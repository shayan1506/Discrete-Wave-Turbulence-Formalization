/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.CoupleTimeIntegral
public import WaveTurbulence.SignedIsserlis
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Proposition 2.12: couple representation of the Dyson correlations

`couple_expectation_identity`: for Gaussian initial data whose covariance `M^{η,η'}` vanishes
outside the ball `B_R`,
`E(\widehat{F_{n₁}^{η₁,ι₁}}(ε^{-1}t, k) \widehat{F_{n₂}^{η₂,ι₂}}(ε^{-1}t, -k)) =
  ∑_{C ∈ 𝒞_{n₁,n₂}^{η₁,η₂,ι₁,ι₂}} J_C(ε^{-1}t, k)` (eq. (2.12)).

The statements are in the library's convention: the torus `(ℝ/2πLℤ)^d`, frequencies
`k = freq L n = n/L` labelled by `n ∈ ℤ^d`, and spatial measure `(2π)^{-d}` times Lebesgue measure.
The paper's box of size `L` is the library's box of size `L/(2π)`.

The proof follows the paper.
* `E|μ_k^η|² = M^{η,η}(k)` (`IsGaussianInitialData.integral_mul_conj`), so almost surely
  `μ_k^{η,ι} = 0` for every `k ∉ B_R` (`IsGaussianInitialData.ae_signedMode_eq_zero`; the first
  claim of Remark 2.8).
* Consequently the decoration sums of Proposition 2.7 are finite sums over the decorations
  with all leaf wave numbers in `B_R ∩ ℤ_L^d` (`treeFourierRHS_eq_sum`,
  `fourierHat_signedDysonCoeff_eq_sum`), and the expectation can be taken term by term.
* Isserlis' theorem gives the expectation of the leaf products, eq. (2.16)
  (`integral_leafProd_mul`).
* The decoration correspondence (2.17) (`sum_decoFinset_wickWeight`) and the rescaling of the
  node times turn the contribution of each pairing into a couple term (`coupleTerm_eq`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ComplexConjugate

namespace WaveTurbulence

open Torus LabelledTree WienerAlgebra

variable {d : ℕ}

/-! ### Lattice points in a ball -/

/-- The lattice points `k ∈ ℤ_L^d` with `|k| ≤ R` (labelled by `ℤ^d`). -/
def ballFinset (L R : ℝ) (d : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-⌈R * L⌉) ⌈R * L⌉).filter
    fun k ↦ sqNorm (freq L k) ≤ R ^ 2

theorem mem_ballFinset {L R : ℝ} (hL : 0 < L) (hR : 0 ≤ R) {k : Fin d → ℤ} :
    k ∈ ballFinset L R d ↔ sqNorm (freq L k) ≤ R ^ 2 := by
  simp only [ballFinset, mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, and_iff_right_iff_imp]
  intro hk j
  have hj : (freq L k j) ^ 2 ≤ R ^ 2 :=
    (Finset.single_le_sum (f := fun i ↦ freq L k i ^ 2) (fun i _ ↦ sq_nonneg _)
      (Finset.mem_univ j)).trans hk
  have habs : |(k j : ℝ) / L| ≤ R := abs_le_of_sq_le_sq' hj hR |> fun h ↦ abs_le.mpr h
  rw [abs_div, abs_of_pos hL, div_le_iff₀ hL] at habs
  have hc : |(k j : ℝ)| ≤ (⌈R * L⌉ : ℝ) := habs.trans (Int.le_ceil _)
  rw [abs_le] at hc
  exact ⟨by exact_mod_cast hc.1, by exact_mod_cast hc.2⟩

theorem neg_mem_ballFinset_iff {L R : ℝ} (hL : 0 < L) (hR : 0 ≤ R) {k : Fin d → ℤ} :
    -k ∈ ballFinset L R d ↔ k ∈ ballFinset L R d := by
  rw [mem_ballFinset hL hR, mem_ballFinset hL hR, freq_neg, sqNorm_neg]

/-! ### Almost sure vanishing of the modes outside the support of `M` -/

theorem neg_one_ne_one_units : (-1 : ℤˣ) ≠ 1 := by decide

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {L : ℝ}
  {μ : (Fin d → ℤ) → Fin 2 → Ω → ℂ} {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ}

namespace IsGaussianInitialData

variable (h : IsGaussianInitialData P L μ M)
include h

/-- `E(μ_k^η \overline{μ_k^η}) = M^{η,η}(k)`. -/
theorem integral_mul_conj (k : Fin d → ℤ) (η : Fin 2) :
    ∫ ω, μ k η ω * conj (μ k η ω) ∂P = M η η (freq L k) := by
  have := h.integral_signedMode_mul k (-k) η η 1 (-1)
  simpa [signedMode, signConj, neg_one_ne_one_units] using this

theorem hasGaussianLaw_mode (k : Fin d → ℤ) (η : Fin 2) : HasGaussianLaw (μ k η) P := by
  simpa using (h.hasGaussianLaw k).map_fun
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) η)

/-- If `M^{η,η}(k) = 0` then `μ_k^η = 0` almost surely. -/
theorem ae_eq_zero_of_eq_zero {k : Fin d → ℤ} {η : Fin 2} (hk : M η η (freq L k) = 0) :
    μ k η =ᵐ[P] 0 := by
  have hint : Integrable (fun ω ↦ ‖μ k η ω‖ ^ 2) P := by
    have h2 := (h.hasGaussianLaw_mode k η).memLp_two
    simpa using h2.integrable_norm_pow (p := 2) two_ne_zero
  have h0 : ∫ ω, ‖μ k η ω‖ ^ 2 ∂P = 0 := by
    have h1 := h.integral_mul_conj k η
    rw [hk] at h1
    have h2 : ∫ ω, μ k η ω * conj (μ k η ω) ∂P = ((∫ ω, ‖μ k η ω‖ ^ 2 ∂P : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      congr 1
      funext ω
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h2] at h1
    exact_mod_cast h1
  have := (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg ‖μ k η ω‖) hint).mp h0
  exact this.mono fun ω hω ↦ by simpa using hω

/-- **Almost surely, all modes outside the ball `B_R` vanish.** -/
theorem ae_signedMode_eq_zero (hL : 0 < L) {R : ℝ} (hR : 0 ≤ R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) :
    ∀ᵐ ω ∂P, ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      signedMode μ η ι k ω = 0 := by
  have hmode : ∀ᵐ ω ∂P, ∀ (k : Fin d → ℤ) (η : Fin 2), k ∉ ballFinset L R d → μ k η ω = 0 := by
    refine ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun η ↦ ?_
    by_cases hk : k ∈ ballFinset L R d
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd hk h
    · have hlt : R ^ 2 < sqNorm (freq L k) := by
        rw [mem_ballFinset hL hR] at hk
        exact lt_of_not_ge hk
      exact (h.ae_eq_zero_of_eq_zero (hM η η _ hlt)).mono fun ω hω _ ↦ hω
  filter_upwards [hmode] with ω hω η ι k hk
  unfold signedMode
  split_ifs
  · exact hω k η hk
  · rw [hω (-k) η ((neg_mem_ballFinset_iff hL hR).not.mpr hk), map_zero]

end IsGaussianInitialData

/-! ### The decoration sums are finite where the modes outside `B_R` vanish -/

variable [hL : Fact (0 < L)]

/-- The decorations `κ ∈ 𝒟_k(T)` with all leaf wave numbers in `B_R`. -/
def decoFinset (L R : ℝ) (T : LabelledTree) (k : Fin d → ℤ) : Finset (Decoration d T) :=
  (Fintype.piFinset fun _ : ↥T.leafSet ↦ ballFinset L R d).filter fun κ ↦ waveNumber T [] κ = k

omit hL in
theorem mem_decoFinset {R : ℝ} {T : LabelledTree} {k : Fin d → ℤ} {κ : Decoration d T} :
    κ ∈ decoFinset L R T k ↔ (∀ l, κ l ∈ ballFinset L R d) ∧ waveNumber T [] κ = k := by
  simp [decoFinset]

variable (ε : ℝ) (Q : Fin 2 → Multiplier d) (fIni : Fin 2 → WienerAlgebra d L)

/-- If all modes outside `B_R` vanish, the decoration sum of Proposition 2.7 is finite. -/
theorem treeFourierRHS_eq_sum {R : ℝ}
    (hzero : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode fIni η ι k = 0)
    (n : ℕ) (T : LabelledTree) (s : ℝ) (k : Fin d → ℤ) :
    treeFourierRHS ε Q fIni n T s k =
      treeConst (d := d) (L := L) ε n T * ∑ κ ∈ decoFinset L R T k, decoratedTerm Q fIni T s κ := by
  rw [treeFourierRHS_eq]
  congr 1
  have h1 : ∑' κ : Decorations d T k, decoratedTerm Q fIni T s κ.1 =
      ∑' κ, ({κ | waveNumber T [] κ = k} : Set (Decoration d T)).indicator
        (decoratedTerm Q fIni T s) κ :=
    tsum_subtype {κ | waveNumber T [] κ = k} (decoratedTerm Q fIni T s)
  set S : Set (Decoration d T) := {κ | waveNumber T [] κ = k} with hS
  rw [h1, tsum_eq_sum (s := decoFinset L R T k)]
  · refine sum_congr rfl fun κ hκ ↦ ?_
    exact Set.indicator_of_mem (s := S) (mem_decoFinset.mp hκ).2 _
  · intro κ hκ
    rw [mem_decoFinset, not_and_or] at hκ
    rcases hκ with hκ | hκ
    · simp only [not_forall] at hκ
      obtain ⟨l, hl⟩ := hκ
      by_cases hroot : waveNumber T [] κ = k
      · rw [Set.indicator_of_mem (s := S) hroot, decoratedTerm_eq]
        exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ l) (hzero _ _ _ hl))
      · exact Set.indicator_of_notMem (s := S) hroot _
    · exact Set.indicator_of_notMem (s := S) hκ _

/-- If all modes outside `B_R` vanish, `\widehat{F_n^{η,ι}}(s,k)` is the finite sum
`∑_{T ∈ 𝒯_n^{ι,η}} treeConst · ∑_{κ ∈ 𝒟_k(T), κ(ℒ(T)) ⊆ B_R} decoratedTerm`. -/
theorem fourierHat_signedDysonCoeff_eq_sum {R : ℝ}
    (hzero : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode fIni η ι k = 0)
    (n : ℕ) (η : Fin 2) (ι : ℤˣ) {s : ℝ} (hs : 0 ≤ s) (k : Fin d → ℤ) :
    fourierHat (signedDysonCoeff ε Q fIni n η ι s) k =
      ∑ T : trees n ι η, treeConst (d := d) (L := L) ε n T.1 *
        ∑ κ ∈ decoFinset L R T.1 k, decoratedTerm Q fIni T.1 s κ := by
  rw [signedDysonCoeff_eq_sum_treeTerm, fourierHat_sum]
  refine sum_congr rfl fun T _ ↦ ?_
  rw [fourierHat_treeTerm ε Q fIni T hs k, treeFourierRHS_eq_sum ε Q fIni hzero]

/-! ### Expectation of the leaf products: Isserlis and coupling maps -/

/-- The colour of a leaf of `ℒ(T) ⊔ ℒ(T')`. -/
def coupleLeafColour {T T' : LabelledTree} : CoupleLeaf T T' → Fin 2 :=
  Sum.elim (fun l ↦ T.colourAt l.1) (fun l ↦ T'.colourAt l.1)

/-- The product of the leaf modes `∏_{𝔩 ∈ ℒ(T)} μ_{κ(𝔩)}^{η_𝔩,ι_𝔩}`. -/
def leafProd (μ : (Fin d → ℤ) → Fin 2 → Ω → ℂ) (T : LabelledTree) (κ : Decoration d T)
    (ω : Ω) : ℂ :=
  ∏ l : ↥T.leafSet, signedMode μ (T.colourAt l) (T.signAt l) (κ l) ω

omit hL in
theorem leafProd_mul_leafProd (T T' : LabelledTree) (κ : Decoration d T) (κ' : Decoration d T')
    (ω : Ω) :
    leafProd μ T κ ω * leafProd μ T' κ' ω =
      ∏ j : CoupleLeaf T T', signedMode μ (coupleLeafColour j) (coupleLeafSign j)
        (Sum.elim κ κ' j) ω := by
  rw [Fintype.prod_sum_type]
  rfl

/-- The Wick weight of a coupling map `σ` on `ℒ(T) ⊔ ℒ(T')` for leaf decorations `κ₁, κ₂`:
`∏_{𝔩 ∈ ℒ_+} δ_{κ(𝔩)+κ(σ(𝔩)),0} M^{η_𝔩,η_{σ(𝔩)}}(κ(𝔩))`. -/
def wickWeight (L : ℝ) (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {T T' : LabelledTree}
    (σ : CoupleLeaf T T' → CoupleLeaf T T') (κ₁ : Decoration d T) (κ₂ : Decoration d T') : ℂ :=
  ∏ l ∈ univ.filter (coupleLeafSign · = 1),
    (if Sum.elim κ₁ κ₂ l + Sum.elim κ₁ κ₂ (σ l) = 0 then
      M (coupleLeafColour l) (coupleLeafColour (σ l)) (freq L (Sum.elim κ₁ κ₂ l)) else 0)


namespace IsGaussianInitialData

variable (h : IsGaussianInitialData P L μ M)
include h

omit hL in
theorem integrable_leafProd_mul (T T' : LabelledTree) (κ : Decoration d T)
    (κ' : Decoration d T') :
    Integrable (fun ω ↦ leafProd μ T κ ω * leafProd μ T' κ' ω) P := by
  simp_rw [leafProd_mul_leafProd]
  exact integrable_comp_of_polyBounded
    (h.hasGaussianLaw_signedModes (Sum.elim κ κ') coupleLeafColour coupleLeafSign)
    (F := fun y ↦ ∏ j, y j) (by fun_prop) (PolyBounded.prod univ fun j _ ↦ PolyBounded.coord j)

omit hL in
/-- **Wick expansion of the leaf products** (eq. (2.16)). Only coupling maps (the pairings of
Definition 2.9) contribute:
`E(∏_{𝔩 ∈ ℒ(T) ⊔ ℒ(T')} μ_{κ(𝔩)}^{η_𝔩,ι_𝔩}) =
  ∑_σ ∏_{𝔩 ∈ ℒ_+} δ_{κ(𝔩)+κ(σ(𝔩)),0} M^{η_𝔩,η_{σ(𝔩)}}(κ(𝔩))`. -/
theorem integral_leafProd_mul (T T' : LabelledTree) (κ : Decoration d T)
    (κ' : Decoration d T') :
    ∫ ω, leafProd μ T κ ω * leafProd μ T' κ' ω ∂P =
      ∑ σ ∈ signedCouplings (coupleLeafSign (T := T) (T' := T')), wickWeight L M σ κ κ' := by
  classical
  unfold wickWeight
  simp_rw [leafProd_mul_leafProd]
  rw [h.integral_prod_signedMode (Sum.elim κ κ') coupleLeafColour coupleLeafSign univ,
    sum_pairings_eq_sum_signedCouplings (sgn := coupleLeafSign)]
  · refine sum_congr rfl fun σ hσ ↦ prod_congr rfl fun l hl ↦ ?_
    have hσ' := mem_signedCouplings.mp hσ
    have hl1 : coupleLeafSign l = 1 := (mem_filter.mp hl).2
    have hσl : coupleLeafSign (σ l) = -coupleLeafSign l := hσ'.sign_apply l
    simp only [signedPairWeight, hσl, true_and, hl1, signConj, ite_true, Units.val_one, one_smul]
  · intro a b hab
    exact ite_eq_right_iff.mpr fun hc ↦ absurd hc.1 hab

end IsGaussianInitialData

/-! ### Expansion of `E(\widehat{F_{n₁}^{η₁,ι₁}}(s,k) \widehat{F_{n₂}^{η₂,ι₂}}(s,-k))` -/

/-- The deterministic factor of a decorated term:
`∏_𝔫 Q_𝔫^T(κ) · ∫_{I_T(s)} ∏_𝔫 e^{iι_𝔫Ω_𝔫^T(κ)t_𝔫} dt`. -/
def detTerm (L : ℝ) (Q : Fin 2 → Multiplier d) (T : LabelledTree) (s : ℝ)
    (κ : Decoration d T) : ℂ :=
  (∏ v ∈ T.nodeSet, nodeWeight L Q T v κ) *
    ∫ τ in T.timeDomain s, ∏ v : ↥T.nodeSet, nodePhase L T κ v (τ v)

theorem decoratedTerm_eq_detTerm_mul (Q : Fin 2 → Multiplier d)
    (fIni : Ω → Fin 2 → WienerAlgebra d L) (ω : Ω) (T : LabelledTree) (s : ℝ)
    (κ : Decoration d T) :
    decoratedTerm Q (fIni ω) T s κ =
      detTerm L Q T s κ * leafProd (fun k η ω ↦ fourierHat (fIni ω η) k) T κ ω :=
  rfl

omit hL in
theorem integral_sum_sum_const_mul {ι κ : Type*} (A : Finset ι) (B : Finset κ) (c : ι → κ → ℂ)
    (f : ι → κ → Ω → ℂ) (hf : ∀ i j, Integrable (f i j) P) :
    ∫ ω, ∑ i ∈ A, ∑ j ∈ B, c i j * f i j ω ∂P = ∑ i ∈ A, ∑ j ∈ B, c i j * ∫ ω, f i j ω ∂P := by
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hf i j).const_mul _]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (hf i j).const_mul _]
  exact sum_congr rfl fun j _ ↦ integral_const_mul _ _

/-- **Expansion of the two-point function into trees and decorations.** -/
theorem integral_fourierHat_mul_eq_sum (ε : ℝ) (Q : Fin 2 → Multiplier d) {R : ℝ} (hR : 0 < R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M)
    (η₁ η₂ : Fin 2) (ι₁ ι₂ : ℤˣ) (n₁ n₂ : ℕ) {s : ℝ} (hs : 0 ≤ s) (k : Fin d → ℤ) :
    ∫ ω, fourierHat (signedDysonCoeff ε Q (fIni ω) n₁ η₁ ι₁ s) k *
        fourierHat (signedDysonCoeff ε Q (fIni ω) n₂ η₂ ι₂ s) (-k) ∂P =
      ∑ T₁ : trees n₁ ι₁ η₁, ∑ T₂ : trees n₂ ι₂ η₂,
        treeConst (d := d) (L := L) ε n₁ T₁.1 * treeConst (d := d) (L := L) ε n₂ T₂.1 *
          ∑ κ₁ ∈ decoFinset L R T₁.1 k, ∑ κ₂ ∈ decoFinset L R T₂.1 (-k),
            detTerm L Q T₁.1 s κ₁ * detTerm L Q T₂.1 s κ₂ *
              ∫ ω, leafProd (fun k η ω ↦ fourierHat (fIni ω η) k) T₁.1 κ₁ ω *
                leafProd (fun k η ω ↦ fourierHat (fIni ω η) k) T₂.1 κ₂ ω ∂P := by
  set μ : (Fin d → ℤ) → Fin 2 → Ω → ℂ := fun k η ω ↦ fourierHat (fIni ω η) k with hμ
  have hG := hdata.ae_signedMode_eq_zero hL.out hR.le hM
  have hpt : ∀ᵐ ω ∂P, fourierHat (signedDysonCoeff ε Q (fIni ω) n₁ η₁ ι₁ s) k *
      fourierHat (signedDysonCoeff ε Q (fIni ω) n₂ η₂ ι₂ s) (-k) =
      ∑ T₁ : trees n₁ ι₁ η₁, ∑ T₂ : trees n₂ ι₂ η₂,
        treeConst (d := d) (L := L) ε n₁ T₁.1 * treeConst (d := d) (L := L) ε n₂ T₂.1 *
          ∑ κ₁ ∈ decoFinset L R T₁.1 k, ∑ κ₂ ∈ decoFinset L R T₂.1 (-k),
            detTerm L Q T₁.1 s κ₁ * detTerm L Q T₂.1 s κ₂ *
              (leafProd μ T₁.1 κ₁ ω * leafProd μ T₂.1 κ₂ ω) := by
    filter_upwards [hG] with ω hω
    have hzero : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
        initialMode (fIni ω) η ι k = 0 := fun η ι k hk ↦ hω η ι k hk
    rw [fourierHat_signedDysonCoeff_eq_sum ε Q (fIni ω) hzero n₁ η₁ ι₁ hs k,
      fourierHat_signedDysonCoeff_eq_sum ε Q (fIni ω) hzero n₂ η₂ ι₂ hs (-k), sum_mul_sum]
    refine sum_congr rfl fun T₁ _ ↦ sum_congr rfl fun T₂ _ ↦ ?_
    rw [mul_mul_mul_comm, sum_mul_sum]
    congr 1
    refine sum_congr rfl fun κ₁ _ ↦ sum_congr rfl fun κ₂ _ ↦ ?_
    rw [decoratedTerm_eq_detTerm_mul, decoratedTerm_eq_detTerm_mul]
    ring
  rw [integral_congr_ae hpt]
  have hinner : ∀ (T₁ : trees n₁ ι₁ η₁) (T₂ : trees n₂ ι₂ η₂), Integrable (fun ω ↦
      ∑ κ₁ ∈ decoFinset L R T₁.1 k, ∑ κ₂ ∈ decoFinset L R T₂.1 (-k),
        detTerm L Q T₁.1 s κ₁ * detTerm L Q T₂.1 s κ₂ *
          (leafProd μ T₁.1 κ₁ ω * leafProd μ T₂.1 κ₂ ω)) P := fun T₁ T₂ ↦
    integrable_finsetSum _ fun κ₁ _ ↦ integrable_finsetSum _ fun κ₂ _ ↦
      (hdata.integrable_leafProd_mul T₁.1 T₂.1 κ₁ κ₂).const_mul _
  rw [integral_sum_sum_const_mul _ _ _ _ hinner]
  refine sum_congr rfl fun T₁ _ ↦ sum_congr rfl fun T₂ _ ↦ ?_
  rw [integral_sum_sum_const_mul _ _ _ _ fun κ₁ κ₂ ↦ hdata.integrable_leafProd_mul T₁.1 T₂.1 κ₁ κ₂]

/-! ### The decoration bijection for a fixed couple -/

namespace Couple

variable (C : Couple)

/-- The left-tree leaf decoration `𝔩 ↦ K_C(𝔩)(κ)` induced by a couple decoration. -/
def decoLeft (κ : C.Decoration d) : WaveTurbulence.Decoration d C.T :=
  fun l ↦ C.leafWave κ (Sum.inl l)

/-- The right-tree leaf decoration `𝔩 ↦ K_C(𝔩)(κ)` induced by a couple decoration. -/
def decoRight (κ : C.Decoration d) : WaveTurbulence.Decoration d C.T' :=
  fun l ↦ C.leafWave κ (Sum.inr l)

omit hL in
theorem sumElim_decoLeft_decoRight (κ : C.Decoration d) :
    Sum.elim (C.decoLeft κ) (C.decoRight κ) = C.leafWave κ := by
  funext l
  cases l <;> rfl

omit hL in
theorem leafWave_pos (κ : C.Decoration d) (l : C.PosLeaf) : C.leafWave κ l.1 = κ l := by
  simp [leafWave, l.2]

omit hL in
theorem waveNumber_decoLeft (κ : C.Decoration d) (v : List (Fin 5)) :
    waveNumber C.T v (C.decoLeft κ) = C.nodeWaveLeft κ v := rfl

omit hL in
theorem waveNumber_decoRight (κ : C.Decoration d) (v : List (Fin 5)) :
    waveNumber C.T' v (C.decoRight κ) = C.nodeWaveRight κ v := rfl

theorem leafWave_mem_ballFinset {R : ℝ} (hR : 0 ≤ R) (κ : C.Decoration d)
    (hκ : ∀ l, κ l ∈ ballFinset L R d) (l : CoupleLeaf C.T C.T') :
    C.leafWave κ l ∈ ballFinset L R d := by
  unfold leafWave
  split_ifs
  · exact hκ _
  · exact (neg_mem_ballFinset_iff hL.out hR).mpr (hκ _)

omit hL in
/-- A pair `(κ₁, κ₂)` with `κ(𝔩) + κ(σ(𝔩)) = 0` for all `𝔩 ∈ ℒ_+` is `K_C(·)(κ)` for
`κ = (κ₁ ⊔ κ₂)|_{ℒ_+}`. -/
theorem leafWave_restrict {κ₁ : WaveTurbulence.Decoration d C.T}
    {κ₂ : WaveTurbulence.Decoration d C.T'}
    (h : ∀ l, coupleLeafSign l = 1 → Sum.elim κ₁ κ₂ l + Sum.elim κ₁ κ₂ (C.σ l) = 0) :
    C.leafWave (fun l : C.PosLeaf ↦ Sum.elim κ₁ κ₂ l.1) = Sum.elim κ₁ κ₂ := by
  funext l
  rcases C.sign_eq_one_or_neg_one l with hl | hl
  · simp [leafWave, hl]
  · have hne : ¬coupleLeafSign l = 1 := by rw [hl]; decide
    have hσ := h (C.σ l) (C.sign_σ_of_neg hl)
    rw [C.σ_involutive l] at hσ
    simp only [leafWave, hne, dite_false]
    exact neg_eq_of_add_eq_zero_right hσ

omit hL in
/-- On the decorations induced by the couple, the Wick weight of `σ` is
`∏_{𝔩 ∈ ℒ(C)_+} M^{η_𝔩,η_{σ(𝔩)}}(κ(𝔩))`. -/
theorem wickWeight_deco (κ : C.Decoration d) :
    wickWeight L M C.σ (C.decoLeft κ) (C.decoRight κ) =
      ∏ l : C.PosLeaf, M (C.leafColour l.1) (C.leafColour (C.σ l.1)) (freq L (κ l)) := by
  classical
  unfold wickWeight
  rw [C.sumElim_decoLeft_decoRight,
    prod_subtype (p := fun x ↦ coupleLeafSign x = 1)
      (univ.filter (coupleLeafSign (T := C.T) (T' := C.T') · = 1)) (fun x ↦ by simp)]
  refine Fintype.prod_congr _ _ fun l ↦ ?_
  rw [ite_eq_left (C.leafWave_add_leafWave_σ κ l.1), C.leafWave_pos κ l]
  rfl

/-- **Decoration correspondence** (eq. (2.17)): for every weight `G` on pairs of tree
decorations,
`∑_{κ₁ ∈ 𝒟_k(T), κ₂ ∈ 𝒟_{-k}(T')} G(κ₁,κ₂) W_σ(κ₁,κ₂) =
  ∑_{κ ∈ 𝒟_k(C)} G(K_C(·)(κ)) ∏_{𝔩 ∈ ℒ(C)_+} M^{η_𝔩,η_{σ(𝔩)}}(κ(𝔩))`.
The left side is restricted to leaf wave numbers in `B_R`. Nothing is lost, because `M`
vanishes outside `B_R`. -/
theorem sum_decoFinset_wickWeight {R : ℝ} (hR : 0 < R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (G : WaveTurbulence.Decoration d C.T → WaveTurbulence.Decoration d C.T' → ℂ)
    (k : Fin d → ℤ) :
    ∑ κ₁ ∈ decoFinset L R C.T k, ∑ κ₂ ∈ decoFinset L R C.T' (-k),
        G κ₁ κ₂ * wickWeight L M C.σ κ₁ κ₂ =
      ∑' κ : C.Decorations d k, G (C.decoLeft κ.1) (C.decoRight κ.1) *
        ∏ l : C.PosLeaf, M (C.leafColour l.1) (C.leafColour (C.σ l.1)) (freq L (κ.1 l)) := by
  classical
  set E : Finset (C.Decorations d k) :=
    (Fintype.piFinset fun _ : C.PosLeaf ↦ ballFinset L R d).subtype
      fun κ ↦ C.nodeWaveLeft κ [] = k with hE
  have hposF : ∀ x, x ∈ univ.filter (coupleLeafSign (T := C.T) (T' := C.T') · = 1) ↔
      coupleLeafSign x = 1 := fun x ↦ by simp
  have hval : ∀ κ : C.Decorations d k, G (C.decoLeft κ.1) (C.decoRight κ.1) *
      ∏ l : C.PosLeaf, M (C.leafColour l.1) (C.leafColour (C.σ l.1)) (freq L (κ.1 l)) =
      G (C.decoLeft κ.1) (C.decoRight κ.1) *
        wickWeight L M C.σ (C.decoLeft κ.1) (C.decoRight κ.1) := fun κ ↦ by
    rw [C.wickWeight_deco]
  -- the right-hand side is a finite sum
  rw [tsum_eq_sum (s := E)]
  swap
  · intro κ hκ
    rw [hE, mem_subtype, Fintype.mem_piFinset] at hκ
    simp only [not_forall] at hκ
    obtain ⟨l, hl⟩ := hκ
    refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ l) (hM _ _ _ ?_))
    rw [mem_ballFinset hL.out hR.le] at hl
    exact lt_of_not_ge hl
  rw [← sum_product']
  symm
  refine sum_bij_ne_zero (fun κ _ _ ↦ (C.decoLeft κ.1, C.decoRight κ.1)) ?_ ?_ ?_
    (fun κ _ _ ↦ hval κ)
  · intro κ hκ _
    rw [hE, mem_subtype, Fintype.mem_piFinset] at hκ
    refine mem_product.mpr ⟨mem_decoFinset.mpr ⟨fun l ↦ ?_, κ.2⟩,
      mem_decoFinset.mpr ⟨fun l ↦ ?_, ?_⟩⟩
    · exact C.leafWave_mem_ballFinset hR.le κ.1 hκ _
    · exact C.leafWave_mem_ballFinset hR.le κ.1 hκ _
    · have h0 := C.nodeWaveLeft_add_nodeWaveRight_root κ.1
      rw [κ.2] at h0
      rw [C.waveNumber_decoRight]
      exact eq_neg_of_add_eq_zero_right h0
  · intro κ _ _ κ' _ _ hκκ'
    refine Subtype.ext (funext fun l ↦ ?_)
    have h1 : Sum.elim (C.decoLeft κ.1) (C.decoRight κ.1) =
        Sum.elim (C.decoLeft κ'.1) (C.decoRight κ'.1) := by
      simp only [Prod.mk.injEq] at hκκ'
      rw [hκκ'.1, hκκ'.2]
    rw [C.sumElim_decoLeft_decoRight, C.sumElim_decoLeft_decoRight] at h1
    rw [← C.leafWave_pos κ.1 l, ← C.leafWave_pos κ'.1 l, h1]
  · rintro ⟨κ₁, κ₂⟩ hp hne
    obtain ⟨h1, h2⟩ := mem_product.mp hp
    obtain ⟨hb1, hr1⟩ := mem_decoFinset.mp h1
    obtain ⟨hb2, -⟩ := mem_decoFinset.mp h2
    have hcon : ∀ l, coupleLeafSign l = 1 →
        Sum.elim κ₁ κ₂ l + Sum.elim κ₁ κ₂ (C.σ l) = 0 := by
      intro l hl
      by_contra hc
      exact hne (mul_eq_zero_of_right _ (prod_eq_zero ((hposF l).mpr hl)
        (ite_eq_right_iff.mpr fun h ↦ absurd h hc)))
    have hw := C.leafWave_restrict hcon
    set κ' : C.Decoration d := fun l ↦ Sum.elim κ₁ κ₂ l.1 with hκ'
    have hfst : κ₁ = C.decoLeft κ' := funext fun l ↦ (congrFun hw (Sum.inl l)).symm
    have hsnd : κ₂ = C.decoRight κ' := funext fun l ↦ (congrFun hw (Sum.inr l)).symm
    have hpair : (κ₁, κ₂) = (C.decoLeft κ', C.decoRight κ') := by rw [← hfst, ← hsnd]
    have hroot : C.nodeWaveLeft κ' [] = k := by
      rw [← C.waveNumber_decoLeft, ← hfst]
      exact hr1
    refine ⟨⟨κ', hroot⟩, ?_, ?_, hpair.symm⟩
    · rw [hE, mem_subtype, Fintype.mem_piFinset]
      rintro ⟨l | l, _⟩
      · exact hb1 l
      · exact hb2 l
    · rw [hval]
      change G (C.decoLeft κ') (C.decoRight κ') *
        wickWeight L M C.σ (C.decoLeft κ') (C.decoRight κ') ≠ 0
      rw [← hfst, ← hsnd]
      exact hne

end Couple

/-! ### Constants and time integrals -/

omit hL in
/-- One tree: `treeConst · detTerm` at time `ε⁻¹t`, after rescaling the node times. -/
theorem treeConst_mul_detTerm {n : ℕ} {ι : ℤˣ} {η : Fin 2} {T : LabelledTree}
    (hT : IsTree n ι η T) {ε : ℝ} (hε : 0 < ε) (Q : Fin 2 → Multiplier d) (κ : Decoration d T)
    (t : ℝ) :
    treeConst (d := d) (L := L) ε n T * detTerm L Q T (ε⁻¹ * t) κ =
      (-Complex.I / (L : ℂ) ^ (2 * d)) ^ n * (∏ v ∈ T.nodeSet, ((T.signAt v : ℤ) : ℂ)) *
        (∏ v ∈ T.nodeSet, nodeWeight L Q T v κ) *
          ∫ τ in T.timeDomain t, ∏ v : ↥T.nodeSet, nodePhase L T κ v (ε⁻¹ * τ v) := by
  have hcard : T.nodeSet.card = n := by rw [card_nodeSet, hT.numNodes_eq]
  unfold treeConst detTerm
  rw [setIntegral_timeDomain_mul T (inv_pos.mpr hε) t, hcard]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have hc : (-(Complex.I * ε) / (L : ℂ) ^ (2 * d)) ^ n * ((ε⁻¹ ^ n : ℝ) : ℂ) =
      (-Complex.I / (L : ℂ) ^ (2 * d)) ^ n := by
    push_cast
    rw [← mul_pow]
    congr 1
    field_simp
  rw [← hc]
  ring

namespace Couple

variable (C : Couple)

/-- **The couple term**: for `T ∈ 𝒯_{n₁}^{ι₁,η₁}`, `T' ∈ 𝒯_{n₂}^{ι₂,η₂}`, the contribution of the
coupling map `σ` to the expansion of the two-point function is `J_C(ε^{-1}t, k)`. -/
theorem coupleTerm_eq {n₁ n₂ : ℕ} {ι₁ ι₂ : ℤˣ} {η₁ η₂ : Fin 2} (hT : IsTree n₁ ι₁ η₁ C.T)
    (hT' : IsTree n₂ ι₂ η₂ C.T') {ε : ℝ} (hε : 0 < ε) (Q : Fin 2 → Multiplier d) {R : ℝ}
    (hR : 0 < R) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) (t : ℝ) (k : Fin d → ℤ) :
    treeConst (d := d) (L := L) ε n₁ C.T * treeConst (d := d) (L := L) ε n₂ C.T' *
        ∑ κ₁ ∈ decoFinset L R C.T k, ∑ κ₂ ∈ decoFinset L R C.T' (-k),
          detTerm L Q C.T (ε⁻¹ * t) κ₁ * detTerm L Q C.T' (ε⁻¹ * t) κ₂ *
            wickWeight L M C.σ κ₁ κ₂ =
      C.coupleTerm ε L Q M t k := by
  rw [C.sum_decoFinset_wickWeight hR hM
    (fun κ₁ κ₂ ↦ detTerm L Q C.T (ε⁻¹ * t) κ₁ * detTerm L Q C.T' (ε⁻¹ * t) κ₂) k]
  unfold coupleTerm
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun κ ↦ ?_
  have hcard : Fintype.card C.Node = n₁ + n₂ := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, card_nodeSet, card_nodeSet,
      hT.numNodes_eq, hT'.numNodes_eq]
  have hsign : ∏ v : C.Node, ((C.nodeSign v : ℤ) : ℂ) =
      (∏ v ∈ C.T.nodeSet, ((C.T.signAt v : ℤ) : ℂ)) *
        ∏ v ∈ C.T'.nodeSet, ((C.T'.signAt v : ℤ) : ℂ) := by
    rw [Fintype.prod_sum_type, ← prod_coe_sort C.T.nodeSet, ← prod_coe_sort C.T'.nodeSet]
    rfl
  have hweight : ∏ v : C.Node, C.nodeWeight L Q κ.1 v =
      (∏ v ∈ C.T.nodeSet, WaveTurbulence.nodeWeight L Q C.T v (C.decoLeft κ.1)) *
        ∏ v ∈ C.T'.nodeSet, WaveTurbulence.nodeWeight L Q C.T' v (C.decoRight κ.1) := by
    rw [Fintype.prod_sum_type, ← prod_coe_sort C.T.nodeSet, ← prod_coe_sort C.T'.nodeSet]
    rfl
  have htime : ∫ τ in C.timeDomain t, ∏ v : C.Node,
      Complex.exp (Complex.I * ((C.nodeSign v : ℤ) : ℂ) * (ε⁻¹ : ℂ) *
        (C.nodeResonance L κ.1 v : ℂ) * τ v) =
      (∫ τ in C.T.timeDomain t, ∏ v : ↥C.T.nodeSet,
        nodePhase L C.T (C.decoLeft κ.1) v (ε⁻¹ * τ v)) *
      ∫ τ in C.T'.timeDomain t, ∏ v : ↥C.T'.nodeSet,
        nodePhase L C.T' (C.decoRight κ.1) v (ε⁻¹ * τ v) := by
    rw [C.setIntegral_timeDomain_prod t (fun v s ↦ Complex.exp (Complex.I *
      ((C.nodeSign v : ℤ) : ℂ) * (ε⁻¹ : ℂ) * (C.nodeResonance L κ.1 v : ℂ) * s))]
    congr 1
    · refine setIntegral_congr_fun (measurableSet_timeDomain _ _)
        fun τ _ ↦ prod_congr rfl fun v _ ↦ ?_
      rw [show C.nodeSign (Sum.inl v) = C.T.signAt v.1 from rfl,
        show C.nodeResonance L κ.1 (Sum.inl v) =
          WaveTurbulence.nodeResonance L C.T v.1 (C.decoLeft κ.1) from rfl]
      unfold nodePhase
      congr 1
      push_cast
      ring
    · refine setIntegral_congr_fun (measurableSet_timeDomain _ _)
        fun τ _ ↦ prod_congr rfl fun v _ ↦ ?_
      rw [show C.nodeSign (Sum.inr v) = C.T'.signAt v.1 from rfl,
        show C.nodeResonance L κ.1 (Sum.inr v) =
          WaveTurbulence.nodeResonance L C.T' v.1 (C.decoRight κ.1) from rfl]
      unfold nodePhase
      congr 1
      push_cast
      ring
  rw [hcard, hsign, hweight, htime, pow_add]
  have h1 := treeConst_mul_detTerm (L := L) hT hε Q (C.decoLeft κ.1) t
  have h2 := treeConst_mul_detTerm (L := L) hT' hε Q (C.decoRight κ.1) t
  calc _ = (treeConst (d := d) (L := L) ε n₁ C.T * detTerm L Q C.T (ε⁻¹ * t) (C.decoLeft κ.1)) *
        (treeConst (d := d) (L := L) ε n₂ C.T' *
          detTerm L Q C.T' (ε⁻¹ * t) (C.decoRight κ.1)) *
        ∏ l : C.PosLeaf, M (C.leafColour l.1) (C.leafColour (C.σ l.1)) (freq L (κ.1 l)) := by
        ring
    _ = _ := by
        rw [h1, h2]
        ring

end Couple

/-! ### Summing over couples -/

theorem isCouplingMap_iff {T T' : LabelledTree} {σ : CoupleLeaf T T' → CoupleLeaf T T'} :
    IsCouplingMap σ ↔ IsSignedCoupling coupleLeafSign σ := Iff.rfl

omit hL in
/-- `∑_{T ∈ 𝒯_{n₁}^{ι₁,η₁}} ∑_{T' ∈ 𝒯_{n₂}^{ι₂,η₂}} ∑_{σ coupling map} f(T,T',σ) =
∑_{C ∈ 𝒞_{n₁,n₂}^{η₁,η₂,ι₁,ι₂}} f(C)`. -/
theorem sum_trees_sum_signedCouplings_eq (n₁ n₂ : ℕ) (η₁ η₂ : Fin 2) (ι₁ ι₂ : ℤˣ)
    (f : Couple → ℂ) :
    ∑ T₁ : trees n₁ ι₁ η₁, ∑ T₂ : trees n₂ ι₂ η₂,
        ∑ σ ∈ (signedCouplings (coupleLeafSign (T := T₁.1) (T' := T₂.1))).attach,
          f ⟨T₁.1, T₂.1, σ.1, isCouplingMap_iff.mpr (mem_signedCouplings.mp σ.2)⟩ =
      ∑ C ∈ coupleFinset n₁ n₂ η₁ η₂ ι₁ ι₂, f C := by
  rw [← sum_product' (s := (univ : Finset (trees n₁ ι₁ η₁)))
      (t := (univ : Finset (trees n₂ ι₂ η₂)))
      (f := fun T₁ T₂ ↦ ∑ σ ∈ (signedCouplings (coupleLeafSign (T := T₁.1) (T' := T₂.1))).attach,
        f ⟨T₁.1, T₂.1, σ.1, isCouplingMap_iff.mpr (mem_signedCouplings.mp σ.2)⟩)]
  refine (sum_sigma' (univ ×ˢ univ)
    (fun p : trees n₁ ι₁ η₁ × trees n₂ ι₂ η₂ ↦
      (signedCouplings (coupleLeafSign (T := p.1.1) (T' := p.2.1))).attach)
    (fun p σ ↦ f ⟨p.1.1, p.2.1, σ.1,
      isCouplingMap_iff.mpr (mem_signedCouplings.mp σ.2)⟩)).trans ?_
  refine sum_bij' (fun x _ ↦ ⟨x.1.1.1, x.1.2.1, x.2.1,
      isCouplingMap_iff.mpr (mem_signedCouplings.mp x.2.2)⟩)
    (fun C hC ↦ ⟨(⟨C.T, (mem_coupleFinset.mp hC).1⟩, ⟨C.T', (mem_coupleFinset.mp hC).2⟩),
      ⟨C.σ, mem_signedCouplings.mpr (isCouplingMap_iff.mp C.isCouplingMap)⟩⟩) ?_ ?_ ?_ ?_ ?_
  · intro x _
    exact mem_coupleFinset.mpr ⟨x.1.1.2, x.1.2.2⟩
  · intro C _
    simp
  · intro x _
    rfl
  · intro C _
    rfl
  · intro x _
    rfl

omit hL in
theorem sum_sum_sum_comm {α β γ : Type*} (A : Finset α) (B : Finset β) (S : Finset γ)
    (F : α → β → γ → ℂ) :
    ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ S, F a b c = ∑ c ∈ S, ∑ a ∈ A, ∑ b ∈ B, F a b c := by
  calc ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ S, F a b c = ∑ a ∈ A, ∑ c ∈ S, ∑ b ∈ B, F a b c :=
        sum_congr rfl fun a _ ↦ sum_comm
    _ = ∑ c ∈ S, ∑ a ∈ A, ∑ b ∈ B, F a b c := sum_comm

/-! ### The couple expectation identity -/

/-- **Proposition 2.12** (couple representation of the Dyson correlations), eq. (2.12). Let
`ε > 0`, let `M^{η,η'}` vanish outside the ball `B_R` (`R > 0`), and let the random initial data
satisfy the assumptions of eq. (1.6). Then for all `η₁, η₂ ∈ {0,1}`, `ι₁, ι₂ ∈ {±}`,
`n₁, n₂ ∈ ℕ`, `t ≥ 0` and `k ∈ ℤ_L^d`,
`E(\widehat{F_{n₁}^{η₁,ι₁}}(ε^{-1}t, k) \widehat{F_{n₂}^{η₂,ι₂}}(ε^{-1}t, -k)) =
  ∑_{C ∈ 𝒞_{n₁,n₂}^{η₁,η₂,ι₁,ι₂}} J_C(ε^{-1}t, k)`,
with `J_C(ε^{-1}t, k)` as in eq. (2.13) (`Couple.coupleTerm`). The statement is in the library's
convention, in which these formulas read as in the paper. -/
theorem couple_expectation_identity {ε : ℝ} (hε : 0 < ε) (Q : Fin 2 → Multiplier d)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {R : ℝ} (hR : 0 < R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M)
    (η₁ η₂ : Fin 2) (ι₁ ι₂ : ℤˣ) (n₁ n₂ : ℕ) {t : ℝ} (ht : 0 ≤ t) (k : Fin d → ℤ) :
    ∫ ω, fourierHat (signedDysonCoeff ε Q (fIni ω) n₁ η₁ ι₁ (ε⁻¹ * t)) k *
        fourierHat (signedDysonCoeff ε Q (fIni ω) n₂ η₂ ι₂ (ε⁻¹ * t)) (-k) ∂P =
      ∑ C ∈ coupleFinset n₁ n₂ η₁ η₂ ι₁ ι₂, C.coupleTerm ε L Q M t k := by
  have hs : 0 ≤ ε⁻¹ * t := mul_nonneg (inv_nonneg.mpr hε.le) ht
  rw [integral_fourierHat_mul_eq_sum ε Q hR hM fIni hdata η₁ η₂ ι₁ ι₂ n₁ n₂ hs k,
    ← sum_trees_sum_signedCouplings_eq]
  refine sum_congr rfl fun T₁ _ ↦ sum_congr rfl fun T₂ _ ↦ ?_
  simp_rw [hdata.integral_leafProd_mul, mul_sum]
  rw [sum_sum_sum_comm, ← sum_attach]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [← Couple.coupleTerm_eq ⟨T₁.1, T₂.1, σ.1, isCouplingMap_iff.mpr (mem_signedCouplings.mp σ.2)⟩
    T₁.2 T₂.2 hε Q hR hM t k, mul_sum]
  refine sum_congr rfl fun κ₁ _ ↦ ?_
  rw [mul_sum]

end WaveTurbulence
