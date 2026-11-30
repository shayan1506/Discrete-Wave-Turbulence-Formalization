/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.FlowerFourierMacro
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Proposition 3.21: the Fourier formula for flower-tree functionals

Proposition 3.21 (flower kernel representation), eq. (3.52) with the flower kernel `𝒢_T` of
eq. (3.53): the analogue of Proposition 2.7 with a time-dependent flower leaf.

* `flowerTerm_fourier_main`: `\hat{J^𝔣_T}(t,k)` as a decoration series with the flower mode
  `\hat v^{η_𝔣,ι_𝔣}(t_{P(𝔣)}, κ(𝔣))` inside the time integral over `I_T(t)` (the first display of
  the proof of Proposition 3.21);
* `hasSum_fourierHat_flowerTerm` (summable form) and `fourierHat_flowerTerm` (Proposition 3.21):
  `\hat{J^𝔣_T}(t,k) = L^{-d} ∑_{k_𝔣} ∫_0^t \hat v^{η_𝔣,ι_𝔣}(s,k_𝔣) 𝒢_T(t,s,k,k_𝔣) ds`;
* `hasSum_fourierHat_signedFlowerIterate`, `fourierHat_signedFlowerIterate_macro`: eq. (3.55), in
  microscopic and in macroscopic time.

The exchange of `∑_κ` and `∫ ds` is controlled by an integrated invariant (`FlowerGood`), not by
`sup_s |\hat v(s,·)|`, which need not be summable.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree Finset MeasureTheory Torus WienerAlgebra

variable {d : ℕ} {L : ℝ} [Fact (0 < L)]
variable (ε : ℝ) (Q : Fin 2 → Multiplier d) (fIni : Fin 2 → WienerAlgebra d L)

/-! ### Tonelli for integrated `ℓ¹` families -/

/-- If `Φ(x, ·) ∈ ℓ¹` with `‖Φ(x, ·)‖_{ℓ¹} ≤ B` for every `x`, then `p ↦ ∫ |Φ(x,p)| dμ(x)` is
summable for a finite measure `μ`. -/
theorem summable_integral_norm_of_tsum_le {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [Countable ι] {Φ : X → ι → ℂ}
    (hm : ∀ p, AEStronglyMeasurable (fun x ↦ Φ x p) μ) (hs : ∀ x, Summable fun p ↦ ‖Φ x p‖)
    {B : ℝ} (hb : ∀ x, ∑' p, ‖Φ x p‖ ≤ B) :
    Summable fun p ↦ ∫ x, ‖Φ x p‖ ∂μ := by
  simp_rw [integral_norm_eq_lintegral_enorm (hm _)]
  refine ENNReal.summable_toReal ?_
  rw [← lintegral_tsum fun p ↦ (hm p).enorm]
  refine ne_top_of_le_ne_top (b := ∫⁻ _x, ENNReal.ofReal B ∂μ) ?_ (lintegral_mono fun x ↦ ?_)
  · rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  · simp_rw [← ofReal_norm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) (hs x)]
    exact ENNReal.ofReal_le_ofReal (hb x)

/-! ### Time integrals with bounded factors -/

namespace LabelledTree

theorem integrable_indicator_timeDomain_of_le (T : LabelledTree) (t : ℝ)
    {g : List (Fin 5) → ℝ → ℂ} (hg : ∀ v, Continuous (g v)) {C : ℝ} (hb : ∀ v s, ‖g v s‖ ≤ C) :
    Integrable ((T.timeDomain t).indicator fun τ ↦ ∏ v : ↥T.nodeSet, g v.1 (τ v)) := by
  rw [integrable_indicator_iff (measurableSet_timeDomain T t)]
  refine IntegrableOn.of_bound (volume_timeDomain_lt_top T t)
    (continuous_finsetProd _ fun v _ ↦ (hg v.1).comp (continuous_apply v)).aestronglyMeasurable
    (C ^ Fintype.card ↥T.nodeSet) (Filter.Eventually.of_forall fun τ ↦ ?_)
  rw [norm_prod, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun v _ ↦ hb _ _

section Node

variable {ι : ℤˣ} {η : Fin 2} {T₀ T₁ T₂ T₃ T₄ : LabelledTree}

local notation "𝐓" => node ι η T₀ T₁ T₂ T₃ T₄

/-- `timeIntegral_node` for factors bounded by an arbitrary constant. -/
theorem timeIntegral_node_of_le {t : ℝ} (ht : 0 ≤ t) {g : List (Fin 5) → ℝ → ℂ}
    (hg : ∀ v, Continuous (g v)) {C : ℝ} (hb : ∀ v s, ‖g v s‖ ≤ C) :
    𝐓.timeIntegral g t =
      ∫ s in (0 : ℝ)..t, g [] s * ∏ i : Fin 5, (𝐓.child i).timeIntegral (fun v ↦ g (i :: v)) s := by
  set F := (𝐓.timeDomain t).indicator fun τ ↦ ∏ v : ↥𝐓.nodeSet, g v.1 (τ v) with hF
  have hint := integrable_indicator_timeDomain_of_le 𝐓 t hg hb
  have hΦ := measurePreserving_timeEquiv (ι := ι) (η := η) (T₀ := T₀) (T₁ := T₁) (T₂ := T₂)
    (T₃ := T₃) (T₄ := T₄)
  have hpt : ∀ z : ℝ × ((Σ i : Fin 5, ↥(𝐓.child i).nodeSet) → ℝ), F (timeEquiv.symm z) =
      (Set.Icc 0 t).indicator (g []) z.1 * ∏ i : Fin 5,
        ((𝐓.child i).timeDomain z.1).indicator
          (fun σ ↦ ∏ v : ↥(𝐓.child i).nodeSet, g (i :: v.1) (σ v)) (fun v ↦ z.2 ⟨i, v⟩) := by
    intro z
    rw [hF]
    by_cases hmem : timeEquiv.symm z ∈ 𝐓.timeDomain t
    · rw [Set.indicator_of_mem hmem]
      rw [mem_timeDomain_node_iff] at hmem
      obtain ⟨h0, hi⟩ := hmem
      rw [timeEquiv_symm_root] at h0 hi
      rw [Set.indicator_of_mem h0, prod_nodeSet_node]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Set.indicator_of_mem (show (fun v ↦ z.2 ⟨i, v⟩) ∈ _ from hi i)]
      rfl
    · rw [Set.indicator_of_notMem hmem]
      rw [mem_timeDomain_node_iff, timeEquiv_symm_root, not_and_or] at hmem
      rcases hmem with h0 | hi
      · rw [Set.indicator_of_notMem h0, zero_mul]
      · simp only [not_forall] at hi
        obtain ⟨i, hi⟩ := hi
        rw [Finset.prod_eq_zero (Finset.mem_univ i)
          (Set.indicator_of_notMem (show (fun v ↦ z.2 ⟨i, v⟩) ∉ _ from hi) _), mul_zero]
  have h1 : ∫ τ, F τ = ∫ z, F (timeEquiv.symm z) := by
    rw [← hΦ.symm.integral_comp' F]
  rw [timeIntegral, ← integral_indicator (measurableSet_timeDomain 𝐓 t), ← hF, h1]
  have hint' : Integrable (fun z ↦ F (timeEquiv.symm z)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hΦ.symm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _) |>.mpr hint
  rw [Measure.volume_eq_prod, integral_prod _ hint']
  simp_rw [hpt]
  simp only [integral_const_mul]
  have hinner : ∀ s : ℝ, ∫ σ : (Σ i : Fin 5, ↥(𝐓.child i).nodeSet) → ℝ, ∏ i : Fin 5,
      ((𝐓.child i).timeDomain s).indicator
        (fun σ ↦ ∏ v : ↥(𝐓.child i).nodeSet, g (i :: v.1) (σ v)) (fun v ↦ σ ⟨i, v⟩) =
      ∏ i : Fin 5, (𝐓.child i).timeIntegral (fun v ↦ g (i :: v)) s := by
    intro s
    rw [integral_pi_sigma_prod (κ := fun i ↦ ↥(𝐓.child i).nodeSet)
      (fun i ↦ ((𝐓.child i).timeDomain s).indicator
        (fun σ ↦ ∏ v : ↥(𝐓.child i).nodeSet, g (i :: v.1) (σ v)))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [integral_indicator (measurableSet_timeDomain _ s)]
    rfl
  simp_rw [hinner]
  have hind : ∀ s : ℝ, (Set.Icc 0 t).indicator (g []) s *
      ∏ i : Fin 5, (𝐓.child i).timeIntegral (fun v ↦ g (i :: v)) s =
      (Set.Icc 0 t).indicator (fun s ↦ g [] s *
        ∏ i : Fin 5, (𝐓.child i).timeIntegral (fun v ↦ g (i :: v)) s) s := by
    intro s
    by_cases hs : s ∈ Set.Icc 0 t
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs]
    · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs, zero_mul]
  simp_rw [hind]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ht]

end Node

/-- `continuous_timeIntegral` for factors bounded by an arbitrary constant. -/
theorem continuous_timeIntegral_of_le (T : LabelledTree) {g : List (Fin 5) → ℝ → ℂ}
    (hg : ∀ v, Continuous (g v)) {C : ℝ} (hb : ∀ v s, ‖g v s‖ ≤ C) :
    Continuous (T.timeIntegral g) := by
  induction T generalizing g with
  | leaf ι η =>
    have : (leaf ι η).timeIntegral g = fun _ ↦ 1 := funext (timeIntegral_leaf ι η g)
    rw [this]
    exact continuous_const
  | node ι η T₀ T₁ T₂ T₃ T₄ h₀ h₁ h₂ h₃ h₄ =>
    have hc : ∀ i : Fin 5, Continuous (((node ι η T₀ T₁ T₂ T₃ T₄).child i).timeIntegral
        (fun v ↦ g (i :: v))) := by
      intro i
      match i with
      | 0 => exact h₀ (fun v ↦ hg _) (fun v ↦ hb _)
      | 1 => exact h₁ (fun v ↦ hg _) (fun v ↦ hb _)
      | 2 => exact h₂ (fun v ↦ hg _) (fun v ↦ hb _)
      | 3 => exact h₃ (fun v ↦ hg _) (fun v ↦ hb _)
      | 4 => exact h₄ (fun v ↦ hg _) (fun v ↦ hb _)
    set h : ℝ → ℂ := fun s ↦ g [] s * ∏ i : Fin 5,
      ((node ι η T₀ T₁ T₂ T₃ T₄).child i).timeIntegral (fun v ↦ g (i :: v)) s with hh
    have hhc : Continuous h := (hg []).mul (continuous_finsetProd _ fun i _ ↦ hc i)
    have heq : (node ι η T₀ T₁ T₂ T₃ T₄).timeIntegral g =
        fun s ↦ ∫ s' in (0 : ℝ)..max s 0, h s' := by
      funext s
      rcases le_or_gt 0 s with hs | hs
      · rw [max_eq_left hs, timeIntegral_node_of_le hs hg hb]
      · rw [max_eq_right hs.le, intervalIntegral.integral_same, timeIntegral_node_of_neg hs]
    rw [heq]
    exact (continuous_iff_continuousAt.mpr fun s ↦
      (hhc.integral_hasStrictDerivAt 0 s).hasDerivAt.continuousAt).comp
        (continuous_id.max continuous_const)

/-- The time integral only sees the factors at the nodes. -/
theorem timeIntegral_congr (T : LabelledTree) {g g' : List (Fin 5) → ℝ → ℂ}
    (h : ∀ w ∈ T.nodeSet, g w = g' w) (s : ℝ) : T.timeIntegral g s = T.timeIntegral g' s := by
  unfold timeIntegral
  congr 1
  funext τ
  exact Finset.prod_congr rfl fun w _ ↦ by rw [h w.1 w.2]

end LabelledTree

/-! ### The root step of Proposition 2.7 for general child data -/

section Root

variable {ι : ℤˣ} {η : Fin 2} {T₀ T₁ T₂ T₃ T₄ : LabelledTree}

local notation "𝐓" => node ι η T₀ T₁ T₂ T₃ T₄

/-- The root summand `Q_r(κ) e^{iιΩ_r(κ)s} ∏_j D_j(s, κ|_j)` of the Duhamel integral at the root. -/
def rootSummand (L : ℝ) (D : ∀ j : Fin 5, ℝ → Decoration d (𝐓.child j) → ℂ) (s : ℝ)
    (κ : Decoration d 𝐓) : ℂ :=
  nodeWeight L Q 𝐓 [] κ * nodePhase L 𝐓 κ [] s * ∏ j, D j s (restrictChild κ j)

/-- **Root step at a fixed time** (proof of Proposition 2.7): if the Fourier coefficients of the
five inputs are `C_j ∑_{κ ∈ 𝒟_p(T_j)} D_j(κ)` with `D_j ∈ ℓ¹`, then the Fourier coefficients of
`C^{η,ι}(s, X)` are `-iιε/L^{2d} ∏ C_j ∑_{κ ∈ 𝒟_k(T)} Q_r(κ) e^{iιΩ_r s} ∏_j D_j(κ|_j)`. -/
theorem fourierHat_signedOperator_root {n : ℕ} (hT : IsTree n ι η 𝐓) (s : ℝ)
    (X : Fin 5 → WienerAlgebra d L) (C : Fin 5 → ℂ)
    (D : ∀ j : Fin 5, Decoration d (𝐓.child j) → ℂ) (hD : ∀ j, Summable fun κ ↦ ‖D j κ‖)
    (hX : ∀ j p, fourierHat (X j) p = C j * ∑' κ : Decorations d (𝐓.child j) p, D j κ.1)
    (k : Fin d → ℤ) :
    fourierHat (signedOperator ε Q η ι s X) k =
      signedOperatorPrefactor ε ι d L * ((∏ j, C j) * ∑' κ : Decorations d 𝐓 k,
        nodeWeight L Q 𝐓 [] κ.1 * nodePhase L 𝐓 κ.1 [] s * ∏ j, D j (restrictChild κ.1 j)) := by
  set Φ : (Fin 5 → Fin d → ℤ) → ℂ := fun p ↦
    Complex.exp (Complex.I * ((ι : ℤ) : ℂ) * s *
      resonanceFactor (freq L k) (fun i ↦ freq L (p i))) *
    signedMultiplier (Q η) ι (fun i ↦ freq L (p i)) with hΦ
  have hΦb : ∀ p, ‖Φ p‖ ≤ ‖Q η‖ := by
    intro p
    rw [hΦ, norm_mul, norm_exp_phase, one_mul]
    exact norm_signedMultiplier_le _ _ _
  let e : Decorations d 𝐓 k ≃
      {x : ∀ i, Decoration d (𝐓.child i) // ∑ i, waveNumber (𝐓.child i) [] (x i) = k} :=
    decorationEquiv.subtypeEquiv fun κ ↦ by rw [waveNumber_nil]; rfl
  rw [fourierHat_signedOperator, signedOperatorCoeff]
  congr 1
  have hsum : ∀ p : {p : Fin 5 → Fin d → ℤ // ∑ i, p i = k},
      signedOperatorSummand Q η ι s X k p.1 =
      (∏ i, C i) * (Φ p.1 * ∏ i, ∑' κ : Decorations d (𝐓.child i) (p.1 i), D i κ.1) := by
    intro p
    rw [signedOperatorSummand, Finset.prod_congr rfl fun i _ ↦ hX i (p.1 i),
      Finset.prod_mul_distrib]
    simp only [hΦ]
    ring
  rw [tsum_congr hsum, tsum_mul_left]
  congr 1
  rw [tsum_fiber_prod (fun i ↦ waveNumber (𝐓.child i) []) D hD Φ hΦb k]
  rw [← e.tsum_eq]
  refine tsum_congr fun κ ↦ ?_
  have hk : waveNumber 𝐓 [] κ.1 = k := κ.2
  have hroot : Φ (fun i ↦ waveNumber (𝐓.child i) [] (restrictChild κ.1 i)) =
      nodeWeight L Q 𝐓 [] κ.1 * nodePhase L 𝐓 κ.1 [] s := by
    simp only [hΦ]
    rw [nodeWeight_nil, nodePhase, signAt_nil, nodeResonance_nil hT, hk, mul_comm]
    congr 2
    ring
  change Φ (fun i ↦ waveNumber (𝐓.child i) [] (restrictChild κ.1 i)) *
    ∏ i, D i (restrictChild κ.1 i) = _
  rw [hroot]

/-- **Root step, integrated** (proof of Proposition 2.7, with the exchange of `∑_κ` and `∫ ds`
justified by the summability of `κ ↦ ∫_0^t |rootSummand|`). -/
theorem fourierHat_integral_signedOperator_root {n : ℕ} (hT : IsTree n ι η 𝐓) {t : ℝ}
    (ht : 0 ≤ t) (X : Fin 5 → ℝ → WienerAlgebra d L)
    (hXc : ∀ j, ContinuousOn (X j) (Set.Icc 0 t)) (C : Fin 5 → ℂ)
    (D : ∀ j : Fin 5, ℝ → Decoration d (𝐓.child j) → ℂ)
    (hD : ∀ j, ∀ s ∈ Set.Icc 0 t, Summable fun κ ↦ ‖D j s κ‖)
    (hX : ∀ j, ∀ s ∈ Set.Icc 0 t, ∀ p,
      fourierHat (X j s) p = C j * ∑' κ : Decorations d (𝐓.child j) p, D j s κ.1)
    (hG : ∀ κ : Decoration d 𝐓, ContinuousOn (fun s ↦ rootSummand Q L D s κ) (Set.Icc 0 t))
    (k : Fin d → ℤ)
    (hsum : Summable fun κ : Decorations d 𝐓 k ↦ ∫ s in (0 : ℝ)..t, ‖rootSummand Q L D s κ.1‖) :
    fourierHat (∫ s in (0 : ℝ)..t, signedOperator ε Q η ι s fun j ↦ X j s) k =
      signedOperatorPrefactor ε ι d L * ((∏ j, C j) *
        ∑' κ : Decorations d 𝐓 k, ∫ s in (0 : ℝ)..t, rootSummand Q L D s κ.1) := by
  have hint : IntervalIntegrable (fun s ↦ signedOperator ε Q η ι s fun j ↦ X j s) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le ht]
    exact ContinuousOn.signedOperator' ε Q η ι continuousOn_id (continuousOn_pi.mpr hXc)
  rw [fourierHat_intervalIntegral hint]
  rw [intervalIntegral.integral_congr (g := fun s ↦ signedOperatorPrefactor ε ι d L *
      ((∏ j, C j) * ∑' κ : Decorations d 𝐓 k, rootSummand Q L D s κ.1)) fun s hs ↦ by
        rw [Set.uIcc_of_le ht] at hs
        exact fourierHat_signedOperator_root ε Q hT s _ C (fun j ↦ D j s) (fun j ↦ hD j s hs)
          (fun j ↦ hX j s hs) k]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  congr 2
  rw [intervalIntegral.integral_of_le ht]
  simp_rw [intervalIntegral.integral_of_le ht]
  refine (integral_tsum_of_summable_integral_norm (fun κ ↦ ?_) ?_).symm
  · exact ((hG κ.1).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  · simpa only [intervalIntegral.integral_of_le ht] using hsum

omit [Fact (0 < L)] in
/-- The constants of eq. (2.8) at the root. -/
theorem treeConst_node :
    treeConst (d := d) (L := L) ε 𝐓.numNodes 𝐓 = signedOperatorPrefactor ε ι d L *
      ∏ j, treeConst (d := d) (L := L) ε (𝐓.child j).numNodes (𝐓.child j) := by
  have c₀ : 𝐓.child 0 = T₀ := rfl
  have c₁ : 𝐓.child 1 = T₁ := rfl
  have c₂ : 𝐓.child 2 = T₂ := rfl
  have c₃ : 𝐓.child 3 = T₃ := rfl
  have c₄ : 𝐓.child 4 = T₄ := rfl
  simp only [treeConst, prod_nodeSet_node', signAt_nil, signAt_cons, Fin.prod_univ_five,
    signedOperatorPrefactor, c₀, c₁, c₂, c₃, c₄, numNodes]
  ring

end Root

/-! ### Flower decorated terms -/

/-- The node factor `e^{iι_𝔫Ω_𝔫 σ}`, multiplied by the flower mode `φ(σ)` at the parent of the
flower at position `f`. -/
def flowerFactor (L : ℝ) (T : LabelledTree) (f : List (Fin 5)) (φ : ℝ → ℂ) (κ : Decoration d T)
    (w : List (Fin 5)) (σ : ℝ) : ℂ :=
  (if w = f.dropLast then φ σ else 1) * nodePhase L T κ w σ

/-- `∫_{I_T(s)} φ(t_{P(𝔣)}) ∏_𝔫 e^{iι_𝔫Ω_𝔫 t_𝔫} dt` (for `T` the trivial tree, `𝔣 = r_T` and
the value is `φ(s)`). -/
def flowerTime (L : ℝ) (T : LabelledTree) (f : List (Fin 5)) (φ : ℝ → ℂ) (κ : Decoration d T)
    (s : ℝ) : ℂ :=
  (if f = [] then φ s else 1) * T.timeIntegral (flowerFactor L T f φ κ) s

/-- `∏_{𝔩 ≠ 𝔣} μ_{κ(𝔩)}^{η_𝔩,ι_𝔩}`, as a product over all leaves. -/
def flowerLeafProd (T : LabelledTree) (f : ↥T.leafSet) (κ : Decoration d T) : ℂ :=
  ∏ l : ↥T.leafSet, if l = f then 1 else initialMode fIni (T.colourAt l) (T.signAt l) (κ l)

/-- The summand of the flower analogue of eq. (2.8), with flower mode `Φ(σ, k_𝔣)` (in
Proposition 3.21, `Φ(σ, ·) = \hat v^{η_𝔣,ι_𝔣}(σ, ·)`). -/
def flowerDec (T : LabelledTree) (f : ↥T.leafSet) (Φ : ℝ → (Fin d → ℤ) → ℂ) (s : ℝ)
    (κ : Decoration d T) : ℂ :=
  (∏ w ∈ T.nodeSet, nodeWeight L Q T w κ) * flowerTime L T f.1 (fun σ ↦ Φ σ (κ f)) κ s *
    flowerLeafProd fIni T f κ

/-- The integrability invariant of the induction: `‖flowerDec(s, ·)‖ ∈ ℓ¹` for every `s ≥ 0`,
and `κ ↦ ∫_0^t ‖flowerDec(s, κ)‖ ds` is summable for every `t ≥ 0`. -/
def FlowerGood (T : LabelledTree) (f : ↥T.leafSet) (Φ : ℝ → (Fin d → ℤ) → ℂ) : Prop :=
  (∀ s, 0 ≤ s → Summable fun κ : Decoration d T ↦ ‖flowerDec Q fIni T f Φ s κ‖) ∧
    ∀ t, 0 ≤ t → Summable fun κ : Decoration d T ↦ ∫ s in (0 : ℝ)..t, ‖flowerDec Q fIni T f Φ s κ‖

/-- The `κ`-summable bound `∏_𝔫 ‖Q^{η_𝔫}‖ |I_T(s)| ∏_𝔩 |μ_{κ(𝔩)}|` of `decoratedTerm`. -/
def decBound (T : LabelledTree) (s : ℝ) (κ : Decoration d T) : ℝ :=
  decoratedBound Q T s * ∏ l : ↥T.leafSet, ‖initialMode fIni (T.colourAt l) (T.signAt l) (κ l)‖

omit [Fact (0 < L)] in
theorem continuous_flowerFactor (T : LabelledTree) (f : List (Fin 5)) {φ : ℝ → ℂ}
    (hφ : Continuous φ) (κ : Decoration d T) (w : List (Fin 5)) :
    Continuous (flowerFactor L T f φ κ w) := by
  unfold flowerFactor
  split_ifs
  · exact hφ.mul (continuous_nodePhase T κ w)
  · exact continuous_const.mul (continuous_nodePhase T κ w)

omit [Fact (0 < L)] in
theorem norm_flowerFactor_le (T : LabelledTree) (f : List (Fin 5)) {φ : ℝ → ℂ} {B : ℝ}
    (hφ : ∀ σ, ‖φ σ‖ ≤ B) (κ : Decoration d T) (w : List (Fin 5)) (σ : ℝ) :
    ‖flowerFactor L T f φ κ w σ‖ ≤ max B 1 := by
  unfold flowerFactor
  rw [norm_mul, norm_nodePhase, mul_one]
  split_ifs
  · exact (hφ σ).trans (le_max_left _ _)
  · simp

theorem continuous_flowerDec (T : LabelledTree) (f : ↥T.leafSet) {Φ : ℝ → (Fin d → ℤ) → ℂ}
    (hΦc : ∀ p, Continuous fun s ↦ Φ s p) {B : ℝ} (hΦn : ∀ s p, ‖Φ s p‖ ≤ B)
    (κ : Decoration d T) : Continuous fun s ↦ flowerDec Q fIni T f Φ s κ := by
  unfold flowerDec flowerTime
  refine (continuous_const.mul (Continuous.mul ?_ (continuous_timeIntegral_of_le T
    (continuous_flowerFactor T f.1 (hΦc _) κ)
    (norm_flowerFactor_le T f.1 (fun σ ↦ hΦn σ _) κ)))).mul continuous_const
  split_ifs
  · exact hΦc _
  · exact continuous_const

theorem flowerDec_leaf (ι : ℤˣ) (η : Fin 2) (f : ↥(leaf ι η).leafSet)
    (Φ : ℝ → (Fin d → ℤ) → ℂ) (s : ℝ) (κ : Decoration d (leaf ι η)) :
    flowerDec Q fIni (leaf ι η) f Φ s κ = Φ s (κ f) := by
  have hf : f.1 = [] := Finset.mem_singleton.mp f.2
  have hsub : ∀ l : ↥(leaf ι η).leafSet, l = f := fun l ↦
    Subtype.ext ((Finset.mem_singleton.mp l.2).trans hf.symm)
  have hN : (leaf ι η).nodeSet = ∅ := rfl
  have hΛ : flowerLeafProd fIni (leaf ι η) f κ = 1 :=
    Finset.prod_eq_one fun l _ ↦ by rw [ite_eq_left (hsub l)]
  simp only [flowerDec, flowerTime, hN, Finset.prod_empty, hf, ite_true, timeIntegral_leaf, hΛ,
    one_mul, mul_one]

theorem decBound_nonneg (T : LabelledTree) (s : ℝ) (κ : Decoration d T) :
    0 ≤ decBound Q fIni T s κ :=
  mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) measureReal_nonneg)
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

theorem summable_decBound (T : LabelledTree) (s : ℝ) : Summable (decBound Q fIni T s) :=
  (summable_prod_fintype (ι := ↥T.leafSet)
    (fun l k ↦ ‖initialMode fIni (T.colourAt l.1) (T.signAt l.1) k‖)
    (fun _ _ ↦ norm_nonneg _) fun _ ↦ summable_initialMode fIni _ _).mul_left _

theorem decBound_mono (T : LabelledTree) {s t : ℝ} (hst : s ≤ t) (κ : Decoration d T) :
    decBound Q fIni T s κ ≤ decBound Q fIni T t κ :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (volume_real_timeDomain_mono T hst)
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

theorem norm_decoratedTerm_le_decBound (T : LabelledTree) (s : ℝ) (κ : Decoration d T) :
    ‖decoratedTerm Q fIni T s κ‖ ≤ decBound Q fIni T s κ :=
  norm_decoratedTerm_le Q fIni T s κ

theorem cons_eq_dropLast_cons_iff {T : LabelledTree} {w f : List (Fin 5)} (hw : w ∈ T.nodeSet)
    (hf : f ∈ T.leafSet) (i : Fin 5) : i :: w = (i :: f).dropLast ↔ w = f.dropLast := by
  cases f with
  | nil =>
    simp only [List.dropLast_singleton, List.dropLast_nil]
    exact ⟨fun h ↦ absurd h (List.cons_ne_nil _ _),
      fun h ↦ absurd h (ne_of_mem_nodeSet_of_mem_leafSet hw hf)⟩
  | cons a f =>
    rw [List.dropLast_cons_cons]
    simp

theorem cons_ne_dropLast_cons {i j : Fin 5} (h : j ≠ i) (w f : List (Fin 5)) :
    j :: w ≠ (i :: f).dropLast := by
  cases f with
  | nil => simp
  | cons a f =>
    rw [List.dropLast_cons_cons]
    simp [h]

theorem nil_eq_dropLast_cons_iff (i : Fin 5) (f : List (Fin 5)) :
    [] = (i :: f).dropLast ↔ f = [] := by
  cases f with
  | nil => simp
  | cons a f =>
    rw [List.dropLast_cons_cons]
    simp

/-- The children of a tree of `𝒯_n^{ι,η}` lie in `𝒯^{childSign ι j, childColour η j}`. -/
theorem isTree_child {n : ℕ} {ι : ℤˣ} {η : Fin 2} {T₀ T₁ T₂ T₃ T₄ : LabelledTree}
    (hT : IsTree n ι η (node ι η T₀ T₁ T₂ T₃ T₄)) (j : Fin 5) :
    IsTree ((node ι η T₀ T₁ T₂ T₃ T₄).child j).numNodes (childSign ι j) (childColour η j)
      ((node ι η T₀ T₁ T₂ T₃ T₄).child j) := by
  cases hT with
  | node h₁ h₂ h₃ h₄ h₅ =>
    fin_cases j
    · change IsTree T₀.numNodes ι η T₀
      rw [IsTree.numNodes_eq h₁]
      exact h₁
    · change IsTree T₁.numNodes (-ι) η T₁
      rw [IsTree.numNodes_eq h₂]
      exact h₂
    · change IsTree T₂.numNodes (-ι) η T₂
      rw [IsTree.numNodes_eq h₃]
      exact h₃
    · change IsTree T₃.numNodes ι (1 - η) T₃
      rw [IsTree.numNodes_eq h₄]
      exact h₄
    · change IsTree T₄.numNodes ι (1 - η) T₄
      rw [IsTree.numNodes_eq h₅]
      exact h₅

section FlowerNode

variable {ι : ℤˣ} {η : Fin 2} {T₀ T₁ T₂ T₃ T₄ : LabelledTree}

local notation "𝐓" => node ι η T₀ T₁ T₂ T₃ T₄

/-- The child data at a node whose `i`-th child carries the flower: `flowerDec` in slot `i`,
`decoratedTerm` (Proposition 2.7) in the other slots. -/
def flowerD (i : Fin 5) (f' : ↥(𝐓.child i).leafSet) (Φ : ℝ → (Fin d → ℤ) → ℂ) :
    ∀ j : Fin 5, ℝ → Decoration d (𝐓.child j) → ℂ :=
  Function.update (fun j ↦ decoratedTerm Q fIni (𝐓.child j)) i (flowerDec Q fIni (𝐓.child i) f' Φ)

theorem summable_node_prod (i : Fin 5) (A : Decoration d (𝐓.child i) → ℝ) (hA0 : ∀ x, 0 ≤ A x)
    (hA : Summable A) (B : ∀ j : Fin 5, Decoration d (𝐓.child j) → ℝ) (hB0 : ∀ j x, 0 ≤ B j x)
    (hB : ∀ j, Summable (B j)) :
    Summable fun κ : Decoration d 𝐓 ↦
      A (restrictChild κ i) * ∏ j ∈ univ.erase i, B j (restrictChild κ j) := by
  set a : ∀ j : Fin 5, Decoration d (𝐓.child j) → ℝ := Function.update B i A with ha
  have h0 : ∀ j x, 0 ≤ a j x := by
    intro j x
    by_cases hji : j = i
    · subst hji
      rw [ha, Function.update_self]
      exact hA0 x
    · rw [ha, Function.update_of_ne hji]
      exact hB0 j x
  have hs : ∀ j, Summable (a j) := by
    intro j
    by_cases hji : j = i
    · subst hji
      rw [ha, Function.update_self]
      exact hA
    · rw [ha, Function.update_of_ne hji]
      exact hB j
  have h := summable_prod_pi_dep (X := fun j ↦ Decoration d (𝐓.child j)) a h0 hs
  have h2 := (decorationEquiv (ι := ι) (η := η) (T₀ := T₀) (T₁ := T₁) (T₂ := T₂) (T₃ := T₃)
    (T₄ := T₄) (d := d)).summable_iff.mpr h
  refine h2.congr fun κ ↦ ?_
  simp only [Function.comp_apply]
  rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
  congr 1
  · change a i (restrictChild κ i) = A (restrictChild κ i)
    rw [ha, Function.update_self]
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    change a j (restrictChild κ j) = B j (restrictChild κ j)
    rw [ha, Function.update_of_ne (Finset.ne_of_mem_erase hj)]

variable (i : Fin 5) (f' : ↥((node ι η T₀ T₁ T₂ T₃ T₄).child i).leafSet) {Φ : ℝ → (Fin d → ℤ) → ℂ}

theorem summable_flowerD (hgood : FlowerGood Q fIni (𝐓.child i) f' Φ) (j : Fin 5) {s : ℝ}
    (hs : 0 ≤ s) : Summable fun κ ↦ ‖flowerD Q fIni i f' Φ j s κ‖ := by
  by_cases hji : j = i
  · subst hji
    simp only [flowerD, Function.update_self]
    exact hgood.1 s hs
  · simp only [flowerD, Function.update_of_ne hji]
    exact summable_norm_decoratedTerm Q fIni _ s

/-- The Fourier coefficients of the five inputs at a node whose `i`-th child carries the flower. -/
theorem fourierHat_child_flowerD {n : ℕ} (hT : IsTree n ι η 𝐓) (X : Fin 5 → ℝ → WienerAlgebra d L)
    (hXi : ∀ s, 0 ≤ s → ∀ p, fourierHat (X i s) p =
      treeConst (d := d) (L := L) ε (𝐓.child i).numNodes (𝐓.child i) *
        ∑' κ : Decorations d (𝐓.child i) p, flowerDec Q fIni (𝐓.child i) f' Φ s κ.1)
    (hXj : ∀ j, j ≠ i → ∀ s, X j s = treeTermAux ε Q fIni (𝐓.child j) s)
    (j : Fin 5) {s : ℝ} (hs : 0 ≤ s) (p : Fin d → ℤ) :
    fourierHat (X j s) p = treeConst (d := d) (L := L) ε (𝐓.child j).numNodes (𝐓.child j) *
      ∑' κ : Decorations d (𝐓.child j) p, flowerD Q fIni i f' Φ j s κ.1 := by
  by_cases hji : j = i
  · subst hji
    simp only [flowerD, Function.update_self]
    exact hXi s hs p
  · simp only [flowerD, Function.update_of_ne hji]
    rw [hXj j hji s]
    exact fourierHat_treeTermAux_eq ε Q fIni (isTree_child hT j) hs p

variable (hΦc : ∀ p, Continuous fun s ↦ Φ s p) {B : ℝ} (hΦn : ∀ s p, ‖Φ s p‖ ≤ B)
include hΦc hΦn

/-- **Root decomposition of the flower decorated term.** -/
theorem flowerDec_node {t : ℝ} (ht : 0 ≤ t) (κ : Decoration d 𝐓) :
    flowerDec Q fIni 𝐓 (leafIncl i f') Φ t κ =
      ∫ s in (0 : ℝ)..t, rootSummand Q L (flowerD Q fIni i f' Φ) s κ := by
  set φ : ℝ → ℂ := fun σ ↦ Φ σ (κ (leafIncl i f')) with hφ
  set g := flowerFactor L 𝐓 (i :: f'.1) φ κ with hg
  have hchild : ∀ j s, flowerD Q fIni i f' Φ j s (restrictChild κ j) =
      (∏ q ∈ (𝐓.child j).nodeSet, nodeWeight L Q (𝐓.child j) q (restrictChild κ j)) *
        ((if j = i ∧ f'.1 = [] then φ s else 1) *
          (𝐓.child j).timeIntegral (fun w ↦ g (j :: w)) s) *
        ∏ l : ↥(𝐓.child j).leafSet, (if leafIncl j l = leafIncl i f' then 1 else
          initialMode fIni (𝐓.colourAt (leafIncl j l).1) (𝐓.signAt (leafIncl j l).1)
            (κ (leafIncl j l))) := by
    intro j s
    by_cases hji : j = i
    · subst hji
      rw [flowerD, Function.update_self]
      have e1 : (if j = j ∧ f'.1 = [] then φ s else 1) =
          (if f'.1 = [] then Φ s (restrictChild κ j f') else 1) := by
        simp [hφ, restrictChild]
      have e2 : (𝐓.child j).timeIntegral (fun w ↦ g (j :: w)) s =
          (𝐓.child j).timeIntegral (flowerFactor L (𝐓.child j) f'.1
            (fun σ ↦ Φ σ (restrictChild κ j f')) (restrictChild κ j)) s := by
        refine timeIntegral_congr _ (fun w hw ↦ ?_) s
        funext σ
        simp only [hg, flowerFactor, cons_eq_dropLast_cons_iff hw f'.2]
        rw [← nodePhase_comp_cons]
        rfl
      have e3 : (∏ l : ↥(𝐓.child j).leafSet, (if leafIncl j l = leafIncl j f' then 1 else
          initialMode fIni (𝐓.colourAt (leafIncl j l).1) (𝐓.signAt (leafIncl j l).1)
            (κ (leafIncl j l)))) = flowerLeafProd fIni (𝐓.child j) f' (restrictChild κ j) := by
        refine Finset.prod_congr rfl fun l _ ↦ ?_
        by_cases hl : l = f'
        · subst hl
          simp
        · have hne : leafIncl j l ≠ leafIncl j f' := by
            intro h
            have h' : j :: l.1 = j :: f'.1 := congrArg Subtype.val h
            exact hl (Subtype.ext (List.cons_injective h'))
          rw [ite_eq_right hl, ite_eq_right hne]
          rfl
      rw [e1, e2, e3]
      rfl
    · simp only [flowerD, Function.update_of_ne hji]
      rw [decoratedTerm_eq]
      have e1 : (if j = i ∧ f'.1 = [] then φ s else 1) = 1 := by simp [hji]
      have e2 : (𝐓.child j).timeIntegral (fun w ↦ g (j :: w)) s =
          (𝐓.child j).timeIntegral (nodePhase L (𝐓.child j) (restrictChild κ j)) s := by
        congr 1
        funext w σ
        simp only [hg, flowerFactor, ite_eq_right (cons_ne_dropLast_cons hji w f'.1), one_mul]
        rw [← nodePhase_comp_cons]
      have e3 : (∏ l : ↥(𝐓.child j).leafSet, (if leafIncl j l = leafIncl i f' then 1 else
          initialMode fIni (𝐓.colourAt (leafIncl j l).1) (𝐓.signAt (leafIncl j l).1)
            (κ (leafIncl j l)))) = ∏ l : ↥(𝐓.child j).leafSet, initialMode fIni
              ((𝐓.child j).colourAt l) ((𝐓.child j).signAt l) (restrictChild κ j l) := by
        refine Finset.prod_congr rfl fun l _ ↦ ?_
        have hne : leafIncl j l ≠ leafIncl i f' := by
          intro h
          have h' : j :: l.1 = i :: f'.1 := congrArg Subtype.val h
          exact hji (List.cons.inj h').1
        rw [ite_eq_right hne]
        rfl
      rw [e1, e2, e3, one_mul]
  have hLHS : flowerDec Q fIni 𝐓 (leafIncl i f') Φ t κ =
      (∏ w ∈ 𝐓.nodeSet, nodeWeight L Q 𝐓 w κ) *
        (∫ s in (0 : ℝ)..t, g [] s * ∏ j, (𝐓.child j).timeIntegral (fun w ↦ g (j :: w)) s) *
        flowerLeafProd fIni 𝐓 (leafIncl i f') κ := by
    have hfl : (leafIncl i f').1 = i :: f'.1 := rfl
    rw [flowerDec, flowerTime, hfl, ite_eq_right (List.cons_ne_nil i f'.1), one_mul,
      timeIntegral_node_of_le ht (continuous_flowerFactor 𝐓 _ (hΦc _) κ)
        (norm_flowerFactor_le 𝐓 _ (fun σ ↦ hΦn σ _) κ)]
  rw [hLHS, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [rootSummand, hchild]
  rw [flowerLeafProd, prod_nodeSet_node', prod_leafSet_node]
  simp only [nodeWeight_cons, Finset.prod_mul_distrib]
  have he : ∏ j : Fin 5, (if j = i ∧ f'.1 = [] then φ s else 1) =
      if f'.1 = [] then φ s else 1 := by
    by_cases hf : f'.1 = []
    · simp only [hf, and_true]
      exact Fintype.prod_ite_eq' i _
    · simp [hf]
  have hroot : g [] s = (if f'.1 = [] then φ s else 1) * nodePhase L 𝐓 κ [] s := by
    simp only [hg, flowerFactor, nil_eq_dropLast_cons_iff]
  rw [he, hroot]
  ring

theorem continuous_rootSummand_flowerD (κ : Decoration d 𝐓) :
    Continuous fun s ↦ rootSummand Q L (flowerD Q fIni i f' Φ) s κ := by
  unfold rootSummand
  refine (continuous_const.mul (continuous_nodePhase 𝐓 κ [])).mul
    (continuous_finsetProd _ fun j _ ↦ ?_)
  by_cases hji : j = i
  · subst hji
    simp only [flowerD, Function.update_self]
    exact continuous_flowerDec Q fIni _ f' hΦc hΦn _
  · simp only [flowerD, Function.update_of_ne hji]
    exact continuous_decoratedTerm Q fIni _ _

omit hΦc hΦn in
theorem norm_rootSummand_flowerD_le {t s : ℝ} (hs : s ∈ Set.Icc 0 t) (κ : Decoration d 𝐓) :
    ‖rootSummand Q L (flowerD Q fIni i f' Φ) s κ‖ ≤
      ‖Q η‖ * (‖flowerDec Q fIni (𝐓.child i) f' Φ s (restrictChild κ i)‖ *
        ∏ j ∈ univ.erase i, decBound Q fIni (𝐓.child j) t (restrictChild κ j)) := by
  rw [rootSummand, norm_mul, norm_mul, norm_nodePhase, mul_one, norm_prod,
    ← Finset.mul_prod_erase univ _ (mem_univ i)]
  refine mul_le_mul (norm_nodeWeight_le Q 𝐓 [] κ) ?_ (by positivity) (norm_nonneg _)
  refine mul_le_mul (le_of_eq ?_) (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j hj ↦ ?_)
    (by positivity) (norm_nonneg _)
  · simp only [flowerD, Function.update_self]
  · simp only [flowerD, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    exact (norm_decoratedTerm_le_decBound Q fIni _ s _).trans (decBound_mono Q fIni _ hs.2 _)

theorem integral_norm_rootSummand_flowerD_le {t : ℝ} (ht : 0 ≤ t) (κ : Decoration d 𝐓) :
    ∫ s in (0 : ℝ)..t, ‖rootSummand Q L (flowerD Q fIni i f' Φ) s κ‖ ≤
      ‖Q η‖ * ((∫ s in (0 : ℝ)..t, ‖flowerDec Q fIni (𝐓.child i) f' Φ s (restrictChild κ i)‖) *
        ∏ j ∈ univ.erase i, decBound Q fIni (𝐓.child j) t (restrictChild κ j)) := by
  have h1 := (continuous_rootSummand_flowerD Q fIni i f' hΦc hΦn κ).norm.intervalIntegrable
    (μ := volume) 0 t
  have h2 := (continuous_flowerDec Q fIni _ f' hΦc hΦn (restrictChild κ i)).norm.intervalIntegrable
    (μ := volume) 0 t
  calc _ ≤ ∫ s in (0 : ℝ)..t, ‖Q η‖ *
        (‖flowerDec Q fIni (𝐓.child i) f' Φ s (restrictChild κ i)‖ *
          ∏ j ∈ univ.erase i, decBound Q fIni (𝐓.child j) t (restrictChild κ j)) :=
      intervalIntegral.integral_mono_on ht h1 ((h2.mul_const _).const_mul _) fun s hs ↦
        norm_rootSummand_flowerD_le Q fIni i f' hs κ
    _ = _ := by rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]

theorem summable_integral_norm_rootSummand_flowerD (hgood : FlowerGood Q fIni (𝐓.child i) f' Φ)
    {t : ℝ} (ht : 0 ≤ t) :
    Summable fun κ : Decoration d 𝐓 ↦
      ∫ s in (0 : ℝ)..t, ‖rootSummand Q L (flowerD Q fIni i f' Φ) s κ‖ := by
  refine Summable.of_nonneg_of_le
    (fun κ ↦ intervalIntegral.integral_nonneg ht fun _ _ ↦ norm_nonneg _)
    (integral_norm_rootSummand_flowerD_le Q fIni i f' hΦc hΦn ht) ?_
  exact (summable_node_prod i _
    (fun x ↦ intervalIntegral.integral_nonneg ht fun _ _ ↦ norm_nonneg _) (hgood.2 t ht)
    (fun j ↦ decBound Q fIni (𝐓.child j) t) (fun j x ↦ decBound_nonneg Q fIni _ t x)
    (fun j ↦ summable_decBound Q fIni _ t)).mul_left _

theorem flowerGood_node (hgood : FlowerGood Q fIni (𝐓.child i) f' Φ) :
    FlowerGood Q fIni 𝐓 (leafIncl i f') Φ := by
  have hbound : ∀ t, 0 ≤ t → ∀ s ∈ Set.Icc 0 t, ∀ κ : Decoration d 𝐓,
      ‖flowerDec Q fIni 𝐓 (leafIncl i f') Φ s κ‖ ≤
        ∫ σ in (0 : ℝ)..t, ‖rootSummand Q L (flowerD Q fIni i f' Φ) σ κ‖ := by
    intro t ht s hs κ
    rw [flowerDec_node Q fIni i f' hΦc hΦn hs.1 κ]
    refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans ?_
    exact intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((continuous_rootSummand_flowerD Q fIni i f' hΦc hΦn κ).norm.intervalIntegrable 0 t)
  refine ⟨fun s hs ↦ ?_, fun t ht ↦ ?_⟩
  · exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hbound s hs s ⟨hs, le_rfl⟩)
      (summable_integral_norm_rootSummand_flowerD Q fIni i f' hΦc hΦn hgood hs)
  · refine Summable.of_nonneg_of_le
      (fun κ ↦ intervalIntegral.integral_nonneg ht fun _ _ ↦ norm_nonneg _) (fun κ ↦ ?_)
      ((summable_integral_norm_rootSummand_flowerD Q fIni i f' hΦc hΦn hgood ht).mul_left t)
    calc ∫ s in (0 : ℝ)..t, ‖flowerDec Q fIni 𝐓 (leafIncl i f') Φ s κ‖
        ≤ ∫ _s in (0 : ℝ)..t,
            ∫ σ in (0 : ℝ)..t, ‖rootSummand Q L (flowerD Q fIni i f' Φ) σ κ‖ :=
          intervalIntegral.integral_mono_on ht
            ((continuous_flowerDec Q fIni 𝐓 _ hΦc hΦn κ).norm.intervalIntegrable 0 t)
            intervalIntegrable_const fun s hs ↦ hbound t ht s hs κ
      _ = t * ∫ σ in (0 : ℝ)..t, ‖rootSummand Q L (flowerD Q fIni i f' Φ) σ κ‖ := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]

end FlowerNode

/-! ### Flower trees: the root decomposition -/

namespace FlowerTree

variable {N : ℕ}

theorem toTree_node {n : ℕ} {ι : ℤˣ} {η : Fin 2} (i : Fin 5)
    (F : FlowerTree N n (childSign ι i) (childColour η i))
    (T : (j : {j : Fin 5 // j ≠ i}) → ↥(treesLE N (childSign ι j) (childColour η j))) :
    (node i F T).toTree = nodeOf ι η fun j ↦ if h : j = i then F.toTree else (T ⟨j, h⟩).1 :=
  rfl

theorem toTree_node_child_self {n : ℕ} {ι : ℤˣ} {η : Fin 2} (i : Fin 5)
    (F : FlowerTree N n (childSign ι i) (childColour η i))
    (T : (j : {j : Fin 5 // j ≠ i}) → ↥(treesLE N (childSign ι j) (childColour η j))) :
    (node i F T).toTree.child i = F.toTree := by
  rw [toTree_node, child_nodeOf, dite_eq_left rfl]

theorem toTree_node_child_ne {n : ℕ} {ι : ℤˣ} {η : Fin 2} (i : Fin 5)
    (F : FlowerTree N n (childSign ι i) (childColour η i))
    (T : (j : {j : Fin 5 // j ≠ i}) → ↥(treesLE N (childSign ι j) (childColour η j)))
    (j : Fin 5) (h : j ≠ i) : (node i F T).toTree.child j = (T ⟨j, h⟩).1 := by
  rw [toTree_node, child_nodeOf, dite_eq_right h]

theorem flowerSign_node {n : ℕ} {ι : ℤˣ} {η : Fin 2} (i : Fin 5)
    (F : FlowerTree N n (childSign ι i) (childColour η i))
    (T : (j : {j : Fin 5 // j ≠ i}) → ↥(treesLE N (childSign ι j) (childColour η j))) :
    (node i F T).flowerSign = F.flowerSign := by
  change ((node i F T).toTree.child i).signAt F.flowerPos = F.toTree.signAt F.flowerPos
  rw [toTree_node_child_self]

theorem flowerColour_node {n : ℕ} {ι : ℤˣ} {η : Fin 2} (i : Fin 5)
    (F : FlowerTree N n (childSign ι i) (childColour η i))
    (T : (j : {j : Fin 5 // j ≠ i}) → ↥(treesLE N (childSign ι j) (childColour η j))) :
    (node i F T).flowerColour = F.flowerColour := by
  change ((node i F T).toTree.child i).colourAt F.flowerPos = F.toTree.colourAt F.flowerPos
  rw [toTree_node_child_self]

end FlowerTree

/-- Transport of a statement about a marked tree along an equality of trees. -/
theorem transport_marked {T T' : LabelledTree} (h : T = T') {f : ↥T.leafSet} {f' : ↥T'.leafSet}
    (hf : f.1 = f'.1) (P : (T : LabelledTree) → ↥T.leafSet → Prop) (hP : P T f) : P T' f' := by
  subst h
  obtain rfl : f = f' := Subtype.ext hf
  exact hP

/-- **Main induction** (Proposition 2.7 with a time-dependent flower leaf), for `v` continuous on
`ℝ` with flower modes `Φ(s, ·) = \hat v^{η_𝔣,ι_𝔣}(s, ·)` uniformly in `ℓ¹`. -/
theorem flowerTerm_fourier_main {N : ℕ} {v : ℝ → Fin 2 → WienerAlgebra d L} (hv : Continuous v)
    {Φ : ℝ → (Fin d → ℤ) → ℂ} (hΦc : ∀ p, Continuous fun s ↦ Φ s p)
    (hΦs : ∀ s, Summable fun p ↦ ‖Φ s p‖) {B : ℝ} (hΦb : ∀ s, ∑' p, ‖Φ s p‖ ≤ B) :
    ∀ {n : ℕ} {ι : ℤˣ} {η : Fin 2} (F : FlowerTree N n ι η),
      (∀ s p, fourierHat (signConjugate F.flowerSign (v s F.flowerColour)) p = Φ s p) →
      (∀ s, 0 ≤ s → ∀ k, fourierHat (flowerTerm ε Q fIni v F s) k =
          treeConst (d := d) (L := L) ε F.toTree.numNodes F.toTree *
            ∑' κ : Decorations d F.toTree k, flowerDec Q fIni F.toTree F.flowerLeaf Φ s κ.1) ∧
        FlowerGood Q fIni F.toTree F.flowerLeaf Φ := by
  have hΦn : ∀ s p, ‖Φ s p‖ ≤ B := fun s p ↦
    ((hΦs s).le_tsum p fun j _ ↦ norm_nonneg _).trans (hΦb s)
  intro n ι η F
  induction F with
  | flower ι η =>
    intro hF
    have hl : ([] : List (Fin 5)) ∈ (leaf ι η).leafSet := Finset.mem_singleton_self _
    let l₀ : ↥(leaf ι η).leafSet := ⟨[], hl⟩
    have hsub : ∀ l : ↥(leaf ι η).leafSet, l = l₀ := fun l ↦
      Subtype.ext (Finset.mem_singleton.mp l.2)
    have hdec : ∀ s (κ : Decoration d (leaf ι η)),
        flowerDec Q fIni (FlowerTree.flower (N := N) ι η).toTree
          (FlowerTree.flower (N := N) ι η).flowerLeaf Φ s κ = Φ s (κ l₀) :=
      fun s κ ↦ flowerDec_leaf Q fIni ι η l₀ Φ s κ
    let e : Decoration d (leaf ι η) ≃ (Fin d → ℤ) :=
      { toFun := fun κ ↦ κ l₀
        invFun := fun p _ ↦ p
        left_inv := fun κ ↦ funext fun l ↦ by rw [hsub l]
        right_inv := fun _ ↦ rfl }
    refine ⟨fun s _ k ↦ ?_, fun s _ ↦ ?_, fun t ht ↦ ?_⟩
    · have hwave : ∀ κ : Decoration d (leaf ι η), waveNumber (leaf ι η) [] κ = κ l₀ := by
        intro κ
        unfold waveNumber
        exact Finset.sum_eq_single l₀ (fun l _ hl ↦ absurd (hsub l) hl)
          (fun h ↦ absurd (by simp : l₀ ∈ Finset.univ.filter fun l : ↥(leaf ι η).leafSet ↦
            ([] : List (Fin 5)) <+: l.1) h)
      let κ₀ : Decorations d (leaf ι η) k := ⟨fun _ ↦ k, by rw [hwave]⟩
      have huniq : ∀ κ : Decorations d (leaf ι η) k, κ = κ₀ := by
        intro κ
        refine Subtype.ext (funext fun l ↦ ?_)
        rw [hsub l]
        exact (hwave κ.1).symm.trans κ.2
      have hN : (leaf ι η).nodeSet = ∅ := rfl
      change fourierHat (signConjugate ι (v s η)) k =
        treeConst (d := d) (L := L) ε 0 (leaf ι η) *
          ∑' κ : Decorations d (leaf ι η) k,
            flowerDec Q fIni (FlowerTree.flower (N := N) ι η).toTree
              (FlowerTree.flower (N := N) ι η).flowerLeaf Φ s κ.1
      rw [tsum_eq_single κ₀ fun κ hκ ↦ absurd (huniq κ) hκ, hdec]
      simp only [treeConst, hN, Finset.prod_empty, pow_zero, mul_one, one_mul]
      exact hF s k
    · refine ((e.summable_iff (f := fun p ↦ ‖Φ s p‖)).mpr (hΦs s)).congr fun κ ↦ ?_
      exact congrArg _ (hdec s κ).symm
    · have h := summable_integral_norm_of_tsum_le (μ := volume.restrict (Set.Ioc 0 t))
        (Φ := fun s p ↦ Φ s p) (fun p ↦ (hΦc p).aestronglyMeasurable) hΦs hΦb
      refine ((e.summable_iff (f := fun p ↦ ∫ s in Set.Ioc 0 t, ‖Φ s p‖)).mpr h).congr
        fun κ ↦ ?_
      change ∫ s in Set.Ioc 0 t, ‖Φ s (κ l₀)‖ = _
      rw [intervalIntegral.integral_of_le ht]
      congr 1
      funext s
      exact congrArg _ (hdec s κ).symm
  | @node n ι η i F T ih =>
    intro hF
    have hF' : ∀ s p, fourierHat (signConjugate F.flowerSign (v s F.flowerColour)) p = Φ s p := by
      intro s p
      rw [← FlowerTree.flowerSign_node i F T, ← FlowerTree.flowerColour_node i F T]
      exact hF s p
    obtain ⟨ihA, ihG⟩ := ih hF'
    set c : Fin 5 → LabelledTree := fun j ↦ if h : j = i then F.toTree else (T ⟨j, h⟩).1 with hc
    have hci : (node ι η (c 0) (c 1) (c 2) (c 3) (c 4)).child i = F.toTree :=
      FlowerTree.toTree_node_child_self i F T
    have hcj : ∀ j (h : j ≠ i), (T ⟨j, h⟩).1 = (node ι η (c 0) (c 1) (c 2) (c 3) (c 4)).child j :=
      fun j h ↦ (FlowerTree.toTree_node_child_ne i F T j h).symm
    let f' : ↥((node ι η (c 0) (c 1) (c 2) (c 3) (c 4)).child i).leafSet :=
      ⟨F.flowerPos, hci ▸ F.flowerPos_mem_leafSet⟩
    obtain ⟨hA', hG'⟩ := transport_marked hci.symm (f := F.flowerLeaf) (f' := f') rfl
      (fun T f ↦ (∀ s, 0 ≤ s → ∀ k, fourierHat (flowerTerm ε Q fIni v F s) k =
          treeConst (d := d) (L := L) ε T.numNodes T *
            ∑' κ : Decorations d T k, flowerDec Q fIni T f Φ s κ.1) ∧
        FlowerGood Q fIni T f Φ) ⟨ihA, ihG⟩
    have hTT : IsTree (node ι η (c 0) (c 1) (c 2) (c 3) (c 4)).numNodes ι η
        (node ι η (c 0) (c 1) (c 2) (c 3) (c 4)) := (FlowerTree.node i F T).toTree_mem_trees
    refine ⟨fun t ht k ↦ ?_, flowerGood_node Q fIni i f' hΦc hΦn hG'⟩
    set X : Fin 5 → ℝ → WienerAlgebra d L := fun j s ↦
      if h : j = i then flowerTerm ε Q fIni v F s else treeTermAux ε Q fIni (T ⟨j, h⟩).1 s with hX
    have hXc : ∀ j, ContinuousOn (X j) (Set.Icc 0 t) := by
      intro j
      by_cases h : j = i
      · simp only [hX, dite_eq_left h]
        exact continuousOn_flowerTerm ε Q fIni hv.continuousOn F
      · simp only [hX, dite_eq_right h]
        exact (continuous_treeTermAux ε Q fIni _).continuousOn
    have hXj : ∀ j, j ≠ i → ∀ s, X j s =
        treeTermAux ε Q fIni ((node ι η (c 0) (c 1) (c 2) (c 3) (c 4)).child j) s := by
      intro j h s
      simp only [hX, dite_eq_right h]
      rw [hcj j h]
    have hXi : ∀ s, 0 ≤ s → ∀ p, fourierHat (X i s) p =
        treeConst (d := d) (L := L) ε ((node ι η (c 0) (c 1) (c 2) (c 3) (c 4)).child i).numNodes
          ((node ι η (c 0) (c 1) (c 2) (c 3) (c 4)).child i) *
          ∑' κ : Decorations d ((node ι η (c 0) (c 1) (c 2) (c 3) (c 4)).child i) p,
            flowerDec Q fIni ((node ι η (c 0) (c 1) (c 2) (c 3) (c 4)).child i) f' Φ s κ.1 := by
      intro s hs p
      simp only [hX, dite_eq_left rfl]
      exact hA' s hs p
    refine (fourierHat_integral_signedOperator_root ε Q hTT ht X hXc
      (fun j ↦ treeConst (d := d) (L := L) ε
        ((node ι η (c 0) (c 1) (c 2) (c 3) (c 4)).child j).numNodes
        ((node ι η (c 0) (c 1) (c 2) (c 3) (c 4)).child j))
      (flowerD Q fIni i f' Φ) (fun j s hs ↦ summable_flowerD Q fIni i f' hG' j hs.1)
      (fun j s hs p ↦ fourierHat_child_flowerD ε Q fIni i f' hTT X hXi hXj j hs.1 p)
      (fun κ ↦ (continuous_rootSummand_flowerD Q fIni i f' hΦc hΦn κ).continuousOn) k
      ((summable_integral_norm_rootSummand_flowerD Q fIni i f' hΦc hΦn hG' ht).comp_injective
        Subtype.val_injective)).trans ?_
    change _ = treeConst (d := d) (L := L) ε (node ι η (c 0) (c 1) (c 2) (c 3) (c 4)).numNodes
        (node ι η (c 0) (c 1) (c 2) (c 3) (c 4)) *
      ∑' κ : Decorations d (node ι η (c 0) (c 1) (c 2) (c 3) (c 4)) k,
        flowerDec Q fIni (node ι η (c 0) (c 1) (c 2) (c 3) (c 4)) (leafIncl i f') Φ t κ.1
    rw [treeConst_node ε, mul_assoc]
    congr 2
    exact tsum_congr fun κ ↦ (flowerDec_node Q fIni i f' hΦc hΦn ht κ.1).symm

/-! ### Pinned Fubini -/

namespace LabelledTree

theorem isClosed_pinnedTimeDomain (T : LabelledTree) (P : ↥T.nodeSet) (t s : ℝ) :
    IsClosed (T.pinnedTimeDomain P t s) := by
  have : T.pinnedTimeDomain P t s =
      (⋂ v, (fun τ : {v : ↥T.nodeSet // v ≠ P} → ℝ ↦ τ v) ⁻¹' Set.Icc 0 t) ∩
        ((⋂ v, ⋂ w, ⋂ (_ : (w : {v : ↥T.nodeSet // v ≠ P}).1.1 <+:
            (v : {v : ↥T.nodeSet // v ≠ P}).1.1), {τ | τ v ≤ τ w}) ∩
          ((⋂ v, ⋂ (_ : (v : {v : ↥T.nodeSet // v ≠ P}).1.1 <+: P.1), {τ | s ≤ τ v}) ∩
            ⋂ v, ⋂ (_ : P.1 <+: (v : {v : ↥T.nodeSet // v ≠ P}).1.1), {τ | τ v ≤ s})) := by
    ext τ
    simp [pinnedTimeDomain]
  rw [this]
  exact (isClosed_iInter fun v ↦ isClosed_Icc.preimage (continuous_apply v)).inter
    ((isClosed_iInter fun v ↦ isClosed_iInter fun w ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_apply v) (continuous_apply w)).inter
      ((isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦
        isClosed_le continuous_const (continuous_apply v)).inter
        (isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦
          isClosed_le (continuous_apply v) continuous_const)))

theorem pinnedTimeDomain_subset_box (T : LabelledTree) (P : ↥T.nodeSet) (t s : ℝ) :
    T.pinnedTimeDomain P t s ⊆ Set.pi Set.univ fun _ ↦ Set.Icc 0 t :=
  fun _ hτ w _ ↦ hτ.1 w

/-- The splitting `(t_𝔫)_𝔫 ↦ (t_P, (t_𝔫)_{𝔫 ≠ P})` of the time variables. -/
def pinnedEquiv (T : LabelledTree) (P : ↥T.nodeSet) :
    (↥T.nodeSet → ℝ) ≃ᵐ ℝ × ({w : ↥T.nodeSet // w ≠ P} → ℝ) :=
  ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (Equiv.optionSubtypeNe P).symm).trans
    (MeasurableEquiv.piOptionEquivProd fun _ ↦ ℝ)).trans MeasurableEquiv.prodComm

theorem measurePreserving_pinnedEquiv (T : LabelledTree) (P : ↥T.nodeSet) :
    MeasurePreserving (T.pinnedEquiv P) volume volume := by
  refine ((volume_measurePreserving_piCongrLeft _ _).trans
    (measurePreserving_piOptionEquivProd_real _)).trans ?_
  rw [Measure.volume_eq_prod]
  exact Measure.measurePreserving_swap

theorem pinnedEquiv_symm_self (T : LabelledTree) (P : ↥T.nodeSet)
    (z : ℝ × ({w : ↥T.nodeSet // w ≠ P} → ℝ)) : (T.pinnedEquiv P).symm z P = z.1 := by
  simp [pinnedEquiv, MeasurableEquiv.piCongrLeft, MeasurableEquiv.piOptionEquivProd,
    MeasurableEquiv.prodComm]
  rfl

theorem pinnedEquiv_symm_ne (T : LabelledTree) (P : ↥T.nodeSet)
    (z : ℝ × ({w : ↥T.nodeSet // w ≠ P} → ℝ)) (w : {w : ↥T.nodeSet // w ≠ P}) :
    (T.pinnedEquiv P).symm z w.1 = z.2 w := by
  simp [pinnedEquiv, MeasurableEquiv.piCongrLeft, MeasurableEquiv.piOptionEquivProd,
    MeasurableEquiv.prodComm, w.2]
  rfl

/-- The common core of the pinned Fubini lemmas. -/
theorem integral_timeDomain_pinned_aux (T : LabelledTree) (P : ↥T.nodeSet) {t : ℝ}
    {H : ℝ → ℂ} (hH : Continuous H) {G : ({w : ↥T.nodeSet // w ≠ P} → ℝ) → ℂ}
    (hG : Continuous G) :
    (∫ τ in T.timeDomain t, H (τ P) * G fun w ↦ τ w.1) =
        ∫ s, (Set.Icc 0 t).indicator (fun s ↦ H s * ∫ τ' in T.pinnedTimeDomain P t s, G τ') s ∧
      Integrable fun s ↦
        (Set.Icc 0 t).indicator (fun s ↦ H s * ∫ τ' in T.pinnedTimeDomain P t s, G τ') s := by
  set F := (T.timeDomain t).indicator fun τ ↦ H (τ P) * G fun w ↦ τ w.1 with hF
  have hint : Integrable F := by
    rw [hF, integrable_indicator_iff (measurableSet_timeDomain T t)]
    refine ContinuousOn.integrableOn_compact ?_ (Continuous.continuousOn ?_)
    · exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
        (isClosed_timeDomain T t) (timeDomain_subset T t)
    · exact (hH.comp (continuous_apply P)).mul
        (hG.comp (continuous_pi fun w ↦ continuous_apply w.1))
  have hΦ := measurePreserving_pinnedEquiv T P
  have hpt : ∀ z : ℝ × ({w : ↥T.nodeSet // w ≠ P} → ℝ), F ((T.pinnedEquiv P).symm z) =
      (Set.Icc 0 t).indicator H z.1 * (T.pinnedTimeDomain P t z.1).indicator G z.2 := by
    intro z
    have h1 : (T.pinnedEquiv P).symm z P = z.1 := pinnedEquiv_symm_self T P z
    have h2 : (fun w : {w : ↥T.nodeSet // w ≠ P} ↦ (T.pinnedEquiv P).symm z w.1) = z.2 :=
      funext (pinnedEquiv_symm_ne T P z)
    rw [hF]
    by_cases hmem : (T.pinnedEquiv P).symm z ∈ T.timeDomain t
    · rw [Set.indicator_of_mem hmem]
      rw [timeDomain_eq_pinned T P t] at hmem
      obtain ⟨hz1, hz2⟩ := hmem
      rw [h1] at hz1 hz2
      rw [h2] at hz2
      rw [Set.indicator_of_mem hz1, Set.indicator_of_mem hz2, h1, h2]
    · rw [Set.indicator_of_notMem hmem]
      rw [timeDomain_eq_pinned T P t] at hmem
      simp only [Set.mem_ofPred_eq, h1, h2, not_and_or] at hmem
      rcases hmem with h | h
      · rw [Set.indicator_of_notMem h, zero_mul]
      · rw [Set.indicator_of_notMem h, mul_zero]
  have hint' : Integrable (fun z ↦ F ((T.pinnedEquiv P).symm z)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hΦ.symm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _) |>.mpr hint
  have hpin : ∀ s : ℝ, ∫ τ', (T.pinnedTimeDomain P t s).indicator G τ' =
      ∫ τ' in T.pinnedTimeDomain P t s, G τ' :=
    fun s ↦ integral_indicator (isClosed_pinnedTimeDomain T P t s).measurableSet
  have hind : ∀ s : ℝ, ∫ τ', F ((T.pinnedEquiv P).symm (s, τ')) =
      (Set.Icc 0 t).indicator (fun s ↦ H s * ∫ τ' in T.pinnedTimeDomain P t s, G τ') s := by
    intro s
    simp only [hpt, integral_const_mul, hpin]
    by_cases hs : s ∈ Set.Icc 0 t
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs]
    · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs, zero_mul]
  refine ⟨?_, ?_⟩
  · have h1 : ∫ τ, F τ = ∫ z, F ((T.pinnedEquiv P).symm z) := by
      rw [← hΦ.symm.integral_comp' F]
    rw [← integral_indicator (measurableSet_timeDomain T t), ← hF, h1, Measure.volume_eq_prod,
      integral_prod _ hint']
    simp_rw [hind]
  · have := hint'.integral_prod_left
    simp_rw [hind] at this
    exact this

/-- **Pinned Fubini** (the Fubini step in the proof of Proposition 3.21):
`∫_{I_T(t)} H(t_P) G((t_𝔫)_{𝔫≠P}) dt = ∫_0^t H(s) ∫_{I_T(t,s)} G dt' ds`. -/
theorem integral_timeDomain_eq_pinned (T : LabelledTree) (P : ↥T.nodeSet) {t : ℝ} (ht : 0 ≤ t)
    {H : ℝ → ℂ} (hH : Continuous H) {G : ({w : ↥T.nodeSet // w ≠ P} → ℝ) → ℂ}
    (hG : Continuous G) :
    (∫ τ in T.timeDomain t, H (τ P) * G fun w ↦ τ w.1) =
      ∫ s in (0 : ℝ)..t, H s * ∫ τ' in T.pinnedTimeDomain P t s, G τ' := by
  rw [(integral_timeDomain_pinned_aux T P hH hG).1, integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]

theorem intervalIntegrable_pinned (T : LabelledTree) (P : ↥T.nodeSet) {t : ℝ} (ht : 0 ≤ t)
    {H : ℝ → ℂ} (hH : Continuous H) {G : ({w : ↥T.nodeSet // w ≠ P} → ℝ) → ℂ}
    (hG : Continuous G) :
    IntervalIntegrable (fun s ↦ H s * ∫ τ' in T.pinnedTimeDomain P t s, G τ') volume 0 t := by
  have h := (integral_timeDomain_pinned_aux T P (t := t) hH hG).2
  rw [integrable_indicator_iff measurableSet_Icc] at h
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr h

end LabelledTree

/-! ### Proposition 3.21 for continuous `v` -/

section Continuous

variable {N n : ℕ} {ι : ℤˣ} {η : Fin 2}

theorem norm_signConjugate (ι' : ℤˣ) (f : WienerAlgebra d L) : ‖signConjugate ι' f‖ = ‖f‖ := by
  unfold signConjugate
  split_ifs
  · rfl
  · exact norm_conjugate f

/-- The flower modes `Φ(s, ·) = \hat v^{η_𝔣,ι_𝔣}(s, ·)` of a continuous bounded path are continuous
in `s` and uniformly in `ℓ¹`: `∑_p |Φ(s,p)| = L^{d/2} ‖v^{η_𝔣,ι_𝔣}(s)‖_A ≤ L^{d/2} M`. -/
theorem flowerModes_props (ι' : ℤˣ) (η' : Fin 2) {v : ℝ → Fin 2 → WienerAlgebra d L}
    (hv : Continuous v) {M : ℝ} (hvb : ∀ s η, ‖v s η‖ ≤ M) :
    (∀ p, Continuous fun s ↦ fourierHat (signConjugate ι' (v s η')) p) ∧
      (∀ s, Summable fun p ↦ ‖fourierHat (signConjugate ι' (v s η')) p‖) ∧
      ∀ s, ∑' p, ‖fourierHat (signConjugate ι' (v s η')) p‖ ≤ halfPow d L * M := by
  refine ⟨fun p ↦ ?_, fun s ↦ (summable_fourierHat _).norm, fun s ↦ ?_⟩
  · exact (fourierHatCLM p).continuous.comp
      ((continuous_signConjugate ι').comp ((continuous_apply η').comp hv))
  · rw [tsum_norm_fourierHat, norm_signConjugate]
    exact mul_le_mul_of_nonneg_left (hvb s η') halfPow_pos.le

/-- `flowerDec` is the summand of the decoration series for `\hat{J^𝔣_T}` in the proof of
Proposition 3.21. -/
theorem flowerDec_eq_summand (hn : 1 ≤ n) (F : FlowerTree N n ι η)
    (Φ : ℝ → (Fin d → ℤ) → ℂ) (t : ℝ) (κ : Decoration d F.toTree) :
    flowerDec Q fIni F.toTree F.flowerLeaf Φ t κ =
      (∏ w ∈ F.toTree.nodeSet, nodeWeight L Q F.toTree w κ) *
        (∫ τ in F.toTree.timeDomain t, Φ (τ (F.flowerParent hn)) (κ F.flowerLeaf) *
          ∏ w : ↥F.toTree.nodeSet, nodePhase L F.toTree κ w.1 (τ w)) *
        ∏ l : {l : ↥F.toTree.leafSet // l ≠ F.flowerLeaf},
          initialMode fIni (F.toTree.colourAt l.1.1) (F.toTree.signAt l.1.1) (κ l.1) := by
  have hpos : F.flowerLeaf.1 ≠ [] := F.flowerPos_ne_nil hn
  rw [flowerDec, flowerTime, ite_eq_right hpos, one_mul, timeIntegral]
  congr 2
  · congr 1
    funext τ
    simp only [flowerFactor, Finset.prod_mul_distrib]
    congr 1
    have hP : ∀ w : ↥F.toTree.nodeSet, (w.1 = F.flowerLeaf.1.dropLast) ↔ w = F.flowerParent hn :=
      fun w ↦ ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    simp only [hP]
    exact Fintype.prod_ite_eq' (F.flowerParent hn) fun w ↦ Φ (τ w) (κ F.flowerLeaf)
  · rw [flowerLeafProd, Fintype.prod_eq_mul_prod_subtype_ne _ F.flowerLeaf, ite_eq_left rfl,
      one_mul]
    exact Finset.prod_congr rfl fun l _ ↦ ite_eq_right l.2

/-- The summand of the kernel `𝒢_T` (eq. (3.53)). -/
def flowerKernelSummand (F : FlowerTree N n ι η) (hn : 1 ≤ n) (t s : ℝ)
    (κ : Decoration d F.toTree) : ℂ :=
  nodePhase L F.toTree κ (F.flowerParent hn).1 s *
    (∏ w ∈ F.toTree.nodeSet, nodeWeight L Q F.toTree w κ) *
    (∫ τ in F.toTree.pinnedTimeDomain (F.flowerParent hn) t s,
      ∏ w : {w : ↥F.toTree.nodeSet // w ≠ F.flowerParent hn},
        nodePhase L F.toTree κ w.1.1 (τ w)) *
    ∏ l : {l : ↥F.toTree.leafSet // l ≠ F.flowerLeaf},
      initialMode fIni (F.toTree.colourAt l.1.1) (F.toTree.signAt l.1.1) (κ l.1)

theorem kernel_eq (F : FlowerTree N n ι η) (hn : 1 ≤ n) (t s : ℝ) (k k𝔣 : Fin d → ℤ) :
    F.kernel ε Q fIni hn t s k k𝔣 =
      (-(Complex.I * ε)) ^ F.toTree.numNodes /
          (L : ℂ) ^ (d * (2 * F.toTree.numNodes - 1)) *
        (∏ w ∈ F.toTree.nodeSet, ((F.toTree.signAt w : ℤ) : ℂ)) *
        ∑' κ : F.Decorations d k k𝔣, flowerKernelSummand Q fIni F hn t s κ.1.1 :=
  rfl

/-- `L^{-d} (-iε)^{n(T)} / L^{d(2n(T)-1)} = (-iε/L^{2d})^{n(T)}` for `n(T) ≥ 1`. -/
theorem kernel_const (hn : 1 ≤ n) (F : FlowerTree N n ι η) :
    ((L : ℂ) ^ d)⁻¹ * ((-(Complex.I * ε)) ^ F.toTree.numNodes /
        (L : ℂ) ^ (d * (2 * F.toTree.numNodes - 1)) *
        ∏ w ∈ F.toTree.nodeSet, ((F.toTree.signAt w : ℤ) : ℂ)) =
      treeConst (d := d) (L := L) ε F.toTree.numNodes F.toTree := by
  obtain ⟨m, hm⟩ : ∃ m, F.toTree.numNodes = m + 1 :=
    ⟨F.toTree.numNodes - 1, by have := F.le_numNodes; omega⟩
  have hL0 : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Fact.out : 0 < L).ne'
  rw [treeConst, hm, show 2 * (m + 1) - 1 = 2 * m + 1 by omega, div_pow, ← pow_mul,
    show 2 * d * (m + 1) = d + d * (2 * m + 1) by ring, pow_add]
  field_simp
  ring

/-- **Pinned Fubini for one decoration**: for `κ ∈ 𝒟_{k,k_𝔣}(T)`,
`∫_0^t Φ(s,k_𝔣) (𝒢-summand)(s, κ) ds` is the summand of the decoration series in the proof of
Proposition 3.21. -/
theorem integral_flowerKernelSummand (hn : 1 ≤ n) (F : FlowerTree N n ι η)
    {Φ : ℝ → (Fin d → ℤ) → ℂ} (hΦc : ∀ p, Continuous fun s ↦ Φ s p) {t : ℝ} (ht : 0 ≤ t)
    {k k𝔣 : Fin d → ℤ} (κ : F.Decorations d k k𝔣) :
    (∫ s in (0 : ℝ)..t, Φ s k𝔣 * flowerKernelSummand Q fIni F hn t s κ.1.1) =
        flowerDec Q fIni F.toTree F.flowerLeaf Φ t κ.1.1 ∧
      IntervalIntegrable (fun s ↦ Φ s k𝔣 * flowerKernelSummand Q fIni F hn t s κ.1.1)
        volume 0 t := by
  have hH : Continuous fun s ↦ Φ s k𝔣 * nodePhase L F.toTree κ.1.1 (F.flowerParent hn).1 s :=
    (hΦc k𝔣).mul (continuous_nodePhase _ _ _)
  have hG : Continuous fun τ' : {w : ↥F.toTree.nodeSet // w ≠ F.flowerParent hn} → ℝ ↦
      ∏ w, nodePhase L F.toTree κ.1.1 w.1.1 (τ' w) :=
    continuous_finsetProd _ fun w _ ↦ (continuous_nodePhase _ _ _).comp (continuous_apply w)
  have hfun : (fun s ↦ Φ s k𝔣 * flowerKernelSummand Q fIni F hn t s κ.1.1) = fun s ↦
      ((∏ w ∈ F.toTree.nodeSet, nodeWeight L Q F.toTree w κ.1.1) *
        ∏ l : {l : ↥F.toTree.leafSet // l ≠ F.flowerLeaf},
          initialMode fIni (F.toTree.colourAt l.1.1) (F.toTree.signAt l.1.1) (κ.1.1 l.1)) *
      ((Φ s k𝔣 * nodePhase L F.toTree κ.1.1 (F.flowerParent hn).1 s) *
        ∫ τ' in F.toTree.pinnedTimeDomain (F.flowerParent hn) t s,
          ∏ w, nodePhase L F.toTree κ.1.1 w.1.1 (τ' w)) := by
    funext s
    simp only [flowerKernelSummand]
    ring
  refine ⟨?_, ?_⟩
  · rw [hfun, intervalIntegral.integral_const_mul,
      ← integral_timeDomain_eq_pinned F.toTree (F.flowerParent hn) ht hH hG,
      flowerDec_eq_summand Q fIni hn F Φ t κ.1.1, κ.2]
    have h : ∀ τ : ↥F.toTree.nodeSet → ℝ,
        (Φ (τ (F.flowerParent hn)) k𝔣 *
            nodePhase L F.toTree κ.1.1 (F.flowerParent hn).1 (τ (F.flowerParent hn))) *
          ∏ w : {w : ↥F.toTree.nodeSet // w ≠ F.flowerParent hn},
            nodePhase L F.toTree κ.1.1 w.1.1 (τ w.1) =
        Φ (τ (F.flowerParent hn)) k𝔣 *
          ∏ w : ↥F.toTree.nodeSet, nodePhase L F.toTree κ.1.1 w.1 (τ w) := by
      intro τ
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ (F.flowerParent hn), mul_assoc]
    simp_rw [h]
    ring
  · rw [hfun]
    exact (intervalIntegrable_pinned F.toTree (F.flowerParent hn) ht hH hG).const_mul _

/-- Exchange of `∑_{κ ∈ 𝒟_{k,k_𝔣}}` and `∫_0^t ds` in the kernel form. -/
theorem integral_tsum_flowerKernelSummand (hn : 1 ≤ n) (F : FlowerTree N n ι η)
    {Φ : ℝ → (Fin d → ℤ) → ℂ} (hΦc : ∀ p, Continuous fun s ↦ Φ s p) {B : ℝ}
    (hΦn : ∀ s p, ‖Φ s p‖ ≤ B) {t : ℝ} (ht : 0 ≤ t) (k k𝔣 : Fin d → ℤ) :
    ∫ s in (0 : ℝ)..t, ∑' κ : F.Decorations d k k𝔣,
        Φ s k𝔣 * flowerKernelSummand Q fIni F hn t s κ.1.1 =
      ∑' κ : F.Decorations d k k𝔣,
        ∫ s in (0 : ℝ)..t, Φ s k𝔣 * flowerKernelSummand Q fIni F hn t s κ.1.1 := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hΦn 0 0)
  set box : Set ({w : ↥F.toTree.nodeSet // w ≠ F.flowerParent hn} → ℝ) :=
    Set.pi Set.univ fun _ ↦ Set.Icc 0 t with hbox_def
  have hbox : volume box < ⊤ := by
    rw [hbox_def, volume_pi_pi]
    exact ENNReal.prod_lt_top fun _ _ ↦ measure_Icc_lt_top
  set C₀ : ℝ := B * ((∏ w ∈ F.toTree.nodeSet, ‖Q (F.toTree.colourAt w)‖) * volume.real box)
    with hC₀
  have hbound : ∀ κ : F.Decorations d k k𝔣, ∀ s ∈ Set.Icc 0 t,
      ‖Φ s k𝔣 * flowerKernelSummand Q fIni F hn t s κ.1.1‖ ≤
        C₀ * ∏ l : {l : ↥F.toTree.leafSet // l ≠ F.flowerLeaf},
          ‖initialMode fIni (F.toTree.colourAt l.1.1) (F.toTree.signAt l.1.1) (κ.1.1 l.1)‖ := by
    intro κ s _
    rw [norm_mul, hC₀, mul_assoc]
    refine mul_le_mul (hΦn s k𝔣) ?_ (norm_nonneg _) hB0
    simp only [flowerKernelSummand, norm_mul, norm_nodePhase, one_mul, norm_prod]
    refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ (norm_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    · exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun w _ ↦ norm_nodeWeight_le Q _ _ _
    · have hsub := pinnedTimeDomain_subset_box F.toTree (F.flowerParent hn) t s
      refine (norm_setIntegral_le_of_norm_le_const (C := 1) ((measure_mono hsub).trans_lt hbox)
        fun τ _ ↦ ?_).trans ?_
      · exact (Finset.norm_prod_le _ _).trans (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
          fun w _ ↦ (norm_nodePhase _ _ _ _).le)
      · rw [one_mul]
        exact measureReal_mono hsub hbox.ne
  have hsumm : Summable fun κ : F.Decorations d k k𝔣 ↦
      ∏ l : {l : ↥F.toTree.leafSet // l ≠ F.flowerLeaf},
        ‖initialMode fIni (F.toTree.colourAt l.1.1) (F.toTree.signAt l.1.1) (κ.1.1 l.1)‖ := by
    have h := summable_prod_fintype (ι := {l : ↥F.toTree.leafSet // l ≠ F.flowerLeaf})
      (fun l q ↦ ‖initialMode fIni (F.toTree.colourAt l.1.1) (F.toTree.signAt l.1.1) q‖)
      (fun _ _ ↦ norm_nonneg _) fun _ ↦ summable_initialMode fIni _ _
    have hinj : Function.Injective fun κ : F.Decorations d k k𝔣 ↦
        fun l : {l : ↥F.toTree.leafSet // l ≠ F.flowerLeaf} ↦ κ.1.1 l.1 := by
      intro κ₁ κ₂ h12
      apply Subtype.ext
      apply Subtype.ext
      funext l
      by_cases hl : l = F.flowerLeaf
      · rw [hl, κ₁.2, κ₂.2]
      · exact congrFun h12 ⟨l, hl⟩
    exact h.comp_injective hinj
  rw [intervalIntegral.integral_of_le ht]
  simp_rw [intervalIntegral.integral_of_le ht]
  refine (integral_tsum_of_summable_integral_norm
    (fun κ ↦ (integral_flowerKernelSummand Q fIni hn F hΦc ht κ).2.1) ?_).symm
  refine Summable.of_nonneg_of_le (fun κ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun κ ↦ ?_)
    ((hsumm.mul_left C₀).mul_left t)
  rw [← intervalIntegral.integral_of_le ht]
  calc _ ≤ ∫ _s in (0 : ℝ)..t, C₀ * ∏ l : {l : ↥F.toTree.leafSet // l ≠ F.flowerLeaf},
          ‖initialMode fIni (F.toTree.colourAt l.1.1) (F.toTree.signAt l.1.1) (κ.1.1 l.1)‖ :=
        intervalIntegral.integral_mono_on ht
          (integral_flowerKernelSummand Q fIni hn F hΦc ht κ).2.norm intervalIntegrable_const
          fun s hs ↦ hbound κ s hs
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]

/-- The summable form of Proposition 3.21 for `v` continuous on `ℝ` and bounded. -/
theorem hasSum_fourierHat_flowerTerm_of_continuous (hn : 1 ≤ n) (F : FlowerTree N n ι η)
    {v : ℝ → Fin 2 → WienerAlgebra d L} (hv : Continuous v) {M : ℝ}
    (hvb : ∀ s η, ‖v s η‖ ≤ M) {t : ℝ} (ht : 0 ≤ t) (k : Fin d → ℤ) :
    HasSum (fun k𝔣 : Fin d → ℤ ↦ ((L : ℂ) ^ d)⁻¹ * ∫ s in (0 : ℝ)..t,
        fourierHat (signConjugate F.flowerSign (v s F.flowerColour)) k𝔣 *
          F.kernel ε Q fIni hn t s k k𝔣)
      (fourierHat (flowerTerm ε Q fIni v F t) k) := by
  obtain ⟨hΦc, hΦs, hΦb⟩ := flowerModes_props F.flowerSign F.flowerColour hv hvb
  have hΦn : ∀ s p, ‖fourierHat (signConjugate F.flowerSign (v s F.flowerColour)) p‖ ≤
      halfPow d L * M := fun s p ↦ ((hΦs s).le_tsum p fun j _ ↦ norm_nonneg _).trans (hΦb s)
  obtain ⟨hA, hG⟩ := flowerTerm_fourier_main ε Q fIni hv hΦc hΦs hΦb F (fun s p ↦ rfl)
  rw [hA t ht k]
  set S : Decoration d F.toTree → ℂ := fun κ ↦ flowerDec Q fIni F.toTree F.flowerLeaf
    (fun s p ↦ fourierHat (signConjugate F.flowerSign (v s F.flowerColour)) p) t κ with hS
  have h1 : HasSum (fun κ : Decorations d F.toTree k ↦ S κ.1)
      (∑' κ : Decorations d F.toTree k, S κ.1) :=
    ((hG.1 t ht).of_norm.comp_injective Subtype.val_injective).hasSum
  have h2 : HasSum (fun x : (Σ k𝔣 : Fin d → ℤ, F.Decorations d k k𝔣) ↦ S x.2.1.1)
      (∑' κ : Decorations d F.toTree k, S κ.1) :=
    (F.decorationsEquivSigma k).hasSum_iff.mp h1
  have ha := h2.sigma fun k𝔣 ↦ (h2.summable.sigma_factor k𝔣).hasSum
  convert ha.mul_left (treeConst (d := d) (L := L) ε F.toTree.numNodes F.toTree) using 1
  funext k𝔣
  have hK : ∀ s, fourierHat (signConjugate F.flowerSign (v s F.flowerColour)) k𝔣 *
      F.kernel ε Q fIni hn t s k k𝔣 =
        ((-(Complex.I * ε)) ^ F.toTree.numNodes /
          (L : ℂ) ^ (d * (2 * F.toTree.numNodes - 1)) *
          ∏ w ∈ F.toTree.nodeSet, ((F.toTree.signAt w : ℤ) : ℂ)) *
        ∑' κ : F.Decorations d k k𝔣,
          fourierHat (signConjugate F.flowerSign (v s F.flowerColour)) k𝔣 *
            flowerKernelSummand Q fIni F hn t s κ.1.1 := by
    intro s
    rw [kernel_eq, tsum_mul_left]
    ring
  rw [intervalIntegral.integral_congr (fun s _ ↦ hK s), intervalIntegral.integral_const_mul,
    integral_tsum_flowerKernelSummand Q fIni hn F hΦc hΦn ht k k𝔣, ← mul_assoc,
    kernel_const ε hn F]
  congr 1
  exact tsum_congr fun κ ↦ (integral_flowerKernelSummand Q fIni hn F hΦc ht κ).1

end Continuous

/-! ### Reduction to continuous `v` -/

section Reduction

variable {N n : ℕ} {ι : ℤˣ} {η : Fin 2}

/-- The continuous extension `v ∘ proj_{[0, tEnd]}`. -/
def extendIcc (tEnd : ℝ) (h0 : 0 ≤ tEnd) (v : ℝ → Fin 2 → WienerAlgebra d L) :
    ℝ → Fin 2 → WienerAlgebra d L :=
  fun s ↦ v (Set.projIcc 0 tEnd h0 s)

theorem extendIcc_of_mem {tEnd : ℝ} (h0 : 0 ≤ tEnd) (v : ℝ → Fin 2 → WienerAlgebra d L) {s : ℝ}
    (hs : s ∈ Set.Icc 0 tEnd) : extendIcc tEnd h0 v s = v s := by
  simp [extendIcc, Set.projIcc_of_mem h0 hs]

theorem continuous_extendIcc {tEnd : ℝ} (h0 : 0 ≤ tEnd) {v : ℝ → Fin 2 → WienerAlgebra d L}
    (hv : ContinuousOn v (Set.Icc 0 tEnd)) : Continuous (extendIcc tEnd h0 v) :=
  hv.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    fun s ↦ (Set.projIcc 0 tEnd h0 s).2

theorem exists_bound_extendIcc {tEnd : ℝ} (h0 : 0 ≤ tEnd) {v : ℝ → Fin 2 → WienerAlgebra d L}
    (hv : ContinuousOn v (Set.Icc 0 tEnd)) : ∃ M, ∀ s η, ‖extendIcc tEnd h0 v s η‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hv).isBounded.exists_norm_le
  exact ⟨M, fun s η ↦ (norm_le_pi_norm _ η).trans
    (hM _ ⟨_, (Set.projIcc 0 tEnd h0 s).2, rfl⟩)⟩

theorem flowerTerm_extendIcc {tEnd : ℝ} (h0 : 0 ≤ tEnd) (v : ℝ → Fin 2 → WienerAlgebra d L)
    (F : FlowerTree N n ι η) {s : ℝ} (hs : s ∈ Set.Icc 0 tEnd) :
    flowerTerm ε Q fIni (extendIcc tEnd h0 v) F s = flowerTerm ε Q fIni v F s := by
  induction F generalizing s with
  | flower ι η => simp only [flowerTerm_flower, extendIcc_of_mem h0 v hs]
  | node i F T ih =>
    rw [flowerTerm_node, flowerTerm_node]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le hs.1] at hτ
    have hτ' : τ ∈ Set.Icc 0 tEnd := ⟨hτ.1, hτ.2.trans hs.2⟩
    simp only [ih hτ']

end Reduction

/-! ### Proposition 3.21 -/

/-- **Proposition 3.21, summable form**:
`\hat{J^𝔣_T}(t,k) = L^{-d} ∑_{k_𝔣} ∫_0^t \hat{v^{η_𝔣,ι_𝔣}}(t_𝔣,k_𝔣) 𝒢_T(t,t_𝔣,k,k_𝔣) dt_𝔣`, the
series converging. -/
theorem hasSum_fourierHat_flowerTerm {N n : ℕ} {ι : ℤˣ} {η : Fin 2} (hn : 1 ≤ n)
    (F : FlowerTree N n ι η) {tEnd : ℝ} {v : ℝ → Fin 2 → WienerAlgebra d L}
    (hv : ContinuousOn v (Set.Icc 0 tEnd)) {t : ℝ} (ht : t ∈ Set.Icc 0 tEnd) (k : Fin d → ℤ) :
    HasSum (fun k𝔣 : Fin d → ℤ ↦ ((L : ℂ) ^ d)⁻¹ * ∫ s in (0 : ℝ)..t,
        fourierHat (signConjugate F.flowerSign (v s F.flowerColour)) k𝔣 *
          F.kernel ε Q fIni hn t s k k𝔣)
      (fourierHat (flowerTerm ε Q fIni v F t) k) := by
  have h0 : 0 ≤ tEnd := ht.1.trans ht.2
  obtain ⟨M, hM⟩ := exists_bound_extendIcc h0 hv
  have hfun : (fun k𝔣 : Fin d → ℤ ↦ ((L : ℂ) ^ d)⁻¹ * ∫ s in (0 : ℝ)..t,
      fourierHat (signConjugate F.flowerSign (extendIcc tEnd h0 v s F.flowerColour)) k𝔣 *
        F.kernel ε Q fIni hn t s k k𝔣) = fun k𝔣 ↦ ((L : ℂ) ^ d)⁻¹ * ∫ s in (0 : ℝ)..t,
      fourierHat (signConjugate F.flowerSign (v s F.flowerColour)) k𝔣 *
        F.kernel ε Q fIni hn t s k k𝔣 := by
    funext k𝔣
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs
    simp only [extendIcc_of_mem h0 v ⟨hs.1, hs.2.trans ht.2⟩]
  rw [← hfun, ← flowerTerm_extendIcc ε Q fIni h0 v F ht]
  exact hasSum_fourierHat_flowerTerm_of_continuous ε Q fIni hn F (continuous_extendIcc h0 hv) hM
    ht.1 k

/-- **Proposition 3.21 (flower kernel representation)**, eq. (3.52), for `n ≥ 1`:
`\hat{J^𝔣_T}(t,k) = L^{-d} ∑_{k_𝔣} ∫_0^t \hat{v^{η_𝔣,ι_𝔣}}(t_𝔣,k_𝔣) 𝒢_T(t,t_𝔣,k,k_𝔣) dt_𝔣`.
(For `n = 0`, `J^𝔣_T = v^{η,ι}` is `flowerTerm_flower`.) -/
theorem fourierHat_flowerTerm {N n : ℕ} {ι : ℤˣ} {η : Fin 2} (hn : 1 ≤ n)
    (F : FlowerTree N n ι η) {tEnd : ℝ} {v : ℝ → Fin 2 → WienerAlgebra d L}
    (hv : ContinuousOn v (Set.Icc 0 tEnd)) {t : ℝ} (ht : t ∈ Set.Icc 0 tEnd) (k : Fin d → ℤ) :
    fourierHat (flowerTerm ε Q fIni v F t) k =
      ((L : ℂ) ^ d)⁻¹ * ∑' k𝔣 : Fin d → ℤ, ∫ s in (0 : ℝ)..t,
        fourierHat (signConjugate F.flowerSign (v s F.flowerColour)) k𝔣 *
          F.kernel ε Q fIni hn t s k k𝔣 := by
  rw [← tsum_mul_left]
  exact (hasSum_fourierHat_flowerTerm ε Q fIni hn F hv ht k).tsum_eq.symm

/-! ### Eq. (3.55) -/

/-- **Eq. (3.55), microscopic time** (the form used in the library's proof of Proposition 3.25; no
`ε` prefactor):
`\widehat{𝓛^m(v)^{η,ι}}(t,k) = L^{-d} ∑_{k_𝔣} ∑_{ι_𝔣,η_𝔣} ∑_{n} ∫_0^t \hat{v^{η_𝔣,ι_𝔣}}(s,k_𝔣)
𝒴_{m,n}^{η,ι,η_𝔣,ι_𝔣}(t,s,k,k_𝔣) ds`, `m ≥ 1`, the series converging. -/
theorem hasSum_fourierHat_signedFlowerIterate (N : ℕ) {m : ℕ} (hm : 1 ≤ m) (η : Fin 2) (ι : ℤˣ)
    {tEnd : ℝ} {v : ℝ → Fin 2 → WienerAlgebra d L} (hv : ContinuousOn v (Set.Icc 0 tEnd))
    {t : ℝ} (ht : t ∈ Set.Icc 0 tEnd) (k : Fin d → ℤ) :
    HasSum (fun k𝔣 : Fin d → ℤ ↦ ∑ ι𝔣 : ℤˣ, ∑ η𝔣 : Fin 2,
        ∑ n ∈ Finset.Icc (4 * m) (4 * m * (4 * N + 1)), ((L : ℂ) ^ d)⁻¹ * ∫ s in (0 : ℝ)..t,
          fourierHat (signConjugate ι𝔣 (v s η𝔣)) k𝔣 *
            flowerKernelSum ε Q fIni N m n hm η ι η𝔣 ι𝔣 t s k k𝔣)
      (fourierHat (signedFlowerIterate ε Q fIni N m v η ι t) k) :=
  hasSum_fourierHat_signedFlowerIterate_of_flowerTerm ε Q fIni
    (hasSum_fourierHat_flowerTerm ε Q fIni) N hm η ι hv ht k

/-- **Eq. (3.55)** (the flower kernel macroscopic expansion). -/
theorem fourierHat_signedFlowerIterate_macro (hε : 0 < ε) (N : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (η : Fin 2) (ι : ℤˣ) {tEnd : ℝ} {v : ℝ → Fin 2 → WienerAlgebra d L}
    (hv : ContinuousOn v (Set.Icc 0 tEnd)) {t : ℝ} (ht : 0 ≤ t) (htEnd : ε⁻¹ * t ≤ tEnd)
    (k : Fin d → ℤ) :
    fourierHat (signedFlowerIterate ε Q fIni N m v η ι (ε⁻¹ * t)) k =
      ∑' k𝔣 : Fin d → ℤ, ∑ ι𝔣 : ℤˣ, ∑ η𝔣 : Fin 2, ∑ n ∈ Icc (4 * m) (4 * m * (4 * N + 1)),
        ((ε : ℂ) * (L : ℂ) ^ d)⁻¹ * ∫ s in (0 : ℝ)..t,
          fourierHat (signConjugate ι𝔣 (v (ε⁻¹ * s) η𝔣)) k𝔣 *
            flowerKernelSum ε Q fIni N m n hm η ι η𝔣 ι𝔣 (ε⁻¹ * t) (ε⁻¹ * s) k k𝔣 :=
  fourierHat_signedFlowerIterate_macro_of_flowerTerm ε Q fIni
    (hasSum_fourierHat_flowerTerm ε Q fIni) hε N hm η ι hv ht htEnd k

end WaveTurbulence
