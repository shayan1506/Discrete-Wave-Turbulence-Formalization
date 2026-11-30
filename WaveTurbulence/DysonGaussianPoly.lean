/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.HyperFamily
public import WaveTurbulence.CoupleExpectation

/-!
# The Dyson coefficients as Gaussian polynomials

This file formalizes the polynomial structure stated in Remark 2.8 (elementary properties of Dyson
iterates) of the paper: `\widehat{F_r^{η,ι}}(s,k)` is a polynomial of degree at most `4r+1` in
the Gaussian initial data. Together with Lemma A.2 (Gaussian hypercontractivity) this gives the
moment comparison used, for instance, in the proof of eq. (3.44).

The real and imaginary parts of the modes `μ_k^η`, `k ∈ B_R`, form a centred real Gaussian family
`modeFamily`. Almost surely, `\widehat{F_r^{η,ι}}(s,k)` is the polynomial `polyF` of degree
`4r+1` in this family (the modes outside `B_R` vanish almost surely). Hence:

* `hyper_fourierHat_signedDysonCoeff`:
  `E|\widehat{F_r^{η,ι}}(s,k)|^{2p} ≤ ((2p-1)^{4r+1} E|\widehat{F_r^{η,ι}}(s,k)|²)^p`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open MeasureTheory ProbabilityTheory Finset Torus LabelledTree Hyper
open scoped ComplexConjugate

variable {d : ℕ}

/-! ### The real coordinates of the modes in `B_R` -/

/-- The index set of real coordinates: `(k, η, re/im)` with `k ∈ B_R`. -/
abbrev ModeIdx (L R : ℝ) (d : ℕ) := {k // k ∈ ballFinset L R d} × Fin 2 × Bool

/-- The number of real coordinates. -/
abbrev nModes (L R : ℝ) (d : ℕ) : ℕ := Fintype.card (ModeIdx L R d)

/-- An enumeration of the real coordinates. -/
def modeEquiv (L R : ℝ) (d : ℕ) : ModeIdx L R d ≃ Fin (nModes L R d) := Fintype.equivFin _

/-- The real (`true`) or imaginary (`false`) part. -/
def modeCoord (z : ℂ) (b : Bool) : ℝ := if b then z.re else z.im

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The real Gaussian family of the modes in `B_R`. -/
def modeFamily (L R : ℝ) (μ : (Fin d → ℤ) → Fin 2 → Ω → ℂ) : Fin (nModes L R d) → Ω → ℝ :=
  fun i ω ↦ modeCoord (μ ((modeEquiv L R d).symm i).1.1 ((modeEquiv L R d).symm i).2.1 ω)
    ((modeEquiv L R d).symm i).2.2

/-- The mode `μ_k^η` reconstructed from the real coordinates. -/
def modeLin (L R : ℝ) (k : Fin d → ℤ) (η : Fin 2) (x : Fin (nModes L R d) → ℝ) : ℂ :=
  if hk : k ∈ ballFinset L R d then
    (x (modeEquiv L R d (⟨k, hk⟩, η, true)) : ℂ) +
      Complex.I * (x (modeEquiv L R d (⟨k, hk⟩, η, false)) : ℂ)
  else 0

theorem modeLin_family (L R : ℝ) {μ : (Fin d → ℤ) → Fin 2 → Ω → ℂ} {k : Fin d → ℤ}
    (hk : k ∈ ballFinset L R d) (η : Fin 2) (ω : Ω) :
    modeLin L R k η (fun i ↦ modeFamily L R μ i ω) = μ k η ω := by
  simp only [modeLin, hk, dite_true, modeFamily, Equiv.symm_apply_apply, modeCoord]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  rw [mul_comm]
  exact Complex.re_add_im (μ k η ω)

/-- The signed mode `μ_k^{η,ι}` reconstructed from the real coordinates. -/
def signedLin (L R : ℝ) (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ) (x : Fin (nModes L R d) → ℝ) : ℂ :=
  if ι = 1 then modeLin L R k η x else conj (modeLin L R (-k) η x)

theorem signedLin_family {L R : ℝ} (hL : 0 < L) (hR : 0 ≤ R) {μ : (Fin d → ℤ) → Fin 2 → Ω → ℂ}
    {k : Fin d → ℤ} (hk : k ∈ ballFinset L R d) (η : Fin 2) (ι : ℤˣ) (ω : Ω) :
    signedLin L R η ι k (fun i ↦ modeFamily L R μ i ω) = signedMode μ η ι k ω := by
  unfold signedLin signedMode
  split_ifs
  · exact modeLin_family L R hk η ω
  · rw [modeLin_family L R ((neg_mem_ballFinset_iff hL hR).mpr hk) η ω]

theorem modeLin_mem (L R : ℝ) (k : Fin d → ℤ) (η : Fin 2) :
    (fun x ↦ modeLin L R k η x) ∈ polyFns (Fin (nModes L R d) → ℝ) 1 := by
  by_cases hk : k ∈ ballFinset L R d
  · have e : (fun x ↦ modeLin L R k η x) =
        (fun x ↦ (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (nModes L R d) ↦ ℝ)
          (modeEquiv L R d (⟨k, hk⟩, η, true)) x : ℂ)) +
        Complex.I • fun x ↦ (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (nModes L R d) ↦ ℝ)
          (modeEquiv L R d (⟨k, hk⟩, η, false)) x : ℂ) := by
      funext x
      simp [modeLin, hk]
    rw [e]
    exact add_mem (linear_mem_polyFns le_rfl _)
      (Submodule.smul_mem _ _ (linear_mem_polyFns le_rfl _))
  · have e : (fun x ↦ modeLin L R k η x) = 0 := by
      funext x
      simp [modeLin, hk]
    rw [e]
    exact Submodule.zero_mem _

theorem signedLin_mem (L R : ℝ) (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ) :
    (fun x ↦ signedLin L R η ι k x) ∈ polyFns (Fin (nModes L R d) → ℝ) 1 := by
  unfold signedLin
  by_cases hι : ι = 1
  · simp only [hι, ite_true]
    exact modeLin_mem L R k η
  · simp only [hι, ite_false]
    exact conj_mem_polyFns (modeLin_mem L R (-k) η)

theorem prod_mem_polyFns {E : Type*} [AddCommGroup E] [Module ℝ E] {ι' : Type*}
    (s : Finset ι') (f : ι' → E → ℂ) (h : ∀ l ∈ s, f l ∈ polyFns E 1) :
    (fun x ↦ ∏ l ∈ s, f l x) ∈ polyFns E s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_polyFns (E := E) 0
  | insert a s ha ih =>
    have e : (fun x ↦ ∏ l ∈ insert a s, f l x) = f a * fun x ↦ ∏ l ∈ s, f l x := by
      funext x
      rw [prod_insert ha]
      rfl
    rw [e, card_insert_of_notMem ha, add_comm]
    exact mul_mem_polyFns (h a (mem_insert_self a s))
      (ih fun l hl ↦ h l (mem_insert_of_mem hl))

/-! ### The modes form a centred real Gaussian family -/

variable {L : ℝ} {μ : (Fin d → ℤ) → Fin 2 → Ω → ℂ} {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ}

theorem IsGaussianInitialData.hasGaussianLaw_modeFamily (h : IsGaussianInitialData P L μ M)
    (R : ℝ) : HasGaussianLaw (fun ω i ↦ modeFamily L R μ i ω) P := by
  classical
  set K := ballFinset L R d
  have hG : HasGaussianLaw (fun ω (q : {k // k ∈ K}) η ↦ μ q.1 η ω) P :=
    iIndepFun.hasGaussianLaw (X := fun (q : {k // k ∈ K}) ω η ↦ μ q.1 η ω)
      (fun q ↦ h.hasGaussianLaw q.1) (h.indep.precomp Subtype.val_injective)
  let Λ : ({k // k ∈ K} → Fin 2 → ℂ) →L[ℝ] (Fin (nModes L R d) → ℝ) :=
    ContinuousLinearMap.pi fun i ↦
      (if ((modeEquiv L R d).symm i).2.2 then Complex.reCLM else Complex.imCLM).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ)
          ((modeEquiv L R d).symm i).2.1).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : {k // k ∈ K} ↦ Fin 2 → ℂ)
            ((modeEquiv L R d).symm i).1))
  convert hG.map_fun Λ using 1
  funext ω i
  simp only [Λ, modeFamily, modeCoord, ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  split_ifs <;> simp

theorem IsGaussianInitialData.integrable_mode (h : IsGaussianInitialData P L μ M)
    (k : Fin d → ℤ) (η : Fin 2) : Integrable (μ k η) P :=
  integrable_comp_of_polyBounded (h.hasGaussianLaw_mode k η) (F := id) continuous_id
    (PolyBounded.of_norm_le 1 fun x ↦ by simp)

theorem IsGaussianInitialData.integral_modeFamily (h : IsGaussianInitialData P L μ M) (R : ℝ)
    (i : Fin (nModes L R d)) : ∫ ω, modeFamily L R μ i ω ∂P = 0 := by
  set q := (modeEquiv L R d).symm i
  have hint := h.integrable_mode q.1.1 q.2.1
  have h0 := h.integral_eq_zero q.1.1 q.2.1
  unfold modeFamily modeCoord
  split_ifs
  · have := Complex.reCLM.integral_comp_comm hint
    simp only [Complex.reCLM_apply] at this
    rw [this, h0, Complex.zero_re]
  · have := Complex.imCLM.integral_comp_comm hint
    simp only [Complex.imCLM_apply] at this
    rw [this, h0, Complex.zero_im]

/-! ### The polynomial representing a Dyson coefficient -/

variable [hL : Fact (0 < L)]

/-- The polynomial `∑_T treeConst ∑_κ detTerm · ∏_𝔩 μ_{κ(𝔩)}^{η_𝔩,ι_𝔩}` in the real
coordinates of the modes in `B_R`. -/
def polyF (ε : ℝ) (L R : ℝ) [Fact (0 < L)] (Q : Fin 2 → Multiplier d) (r : ℕ) (η : Fin 2)
    (ι : ℤˣ) (s : ℝ) (k : Fin d → ℤ) (x : Fin (nModes L R d) → ℝ) : ℂ :=
  ∑ T : trees r ι η, treeConst (d := d) (L := L) ε r T.1 *
    ∑ κ ∈ decoFinset L R T.1 k, detTerm L Q T.1 s κ *
      ∏ l : ↥T.1.leafSet, signedLin L R (T.1.colourAt l) (T.1.signAt l) (κ l) x

theorem polyF_mem (ε R : ℝ) (Q : Fin 2 → Multiplier d) (r : ℕ) (η : Fin 2) (ι : ℤˣ) (s : ℝ)
    (k : Fin d → ℤ) :
    (fun x ↦ polyF ε L R Q r η ι s k x) ∈ polyFns (Fin (nModes L R d) → ℝ) (4 * r + 1) := by
  have e : (fun x ↦ polyF ε L R Q r η ι s k x) =
      ∑ T : trees r ι η, ∑ κ ∈ decoFinset L R T.1 k,
        (treeConst (d := d) (L := L) ε r T.1 * detTerm L Q T.1 s κ) •
          fun x ↦ ∏ l : ↥T.1.leafSet, signedLin L R (T.1.colourAt l) (T.1.signAt l) (κ l) x := by
    funext x
    simp only [polyF, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun T _ ↦ sum_congr rfl fun κ _ ↦ by ring
  rw [e]
  refine Submodule.sum_mem _ fun T _ ↦ Submodule.sum_mem _ fun κ _ ↦ Submodule.smul_mem _ _ ?_
  have hc : (univ : Finset ↥T.1.leafSet).card = 4 * r + 1 := by
    rw [card_univ, Fintype.card_coe, card_leafSet, IsTree.numLeaves_eq T.2]
  rw [← hc]
  exact prod_mem_polyFns _ _ fun l _ ↦ signedLin_mem L R _ _ _

/-- **Almost surely, a signed Dyson coefficient is the polynomial `polyF` of the modes.** -/
theorem ae_fourierHat_signedDysonCoeff_eq (ε : ℝ) (Q : Fin 2 → Multiplier d) {R : ℝ}
    (hR : 0 < R) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M) (r : ℕ)
    (η : Fin 2) (ι : ℤˣ) {s : ℝ} (hs : 0 ≤ s) (k : Fin d → ℤ) :
    ∀ᵐ ω ∂P, fourierHat (signedDysonCoeff ε Q (fIni ω) r η ι s) k =
      polyF ε L R Q r η ι s k
        (fun i ↦ modeFamily L R (fun k η ω ↦ fourierHat (fIni ω η) k) i ω) := by
  filter_upwards [hdata.ae_signedMode_eq_zero hL.out hR.le hM] with ω hω
  have hzero : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode (fIni ω) η ι k = 0 := fun η ι k hk ↦ hω η ι k hk
  rw [fourierHat_signedDysonCoeff_eq_sum ε Q (fIni ω) hzero r η ι hs k]
  unfold polyF
  refine sum_congr rfl fun T _ ↦ congrArg (treeConst (d := d) (L := L) ε r T.1 * ·) ?_
  refine sum_congr rfl fun κ hκ ↦ ?_
  rw [decoratedTerm_eq_detTerm_mul]
  refine congrArg (detTerm L Q T.1 s κ * ·) ?_
  unfold leafProd
  refine prod_congr rfl fun l _ ↦ ?_
  exact (signedLin_family hL.out hR.le ((mem_decoFinset.mp hκ).1 l) _ _ ω).symm

/-- **Gaussian hypercontractivity for the Dyson coefficients** (Lemma A.2 for the polynomial of
Remark 2.8, with the exponent `2p`). -/
theorem hyper_fourierHat_signedDysonCoeff (ε : ℝ) (Q : Fin 2 → Multiplier d) {R : ℝ}
    (hR : 0 < R) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M) {p : ℕ}
    (hp : 1 ≤ p) (r : ℕ) (η : Fin 2) (ι : ℤˣ) {s : ℝ} (hs : 0 ≤ s) (k : Fin d → ℤ) :
    ∫ ω, ‖fourierHat (signedDysonCoeff ε Q (fIni ω) r η ι s) k‖ ^ (2 * p) ∂P ≤
      ((2 * p - 1 : ℝ) ^ (4 * r + 1) *
        ∫ ω, ‖fourierHat (signedDysonCoeff ε Q (fIni ω) r η ι s) k‖ ^ 2 ∂P) ^ p := by
  have hae := ae_fourierHat_signedDysonCoeff_eq ε Q hR hM fIni hdata r η ι hs k
  set X := fun i ω ↦ modeFamily L R (fun k η ω ↦ fourierHat (fIni ω η) k) i ω
  have h1 : ∫ ω, ‖fourierHat (signedDysonCoeff ε Q (fIni ω) r η ι s) k‖ ^ (2 * p) ∂P =
      ∫ ω, ‖polyF ε L R Q r η ι s k (fun i ↦ X i ω)‖ ^ (2 * p) ∂P :=
    integral_congr_ae (hae.mono fun ω h ↦ by simp only [h, X])
  have h2 : ∫ ω, ‖fourierHat (signedDysonCoeff ε Q (fIni ω) r η ι s) k‖ ^ 2 ∂P =
      ∫ ω, ‖polyF ε L R Q r η ι s k (fun i ↦ X i ω)‖ ^ 2 ∂P :=
    integral_congr_ae (hae.mono fun ω h ↦ by simp only [h, X])
  rw [h1, h2]
  exact hyper_gaussian_family hp (hdata.hasGaussianLaw_modeFamily R)
    (hdata.integral_modeFamily R) (polyF_mem ε R Q r η ι s k)

/-- The powers `|\widehat{F_r^{η,ι}}(s,k)|^n` are integrable. -/
theorem integrable_norm_pow_fourierHat_signedDysonCoeff (ε : ℝ) (Q : Fin 2 → Multiplier d)
    {R : ℝ} (hR : 0 < R) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M) (q : ℕ)
    (r : ℕ) (η : Fin 2) (ι : ℤˣ) {s : ℝ} (hs : 0 ≤ s) (k : Fin d → ℤ) :
    Integrable (fun ω ↦ ‖fourierHat (signedDysonCoeff ε Q (fIni ω) r η ι s) k‖ ^ (2 * q)) P := by
  have hae := ae_fourierHat_signedDysonCoeff_eq ε Q hR hM fIni hdata r η ι hs k
  have h := (integrable_poly (hdata.hasGaussianLaw_modeFamily R)
    (normPow_mem_polyFns (polyF_mem ε R Q r η ι s k) q)).re
  refine h.congr (hae.mono fun ω hω ↦ ?_)
  beta_reduce
  rw [hω]
  exact Complex.ofReal_re _

end WaveTurbulence
