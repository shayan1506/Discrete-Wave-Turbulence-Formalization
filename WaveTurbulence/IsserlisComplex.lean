/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.Isserlis
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Isserlis' theorem for complex Gaussian families

Let `(Y_j)_{j ∈ J}` (finite `J`) be complex random variables whose real and imaginary parts are
jointly Gaussian and centred, i.e. `HasGaussianLaw (fun ω j ↦ Y j ω) P` on the real vector space
`J → ℂ` and `E[Y_j] = 0`. Then for every finite `s ⊆ J`,
`E[∏_{j ∈ s} Y_j] = ∑_{𝒫 pairing of s} ∏_{{a,b} ∈ 𝒫} E[Y_a Y_b]` (`isserlis_complex`).

No properness is assumed here: the pair weights are the plain second moments `E[Y_a Y_b]`.
Properness (`E[μ_k μ_{k'}] = 0`) only enters when these moments are evaluated, see
`SignedIsserlis`.

Proof: a Wick recursion with a *real* regressor (`mixed_wick_step`). For `(U, Y)` jointly
Gaussian and centred with `U` real, write `Y_j = α_j U + Z_j` with `α_j = E[U Y_j]/E[U²]`; then `U`
and `Z` are uncorrelated, hence independent (`HasGaussianLaw.indepFun_of_covariance_strongDual`).
Splitting `Y_a = Re Y_a + i Im Y_a` gives the complex recursion (`complex_wick_step`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Complex

namespace WaveTurbulence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {J : Type*}

/-- The regression map `(u, y) ↦ (u, y - u α)`. -/
def regressCLM (α : J → ℂ) : ℝ × (J → ℂ) →L[ℝ] ℝ × (J → ℂ) :=
  (ContinuousLinearMap.fst ℝ ℝ (J → ℂ)).prod
    (ContinuousLinearMap.snd ℝ ℝ (J → ℂ) - (ContinuousLinearMap.fst ℝ ℝ (J → ℂ)).smulRight α)

theorem regressCLM_apply (α : J → ℂ) (x : ℝ × (J → ℂ)) :
    regressCLM α x = (x.1, x.2 - x.1 • α) := rfl

theorem polyBounded_fst_ofReal [Fintype J] : PolyBounded (fun x : ℝ × (J → ℂ) ↦ (x.1 : ℂ)) :=
  PolyBounded.of_norm_le 1 fun x ↦ by
    rw [one_mul, Complex.norm_real]
    exact norm_fst_le x

theorem polyBounded_snd_apply [Fintype J] (j : J) : PolyBounded (fun x : ℝ × (J → ℂ) ↦ x.2 j) :=
  PolyBounded.of_norm_le 1 fun x ↦ by
    rw [one_mul]
    exact (norm_le_pi_norm x.2 j).trans (norm_snd_le x)

/-- A real continuous linear functional on `ℝ` is multiplication by its value at `1`. -/
theorem strongDual_real_apply (L : StrongDual ℝ ℝ) (x : ℝ) : L x = x * L 1 := by
  rw [← smul_eq_mul, ← L.map_smul, smul_eq_mul, mul_one]

theorem polyBounded_re_apply [Fintype J] (a : J) : PolyBounded (fun y : J → ℂ ↦ ((y a).re : ℂ)) :=
  PolyBounded.of_norm_le 1 fun y ↦ by
    rw [one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (norm_le_pi_norm y a)

theorem polyBounded_im_apply [Fintype J] (a : J) : PolyBounded (fun y : J → ℂ ↦ ((y a).im : ℂ)) :=
  PolyBounded.of_norm_le 1 fun y ↦ by
    rw [one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (Complex.abs_im_le_norm _).trans (norm_le_pi_norm y a)

/-! ### Wick recursion with a real regressor -/

section Mixed

variable [Finite J] {U : Ω → ℝ} {Y : J → Ω → ℂ}

/-- The residual `Z_j = Y_j - U α_j`. -/
def mixedResid (U : Ω → ℝ) (Y : J → Ω → ℂ) (α : J → ℂ) (j : J) (ω : Ω) : ℂ :=
  Y j ω - (U ω : ℂ) * α j

variable (hUY : HasGaussianLaw (fun ω ↦ (U ω, fun j ↦ Y j ω)) P)
include hUY

omit [Finite J] in
theorem integrable_mixedPoly [Fintype J] {F : ℝ × (J → ℂ) → ℂ} (hFc : Continuous F)
    (hF : PolyBounded F) : Integrable (fun ω ↦ F (U ω, fun j ↦ Y j ω)) P :=
  integrable_comp_of_polyBounded hUY hFc hF

theorem integrable_ofReal_pow_mul_prod_mixedResid (α : J → ℂ) (k : ℕ) (V : Finset J) :
    Integrable (fun ω ↦ (U ω : ℂ) ^ k * ∏ j ∈ V, mixedResid U Y α j ω) P := by
  have := Fintype.ofFinite J
  have hF : PolyBounded (fun x : ℝ × (J → ℂ) ↦ (x.1 : ℂ) ^ k * ∏ j ∈ V, (x.2 j - x.1 * α j)) :=
    (polyBounded_fst_ofReal.pow k).mul (PolyBounded.prod V fun j _ ↦
      (polyBounded_snd_apply j).sub (polyBounded_fst_ofReal.mul (PolyBounded.const (α j))))
  exact integrable_mixedPoly hUY (by fun_prop) hF

theorem integrable_ofReal_mul_apply (j : J) : Integrable (fun ω ↦ (U ω : ℂ) * Y j ω) P := by
  have := Fintype.ofFinite J
  exact integrable_mixedPoly hUY (F := fun x ↦ (x.1 : ℂ) * x.2 j) (by fun_prop)
    (polyBounded_fst_ofReal.mul (polyBounded_snd_apply j))

theorem integrable_apply_of_mixed (j : J) : Integrable (Y j) P := by
  have := Fintype.ofFinite J
  exact integrable_mixedPoly hUY (F := fun x ↦ x.2 j) (by fun_prop) (polyBounded_snd_apply j)

theorem hasGaussianLaw_fst_of_mixed : HasGaussianLaw U P := by
  have := Fintype.ofFinite J
  exact hUY.fst

theorem integrable_sq_of_mixed : Integrable (fun ω ↦ U ω ^ 2) P := by
  simpa using (hasGaussianLaw_fst_of_mixed hUY).memLp_two.integrable_sq

theorem integrable_mixedResid (α : J → ℂ) (j : J) : Integrable (mixedResid U Y α j) P := by
  have := Fintype.ofFinite J
  exact integrable_mixedPoly hUY (F := fun x ↦ x.2 j - x.1 * α j) (by fun_prop)
    ((polyBounded_snd_apply j).sub (polyBounded_fst_ofReal.mul (PolyBounded.const _)))

theorem integrable_ofReal_mul_mixedResid (α : J → ℂ) (j : J) :
    Integrable (fun ω ↦ (U ω : ℂ) * mixedResid U Y α j ω) P := by
  have := Fintype.ofFinite J
  exact integrable_mixedPoly hUY (F := fun x ↦ (x.1 : ℂ) * (x.2 j - x.1 * α j)) (by fun_prop)
    (polyBounded_fst_ofReal.mul
      ((polyBounded_snd_apply j).sub (polyBounded_fst_ofReal.mul (PolyBounded.const _))))

theorem hasGaussianLaw_mixedResid (α : J → ℂ) :
    HasGaussianLaw (fun ω ↦ (U ω, fun j ↦ mixedResid U Y α j ω)) P := by
  have := Fintype.ofFinite J
  have h := hUY.map_fun (regressCLM α)
  convert h using 1
  funext ω
  rw [regressCLM_apply]
  refine Prod.ext rfl (funext fun j ↦ ?_)
  simp [mixedResid, Complex.real_smul, mul_comm]

variable (hU0 : ∫ ω, U ω ∂P = 0) (hY0 : ∀ j, ∫ ω, Y j ω ∂P = 0)
include hU0 hY0

/-- The regression coefficients `α_j = E[U Y_j] / E[U²]`. -/
def regressCoeff (U : Ω → ℝ) (Y : J → Ω → ℂ) (P : Measure Ω) (j : J) : ℂ :=
  (∫ ω, (U ω : ℂ) * Y j ω ∂P) / ((∫ ω, U ω ^ 2 ∂P : ℝ) : ℂ)

omit hU0 hY0 in
theorem integral_ofReal_mul_eq_zero_of_sq (hv : ∫ ω, U ω ^ 2 ∂P = 0) (F : Ω → ℂ) :
    ∫ ω, (U ω : ℂ) * F ω ∂P = 0 := by
  have h := ae_eq_zero_of_integral_sq_eq_zero (integrable_sq_of_mixed hUY) hv
  refine integral_eq_zero_of_ae (h.mono fun ω hω ↦ ?_)
  simp only [Pi.zero_apply] at hω
  simp [hω]

theorem integral_mixedResid (j : J) :
    ∫ ω, mixedResid U Y (regressCoeff U Y P) j ω ∂P = 0 := by
  have hU : Integrable (fun ω ↦ (U ω : ℂ)) P := by
    simpa using Complex.ofRealCLM.integrable_comp (hasGaussianLaw_fst_of_mixed hUY).integrable
  simp only [mixedResid]
  rw [integral_sub (integrable_apply_of_mixed hUY j) (hU.mul_const _), integral_mul_const,
    integral_complex_ofReal, hU0, hY0 j]
  simp

omit hU0 hY0 in
theorem integral_ofReal_mul_mixedResid (j : J) :
    ∫ ω, (U ω : ℂ) * mixedResid U Y (regressCoeff U Y P) j ω ∂P = 0 := by
  rcases eq_or_ne (∫ ω, U ω ^ 2 ∂P) 0 with hv | hv
  · exact integral_ofReal_mul_eq_zero_of_sq hUY hv _
  have hUU : Integrable (fun ω ↦ (U ω : ℂ) * ((U ω : ℂ) * regressCoeff U Y P j)) P := by
    have : Integrable (fun ω ↦ ((U ω ^ 2 : ℝ) : ℂ)) P := by
      simpa using Complex.ofRealCLM.integrable_comp (integrable_sq_of_mixed hUY)
    refine (this.mul_const (regressCoeff U Y P j)).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    push_cast
    ring
  simp only [mixedResid, mul_sub]
  rw [integral_sub (integrable_ofReal_mul_apply hUY j) hUU]
  have h2 : ∫ ω, (U ω : ℂ) * ((U ω : ℂ) * regressCoeff U Y P j) ∂P =
      ((∫ ω, U ω ^ 2 ∂P : ℝ) : ℂ) * regressCoeff U Y P j := by
    rw [← integral_complex_ofReal, ← integral_mul_const]
    congr 1
    funext ω
    push_cast
    ring
  rw [h2, regressCoeff]
  field_simp [Complex.ofReal_ne_zero.mpr hv]
  ring

/-- `U` is independent of the residual vector `Z = Y - U α`. -/
theorem indepFun_mixedResid :
    IndepFun U (fun ω j ↦ mixedResid U Y (regressCoeff U Y P) j ω) P := by
  have := Fintype.ofFinite J
  set α := regressCoeff U Y P
  set Zv : Ω → J → ℂ := fun ω j ↦ mixedResid U Y α j ω with hZv
  have hZint : Integrable Zv P := Integrable.of_eval fun j ↦ integrable_mixedResid hUY α j
  have hUZint : Integrable (fun ω ↦ U ω • Zv ω) P := Integrable.of_eval fun j ↦ by
    simpa [hZv, Complex.real_smul] using integrable_ofReal_mul_mixedResid hUY α j
  have hZ0 : ∫ ω, Zv ω ∂P = 0 := by
    funext j
    rw [eval_integral (fun j ↦ integrable_mixedResid hUY α j)]
    exact integral_mixedResid hUY hU0 hY0 j
  have hUZ0 : ∫ ω, U ω • Zv ω ∂P = 0 := by
    funext j
    rw [eval_integral (fun j ↦ by simpa using hUZint.eval j)]
    simpa [hZv, Complex.real_smul] using integral_ofReal_mul_mixedResid hUY j
  refine (hasGaussianLaw_mixedResid hUY α).indepFun_of_covariance_strongDual fun L₁ L₂ ↦ ?_
  have hL₁ : ∫ ω, (L₁ ∘ U) ω ∂P = 0 := by
    simp only [Function.comp_apply, strongDual_real_apply L₁ (U _)]
    rw [integral_mul_const, hU0, zero_mul]
  have hL₂ : ∫ ω, (L₂ ∘ Zv) ω ∂P = 0 := by
    simp only [Function.comp_apply]
    rw [L₂.integral_comp_comm hZint, hZ0, map_zero]
  rw [covariance, hL₁, hL₂]
  calc ∫ ω, ((L₁ ∘ U) ω - 0) * ((L₂ ∘ Zv) ω - 0) ∂P = ∫ ω, L₁ 1 * L₂ (U ω • Zv ω) ∂P := by
        congr 1
        funext ω
        simp only [Function.comp_apply, sub_zero, strongDual_real_apply L₁ (U ω), L₂.map_smul,
          smul_eq_mul]
        ring
    _ = 0 := by rw [integral_const_mul, L₂.integral_comp_comm hUZint, hUZ0, map_zero, mul_zero]

/-- **Wick recursion with a real regressor.** -/
theorem mixed_wick_step [DecidableEq J] (S : Finset J) :
    ∫ ω, (U ω : ℂ) * ∏ j ∈ S, Y j ω ∂P =
      ∑ b ∈ S, (∫ ω, (U ω : ℂ) * Y b ω ∂P) * ∫ ω, ∏ j ∈ S.erase b, Y j ω ∂P := by
  have := Fintype.ofFinite J
  set v : ℝ := ∫ ω, U ω ^ 2 ∂P with hv
  set α := regressCoeff U Y P with hα
  set Z := mixedResid U Y α with hZ
  set M : ℕ → ℂ := fun n ↦ ∫ ω, (U ω : ℂ) ^ n ∂P with hM
  set N : Finset J → ℂ := fun V ↦ ∫ ω, ∏ j ∈ V, Z j ω ∂P with hN
  have hind := indepFun_mixedResid hUY hU0 hY0
  have hZm : AEMeasurable (fun ω j ↦ Z j ω) P :=
    (have := Fintype.ofFinite J; (hasGaussianLaw_mixedResid hUY α).snd.aemeasurable)
  have hfact : ∀ (k : ℕ) (V : Finset J),
      ∫ ω, (U ω : ℂ) ^ k * ∏ j ∈ V, Z j ω ∂P = M k * N V := fun k V ↦
    hind.integral_fun_comp_mul_comp (f := fun u : ℝ ↦ (u : ℂ) ^ k)
      (g := fun z : J → ℂ ↦ ∏ j ∈ V, z j) (hasGaussianLaw_fst_of_mixed hUY).aemeasurable hZm
      (by fun_prop : Continuous fun u : ℝ ↦ (u : ℂ) ^ k).aestronglyMeasurable
      (by fun_prop : Continuous fun z : J → ℂ ↦ ∏ j ∈ V, z j).aestronglyMeasurable
  have hMreal : ∀ n, M n = ((∫ ω, U ω ^ n ∂P : ℝ) : ℂ) := fun n ↦ by
    change ∫ ω, (U ω : ℂ) ^ n ∂P = _
    simp_rw [← Complex.ofReal_pow]
    exact integral_complex_ofReal
  have hexp : ∀ (k : ℕ) (W : Finset J), ∫ ω, (U ω : ℂ) ^ k * ∏ j ∈ W, Y j ω ∂P =
      ∑ T ∈ W.powerset, (∏ j ∈ T, α j) * M (T.card + k) * N (W \ T) := by
    intro k W
    have hpt : ∀ ω, (U ω : ℂ) ^ k * ∏ j ∈ W, Y j ω = ∑ T ∈ W.powerset,
        (∏ j ∈ T, α j) * ((U ω : ℂ) ^ (T.card + k) * ∏ j ∈ W \ T, Z j ω) := by
      intro ω
      have hY' : ∀ j, Y j ω = α j * (U ω : ℂ) + Z j ω := fun j ↦ by
        simp only [hZ, mixedResid]
        ring
      rw [Finset.prod_congr rfl fun j _ ↦ hY' j, prod_add, mul_sum]
      refine sum_congr rfl fun T _ ↦ ?_
      rw [prod_mul_distrib, prod_const, pow_add]
      ring
    simp_rw [hpt]
    rw [integral_finsetSum _ fun T _ ↦
      (integrable_ofReal_pow_mul_prod_mixedResid hUY α _ _).const_mul _]
    refine sum_congr rfl fun T _ ↦ ?_
    rw [integral_const_mul, hfact]
    ring
  have hmom : ∀ T : Finset J, M (T.card + 1) = (T.card : ℂ) * v * M (T.card - 1) := by
    intro T
    rcases Nat.eq_zero_or_pos T.card with h | h
    · rw [h, hMreal]
      simp [hU0]
    · obtain ⟨n, hn⟩ : ∃ n, T.card = n + 1 := ⟨T.card - 1, by omega⟩
      rw [hn, show n + 1 + 1 = n + 2 by ring, Nat.add_sub_cancel, hMreal, hMreal,
        integral_pow_add_two_of_hasGaussianLaw (hasGaussianLaw_fst_of_mixed hUY) hU0 n]
      push_cast
      ring
  have hL : ∫ ω, (U ω : ℂ) * ∏ j ∈ S, Y j ω ∂P =
      v * ∑ T ∈ S.powerset, (T.card : ℂ) * (∏ j ∈ T, α j) * M (T.card - 1) * N (S \ T) := by
    have := hexp 1 S
    simp only [pow_one] at this
    rw [this, mul_sum]
    refine sum_congr rfl fun T _ ↦ ?_
    rw [hmom T]
    ring
  have hR : ∀ b ∈ S, (∫ ω, (U ω : ℂ) * Y b ω ∂P) * ∫ ω, ∏ j ∈ S.erase b, Y j ω ∂P =
      v * (α b * ∑ T ∈ (S.erase b).powerset,
        (∏ j ∈ T, α j) * M T.card * N ((S.erase b) \ T)) := by
    intro b _
    have := hexp 0 (S.erase b)
    simp only [pow_zero, one_mul, add_zero] at this
    rw [this]
    rcases eq_or_ne v 0 with h0 | h0
    · rw [integral_ofReal_mul_eq_zero_of_sq hUY h0, h0]
      simp
    · simp only [hα, regressCoeff, ← hv]
      field_simp [Complex.ofReal_ne_zero.mpr h0]
  rw [hL, sum_congr rfl hR, ← mul_sum, sum_powerset_card_mul]

end Mixed

/-! ### The complex Wick recursion and Isserlis' theorem -/

section Complex

variable [Finite J] {Y : J → Ω → ℂ} (hY : HasGaussianLaw (fun ω j ↦ Y j ω) P)
include hY

omit [Finite J] hY in
/-- `E[Y_a F] = E[Re Y_a · F] + i E[Im Y_a · F]`. -/
theorem integral_mul_eq_re_add_im {a : J} {F : Ω → ℂ}
    (hre : Integrable (fun ω ↦ ((Y a ω).re : ℂ) * F ω) P)
    (him : Integrable (fun ω ↦ ((Y a ω).im : ℂ) * F ω) P) :
    ∫ ω, Y a ω * F ω ∂P =
      ∫ ω, ((Y a ω).re : ℂ) * F ω ∂P + I * ∫ ω, ((Y a ω).im : ℂ) * F ω ∂P := by
  rw [← integral_const_mul, ← integral_add hre (him.const_mul I)]
  congr 1
  funext ω
  conv_lhs => rw [← Complex.re_add_im (Y a ω)]
  ring

theorem hasGaussianLaw_re_prod (a : J) :
    HasGaussianLaw (fun ω ↦ ((Y a ω).re, fun j ↦ Y j ω)) P := by
  have := Fintype.ofFinite J
  have h := hY.map_fun ((Complex.reCLM.comp (ContinuousLinearMap.proj a)).prod
    (ContinuousLinearMap.id ℝ (J → ℂ)))
  convert h using 1
  funext ω
  simp

theorem hasGaussianLaw_im_prod (a : J) :
    HasGaussianLaw (fun ω ↦ ((Y a ω).im, fun j ↦ Y j ω)) P := by
  have := Fintype.ofFinite J
  have h := hY.map_fun ((Complex.imCLM.comp (ContinuousLinearMap.proj a)).prod
    (ContinuousLinearMap.id ℝ (J → ℂ)))
  convert h using 1
  funext ω
  simp

theorem integrable_apply_of_hasGaussianLaw (a : J) : Integrable (Y a) P := by
  have := Fintype.ofFinite J
  exact integrable_comp_of_polyBounded hY (F := fun y ↦ y a) (by fun_prop) (PolyBounded.coord a)

variable (hY0 : ∀ j, ∫ ω, Y j ω ∂P = 0)
include hY0

/-- **Complex Wick recursion.** -/
theorem complex_wick_step [DecidableEq J] (a : J) (S : Finset J) :
    ∫ ω, Y a ω * ∏ j ∈ S, Y j ω ∂P =
      ∑ b ∈ S, (∫ ω, Y a ω * Y b ω ∂P) * ∫ ω, ∏ j ∈ S.erase b, Y j ω ∂P := by
  have := Fintype.ofFinite J
  have hre0 : ∫ ω, (Y a ω).re ∂P = 0 := by
    have h := integral_re (integrable_apply_of_hasGaussianLaw hY a)
    simp only [RCLike.re_to_complex] at h
    rw [h, hY0 a, Complex.zero_re]
  have him0 : ∫ ω, (Y a ω).im ∂P = 0 := by
    have h := integral_im (integrable_apply_of_hasGaussianLaw hY a)
    simp only [RCLike.im_to_complex] at h
    rw [h, hY0 a, Complex.zero_im]
  have hint : ∀ (V : Finset J), Integrable (fun ω ↦ ((Y a ω).re : ℂ) * ∏ j ∈ V, Y j ω) P ∧
      Integrable (fun ω ↦ ((Y a ω).im : ℂ) * ∏ j ∈ V, Y j ω) P := fun V ↦
    ⟨integrable_comp_of_polyBounded hY (F := fun y ↦ ((y a).re : ℂ) * ∏ j ∈ V, y j)
        (by fun_prop) ((polyBounded_re_apply a).mul (PolyBounded.prod V fun j _ ↦
          PolyBounded.coord j)),
      integrable_comp_of_polyBounded hY (F := fun y ↦ ((y a).im : ℂ) * ∏ j ∈ V, y j)
        (by fun_prop) ((polyBounded_im_apply a).mul (PolyBounded.prod V fun j _ ↦
          PolyBounded.coord j))⟩
  rw [integral_mul_eq_re_add_im (hint S).1 (hint S).2,
    mixed_wick_step (hasGaussianLaw_re_prod hY a) hre0 hY0 S,
    mixed_wick_step (hasGaussianLaw_im_prod hY a) him0 hY0 S, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun b _ ↦ ?_
  have hb := integral_mul_eq_re_add_im (Y := Y) (a := a) (F := Y b)
    (by simpa using (hint {b}).1) (by simpa using (hint {b}).2)
  rw [hb]
  ring

/-- **Isserlis' theorem** for a centred family of complex random variables whose real and
imaginary parts are jointly Gaussian:
`E[∏_{j ∈ s} Y_j] = ∑_{𝒫 pairing of s} ∏_{{a,b} ∈ 𝒫} E[Y_a Y_b]`. -/
theorem isserlis_complex (s : Finset J) :
    ∫ ω, ∏ j ∈ s, Y j ω ∂P =
      ∑ pa ∈ pairings s, ∏ e ∈ pa, Sym2.lift
        ⟨fun a b ↦ ∫ ω, Y a ω * Y b ω ∂P, fun a b ↦ by simp only [mul_comm]⟩ e := by
  classical
  have := hY.isProbabilityMeasure
  induction s using Finset.strongInduction with
  | H s ih =>
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp [pairings_empty]
  · rw [sum_prod_pairings_eq ha]
    rw [show (fun ω ↦ ∏ j ∈ s, Y j ω) = fun ω ↦ Y a ω * ∏ j ∈ s.erase a, Y j ω from
      funext fun ω ↦ (mul_prod_erase s (fun j ↦ Y j ω) ha).symm]
    rw [complex_wick_step hY hY0 a (s.erase a)]
    refine sum_congr rfl fun b hb ↦ ?_
    rw [Sym2.lift_mk, ih _ ((erase_ssubset hb).trans (erase_ssubset ha))]

end Complex

end WaveTurbulence
