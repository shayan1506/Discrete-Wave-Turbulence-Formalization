/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Algebra.Order.Star.Real

/-!
# Moments of Gaussian variables and integrability of polynomial expressions

* `integral_pow_add_two_gaussianReal`: for `g ~ N(0,v)`, `E[g^{m+2}] = (m+1) v E[g^m]`
  (Gaussian integration by parts against the density).
* `PolyBounded`, `integrable_comp_of_polyBounded`: continuous functions of polynomial growth of a
  Gaussian random vector are integrable (all polynomial moments of a Gaussian vector are finite).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

namespace WaveTurbulence

/-! ### One-dimensional moments -/

theorem integrable_pow_gaussianReal (μ : ℝ) (v : ℝ≥0) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (gaussianReal μ v) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero]
    exact integrable_const 1
  · have hm : MemLp id (k : ℝ≥0∞) (gaussianReal μ v) := by
      simpa using memLp_id_gaussianReal (μ := μ) (v := v) (k : ℝ≥0)
    refine (hm.integrable_norm_pow hk.ne').mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
    · exact (continuous_pow k).aestronglyMeasurable
    · simp [norm_pow]

theorem hasDerivAt_gaussianPDFReal_zero (v : ℝ≥0) (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 v) (-(x / v) * gaussianPDFReal 0 v x) x := by
  have h : HasDerivAt (fun y : ℝ ↦ -(y - 0) ^ 2 / (2 * (v : ℝ))) (-(2 * (x - 0)) / (2 * v)) x := by
    have := ((hasDerivAt_id x).sub_const 0).pow 2
    simpa using (this.neg).div_const (2 * (v : ℝ))
  have h2 := (h.exp).const_mul (√(2 * π * v))⁻¹
  convert h2 using 1
  · ext y
    rfl
  · rw [gaussianPDFReal]
    ring

theorem integrable_mul_gaussianPDFReal {v : ℝ≥0} (hv : v ≠ 0) (k : ℕ) :
    Integrable (fun x : ℝ ↦ gaussianPDFReal 0 v x * x ^ k) := by
  have h := integrable_pow_gaussianReal 0 v k
  rw [gaussianReal_of_var_ne_zero _ hv,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 v)
      (Filter.Eventually.of_forall fun _ ↦ gaussianPDF_lt_top)] at h
  simpa [toReal_gaussianPDF, smul_eq_mul] using h

/-- **Gaussian moment recursion**: for `g ~ N(0,v)`, `E[g^{m+2}] = (m+1) v E[g^m]`. -/
theorem integral_pow_add_two_gaussianReal (v : ℝ≥0) (m : ℕ) :
    ∫ x, x ^ (m + 2) ∂gaussianReal 0 v = (m + 1) * v * ∫ x, x ^ m ∂gaussianReal 0 v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [gaussianReal_zero_var]
  rw [integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul]
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  -- integration by parts with `u = x^{m+1}` and `w = gaussianPDFReal 0 v`
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x : ℝ ↦ x ^ (m + 1)) (u' := fun x ↦ (m + 1 : ℝ) * x ^ m)
    (v := gaussianPDFReal 0 v) (v' := fun x ↦ -(x / v) * gaussianPDFReal 0 v x)
    (fun x _ ↦ by simpa using hasDerivAt_pow (m + 1) x)
    (fun x _ ↦ hasDerivAt_gaussianPDFReal_zero v x)
    (by
      have := (integrable_mul_gaussianPDFReal hv (m + 2)).const_mul (-(1 / (v : ℝ)))
      refine this.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [Pi.mul_apply]
      field_simp
      ring)
    (by
      have := (integrable_mul_gaussianPDFReal hv m).const_mul ((m : ℝ) + 1)
      refine this.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [Pi.mul_apply]
      ring)
    (by
      have := integrable_mul_gaussianPDFReal hv (m + 1)
      refine this.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [Pi.mul_apply]
      ring)
  -- rewrite both sides of the integration by parts
  have hL : ∫ x, x ^ (m + 1) * (-(x / v) * gaussianPDFReal 0 v x) =
      -(1 / (v : ℝ)) * ∫ x, gaussianPDFReal 0 v x * x ^ (m + 2) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only
    field_simp
    ring
  have hR : ∫ x, (m + 1 : ℝ) * x ^ m * gaussianPDFReal 0 v x =
      (m + 1) * ∫ x, gaussianPDFReal 0 v x * x ^ m := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only
    ring
  rw [hL, hR] at hibp
  field_simp at hibp
  linear_combination -hibp

/-! ### Integrability of polynomial expressions in a Gaussian vector -/

variable {E : Type*} [SeminormedAddCommGroup E] {𝕜 : Type*} [NormedCommRing 𝕜]

/-- `F` has polynomial growth: `‖F x‖ ≤ C (1 + ‖x‖)^N`. -/
def PolyBounded (F : E → 𝕜) : Prop := ∃ C N, ∀ x, ‖F x‖ ≤ C * (1 + ‖x‖) ^ N

namespace PolyBounded

theorem one_le (x : E) : 1 ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg x)

theorem const (c : 𝕜) : PolyBounded (fun _ : E ↦ c) := ⟨‖c‖, 0, fun x ↦ by simp⟩

theorem of_norm_le {F : E → 𝕜} (C : ℝ) (h : ∀ x, ‖F x‖ ≤ C * ‖x‖) : PolyBounded F :=
  ⟨max C 0, 1, fun x ↦ (h x).trans (by
    rw [pow_one]
    exact mul_le_mul (le_max_left _ _) (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
      (le_max_right _ _))⟩

theorem clm [NormedSpace ℝ 𝕜] {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] 𝕜) : PolyBounded (fun x ↦ L x) :=
  of_norm_le ‖L‖ L.le_opNorm

theorem coord {ι : Type*} [Fintype ι] (i : ι) : PolyBounded (fun x : ι → 𝕜 ↦ x i) :=
  of_norm_le 1 fun x ↦ by rw [one_mul]; exact norm_le_pi_norm x i

theorem mono {F : E → 𝕜} {C : ℝ} {N M : ℕ} (h : ∀ x, ‖F x‖ ≤ C * (1 + ‖x‖) ^ N)
    (hNM : N ≤ M) : ∀ x, ‖F x‖ ≤ max C 0 * (1 + ‖x‖) ^ M := fun x ↦
  (h x).trans (mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ (one_le x) hNM)
    (by positivity) (le_max_right _ _))

theorem add {F G : E → 𝕜} (hF : PolyBounded F) (hG : PolyBounded G) :
    PolyBounded (fun x ↦ F x + G x) := by
  obtain ⟨C₁, N₁, h₁⟩ := hF
  obtain ⟨C₂, N₂, h₂⟩ := hG
  refine ⟨max C₁ 0 + max C₂ 0, max N₁ N₂, fun x ↦ ?_⟩
  calc ‖F x + G x‖ ≤ ‖F x‖ + ‖G x‖ := norm_add_le _ _
    _ ≤ max C₁ 0 * (1 + ‖x‖) ^ max N₁ N₂ + max C₂ 0 * (1 + ‖x‖) ^ max N₁ N₂ :=
        add_le_add (mono h₁ (le_max_left _ _) x) (mono h₂ (le_max_right _ _) x)
    _ = _ := by ring

theorem mul {F G : E → 𝕜} (hF : PolyBounded F) (hG : PolyBounded G) :
    PolyBounded (fun x ↦ F x * G x) := by
  obtain ⟨C₁, N₁, h₁⟩ := hF
  obtain ⟨C₂, N₂, h₂⟩ := hG
  refine ⟨max C₁ 0 * max C₂ 0, N₁ + N₂, fun x ↦ (norm_mul_le _ _).trans ?_⟩
  rw [pow_add]
  calc ‖F x‖ * ‖G x‖ ≤ (max C₁ 0 * (1 + ‖x‖) ^ N₁) * (max C₂ 0 * (1 + ‖x‖) ^ N₂) :=
        mul_le_mul (mono h₁ le_rfl x) (mono h₂ le_rfl x) (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem const_mul (c : 𝕜) {F : E → 𝕜} (hF : PolyBounded F) :
    PolyBounded (fun x ↦ c * F x) := (const c).mul hF

theorem sub {F G : E → 𝕜} (hF : PolyBounded F) (hG : PolyBounded G) :
    PolyBounded (fun x ↦ F x - G x) := by
  simpa [sub_eq_add_neg, neg_one_mul] using hF.add (hG.const_mul (-1))

theorem prod [NormOneClass 𝕜] {κ : Type*} (s : Finset κ) {F : κ → E → 𝕜}
    (hF : ∀ k ∈ s, PolyBounded (F k)) : PolyBounded (fun x ↦ ∏ k ∈ s, F k x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (E := E) (1 : 𝕜)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).mul
      (ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk))

theorem pow [NormOneClass 𝕜] {F : E → 𝕜} (hF : PolyBounded F) (n : ℕ) :
    PolyBounded (fun x ↦ F x ^ n) := by
  simpa using prod (Finset.range n) (F := fun _ ↦ F) (fun _ _ ↦ hF)

end PolyBounded

theorem one_add_pow_le (t : ℝ) (ht : 0 ≤ t) (N : ℕ) : (1 + t) ^ N ≤ 2 ^ N * (1 + t ^ N) := by
  rcases le_total t 1 with h | h
  · calc (1 + t) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
      _ ≤ 2 ^ N * (1 + t ^ N) := le_mul_of_one_le_right (by positivity)
          (le_add_of_nonneg_right (by positivity))
  · calc (1 + t) ^ N ≤ (2 * t) ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
      _ = 2 ^ N * t ^ N := mul_pow 2 t N
      _ ≤ 2 ^ N * (1 + t ^ N) := by gcongr; linarith

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Continuous functions of polynomial growth of a Gaussian random vector are integrable. -/
theorem integrable_comp_of_polyBounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E]
    {X : Ω → E} (hX : HasGaussianLaw X P)
    {F : E → 𝕜} (hFc : Continuous F) (hF : PolyBounded F) :
    Integrable (fun ω ↦ F (X ω)) P := by
  have := hX.isProbabilityMeasure
  obtain ⟨C, N, hb⟩ := hF
  have hXm : AEMeasurable X P := hX.aemeasurable
  have hnorm : Integrable (fun ω ↦ ‖X ω‖ ^ N) P := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp only [pow_zero]
      exact integrable_const 1
    · exact (hX.memLp (p := (N : ℝ≥0∞)) (by simp)).integrable_norm_pow hN.ne'
  have hbound : Integrable (fun ω ↦ |C| * (2 ^ N * (1 + ‖X ω‖ ^ N))) P :=
    (((integrable_const 1).add hnorm).const_mul (2 ^ N)).const_mul |C|
  refine hbound.mono' (hFc.comp_aestronglyMeasurable hXm.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  calc ‖F (X ω)‖ ≤ C * (1 + ‖X ω‖) ^ N := hb _
    _ ≤ |C| * (1 + ‖X ω‖) ^ N := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ |C| * (2 ^ N * (1 + ‖X ω‖ ^ N)) :=
        mul_le_mul_of_nonneg_left (one_add_pow_le _ (norm_nonneg _) N) (abs_nonneg C)

/-- Moment recursion for a centred real Gaussian `U`: `E[U^{m+2}] = (m+1) E[U²] E[U^m]`. -/
theorem integral_pow_add_two_of_hasGaussianLaw {U : Ω → ℝ} (hU : HasGaussianLaw U P)
    (h0 : ∫ ω, U ω ∂P = 0) (m : ℕ) :
    ∫ ω, U ω ^ (m + 2) ∂P = (m + 1) * (∫ ω, U ω ^ 2 ∂P) * ∫ ω, U ω ^ m ∂P := by
  have hmeas : AEMeasurable U P := hU.aemeasurable
  have hmap := hU.map_eq_gaussianReal
  have hvar : Var[U; P] = ∫ ω, U ω ^ 2 ∂P := variance_of_integral_eq_zero hmeas h0
  rw [h0, hvar] at hmap
  have hpow : ∀ n : ℕ, ∫ ω, U ω ^ n ∂P =
      ∫ x, x ^ n ∂gaussianReal 0 (∫ ω, U ω ^ 2 ∂P).toNNReal := by
    intro n
    rw [← hmap, integral_map hmeas (continuous_pow n).aestronglyMeasurable]
  rw [hpow (m + 2), hpow m, integral_pow_add_two_gaussianReal,
    Real.coe_toNNReal _ (integral_nonneg fun ω ↦ sq_nonneg _)]

/-- A centred real random variable with vanishing second moment vanishes almost surely. -/
theorem ae_eq_zero_of_integral_sq_eq_zero {U : Ω → ℝ} (hU : Integrable (fun ω ↦ U ω ^ 2) P)
    (h : ∫ ω, U ω ^ 2 ∂P = 0) : U =ᵐ[P] 0 := by
  have hsq := (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg (U ω)) hU).mp h
  exact hsq.mono fun ω hω ↦ by simpa using hω

end WaveTurbulence
