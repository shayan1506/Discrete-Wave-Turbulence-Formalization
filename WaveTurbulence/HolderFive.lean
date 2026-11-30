/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Hölder's inequality with five factors

Hölder's inequality with five exponents equal to `10`, combined with hypercontractivity. It is
used for the moment bounds of the time derivatives of the Dyson iterates
(`DysonDerivativeL2.lean`).

* `integral_prod_five_le`: `∫ ∏_{i<5} W_i ≤ ∏_i (∫ W_i^5)^{1/5}` for nonnegative `W_i`;
* `integral_prod_sq_le_of_hyper`: if `E|Z_i|^{10} ≤ (c_i E|Z_i|²)^5`, then
  `E ∏_i |Z_i|² ≤ ∏_i c_i E|Z_i|²`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open MeasureTheory Finset
open scoped ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Hölder's inequality with five factors.** -/
theorem integral_prod_five_le (W : Fin 5 → Ω → ℝ) (hW0 : ∀ i ω, 0 ≤ W i ω)
    (hWm : ∀ i, AEStronglyMeasurable (W i) P) (hW5 : ∀ i, Integrable (fun ω ↦ W i ω ^ 5) P) :
    ∫ ω, ∏ i, W i ω ∂P ≤ ∏ i, (∫ ω, W i ω ^ 5 ∂P) ^ ((5 : ℝ)⁻¹) := by
  have hH := ENNReal.lintegral_prod_norm_pow_le (μ := P) (univ : Finset (Fin 5))
    (f := fun i ω ↦ ENNReal.ofReal (W i ω ^ 5))
    (fun i _ ↦ ((hWm i).pow 5).aemeasurable.ennreal_ofReal) (p := fun _ ↦ (5 : ℝ)⁻¹)
    (by simp) (fun _ _ ↦ by positivity)
  have hroot : ∀ i ω, ENNReal.ofReal (W i ω ^ 5) ^ ((5 : ℝ)⁻¹) = ENNReal.ofReal (W i ω) := by
    intro i ω
    rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg (hW0 i ω) 5) (by positivity),
      show ((5 : ℝ)⁻¹) = ((5 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.pow_rpow_inv_natCast (hW0 i ω) (by norm_num)]
  simp only [hroot] at hH
  have hprod : ∀ ω, ∏ i, ENNReal.ofReal (W i ω) = ENNReal.ofReal (∏ i, W i ω) := fun ω ↦
    (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hW0 i ω).symm
  simp only [hprod] at hH
  have hR : ∀ i, ∫⁻ ω, ENNReal.ofReal (W i ω ^ 5) ∂P = ENNReal.ofReal (∫ ω, W i ω ^ 5 ∂P) :=
    fun i ↦ (ofReal_integral_eq_lintegral_ofReal (hW5 i)
      (Filter.Eventually.of_forall fun ω ↦ pow_nonneg (hW0 i ω) 5)).symm
  simp only [hR] at hH
  have hm : AEStronglyMeasurable (fun ω ↦ ∏ i, W i ω) P :=
    Finset.aestronglyMeasurable_fun_prod _ fun i _ ↦ hWm i
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω ↦
    prod_nonneg fun i _ ↦ hW0 i ω) hm]
  have hfin : ∏ i, ENNReal.ofReal (∫ ω, W i ω ^ 5 ∂P) ^ ((5 : ℝ)⁻¹) ≠ ∞ :=
    ENNReal.prod_ne_top fun i _ ↦ ENNReal.rpow_ne_top_of_nonneg (by positivity)
      ENNReal.ofReal_ne_top
  calc (∫⁻ ω, ENNReal.ofReal (∏ i, W i ω) ∂P).toReal
      ≤ (∏ i, ENNReal.ofReal (∫ ω, W i ω ^ 5 ∂P) ^ ((5 : ℝ)⁻¹)).toReal :=
        ENNReal.toReal_mono hfin hH
    _ = ∏ i, (∫ ω, W i ω ^ 5 ∂P) ^ ((5 : ℝ)⁻¹) := by
        rw [ENNReal.toReal_prod]
        refine prod_congr rfl fun i _ ↦ ?_
        rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal
          (integral_nonneg fun ω ↦ pow_nonneg (hW0 i ω) 5)]

/-- **A fivefold Gaussian estimate**: Hölder plus hypercontractivity. -/
theorem integral_prod_sq_le_of_hyper (Z : Fin 5 → Ω → ℂ) (c : Fin 5 → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hZm : ∀ i, AEStronglyMeasurable (Z i) P)
    (hint : ∀ i, Integrable (fun ω ↦ ‖Z i ω‖ ^ (2 * 5)) P)
    (hyp : ∀ i, ∫ ω, ‖Z i ω‖ ^ (2 * 5) ∂P ≤ (c i * ∫ ω, ‖Z i ω‖ ^ 2 ∂P) ^ 5) :
    ∫ ω, ∏ i, ‖Z i ω‖ ^ 2 ∂P ≤ ∏ i, (c i * ∫ ω, ‖Z i ω‖ ^ 2 ∂P) := by
  have h := integral_prod_five_le (P := P) (fun i ω ↦ ‖Z i ω‖ ^ 2) (fun i ω ↦ by positivity)
    (fun i ↦ ((hZm i).norm.pow 2)) (fun i ↦ by simpa [← pow_mul] using hint i)
  refine h.trans (prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦ ?_)
  have hb : 0 ≤ c i * ∫ ω, ‖Z i ω‖ ^ 2 ∂P :=
    mul_nonneg (hc i) (integral_nonneg fun ω ↦ by positivity)
  calc (∫ ω, (‖Z i ω‖ ^ 2) ^ 5 ∂P) ^ ((5 : ℝ)⁻¹)
      ≤ ((c i * ∫ ω, ‖Z i ω‖ ^ 2 ∂P) ^ 5) ^ ((5 : ℝ)⁻¹) := by
        refine Real.rpow_le_rpow (integral_nonneg fun ω ↦ by positivity) ?_ (by positivity)
        simpa [← pow_mul] using hyp i
    _ = c i * ∫ ω, ‖Z i ω‖ ^ 2 ∂P := by
        rw [show ((5 : ℝ)⁻¹) = ((5 : ℕ) : ℝ)⁻¹ by norm_num,
          Real.pow_rpow_inv_natCast hb (by norm_num)]

end WaveTurbulence
