/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Group.LIntegral

/-!
# The two contour regions

The two regions `|ξ| ≤ ε^{-2}` and `|ξ| > ε^{-2}` of the contour integral in the proof of
Proposition 3.16 (summed couple estimate) of the paper: the logarithmic factor in eq. (3.36) and
the decay used for eq. (3.37).

* `lintegral_central_le`: `∫⁻_{|ξ| ≤ X} (1 + |ξ|)^{-1} dξ ≤ 2 log(1 + X)`.
* `lintegral_tail_le`: `∫⁻_{|ξ| > X} |ξ|^{-(m+1)} dξ ≤ 2 X^{-m} / m` for `m ≥ 1`, `X > 0`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open MeasureTheory Set

theorem integral_inv_one_add {X : ℝ} (hX : 0 ≤ X) :
    ∫ x in (0 : ℝ)..X, (1 + x)⁻¹ = Real.log (1 + X) := by
  have : ∫ x in (0 : ℝ)..X, (1 + x)⁻¹ = ∫ x in (0 : ℝ)..X, (x + 1)⁻¹ := by
    congr 1
    funext x
    rw [add_comm]
  rw [this, intervalIntegral.integral_comp_add_right (fun x ↦ x⁻¹),
    integral_inv_of_pos (by norm_num) (by linarith)]
  simp [add_comm]

theorem lintegral_Icc_inv_one_add {X : ℝ} (hX : 0 ≤ X) :
    ∫⁻ x in Icc 0 X, ENNReal.ofReal ((1 + x)⁻¹) = ENNReal.ofReal (Real.log (1 + X)) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ (1 + x)⁻¹) (Icc 0 X) :=
    ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) fun x hx ↦ by
      have := hx.1
      positivity
  rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_compact isCompact_Icc)
    (ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ by
      have := hx.1
      positivity)]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hX, integral_inv_one_add hX]

/-- `∫⁻_{|ξ| ≤ X} (1 + |ξ|)^{-1} dξ ≤ 2 log(1 + X)`. -/
theorem lintegral_central_le {X : ℝ} (hX : 0 ≤ X) :
    ∫⁻ ξ in Icc (-X) X, ENNReal.ofReal ((1 + |ξ|)⁻¹) ≤
      ENNReal.ofReal (2 * Real.log (1 + X)) := by
  set h : ℝ → ENNReal := (Icc 0 X).indicator fun x ↦ ENNReal.ofReal ((1 + x)⁻¹)
  have hmeas : Measurable h :=
    (ENNReal.measurable_ofReal.comp ((measurable_const.add measurable_id).inv)).indicator
      measurableSet_Icc
  have hpt : ∀ ξ, (Icc (-X) X).indicator (fun ξ ↦ ENNReal.ofReal ((1 + |ξ|)⁻¹)) ξ ≤
      h ξ + h (-ξ) := by
    intro ξ
    by_cases hξ : ξ ∈ Icc (-X) X
    · rw [indicator_of_mem hξ]
      rcases le_total 0 ξ with h0 | h0
      · have hmem : ξ ∈ Icc 0 X := ⟨h0, hξ.2⟩
        rw [abs_of_nonneg h0]
        exact le_add_right (by rw [show h ξ = _ from indicator_of_mem hmem _])
      · have hmem : -ξ ∈ Icc 0 X := ⟨by linarith, by linarith [hξ.1]⟩
        rw [abs_of_nonpos h0]
        exact le_add_left (by rw [show h (-ξ) = _ from indicator_of_mem hmem _])
    · rw [indicator_of_notMem hξ]
      exact bot_le
  rw [← lintegral_indicator measurableSet_Icc]
  calc ∫⁻ ξ, (Icc (-X) X).indicator (fun ξ ↦ ENNReal.ofReal ((1 + |ξ|)⁻¹)) ξ
      ≤ ∫⁻ ξ, (h ξ + h (-ξ)) := lintegral_mono hpt
    _ = (∫⁻ ξ, h ξ) + ∫⁻ ξ, h (-ξ) := lintegral_add_left hmeas _
    _ = 2 * ∫⁻ ξ, h ξ := by rw [lintegral_neg_eq_self, two_mul]
    _ = ENNReal.ofReal (2 * Real.log (1 + X)) := by
        rw [lintegral_indicator measurableSet_Icc, lintegral_Icc_inv_one_add hX,
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

/-- `∫⁻_{|ξ| > X} |ξ|^{-(m+1)} dξ ≤ 2 X^{-m} / m`. -/
theorem lintegral_tail_le {X : ℝ} (hX : 0 < X) {m : ℕ} (hm : 1 ≤ m) :
    ∫⁻ ξ in (Icc (-X) X)ᶜ, ENNReal.ofReal (|ξ| ^ (-((m : ℝ) + 1))) ≤
      ENNReal.ofReal (2 * (X ^ (-(m : ℝ)) / m)) := by
  set h : ℝ → ENNReal := (Ioi X).indicator fun x ↦ ENNReal.ofReal (x ^ (-((m : ℝ) + 1)))
  have hmeas : Measurable h :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).indicator measurableSet_Ioi
  have hpt : ∀ ξ, (Icc (-X) X)ᶜ.indicator
      (fun ξ ↦ ENNReal.ofReal (|ξ| ^ (-((m : ℝ) + 1)))) ξ ≤ h ξ + h (-ξ) := by
    intro ξ
    by_cases hξ : ξ ∈ (Icc (-X) X)ᶜ
    · rw [indicator_of_mem hξ]
      simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hξ
      rcases hξ with h1 | h1
      · have hmem : -ξ ∈ Ioi X := by
          change X < -ξ
          linarith
        rw [abs_of_neg (by linarith)]
        exact le_add_left (by rw [show h (-ξ) = _ from indicator_of_mem hmem _])
      · have hmem : ξ ∈ Ioi X := h1
        rw [abs_of_pos (by linarith)]
        exact le_add_right (by rw [show h ξ = _ from indicator_of_mem hmem _])
    · rw [indicator_of_notMem hξ]
      exact bot_le
  have hint : ∫⁻ x in Ioi X, ENNReal.ofReal (x ^ (-((m : ℝ) + 1))) =
      ENNReal.ofReal (X ^ (-(m : ℝ)) / m) := by
    have hlt : -((m : ℝ) + 1) < -1 := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hlt hX)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ by
        have : 0 < x := hX.trans hx
        positivity),
      integral_Ioi_rpow_of_lt hlt hX]
    congr 1
    have : -((m : ℝ) + 1) + 1 = -(m : ℝ) := by ring
    rw [this]
    have hm0 : (m : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    field_simp
  rw [← lintegral_indicator measurableSet_Icc.compl]
  calc ∫⁻ ξ, (Icc (-X) X)ᶜ.indicator (fun ξ ↦ ENNReal.ofReal (|ξ| ^ (-((m : ℝ) + 1)))) ξ
      ≤ ∫⁻ ξ, (h ξ + h (-ξ)) := lintegral_mono hpt
    _ = (∫⁻ ξ, h ξ) + ∫⁻ ξ, h (-ξ) := lintegral_add_left hmeas _
    _ = 2 * ∫⁻ ξ, h ξ := by rw [lintegral_neg_eq_self, two_mul]
    _ = ENNReal.ofReal (2 * (X ^ (-(m : ℝ)) / m)) := by
        rw [lintegral_indicator measurableSet_Ioi, hint, ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_ofNat]

end WaveTurbulence
