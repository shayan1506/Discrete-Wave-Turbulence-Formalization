/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# One-dimensional resolvent integrals

For `p > 1`, `∫_ℝ ds / (A² + s²)^{p/2} = C_p |A|^{1-p}`, with `C_p ≤ π` for `p ≥ 2`. This file
proves the bound, which controls the `ξ`-integrals of the contour representation (for instance in
the proof of Proposition 3.16, summed couple estimate):
* `∫_ℝ ds / (A² + s²) = π / |A|` for `A ≠ 0` (`integral_inv_sq_add_sq`);
* `∫_ℝ ds / (A² + s²)^{p/2} ≤ π |A|^{1-p}` for `A ≠ 0`, `p ≥ 2` (`integral_resolvent_le`).
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open MeasureTheory Real

/-- The resolvent weight `(A² + s²)^{-p/2}`. -/
def resolventWeight (A p s : ℝ) : ℝ := ((A ^ 2 + s ^ 2) ^ (p / 2))⁻¹

theorem resolventWeight_nonneg (A p s : ℝ) : 0 ≤ resolventWeight A p s := by
  unfold resolventWeight
  positivity

theorem continuous_resolventWeight {A : ℝ} (hA : A ≠ 0) (p : ℝ) :
    Continuous (resolventWeight A p) := by
  have hpos : ∀ s : ℝ, 0 < A ^ 2 + s ^ 2 := fun s ↦ by positivity
  refine Continuous.inv₀ ?_ fun s ↦ (rpow_pos_of_pos (hpos s) _).ne'
  exact (continuous_const.add (continuous_pow 2)).rpow_const fun s ↦ Or.inl (hpos s).ne'

/-- `∫_ℝ ds / (A² + s²) = π / |A|`. -/
theorem integral_inv_sq_add_sq {A : ℝ} (hA : A ≠ 0) :
    ∫ s : ℝ, (A ^ 2 + s ^ 2)⁻¹ = π / |A| := by
  have hA' : 0 < |A| := abs_pos.mpr hA
  set I := ∫ s : ℝ, (A ^ 2 + s ^ 2)⁻¹
  have h := Measure.integral_comp_mul_left (fun s : ℝ ↦ (A ^ 2 + s ^ 2)⁻¹) |A|
  have h2 : ∀ x : ℝ, (A ^ 2 + (|A| * x) ^ 2)⁻¹ = (A ^ 2)⁻¹ * (1 + x ^ 2)⁻¹ := fun x ↦ by
    rw [mul_pow, sq_abs, ← mul_inv, mul_add, mul_one]
  have hL : ∫ x : ℝ, (A ^ 2 + (|A| * x) ^ 2)⁻¹ = (A ^ 2)⁻¹ * π := by
    simp_rw [h2]
    rw [integral_const_mul, integral_univ_inv_one_add_sq]
  rw [hL, abs_inv, abs_abs, smul_eq_mul] at h
  have hI : I = |A| * ((A ^ 2)⁻¹ * π) := by
    rw [h, ← mul_assoc, mul_inv_cancel₀ hA'.ne', one_mul]
  rw [hI, ← sq_abs A]
  field_simp

theorem integrable_inv_sq_add_sq {A : ℝ} (hA : A ≠ 0) :
    Integrable fun s : ℝ ↦ (A ^ 2 + s ^ 2)⁻¹ := by
  have h := (integrable_inv_one_add_sq.comp_div hA).const_mul (A ^ 2)⁻¹
  refine h.congr (Filter.Eventually.of_forall fun s ↦ ?_)
  simp only [div_pow]
  field_simp

/-- `(A² + s²)^{-p/2} ≤ |A|^{2-p} (A² + s²)^{-1}` for `p ≥ 2`. -/
theorem resolventWeight_le {A : ℝ} (hA : A ≠ 0) {p : ℝ} (hp : 2 ≤ p) (s : ℝ) :
    resolventWeight A p s ≤ |A| ^ (2 - p) * (A ^ 2 + s ^ 2)⁻¹ := by
  have hA' : 0 < |A| := abs_pos.mpr hA
  have hpos : 0 < A ^ 2 + s ^ 2 := by positivity
  have hsplit : (A ^ 2 + s ^ 2) ^ (p / 2) = (A ^ 2 + s ^ 2) * (A ^ 2 + s ^ 2) ^ ((p - 2) / 2) := by
    rw [← rpow_one_add' hpos.le (by linarith)]
    congr 1
    ring
  have hmono : |A| ^ (p - 2) ≤ (A ^ 2 + s ^ 2) ^ ((p - 2) / 2) := by
    have h1 : |A| ^ (p - 2) = (A ^ 2) ^ ((p - 2) / 2) := by
      rw [← sq_abs, ← rpow_natCast, ← rpow_mul hA'.le]
      congr 1
      push_cast
      ring
    rw [h1]
    exact rpow_le_rpow (by positivity) (by nlinarith) (by linarith)
  unfold resolventWeight
  rw [hsplit, rpow_sub hA']
  have hpow : 0 < |A| ^ p := rpow_pos_of_pos hA' p
  have h3 : |A| ^ p / |A| ^ (2 : ℝ) ≤ (A ^ 2 + s ^ 2) ^ ((p - 2) / 2) := by
    rw [← rpow_sub hA']
    exact hmono
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < |A| ^ p), mul_inv]
  calc ((A ^ 2 + s ^ 2)⁻¹ * ((A ^ 2 + s ^ 2) ^ ((p - 2) / 2))⁻¹) * |A| ^ p
      = (A ^ 2 + s ^ 2)⁻¹ * (|A| ^ p / (A ^ 2 + s ^ 2) ^ ((p - 2) / 2)) := by ring
    _ ≤ (A ^ 2 + s ^ 2)⁻¹ * |A| ^ (2 : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_iff₀ (rpow_pos_of_pos hpos _)]
        rw [div_le_iff₀ (by positivity)] at h3
        linarith
    _ = |A| ^ (2 : ℝ) * (A ^ 2 + s ^ 2)⁻¹ := by ring

theorem integrable_resolventWeight {A : ℝ} (hA : A ≠ 0) {p : ℝ} (hp : 2 ≤ p) :
    Integrable (resolventWeight A p) := by
  refine ((integrable_inv_sq_add_sq hA).const_mul (|A| ^ (2 - p))).mono'
    (continuous_resolventWeight hA p).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (resolventWeight_nonneg A p s)]
  exact resolventWeight_le hA hp s

/-- **The one-dimensional resolvent integral** (bound): `∫_ℝ ds / (A² + s²)^{p/2} ≤ π |A|^{1-p}`
for `A ≠ 0` and `p ≥ 2`. -/
theorem integral_resolvent_le {A : ℝ} (hA : A ≠ 0) {p : ℝ} (hp : 2 ≤ p) :
    ∫ s, resolventWeight A p s ≤ π * |A| ^ (1 - p) := by
  have hA' : 0 < |A| := abs_pos.mpr hA
  calc ∫ s, resolventWeight A p s ≤ ∫ s, |A| ^ (2 - p) * (A ^ 2 + s ^ 2)⁻¹ :=
        integral_mono (integrable_resolventWeight hA hp)
          ((integrable_inv_sq_add_sq hA).const_mul _) (resolventWeight_le hA hp)
    _ = |A| ^ (2 - p) * (π / |A|) := by rw [integral_const_mul, integral_inv_sq_add_sq hA]
    _ = π * |A| ^ (1 - p) := by
        rw [show (1 : ℝ) - p = (2 - p) - 1 by ring, rpow_sub_one hA'.ne']
        ring

end WaveTurbulence
