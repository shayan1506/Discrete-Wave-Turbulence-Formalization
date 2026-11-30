/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Grönwall's inequality in integral form

Used for the uniqueness statements of Proposition 3.26 (microscopic well-posedness) and of
Proposition 4.1 (well-posedness of the effective system).

`le_mul_exp_of_le_add_integral`: if `0 ≤ u` is continuous on `[0, T]` and
`u(t) ≤ a + K ∫_0^t u` there (`a, K ≥ 0`), then `u(t) ≤ a e^{Kt}` on `[0, T]`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace WaveTurbulence

/-- **Grönwall's inequality in integral form.** -/
theorem le_mul_exp_of_le_add_integral {u : ℝ → ℝ} {a K T : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K)
    (hu : ContinuousOn u (Icc 0 T)) (hu0 : ∀ t ∈ Icc 0 T, 0 ≤ u t)
    (h : ∀ t ∈ Icc 0 T, u t ≤ a + K * ∫ s in (0 : ℝ)..t, u s) :
    ∀ t ∈ Icc 0 T, u t ≤ a * Real.exp (K * t) := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  set G : ℝ → ℝ := fun t ↦ a + K * ∫ s in (0 : ℝ)..t, u s with hG
  have hint : IntegrableOn u (uIcc 0 T) := by
    rw [uIcc_of_le hT]; exact hu.integrableOn_Icc
  have hGc : ContinuousOn G (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval hint
    rw [uIcc_of_le hT] at this
    exact continuousOn_const.add (continuousOn_const.mul this)
  have hGnn : ∀ x ∈ Icc 0 T, 0 ≤ ∫ s in (0 : ℝ)..x, u s := fun x hx ↦
    intervalIntegral.integral_nonneg hx.1 fun s hs ↦ hu0 s ⟨hs.1, hs.2.trans hx.2⟩
  have hderiv : ∀ x ∈ Ico 0 T, HasDerivWithinAt G (K * u x) (Ici x) x := by
    intro x hx
    have hmem : Icc 0 T ∈ 𝓝[>] x :=
      mem_of_superset (Ioo_mem_nhdsGT hx.2) fun y hy ↦ ⟨hx.1.trans hy.1.le, hy.2.le⟩
    have hcont : ContinuousWithinAt u (Ioi x) x :=
      (hu x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin hmem
    have hmeas : StronglyMeasurableAtFilter u (𝓝[>] x) :=
      (hu.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x).filter_mono
        (nhdsWithin_le_of_mem hmem)
    have hII : IntervalIntegrable u MeasureTheory.volume 0 x := by
      refine (hu.mono ?_).intervalIntegrable_of_Icc hx.1
      exact Icc_subset_Icc le_rfl hx.2.le
    have := intervalIntegral.integral_hasDerivWithinAt_right hII hmeas hcont (s := Ici x)
    exact (this.const_mul K).const_add a
  have hbound := norm_le_gronwallBound_of_norm_deriv_right_le (f := G) (f' := fun x ↦ K * u x)
    (δ := a) (K := K) (ε := 0) hGc hderiv (by simp [hG, abs_of_nonneg ha])
    (fun x hx ↦ by
      have hx' : x ∈ Icc 0 T := Ico_subset_Icc_self hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hK (hu0 x hx')),
        abs_of_nonneg (add_nonneg ha (mul_nonneg hK (hGnn x hx'))), add_zero]
      exact mul_le_mul_of_nonneg_left (h x hx') hK) t ht
  rw [gronwallBound_ε0, sub_zero, Real.norm_eq_abs] at hbound
  exact (h t ht).trans ((le_abs_self _).trans hbound)

end WaveTurbulence
