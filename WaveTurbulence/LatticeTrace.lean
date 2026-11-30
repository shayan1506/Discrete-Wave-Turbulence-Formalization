/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Uniform lattice sampling of a Lipschitz integrable function

This file proves a sampling bound `L^{-q} ∑_z F(g(z))^P ≤ C_F` for `F ≥ 0` in `L¹ ∩ W^{1,∞}` and
`P ≥ D + 1`, under a multiplicity bound on the sample points `g(z)`. In the library's proof of the
bound (3.20) of Lemma 3.12 it plays the role of Lemma A.3 (uniform coordinate-slice sampling) of
the paper.

As in the proof of Lemma A.3, `F` is bounded below on a ball around each sample point.
- Around each sample point `y_x = g(x)` with value `v_x = F(y_x)`, the ball of radius
  `v_x / (2K')` carries `F ≥ v_x / 2`, so `v_x^{D+1} ≲ ∫_{ball} F`.
- All radii are at most `R₀ = B / (2K')`, where `B ≥ F` is a bound. Hence every point lies in at
  most `N(R₀)` of the balls, where `N(ρ)` bounds the number of sample points in a ball of radius
  `ρ`.
- For lattice samples with an identity block, `N(ρ) ≤ (2ρL + 1)^q`. This multiplicity bound is the
  hypothesis `hmult`.

The bound then follows from `v^P ≤ v^{D+1} B^{P-D-1}`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open MeasureTheory Finset
open scoped ENNReal NNReal

section Trace

variable {E : Type*} [NormedAddCommGroup E]

/-- The sample value `v` of a `K`-Lipschitz function at `y` is a lower bound for `2F` on the
ball of radius `v / (2(K + 1))` about `y`. -/
theorem half_le_of_mem_ball {F : E → ℝ} {K : ℝ≥0} (hK : LipschitzWith K F) {y z : E}
    (hz : z ∈ Metric.ball y (F y / (2 * ((K : ℝ) + 1)))) : F y / 2 ≤ F z := by
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hd : dist (F z) (F y) ≤ K * dist z y := hK.dist_le_mul z y
  rw [Metric.mem_ball] at hz
  have hFy : 0 ≤ F y := by
    by_contra h
    have : F y / (2 * ((K : ℝ) + 1)) < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
    exact absurd (dist_nonneg.trans_lt hz) (not_lt.mpr this.le)
  have h1 : (K : ℝ) * dist z y ≤ ((K : ℝ) + 1) * (F y / (2 * ((K : ℝ) + 1))) :=
    mul_le_mul (by linarith) hz.le dist_nonneg hK1.le
  have h2 : ((K : ℝ) + 1) * (F y / (2 * ((K : ℝ) + 1))) = F y / 2 := by
    field_simp
  rw [Real.dist_eq] at hd
  have := neg_abs_le (F z - F y)
  linarith

/-- **Lattice trace bound.** Let `F ≥ 0` be `K`-Lipschitz, integrable and bounded by `B`, on a
space whose balls of radius `r` have measure at least `(2r)^D`. Let the samples `g(x)`, `x ∈ S`,
satisfy the multiplicity bound `#{x ∈ S | dist(g(x), y) < ρ} ≤ (2ρL + 1)^q`. Then for
`L ≥ L₀ > 0` and `P ≥ D + 1`,
`L^{-q} ∑_{x ∈ S} F(g(x))^P ≤ 2(K+1)^D (2ρ₀ + 1/L₀)^q ∫F B^{P-D-1}` with
`ρ₀ = B/(2(K+1)) + 1`. -/
theorem lattice_trace_bound_of_le [MeasurableSpace E] [BorelSpace E] (μ : Measure E) {D : ℕ}
    (hball : ∀ (y : E) (r : ℝ), 0 < r → ENNReal.ofReal ((2 * r) ^ D) ≤ μ (Metric.ball y r))
    {F : E → ℝ} (hF0 : ∀ y, 0 ≤ F y) {K : ℝ≥0} (hK : LipschitzWith K F) (hint : Integrable F μ)
    {B : ℝ} (hB : ∀ y, F y ≤ B) {α : Type*} (S : Finset α) (g : α → E) {L₀ L : ℝ}
    (hL₀ : 0 < L₀) (hL : L₀ ≤ L) {q : ℕ}
    (hmult : ∀ (y : E) (ρ : ℝ), 0 < ρ →
      (((S.filter fun x ↦ dist (g x) y < ρ).card : ℕ) : ℝ) ≤ (2 * ρ * L + 1) ^ q)
    {P : ℕ} (hP : D + 1 ≤ P) :
    (L ^ q)⁻¹ * ∑ x ∈ S, F (g x) ^ P ≤
      2 * ((K : ℝ) + 1) ^ D * (2 * (B / (2 * ((K : ℝ) + 1)) + 1) + 1 / L₀) ^ q *
        (∫ y, F y ∂μ) * B ^ (P - (D + 1)) := by
  classical
  have hL0 : 0 < L := hL₀.trans_le hL
  set K' : ℝ := (K : ℝ) + 1 with hK'
  have hK'0 : 0 < K' := by positivity
  have hB0 : 0 ≤ B := (hF0 0).trans (hB 0)
  set ρ : ℝ := B / (2 * K') + 1 with hρ
  have hρ0 : 0 < ρ := by positivity
  set N₀ : ℝ := (2 * ρ * L + 1) ^ q with hN₀
  have hN₀0 : 0 ≤ N₀ := by positivity
  set v : α → ℝ := fun x ↦ F (g x)
  set r : α → ℝ := fun x ↦ v x / (2 * K')
  have hmeasF : Measurable fun y ↦ ENNReal.ofReal (F y) :=
    ENNReal.measurable_ofReal.comp hK.continuous.measurable
  -- each ball carries a definite amount of the integral
  have hloc : ∀ x, ENNReal.ofReal (v x ^ (D + 1) / (2 * K' ^ D)) ≤
      ∫⁻ y in Metric.ball (g x) (r x), ENNReal.ofReal (F y) ∂μ := by
    intro x
    rcases (hF0 (g x)).eq_or_lt with h0 | hpos
    · have : v x = 0 := h0.symm
      simp [this]
    · have hr : 0 < r x := div_pos hpos (by positivity)
      calc ENNReal.ofReal (v x ^ (D + 1) / (2 * K' ^ D))
          = ENNReal.ofReal (v x / 2) * ENNReal.ofReal ((2 * r x) ^ D) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have h2r : 2 * r x = v x / K' := by
              simp only [r]
              field_simp
            rw [h2r, div_pow, pow_succ]
            field_simp
        _ ≤ ENNReal.ofReal (v x / 2) * μ (Metric.ball (g x) (r x)) := by
            gcongr
            exact hball _ _ hr
        _ = ∫⁻ _y in Metric.ball (g x) (r x), ENNReal.ofReal (v x / 2) ∂μ :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ y in Metric.ball (g x) (r x), ENNReal.ofReal (F y) ∂μ :=
            setLIntegral_mono hmeasF fun z hz ↦
              ENNReal.ofReal_le_ofReal (half_le_of_mem_ball hK hz)
  -- bounded overlap of the balls
  have hover : ∀ y, ∑ x ∈ S, (Metric.ball (g x) (r x)).indicator
      (fun y ↦ ENNReal.ofReal (F y)) y ≤ ENNReal.ofReal N₀ * ENNReal.ofReal (F y) := by
    intro y
    simp only [Set.indicator_apply]
    rw [← sum_filter]
    rw [sum_const, nsmul_eq_mul]
    gcongr
    have hsub : (S.filter fun x ↦ y ∈ Metric.ball (g x) (r x)) ⊆
        S.filter fun x ↦ dist (g x) y < ρ := by
      intro x hx
      rw [mem_filter] at hx ⊢
      refine ⟨hx.1, ?_⟩
      have h1 := hx.2
      rw [Metric.mem_ball, dist_comm] at h1
      have h2 : r x ≤ B / (2 * K') :=
        div_le_div_of_nonneg_right (hB _) (by positivity)
      linarith
    have hc := (Nat.cast_le (α := ℝ)).mpr (card_le_card hsub)
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (hc.trans (hmult y ρ hρ0))
  have hsumle : ∑ x ∈ S, ENNReal.ofReal (v x ^ (D + 1) / (2 * K' ^ D)) ≤
      ENNReal.ofReal N₀ * ENNReal.ofReal (∫ y, F y ∂μ) := by
    calc ∑ x ∈ S, ENNReal.ofReal (v x ^ (D + 1) / (2 * K' ^ D))
        ≤ ∑ x ∈ S, ∫⁻ y in Metric.ball (g x) (r x), ENNReal.ofReal (F y) ∂μ :=
          sum_le_sum fun x _ ↦ hloc x
      _ = ∫⁻ y, ∑ x ∈ S, (Metric.ball (g x) (r x)).indicator
            (fun y ↦ ENNReal.ofReal (F y)) y ∂μ := by
          rw [lintegral_finsetSum]
          · exact sum_congr rfl fun x _ ↦ (lintegral_indicator Metric.isOpen_ball.measurableSet
              _).symm
          · exact fun x _ ↦ hmeasF.indicator Metric.isOpen_ball.measurableSet
      _ ≤ ∫⁻ y, ENNReal.ofReal N₀ * ENNReal.ofReal (F y) ∂μ := lintegral_mono hover
      _ = ENNReal.ofReal N₀ * ∫⁻ y, ENNReal.ofReal (F y) ∂μ := lintegral_const_mul _ hmeasF
      _ = ENNReal.ofReal N₀ * ENNReal.ofReal (∫ y, F y ∂μ) := by
          rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hF0)]
  have hint0 : 0 ≤ ∫ y, F y ∂μ := integral_nonneg hF0
  have hreal : ∑ x ∈ S, v x ^ (D + 1) / (2 * K' ^ D) ≤ N₀ * ∫ y, F y ∂μ := by
    rw [← ENNReal.ofReal_mul hN₀0, ← ENNReal.ofReal_sum_of_nonneg
      (fun x _ ↦ by have := hF0 (g x); positivity)] at hsumle
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsumle
  -- powers
  have hpow : ∀ x, v x ^ P ≤ v x ^ (D + 1) * B ^ (P - (D + 1)) := by
    intro x
    rw [show P = (D + 1) + (P - (D + 1)) by omega, pow_add, Nat.add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hF0 _) (hB _) _)
      (by have := hF0 (g x); positivity)
  have hLq : 0 < L ^ q := by positivity
  have hN₀L : (L ^ q)⁻¹ * N₀ ≤ (2 * ρ + 1 / L₀) ^ q := by
    rw [hN₀, ← inv_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ q
    rw [mul_add, show L⁻¹ * (2 * ρ * L) = 2 * ρ by field_simp, mul_one]
    have : L⁻¹ ≤ 1 / L₀ := by
      rw [one_div]
      exact inv_anti₀ hL₀ hL
    linarith
  calc (L ^ q)⁻¹ * ∑ x ∈ S, F (g x) ^ P
      ≤ (L ^ q)⁻¹ * ∑ x ∈ S, v x ^ (D + 1) * B ^ (P - (D + 1)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun x _ ↦ hpow x) (by positivity)
    _ = (L ^ q)⁻¹ * (2 * K' ^ D) * (∑ x ∈ S, v x ^ (D + 1) / (2 * K' ^ D)) *
          B ^ (P - (D + 1)) := by
        rw [← sum_mul, ← sum_div]
        field_simp
    _ ≤ (L ^ q)⁻¹ * (2 * K' ^ D) * (N₀ * ∫ y, F y ∂μ) * B ^ (P - (D + 1)) := by
        gcongr
    _ = 2 * K' ^ D * ((L ^ q)⁻¹ * N₀) * (∫ y, F y ∂μ) * B ^ (P - (D + 1)) := by ring
    _ ≤ 2 * K' ^ D * (2 * ρ + 1 / L₀) ^ q * (∫ y, F y ∂μ) * B ^ (P - (D + 1)) := by
        gcongr

/-- **Lattice trace bound** for `L ≥ 1` (`lattice_trace_bound_of_le` with `L₀ = 1`):
`L^{-q} ∑_{x ∈ S} F(g(x))^P ≤ 2(K+1)^D (2ρ₀ + 1)^q ∫F B^{P-D-1}` with `ρ₀ = B/(2(K+1)) + 1`. -/
theorem lattice_trace_bound [MeasurableSpace E] [BorelSpace E] (μ : Measure E) {D : ℕ}
    (hball : ∀ (y : E) (r : ℝ), 0 < r → ENNReal.ofReal ((2 * r) ^ D) ≤ μ (Metric.ball y r))
    {F : E → ℝ} (hF0 : ∀ y, 0 ≤ F y) {K : ℝ≥0} (hK : LipschitzWith K F) (hint : Integrable F μ)
    {B : ℝ} (hB : ∀ y, F y ≤ B) {α : Type*} (S : Finset α) (g : α → E) {L : ℝ} (hL : 1 ≤ L)
    {q : ℕ}
    (hmult : ∀ (y : E) (ρ : ℝ), 0 < ρ →
      (((S.filter fun x ↦ dist (g x) y < ρ).card : ℕ) : ℝ) ≤ (2 * ρ * L + 1) ^ q)
    {P : ℕ} (hP : D + 1 ≤ P) :
    (L ^ q)⁻¹ * ∑ x ∈ S, F (g x) ^ P ≤
      2 * ((K : ℝ) + 1) ^ D * (2 * (B / (2 * ((K : ℝ) + 1)) + 1) + 1) ^ q *
        (∫ y, F y ∂μ) * B ^ (P - (D + 1)) := by
  simpa only [div_one] using
    lattice_trace_bound_of_le μ hball hF0 hK hint hB S g one_pos hL hmult hP

end Trace

/-! ### Balls in `(ℝ^d)^m` -/

theorem volume_ball_pi_pi {m d : ℕ} (y : Fin m → Fin d → ℝ) {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball y r) = ENNReal.ofReal ((2 * r) ^ (m * d)) := by
  rw [MeasureTheory.volume_pi_ball y hr]
  simp only [Real.volume_pi_ball _ hr, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  rw [← ENNReal.ofReal_pow (by positivity), ← pow_mul, mul_comm d m]

end WaveTurbulence
