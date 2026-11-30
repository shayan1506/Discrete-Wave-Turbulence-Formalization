/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.DysonModeSup

/-!
# Auxiliary bounds for the high-probability Sobolev estimate

Auxiliary bounds for the library's proof of the estimate (3.43) of Corollary 3.17 (Dyson Sobolev
bounds) of the paper: the frequency box contains the support of the Dyson coefficients (compare
Remark 2.8), on which the weight `⟨k⟩^{2s}` is bounded, and the final probability bound uses
Markov's inequality.

* `weight_le`: `⟨k⟩^{2s} ≤ (1 + d(R+1)²)^s (25^s)^n` on the box `|k_i| ≤ (4n+1)⌈RL⌉`;
* `hsNormSq_le_of_good`: on the event where the modes outside `B_R` vanish,
  `‖F_n^η(τ)‖²_{H^s} ≤ ∑_{k ∈ box_n} ⟨k⟩^{2s}_max |\widehat{F_n^η}(τ,k)|²`;
* `measure_le_of_lintegral`: Markov's inequality up to a null set.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open MeasureTheory ProbabilityTheory Finset Torus LabelledTree WienerAlgebra Hyper
open scoped ENNReal

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]

omit hL in
/-- The weight bound on the box. -/
theorem weight_le {R s : ℝ} (hR : 0 ≤ R) (hs : 0 ≤ s) (hL1 : 1 ≤ L) {n : ℕ} {k : Fin d → ℤ}
    (hk : k ∈ boxF ⌈R * L⌉ n) :
    (1 + sqNorm (freq L k)) ^ s ≤ (1 + d * (R + 1) ^ 2) ^ s * ((25 : ℝ) ^ s) ^ n := by
  have hL0 : 0 < L := by linarith
  have hc : (⌈R * L⌉ : ℝ) ≤ (R + 1) * L := by
    have := (Int.ceil_lt_add_one (R * L)).le
    nlinarith
  have h5 : (4 * (n : ℝ) + 1) ≤ 5 ^ n := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 4 by norm_num) n
    norm_num at this ⊢
    linarith
  have hcoord : ∀ i, (freq L k i) ^ 2 ≤ (R + 1) ^ 2 * 25 ^ n := by
    intro i
    have hki := Fintype.mem_piFinset.mp hk i
    rw [mem_Icc] at hki
    have habs : |(k i : ℝ)| ≤ (4 * n + 1) * ((R + 1) * L) := by
      have h1 : |k i| ≤ ((4 * n + 1 : ℕ) : ℤ) * ⌈R * L⌉ := abs_le.mpr hki
      have h3 : |(k i : ℝ)| ≤ ((4 * n + 1 : ℕ) : ℝ) * ⌈R * L⌉ := by
        rw [← Int.cast_abs]
        exact_mod_cast h1
      calc |(k i : ℝ)| ≤ ((4 * n + 1 : ℕ) : ℝ) * ⌈R * L⌉ := h3
        _ ≤ (4 * n + 1) * ((R + 1) * L) := by
            push_cast
            exact mul_le_mul_of_nonneg_left hc (by positivity)
    have hf : |freq L k i| ≤ (4 * n + 1) * (R + 1) := by
      unfold freq
      rw [abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
      linarith
    calc (freq L k i) ^ 2 = |freq L k i| ^ 2 := (sq_abs _).symm
      _ ≤ ((4 * n + 1) * (R + 1)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hf 2
      _ ≤ (5 ^ n * (R + 1)) ^ 2 := by gcongr
      _ = (R + 1) ^ 2 * 25 ^ n := by
          rw [mul_pow, ← pow_mul, show (5 : ℝ) ^ (n * 2) = 25 ^ n by
            rw [pow_mul']; norm_num]
          ring
  have hsq : sqNorm (freq L k) ≤ d * ((R + 1) ^ 2 * 25 ^ n) := by
    unfold sqNorm
    calc ∑ i, freq L k i ^ 2 ≤ ∑ _i : Fin d, (R + 1) ^ 2 * 25 ^ n := sum_le_sum fun i _ ↦ hcoord i
      _ = d * ((R + 1) ^ 2 * 25 ^ n) := by simp
  have h25 : (1 : ℝ) ≤ 25 ^ n := one_le_pow₀ (by norm_num)
  have hbase : 1 + sqNorm (freq L k) ≤ (1 + d * (R + 1) ^ 2) * 25 ^ n := by
    nlinarith [sq_nonneg (R + 1), (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hpos : 0 ≤ 1 + sqNorm (freq L k) := by
    unfold sqNorm
    positivity
  calc (1 + sqNorm (freq L k)) ^ s ≤ ((1 + d * (R + 1) ^ 2) * 25 ^ n) ^ s :=
        Real.rpow_le_rpow hpos hbase hs
    _ = (1 + d * (R + 1) ^ 2) ^ s * ((25 : ℝ) ^ s) ^ n := by
        have e : ((25 : ℝ) ^ n) ^ s = ((25 : ℝ) ^ s) ^ n := by
          rw [← Real.rpow_natCast (25 : ℝ) n, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast ((25 : ℝ) ^ s) n, ← Real.rpow_mul (by norm_num), mul_comm]
        rw [Real.mul_rpow (by positivity) (by positivity), e]

/-- **The Sobolev norm on the good event** is a finite sum over the box. -/
theorem hsNormSq_le_of_good (ε : ℝ) (Q : Fin 2 → Multiplier d) {R : ℝ} (hR : 0 < R)
    (fIni : Fin 2 → WienerAlgebra d L)
    (hzero : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode fIni η ι k = 0)
    {s : ℝ} (hs : 0 ≤ s) (hL1 : 1 ≤ L) (n : ℕ) (η : Fin 2) {τ : ℝ} (hτ : 0 ≤ τ) :
    hsNormSq s (dysonCoeff ε Q fIni n η τ) ≤
      ∑ k ∈ boxF ⌈R * L⌉ n, ENNReal.ofReal ((1 + d * (R + 1) ^ 2) ^ s * ((25 : ℝ) ^ s) ^ n) *
        ENNReal.ofReal (‖fourierHat (dysonCoeff ε Q fIni n η τ) k‖ ^ 2) := by
  have hzk : ∀ k ∉ boxF ⌈R * L⌉ n, fourierHat (dysonCoeff ε Q fIni n η τ) k = 0 := by
    intro k hk
    have := fourierHat_signedDysonCoeff_eq_zero ε Q fIni hzero n η 1 hτ hk
    rwa [signedDysonCoeff, signConjugate_one] at this
  unfold hsNormSq
  rw [tsum_eq_sum (s := boxF ⌈R * L⌉ n) fun k hk ↦ by rw [hzk k hk]; simp]
  refine sum_le_sum fun k hk ↦ ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (weight_le hR.le hs hL1 hk) (by positivity))

/-- **Markov's inequality** up to a null set. -/
theorem measure_le_of_lintegral {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Φ : Ω → ℝ≥0∞} (hΦ : AEMeasurable Φ P) {B E : ℝ} (hB : 0 < B)
    (hE : ∫⁻ ω, Φ ω ∂P ≤ ENNReal.ofReal E) {S N : Set Ω}
    (hS : S ⊆ {ω | ENNReal.ofReal B ≤ Φ ω} ∪ N) (hN : P N = 0) :
    P S ≤ ENNReal.ofReal (E / B) := by
  calc P S ≤ P ({ω | ENNReal.ofReal B ≤ Φ ω} ∪ N) := measure_mono hS
    _ ≤ P {ω | ENNReal.ofReal B ≤ Φ ω} + P N := measure_union_le _ _
    _ = P {ω | ENNReal.ofReal B ≤ Φ ω} := by rw [hN, add_zero]
    _ ≤ (∫⁻ ω, Φ ω ∂P) / ENNReal.ofReal B :=
        meas_ge_le_lintegral_div hΦ (by simpa using hB) ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal E / ENNReal.ofReal B := by gcongr
    _ = ENNReal.ofReal (E / B) := (ENNReal.ofReal_div_of_pos hB).symm

end WaveTurbulence
