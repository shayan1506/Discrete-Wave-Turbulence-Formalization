/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Polylogarithmic factors against powers of `ε`

The elementary asymptotics behind the steps "since `n ≤ |ln ε|³` ... for sufficiently small `ε`"
in Section 3.2 of the paper, for instance in the proof of Proposition 3.16 (summed couple
estimate).

* `exists_poly_log_mul_rpow_le`: for `A ∈ ℝ`, `q ∈ ℕ` and `c > 0` there is `ε₀ ∈ (0, 1]` with
  `A (|ln ε| + 1)^q ε^c ≤ 1` for all `0 < ε ≤ ε₀`.
* `add_one_le_of_le_log_cube`: `n ≤ |ln ε|³` implies `n + 1 ≤ (|ln ε| + 1)³`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open Filter Topology

theorem tendsto_add_one_pow_mul_exp_neg (q : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ (t + 1) ^ q * Real.exp (-(c * t))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ c * (t + 1)) atTop atTop :=
    (tendsto_atTop_add_const_right _ 1 tendsto_id).const_mul_atTop hc
  have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero q).comp h1
  have h3 := h2.const_mul (Real.exp c * (c ^ q)⁻¹)
  rw [mul_zero] at h3
  refine h3.congr fun t ↦ ?_
  simp only [Function.comp_apply]
  rw [mul_pow, show -(c * (t + 1)) = -(c * t) + -c by ring, Real.exp_add, Real.exp_neg c]
  have hcq : c ^ q ≠ 0 := pow_ne_zero _ hc.ne'
  have hec : Real.exp c ≠ 0 := (Real.exp_pos c).ne'
  field_simp

/-- **Polylogarithmic factors are beaten by powers.** -/
theorem exists_poly_log_mul_rpow_le (A : ℝ) (q : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ ε₀ > 0, ε₀ ≤ 1 ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → A * (|Real.log ε| + 1) ^ q * ε ^ c ≤ 1 := by
  have hlim := (tendsto_add_one_pow_mul_exp_neg q hc).const_mul A
  rw [mul_zero] at hlim
  obtain ⟨T, hT⟩ := (eventually_atTop.mp (hlim.eventually (gt_mem_nhds one_pos)))
  refine ⟨min 1 (Real.exp (-(max T 0))), by positivity, min_le_left _ _, fun ε hε hεle ↦ ?_⟩
  have hε1 : ε ≤ 1 := hεle.trans (min_le_left _ _)
  have hlog : Real.log ε ≤ 0 := Real.log_nonpos hε.le hε1
  set t := -Real.log ε with ht
  have htT : T ≤ t := by
    have h1 : ε ≤ Real.exp (-(max T 0)) := hεle.trans (min_le_right _ _)
    have h2 : Real.log ε ≤ -(max T 0) := by
      rw [← Real.log_exp (-(max T 0))]
      exact Real.log_le_log hε h1
    have := le_max_left T 0
    linarith
  have habs : |Real.log ε| = t := by rw [abs_of_nonpos hlog]
  have hpow : ε ^ c = Real.exp (-(c * t)) := by
    rw [Real.rpow_def_of_pos hε, ht]
    congr 1
    ring
  rw [habs, hpow, mul_assoc]
  exact (hT t htT).le

theorem add_one_le_of_le_log_cube {n : ℕ} {ε : ℝ} (hn : (n : ℝ) ≤ |Real.log ε| ^ 3) :
    (n : ℝ) + 1 ≤ (|Real.log ε| + 1) ^ 3 := by
  have h0 : 0 ≤ |Real.log ε| := abs_nonneg _
  nlinarith [pow_nonneg h0 2, pow_nonneg h0 3]

end WaveTurbulence
