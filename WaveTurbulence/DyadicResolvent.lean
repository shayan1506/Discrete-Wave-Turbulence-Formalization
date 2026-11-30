/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Dyadic decomposition of resolvent powers

This file contains the dyadic decomposition in the proof of Lemma 3.12 (local resolvent bounds)
of the paper: the shells `2^{m-1}ρ < |ω_𝔫 + εξ| ≤ 2^m ρ`, `ρ = aε`, of the display (3.23).

* `norm_resolvent_sq`: `‖ν - i t‖² = ν² + t²`, hence `ν ≤ ‖ν - i t‖` and `|t| ≤ ‖ν - i t‖`.
* `sum_inv_norm_resolvent_pow_le`: if `#{z ∈ S | |φ(z)| ≤ 2^k νε} ≤ 2^k B` for every `k ≥ 0`,
  then `∑_{z ∈ S} ‖ν - i φ(z)/ε‖^{-P} ≤ 2^{P+1} B / ν^P` for `P ≥ 2`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open Finset

theorem norm_resolvent_sq (ν t : ℝ) :
    ‖(ν : ℂ) - Complex.I * (t : ℂ)‖ ^ 2 = ν ^ 2 + t ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

theorem le_norm_resolvent (ν t : ℝ) : ν ≤ ‖(ν : ℂ) - Complex.I * (t : ℂ)‖ := by
  have h := norm_resolvent_sq ν t
  nlinarith [norm_nonneg ((ν : ℂ) - Complex.I * (t : ℂ)), sq_nonneg t]

theorem abs_le_norm_resolvent (ν t : ℝ) : |t| ≤ ‖(ν : ℂ) - Complex.I * (t : ℂ)‖ := by
  have h := norm_resolvent_sq ν t
  rw [← Real.sqrt_sq (norm_nonneg _), h, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ν])

theorem norm_resolvent_pos {ν : ℝ} (hν : 0 < ν) (t : ℝ) :
    0 < ‖(ν : ℂ) - Complex.I * (t : ℂ)‖ :=
  hν.trans_le (le_norm_resolvent ν t)

/-- **Dyadic shells.** If the sublevel sets of `|φ|` at the dyadic levels `2^k νε` have at most
`2^k B` points, then `∑_{z ∈ S} ‖ν - i φ(z)/ε‖^{-P} ≤ 2^{P+1} B / ν^P` for `P ≥ 2`. -/
theorem sum_inv_norm_resolvent_pow_le {α : Type*} (S : Finset α) (φ : α → ℝ) {ν ε : ℝ}
    (hν : 0 < ν) (hε : 0 < ε) {P : ℕ} (hP : 2 ≤ P) {B : ℝ}
    (hcount : ∀ k : ℕ, ((S.filter fun z ↦ |φ z| ≤ 2 ^ k * (ν * ε)).card : ℝ) ≤ 2 ^ k * B) :
    ∑ z ∈ S, (‖(ν : ℂ) - Complex.I * ((φ z / ε : ℝ) : ℂ)‖ ^ P)⁻¹ ≤ 2 ^ (P + 1) * B / ν ^ P := by
  classical
  have hρ : 0 < ν * ε := mul_pos hν hε
  have hB : 0 ≤ B := by
    have := hcount 0
    simp only [pow_zero, one_mul] at this
    exact (Nat.cast_nonneg _).trans this
  -- a common dyadic level for all points
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ z ∈ S, |φ z| ≤ 2 ^ K * (ν * ε) := by
    obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt ((∑ z ∈ S, |φ z|) / (ν * ε)) one_lt_two
    refine ⟨K, fun z hz ↦ ?_⟩
    have h1 : |φ z| ≤ ∑ z ∈ S, |φ z| := single_le_sum (fun z _ ↦ abs_nonneg (φ z)) hz
    rw [div_lt_iff₀ hρ] at hK
    linarith
  set c : ℕ → ℝ := fun k ↦ 2 ^ P / (2 ^ k) ^ P / ν ^ P
  have hc0 : ∀ k, 0 ≤ c k := fun k ↦ by positivity
  -- pointwise bound by the dyadic terms
  have hpt : ∀ z ∈ S, (‖(ν : ℂ) - Complex.I * ((φ z / ε : ℝ) : ℂ)‖ ^ P)⁻¹ ≤
      ∑ k ∈ range (K + 1), if |φ z| ≤ 2 ^ k * (ν * ε) then c k else 0 := by
    intro z hz
    have hex : ∃ k, |φ z| ≤ 2 ^ k * (ν * ε) := ⟨K, hK z hz⟩
    set k₀ := Nat.find hex
    have hk₀ : |φ z| ≤ 2 ^ k₀ * (ν * ε) := Nat.find_spec hex
    have hk₀K : k₀ ≤ K := Nat.find_min' hex (hK z hz)
    have hterm : (‖(ν : ℂ) - Complex.I * ((φ z / ε : ℝ) : ℂ)‖ ^ P)⁻¹ ≤ c k₀ := by
      have hpos := norm_resolvent_pos hν (φ z / ε)
      rcases Nat.eq_zero_or_eq_succ_pred k₀ with h0 | hsucc
      · rw [h0]
        simp only [c, pow_zero, one_pow, div_one]
        rw [inv_le_iff_one_le_mul₀ (by positivity)]
        have h1 : ν ^ P ≤ ‖(ν : ℂ) - Complex.I * ((φ z / ε : ℝ) : ℂ)‖ ^ P :=
          pow_le_pow_left₀ hν.le (le_norm_resolvent ν _) P
        have h2 : (1 : ℝ) ≤ 2 ^ P := one_le_pow₀ (by norm_num)
        calc (1 : ℝ) ≤ 2 ^ P := h2
          _ = 2 ^ P / ν ^ P * ν ^ P := by field_simp
          _ ≤ 2 ^ P / ν ^ P * ‖(ν : ℂ) - Complex.I * ((φ z / ε : ℝ) : ℂ)‖ ^ P :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = _ := by ring
      · have hlt : ¬|φ z| ≤ 2 ^ (k₀ - 1) * (ν * ε) := Nat.find_min hex (by omega)
        push Not at hlt
        have hbig : 2 ^ (k₀ - 1) * ν ≤ ‖(ν : ℂ) - Complex.I * ((φ z / ε : ℝ) : ℂ)‖ := by
          refine le_trans ?_ (abs_le_norm_resolvent ν _)
          rw [abs_div, abs_of_pos hε, le_div_iff₀ hε]
          linarith
        have hbig' : (2 ^ (k₀ - 1) * ν) ^ P ≤
            ‖(ν : ℂ) - Complex.I * ((φ z / ε : ℝ) : ℂ)‖ ^ P :=
          pow_le_pow_left₀ (by positivity) hbig P
        calc (‖(ν : ℂ) - Complex.I * ((φ z / ε : ℝ) : ℂ)‖ ^ P)⁻¹
            ≤ ((2 ^ (k₀ - 1) * ν) ^ P)⁻¹ := inv_anti₀ (by positivity) hbig'
          _ = c k₀ := by
              simp only [c]
              rw [hsucc, Nat.succ_sub_one, pow_succ, mul_pow, mul_pow]
              field_simp
    calc (‖(ν : ℂ) - Complex.I * ((φ z / ε : ℝ) : ℂ)‖ ^ P)⁻¹ ≤ c k₀ := hterm
      _ = if |φ z| ≤ 2 ^ k₀ * (ν * ε) then c k₀ else 0 := by simp [hk₀]
      _ ≤ ∑ k ∈ range (K + 1), if |φ z| ≤ 2 ^ k * (ν * ε) then c k else 0 :=
          single_le_sum (f := fun k ↦ if |φ z| ≤ 2 ^ k * (ν * ε) then c k else 0)
            (fun k _ ↦ by split_ifs <;> simp [hc0]) (mem_range.mpr (by omega))
  calc ∑ z ∈ S, (‖(ν : ℂ) - Complex.I * ((φ z / ε : ℝ) : ℂ)‖ ^ P)⁻¹
      ≤ ∑ z ∈ S, ∑ k ∈ range (K + 1), if |φ z| ≤ 2 ^ k * (ν * ε) then c k else 0 :=
        sum_le_sum hpt
    _ = ∑ k ∈ range (K + 1), c k * ((S.filter fun z ↦ |φ z| ≤ 2 ^ k * (ν * ε)).card : ℝ) := by
        rw [sum_comm]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ k ∈ range (K + 1), c k * (2 ^ k * B) :=
        sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hcount k) (hc0 k)
    _ = 2 ^ P * B / ν ^ P * ∑ k ∈ range (K + 1), (1 / 2 : ℝ) ^ (k * (P - 1)) := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ ↦ ?_
        have h1 : (1 / 2 : ℝ) ^ (k * (P - 1)) = (((2 : ℝ) ^ k) ^ (P - 1))⁻¹ := by
          rw [one_div, inv_pow, pow_mul]
        have h2 : ((2 : ℝ) ^ k) ^ P = ((2 : ℝ) ^ k) ^ (P - 1) * 2 ^ k := by
          rw [← pow_succ]
          congr 1
          omega
        rw [h1]
        simp only [c]
        rw [h2]
        field_simp
    _ ≤ 2 ^ P * B / ν ^ P * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ∑ k ∈ range (K + 1), (1 / 2 : ℝ) ^ (k * (P - 1))
            ≤ ∑ k ∈ range (K + 1), (1 / 2 : ℝ) ^ k :=
              sum_le_sum fun k _ ↦ pow_le_pow_of_le_one (by norm_num) (by norm_num)
                (Nat.le_mul_of_pos_right k (by omega))
          _ ≤ 2 := sum_geometric_two_le _
    _ = 2 ^ (P + 1) * B / ν ^ P := by ring

end WaveTurbulence
