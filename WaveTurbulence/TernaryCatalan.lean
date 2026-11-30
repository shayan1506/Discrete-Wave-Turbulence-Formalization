/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.Tactic

/-!
# Ternary Catalan numbers

The Catalan coefficients of eq. (4.4): `c_0 = 1`,
`c_{n+1} = ∑_{n_1+n_2+n_3=n} c_{n_1} c_{n_2} c_{n_3}`, and `c_n ≤ 8^n`. Here `c_n ≤ 8^n` follows
from the partial sums `S_n = ∑_{k ≤ n} c_k 8^{-k}`, which satisfy `S_n ≤ 1 + S_{n-1}³/8 ≤ 2`; the
closed formula is proved in `TernaryCatalanClosed`.

* `ternCatalan`, `ternCatalan_succ`;
* `ternCatalan_le`: `c_n ≤ 8^n`.
-/

@[expose] public section

open Finset

namespace WaveTurbulence

/-- The ternary Catalan numbers, `c_0 = 1`, `c_{n+1} = ∑_{n_1+n_2+n_3=n} c_{n_1}c_{n_2}c_{n_3}`. -/
def ternCatalan : ℕ → ℕ
  | 0 => 1
  | n + 1 => ∑ p ∈ (Finset.Nat.antidiagonalTuple 3 n).attach,
      ternCatalan (p.1 0) * ternCatalan (p.1 1) * ternCatalan (p.1 2)
decreasing_by
  all_goals
    have h := (Finset.Nat.mem_antidiagonalTuple.mp p.2)
    simp only [Fin.sum_univ_three] at h
    omega

theorem ternCatalan_zero : ternCatalan 0 = 1 := by rw [ternCatalan]

theorem ternCatalan_succ (n : ℕ) :
    ternCatalan (n + 1) = ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n,
      ternCatalan (p 0) * ternCatalan (p 1) * ternCatalan (p 2) := by
  rw [ternCatalan]
  exact Finset.sum_attach (Finset.Nat.antidiagonalTuple 3 n)
    (fun p ↦ ternCatalan (p 0) * ternCatalan (p 1) * ternCatalan (p 2))

/-- A sum over the antidiagonals `n_1 + n_2 + n_3 = k ≤ n` is at most the cube of the sum over
`k ≤ n`. -/
theorem sum_antidiagonalTuple_le_cube (x : ℕ → ℝ) (hx : ∀ k, 0 ≤ x k) (n : ℕ) :
    ∑ k ∈ range (n + 1), ∑ p ∈ Finset.Nat.antidiagonalTuple 3 k, x (p 0) * x (p 1) * x (p 2) ≤
      (∑ k ∈ range (n + 1), x k) ^ 3 := by
  have hcube : (∑ k ∈ range (n + 1), x k) ^ 3 =
      ∑ p ∈ Fintype.piFinset fun _ : Fin 3 ↦ range (n + 1), x (p 0) * x (p 1) * x (p 2) := by
    rw [Finset.sum_pow']
    exact sum_congr rfl fun p _ ↦ Fin.prod_univ_three _
  rw [hcube, ← Finset.sum_biUnion]
  · refine sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ ↦
      mul_nonneg (mul_nonneg (hx _) (hx _)) (hx _)
    intro p hp
    simp only [mem_biUnion, mem_range, Finset.Nat.mem_antidiagonalTuple] at hp
    obtain ⟨k, hk, hpk⟩ := hp
    simp only [Fintype.mem_piFinset, mem_range]
    intro i
    have : p i ≤ ∑ j, p j := Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) (mem_univ i)
    omega
  · intro k _ k' _ hkk'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p h1 h2
    rw [Finset.Nat.mem_antidiagonalTuple] at h1 h2
    exact hkk' (h1.symm.trans h2)

/-- `S_n = ∑_{k ≤ n} c_k 8^{-k} ≤ 2`. -/
theorem sum_ternCatalan_div_le (n : ℕ) :
    ∑ k ∈ range (n + 1), (ternCatalan k : ℝ) / 8 ^ k ≤ 2 := by
  induction n with
  | zero => simp [ternCatalan_zero]
  | succ n ih =>
    obtain ⟨S, hS⟩ : ∃ S, S = ∑ k ∈ range (n + 1), (ternCatalan k : ℝ) / 8 ^ k := ⟨_, rfl⟩
    rw [← hS] at ih
    have hS0 : 0 ≤ S := hS ▸ sum_nonneg fun k _ ↦ by positivity
    have hcube := sum_antidiagonalTuple_le_cube (fun k ↦ (ternCatalan k : ℝ) / 8 ^ k)
      (fun k ↦ by positivity) n
    rw [← hS] at hcube
    have heq : ∑ k ∈ range (n + 1), (ternCatalan (k + 1) : ℝ) / 8 ^ (k + 1) =
        1 / 8 * ∑ k ∈ range (n + 1), ∑ p ∈ Finset.Nat.antidiagonalTuple 3 k,
          (ternCatalan (p 0) : ℝ) / 8 ^ (p 0) * ((ternCatalan (p 1) : ℝ) / 8 ^ (p 1)) *
            ((ternCatalan (p 2) : ℝ) / 8 ^ (p 2)) := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [ternCatalan_succ]
      push_cast
      rw [sum_div, mul_sum]
      refine sum_congr rfl fun p hp ↦ ?_
      have hk : p 0 + p 1 + p 2 = k := by
        have := Finset.Nat.mem_antidiagonalTuple.mp hp
        simpa [Fin.sum_univ_three] using this
      rw [← hk, pow_succ, pow_add, pow_add]
      field_simp
    have hS3 : S ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ hS0 ih 3
    rw [sum_range_succ', heq, pow_zero, div_one, ternCatalan_zero, Nat.cast_one]
    nlinarith

/-- **`c_n ≤ 8^n`.** -/
theorem ternCatalan_le (n : ℕ) : (ternCatalan n : ℝ) ≤ 8 ^ n := by
  rcases n with _ | n
  · simp [ternCatalan_zero]
  · have h1 := sum_ternCatalan_div_le (n + 1)
    have h2 : (1 : ℝ) ≤ ∑ k ∈ range (n + 1), (ternCatalan k : ℝ) / 8 ^ k := by
      have := Finset.single_le_sum (f := fun k ↦ (ternCatalan k : ℝ) / 8 ^ k)
        (fun k _ ↦ by positivity) (mem_range.mpr (Nat.succ_pos n))
      simpa [ternCatalan_zero] using this
    rw [sum_range_succ] at h1
    have h3 : (ternCatalan (n + 1) : ℝ) / 8 ^ (n + 1) ≤ 1 := by linarith
    rwa [div_le_one (by positivity)] at h3

end WaveTurbulence
