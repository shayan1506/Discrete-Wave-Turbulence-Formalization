/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic

/-!
# The two-point inequality for even exponents

A step in the proof of Gaussian hypercontractivity (Lemma A.2 of the paper), which passes from the
discrete cube to the Gaussian measure by a central limit argument.

* `choose_two_mul_le`: `C(2p, 2i) ≤ C(p, i) (2p-1)^i`;
* `two_point`: for `ρ²(2p-1) ≤ 1` and real `a, b`,
  `((a + ρb)^{2p} + (a - ρb)^{2p}) / 2 ≤ (a² + b²)^p`.
-/

@[expose] public section

namespace WaveTurbulence

open Finset

theorem choose_two_mul_le (p i : ℕ) :
    (2 * p).choose (2 * i) ≤ p.choose i * (2 * p - 1) ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rcases lt_or_ge i p with hip | hip
    · -- `C(2p,2i+2)(2i+1)(2i+2) = C(2p,2i)(2p-2i)(2p-2i-1)`
      have h1 := Nat.choose_succ_right_eq (2 * p) (2 * i)
      have h2 := Nat.choose_succ_right_eq (2 * p) (2 * i + 1)
      have h3 := Nat.choose_succ_right_eq p i
      have e1 : 2 * (i + 1) = 2 * i + 1 + 1 := by ring
      rw [e1]
      -- work over `ℚ`-free natural arithmetic: multiply the goal by `(2i+1)(2i+2) > 0`
      have hpos : 0 < (2 * i + 1) * (2 * i + 1 + 1) := by positivity
      refine Nat.le_of_mul_le_mul_right ?_ hpos
      have hL : (2 * p).choose (2 * i + 1 + 1) * ((2 * i + 1) * (2 * i + 1 + 1)) =
          (2 * p).choose (2 * i) * ((2 * p - 2 * i) * (2 * p - (2 * i + 1))) := by
        calc (2 * p).choose (2 * i + 1 + 1) * ((2 * i + 1) * (2 * i + 1 + 1))
            = ((2 * p).choose (2 * i + 1 + 1) * (2 * i + 1 + 1)) * (2 * i + 1) := by ring
          _ = (2 * p).choose (2 * i + 1) * (2 * p - (2 * i + 1)) * (2 * i + 1) := by rw [h2]
          _ = ((2 * p).choose (2 * i + 1) * (2 * i + 1)) * (2 * p - (2 * i + 1)) := by ring
          _ = (2 * p).choose (2 * i) * (2 * p - 2 * i) * (2 * p - (2 * i + 1)) := by rw [h1]
          _ = _ := by ring
      have hR : p.choose (i + 1) * (2 * p - 1) ^ (i + 1) * ((2 * i + 1) * (2 * i + 1 + 1)) =
          p.choose i * (p - i) * (2 * (2 * i + 1) * (2 * p - 1) ^ (i + 1)) := by
        calc p.choose (i + 1) * (2 * p - 1) ^ (i + 1) * ((2 * i + 1) * (2 * i + 1 + 1))
            = (p.choose (i + 1) * (i + 1)) * (2 * (2 * i + 1) * (2 * p - 1) ^ (i + 1)) := by
              ring
          _ = _ := by rw [h3]
      rw [hL, hR]
      -- `2p - 2i = 2(p - i)` and `2p - (2i+1) ≤ (2i+1)(2p-1)`
      have hsub : 2 * p - 2 * i = 2 * (p - i) := by omega
      have hle : 2 * p - (2 * i + 1) ≤ (2 * i + 1) * (2 * p - 1) := by
        have : 1 ≤ 2 * i + 1 := by omega
        calc 2 * p - (2 * i + 1) ≤ 2 * p - 1 := by omega
          _ = 1 * (2 * p - 1) := (one_mul _).symm
          _ ≤ (2 * i + 1) * (2 * p - 1) := Nat.mul_le_mul_right _ this
      rw [hsub]
      calc (2 * p).choose (2 * i) * (2 * (p - i) * (2 * p - (2 * i + 1)))
          ≤ p.choose i * (2 * p - 1) ^ i * (2 * (p - i) * ((2 * i + 1) * (2 * p - 1))) :=
            Nat.mul_le_mul ih (Nat.mul_le_mul_left _ hle)
        _ = p.choose i * (p - i) * (2 * (2 * i + 1) * (2 * p - 1) ^ (i + 1)) := by ring
    · have h0 : p.choose (i + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have h0' : (2 * p).choose (2 * (i + 1)) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [h0, h0']
      simp

/-- Splitting a sum over `range (2p+1)` into even and odd indices. -/
theorem sum_range_two_mul_add_one {M : Type*} [AddCommMonoid M] (f : ℕ → M) (p : ℕ) :
    ∑ k ∈ range (2 * p + 1), f k =
      ∑ i ∈ range (p + 1), f (2 * i) + ∑ i ∈ range p, f (2 * i + 1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [show 2 * (p + 1) + 1 = 2 * p + 1 + 1 + 1 by ring, sum_range_succ f (2 * p + 1 + 1),
      sum_range_succ f (2 * p + 1), ih, sum_range_succ (fun i ↦ f (2 * i)) (p + 1),
      sum_range_succ (fun i ↦ f (2 * i + 1)) p]
    have e2 : f (2 * p + 1 + 1) = f (2 * (p + 1)) := by congr 1
    rw [e2]
    abel

/-- **The two-point inequality** for the exponent `2p`. -/
theorem two_point {p : ℕ} (hp : 1 ≤ p) {ρ : ℝ} (hρ : ρ ^ 2 * (2 * p - 1) ≤ 1) (a b : ℝ) :
    ((a + ρ * b) ^ (2 * p) + (a - ρ * b) ^ (2 * p)) / 2 ≤ (a ^ 2 + b ^ 2) ^ p := by
  have hp1 : (1 : ℝ) ≤ 2 * p - 1 := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  -- binomial expansions
  have hL : (a + ρ * b) ^ (2 * p) + (a - ρ * b) ^ (2 * p) =
      ∑ i ∈ range (p + 1), 2 * ((ρ ^ 2) ^ i * (2 * p).choose (2 * i)) *
        ((b ^ 2) ^ i * (a ^ 2) ^ (p - i)) := by
    rw [add_comm a, sub_eq_neg_add, add_pow, add_pow, ← sum_add_distrib,
      sum_range_two_mul_add_one]
    have hodd : ∑ i ∈ range p, ((ρ * b) ^ (2 * i + 1) * a ^ (2 * p - (2 * i + 1)) *
        ((2 * p).choose (2 * i + 1) : ℝ) + (-(ρ * b)) ^ (2 * i + 1) *
          a ^ (2 * p - (2 * i + 1)) * ((2 * p).choose (2 * i + 1) : ℝ)) = 0 :=
      sum_eq_zero fun i _ ↦ by rw [Odd.neg_pow ⟨i, rfl⟩]; ring
    rw [hodd, add_zero]
    refine sum_congr rfl fun i hi ↦ ?_
    have hi' : i ≤ p := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [show 2 * p - 2 * i = 2 * (p - i) by omega, Even.neg_pow ⟨i, by ring⟩]
    simp only [pow_mul, mul_pow]
    ring
  have hR : (a ^ 2 + b ^ 2) ^ p =
      ∑ i ∈ range (p + 1), (p.choose i : ℝ) * ((b ^ 2) ^ i * (a ^ 2) ^ (p - i)) := by
    rw [add_comm, add_pow]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [hL, hR, sum_div]
  refine sum_le_sum fun i _ ↦ ?_
  have hc : (ρ ^ 2) ^ i * ((2 * p).choose (2 * i) : ℝ) ≤ p.choose i := by
    have h1 : ((2 * p).choose (2 * i) : ℝ) ≤ p.choose i * (2 * p - 1) ^ i := by
      have := choose_two_mul_le p i
      have h2 : ((2 * p - 1 : ℕ) : ℝ) = 2 * p - 1 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      calc ((2 * p).choose (2 * i) : ℝ) ≤ ((p.choose i * (2 * p - 1) ^ i : ℕ) : ℝ) := by
            exact_mod_cast this
        _ = _ := by push_cast [h2]; ring
    calc (ρ ^ 2) ^ i * ((2 * p).choose (2 * i) : ℝ)
        ≤ (ρ ^ 2) ^ i * (p.choose i * (2 * p - 1) ^ i) := by gcongr
      _ = p.choose i * (ρ ^ 2 * (2 * p - 1)) ^ i := by rw [mul_pow]; ring
      _ ≤ p.choose i * 1 ^ i := by gcongr
      _ = p.choose i := by ring
  have hx : 0 ≤ (b ^ 2) ^ i * (a ^ 2) ^ (p - i) := by positivity
  calc 2 * ((ρ ^ 2) ^ i * ((2 * p).choose (2 * i) : ℝ)) * ((b ^ 2) ^ i * (a ^ 2) ^ (p - i)) / 2
      = (ρ ^ 2) ^ i * ((2 * p).choose (2 * i) : ℝ) * ((b ^ 2) ^ i * (a ^ 2) ^ (p - i)) := by ring
    _ ≤ (p.choose i : ℝ) * ((b ^ 2) ^ i * (a ^ 2) ^ (p - i)) :=
        mul_le_mul_of_nonneg_right hc hx

end WaveTurbulence
