/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.TernaryCatalan
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The closed formula for the ternary Catalan numbers (eq. (4.4))

Eq. (4.4) states `c_0 = 1` and, for `n ≥ 1`,
`c_n = ∑_{n_1+n_2+n_3=n-1} c_{n_1} c_{n_2} c_{n_3} = (1/(2n+1)) binom(3n, n) ≤ 8^n`.

Route (no Lagrange inversion): with `C = ∑ c_n zⁿ` the generating function identity
`C = 1 + z C³` gives `C^{k+1} = C^k + z C^{k+3}`, a convolution-free recursion for the
coefficients `F(k,n) = [zⁿ] C^k`; by a double induction `(3n+k) F(k,n) = k binom(3n+k, n)`
(the Fuss–Catalan numbers), and `k = 1` gives `(2n+1) c_n = binom(3n, n)`.
-/

@[expose] public section

open Finset PowerSeries

namespace WaveTurbulence

/-- `∑_{n_1+n_2+n_3=n} f(n_1) f(n_2) f(n_3)` as the iterated binary convolution. -/
theorem sum_antidiagonalTuple_three_eq {R : Type*} [CommSemiring R] (f : ℕ → R) (n : ℕ) :
    ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n, f (p 0) * f (p 1) * f (p 2) =
      ∑ x ∈ antidiagonal n, f x.1 * ∑ y ∈ antidiagonal x.2, f y.1 * f y.2 := by
  simp_rw [mul_sum]
  rw [← Finset.sum_sigma (antidiagonal n) (fun x ↦ antidiagonal x.2)
    (fun z ↦ f z.1.1 * (f z.2.1 * f z.2.2))]
  refine Finset.sum_nbij' (fun p ↦ ⟨(p 0, p 1 + p 2), (p 1, p 2)⟩)
    (fun z ↦ ![z.1.1, z.2.1, z.2.2]) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have h := Finset.Nat.mem_antidiagonalTuple.mp hp
    simp only [Fin.sum_univ_three] at h
    simp only [Finset.mem_sigma, mem_antidiagonal]
    refine ⟨by omega, ?_⟩
    trivial
  · rintro ⟨⟨a, m⟩, ⟨b, c⟩⟩ hz
    simp only [Finset.mem_sigma, mem_antidiagonal] at hz
    simp [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three]
    omega
  · intro p _
    funext i
    fin_cases i <;> rfl
  · rintro ⟨⟨a, m⟩, ⟨b, c⟩⟩ hz
    simp only [Finset.mem_sigma, mem_antidiagonal] at hz
    obtain ⟨-, rfl⟩ := hz
    rfl
  · intro p _
    ring

/-- The generating function `C(z) = ∑ c_n zⁿ` of the ternary Catalan numbers (over `ℚ`). -/
noncomputable def ternCatalanGF : PowerSeries ℚ := PowerSeries.mk fun n ↦ (ternCatalan n : ℚ)

/-- **The generating function identity** `C(z) = 1 + z C(z)³`. -/
theorem ternCatalanGF_eq : ternCatalanGF = 1 + X * ternCatalanGF ^ 3 := by
  ext n
  rcases n with _ | n
  · simp [ternCatalanGF, ternCatalan_zero]
  · rw [map_add, coeff_succ_X_mul, coeff_one]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, zero_add]
    rw [ternCatalanGF, coeff_mk, ternCatalan_succ, Nat.cast_sum,
      show (PowerSeries.mk fun n ↦ (ternCatalan n : ℚ)) ^ 3 =
        PowerSeries.mk (fun n ↦ (ternCatalan n : ℚ)) *
          (PowerSeries.mk (fun n ↦ (ternCatalan n : ℚ)) *
            PowerSeries.mk (fun n ↦ (ternCatalan n : ℚ))) by ring,
      coeff_mul]
    push_cast
    rw [sum_antidiagonalTuple_three_eq (fun k ↦ (ternCatalan k : ℚ)) n]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [coeff_mk, coeff_mul]
    simp only [coeff_mk]

/-- `C^{k+1} = C^k + z C^{k+3}`. -/
theorem ternCatalanGF_pow_succ (k : ℕ) :
    ternCatalanGF ^ (k + 1) = ternCatalanGF ^ k + X * ternCatalanGF ^ (k + 3) := by
  calc ternCatalanGF ^ (k + 1) = ternCatalanGF ^ k * ternCatalanGF := pow_succ _ _
    _ = ternCatalanGF ^ k * (1 + X * ternCatalanGF ^ 3) := by rw [← ternCatalanGF_eq]
    _ = ternCatalanGF ^ k + X * ternCatalanGF ^ (k + 3) := by ring

/-- **The Fuss–Catalan coefficients**: `(3n+k) [zⁿ] C(z)^k = k binom(3n+k, n)`. -/
theorem ternCatalanGF_coeff_pow (n : ℕ) : ∀ k : ℕ,
    ((3 * n + k : ℕ) : ℚ) * coeff n (ternCatalanGF ^ k) = k * ((3 * n + k).choose n : ℚ) := by
  induction n with
  | zero =>
    intro k
    rw [coeff_zero_eq_constantCoeff_apply, map_pow]
    simp [ternCatalanGF, ternCatalan_zero]
  | succ n ih =>
    intro k
    induction k with
    | zero => simp [coeff_one]
    | succ k ihk =>
      set N := 3 * n + k + 3 with hN
      have h1 : (N : ℚ) * coeff (n + 1) (ternCatalanGF ^ k) = k * (N.choose (n + 1) : ℚ) := by
        have := ihk
        rwa [show 3 * (n + 1) + k = N by omega] at this
      have h2 : (N : ℚ) * coeff n (ternCatalanGF ^ (k + 3)) =
          ((k + 3 : ℕ) : ℚ) * (N.choose n : ℚ) := by
        have := ih (k + 3)
        rwa [show 3 * n + (k + 3) = N by omega] at this
      have h3 : (N.choose (n + 1) : ℚ) * ((n + 1 : ℕ) : ℚ) =
          (N.choose n : ℚ) * ((2 * n + k + 3 : ℕ) : ℚ) := by
        have := Nat.choose_succ_right_eq N n
        rw [show N - n = 2 * n + k + 3 by omega] at this
        exact_mod_cast this
      have h4 : ((N + 1).choose (n + 1) : ℚ) * ((n + 1 : ℕ) : ℚ) =
          ((N + 1 : ℕ) : ℚ) * (N.choose n : ℚ) := by
        have := Nat.add_one_mul_choose_eq N n
        exact_mod_cast this.symm
      rw [ternCatalanGF_pow_succ, map_add, coeff_succ_X_mul,
        show 3 * (n + 1) + (k + 1) = N + 1 by omega]
      have hN0 : (N : ℚ) ≠ 0 := by
        rw [hN]
        positivity
      have hn0 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have key : (N : ℚ) * ((n + 1 : ℕ) : ℚ) *
          (((N + 1 : ℕ) : ℚ) * (coeff (n + 1) (ternCatalanGF ^ k) +
            coeff n (ternCatalanGF ^ (k + 3)))) =
          (N : ℚ) * ((n + 1 : ℕ) : ℚ) *
            (((k + 1 : ℕ) : ℚ) * ((N + 1).choose (n + 1) : ℚ)) := by
        rw [hN] at h1 h2 h3 h4 ⊢
        push_cast at h1 h2 h3 h4 ⊢
        linear_combination ((n : ℚ) + 1) * ((3 * n + k + 3 : ℚ) + 1) * h1 +
          ((n : ℚ) + 1) * ((3 * n + k + 3 : ℚ) + 1) * h2 +
          ((3 * n + k + 3 : ℚ) + 1) * (k : ℚ) * h3 -
          ((k : ℚ) + 1) * (3 * n + k + 3 : ℚ) * h4
      exact mul_left_cancel₀ (mul_ne_zero hN0 hn0) key

/-- `[zⁿ] C(z) = c_n`. -/
theorem coeff_ternCatalanGF (n : ℕ) : coeff n ternCatalanGF = (ternCatalan n : ℚ) := by
  rw [ternCatalanGF, coeff_mk]

/-- **The closed formula** in multiplied-out form: `(2n+1) c_n = binom(3n, n)`, every `n ≥ 0`. -/
theorem two_mul_add_one_mul_ternCatalan (n : ℕ) :
    (2 * n + 1) * ternCatalan n = (3 * n).choose n := by
  have h := ternCatalanGF_coeff_pow n 1
  rw [pow_one, coeff_ternCatalanGF, Nat.cast_one, one_mul] at h
  have hc : ((3 * n).choose n : ℚ) * ((3 * n + 1 : ℕ) : ℚ) =
      ((3 * n + 1).choose n : ℚ) * ((2 * n + 1 : ℕ) : ℚ) := by
    have := Nat.choose_mul_succ_eq (3 * n) n
    rw [show 3 * n + 1 - n = 2 * n + 1 by omega] at this
    exact_mod_cast this
  have h3 : ((3 * n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have key : ((3 * n + 1 : ℕ) : ℚ) * (((2 * n + 1 : ℕ) : ℚ) * (ternCatalan n : ℚ)) =
      ((3 * n + 1 : ℕ) : ℚ) * ((3 * n).choose n : ℚ) := by
    linear_combination ((2 * n + 1 : ℕ) : ℚ) * h - hc
  have := mul_left_cancel₀ h3 key
  exact_mod_cast this

/-- **The closed formula of eq. (4.4)** as written: `c_n = (1/(2n+1)) binom(3n, n)`. Stated for
every `n ≥ 0` (eq. (4.4) has `n ≥ 1`; at `n = 0` both sides are `1`). -/
theorem ternCatalan_eq_choose (n : ℕ) :
    (ternCatalan n : ℝ) = 1 / (2 * n + 1) * ((3 * n).choose n : ℝ) := by
  have h := two_mul_add_one_mul_ternCatalan n
  have h' : ((2 * n + 1 : ℕ) : ℝ) * (ternCatalan n : ℝ) = ((3 * n).choose n : ℝ) := by
    exact_mod_cast h
  have h0 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  push_cast at h'
  rw [← h']
  field_simp

/-- **Eq. (4.4)**, the whole display:
`c_0 = 1` and, for every `n ≥ 1`,
`c_n = ∑_{n_1+n_2+n_3=n-1} c_{n_1} c_{n_2} c_{n_3} = (1/(2n+1)) binom(3n, n) ≤ 8^n`. -/
theorem ternary_catalan_recursion :
    ternCatalan 0 = 1 ∧
      ∀ n : ℕ, 1 ≤ n →
        (ternCatalan n : ℝ) = ∑ p ∈ Finset.Nat.antidiagonalTuple 3 (n - 1),
            (ternCatalan (p 0) : ℝ) * ternCatalan (p 1) * ternCatalan (p 2) ∧
          (ternCatalan n : ℝ) = 1 / (2 * n + 1) * ((3 * n).choose n : ℝ) ∧
          (ternCatalan n : ℝ) ≤ 8 ^ n := by
  refine ⟨ternCatalan_zero, fun n hn ↦ ⟨?_, ternCatalan_eq_choose n, ternCatalan_le n⟩⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, ternCatalan_succ]
  push_cast
  rfl

end WaveTurbulence

