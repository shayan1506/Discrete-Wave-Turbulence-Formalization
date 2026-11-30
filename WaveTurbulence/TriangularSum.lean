/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Finset
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Iterated sums with triangular dependence

The iterated summation in the proof of Lemma 3.13 (global resolvent bound) of the paper, which
uses that the indicator `𝟙^b_𝔫` depends only on `(x_μ)_{𝔫 <' μ}` and the factor `Ã_𝔫` only on
`(x_μ)_{𝔫 ≤' μ}`.

Let `x = (x₀, …, x_{m-1})` range over a product of finite sets, and let the `i`-th factor `Φ_i`
depend only on the coordinates `x_j` with `j ≥ i`. If `∑_{x_i} Φ_i ≤ B_i` with the later
coordinates fixed, then `∑_x ∏_i Φ_i(x) ≤ ∏_i B_i` (`sum_prod_le_of_triangular`). The sum over
`x₀` is performed first.
-/

@[expose] public section

namespace WaveTurbulence

open Finset Fintype

set_option linter.unusedDecidableInType false in
/-- **Triangular iterated sums**: `∑_x ∏_i Φ_i(x) ≤ ∏_i B_i` when `Φ_i ≥ 0` depends only on the
coordinates `x_j`, `j ≥ i`, and `∑_{z ∈ S_i} Φ_i(x[i ↦ z]) ≤ B_i` for every `x ∈ ∏ S`. -/
theorem sum_prod_le_of_triangular {α : Type*} [DecidableEq α] :
    ∀ (m : ℕ) (S : Fin m → Finset α) (Φ : Fin m → (Fin m → α) → ℝ) (B : Fin m → ℝ),
      (∀ i x, 0 ≤ Φ i x) → (∀ i, 0 ≤ B i) →
      (∀ i x y, (∀ j, i ≤ j → x j = y j) → Φ i x = Φ i y) →
      (∀ i, ∀ x ∈ piFinset S, ∑ z ∈ S i, Φ i (Function.update x i z) ≤ B i) →
      ∑ x ∈ piFinset S, ∏ i, Φ i x ≤ ∏ i, B i
  | 0, S, Φ, B, _, _, _, _ => by simp
  | m + 1, S, Φ, B, hΦ, hB0, hdep, hB => by
    have hsplit := filter_piFinset_eq_map_consEquiv S (fun _ ↦ True)
    simp only [Finset.filter_true] at hsplit
    rw [hsplit, sum_map, sum_product_right]
    by_cases hS0 : (S 0).Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp hS0]
      simp only [Finset.sum_empty, sum_const_zero]
      exact prod_nonneg fun i _ ↦ hB0 i
    obtain ⟨z₀, hz₀⟩ := hS0
    set Ψ : Fin m → (Fin m → α) → ℝ := fun i y ↦ Φ i.succ (Fin.cons z₀ y)
    have hcons : ∀ (z : α) (y : Fin m → α) (i : Fin m),
        Φ i.succ (Fin.cons z y) = Ψ i y := fun z y i ↦
      hdep i.succ _ _ fun j hj ↦ by
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · exact absurd hj (not_le.mpr (Fin.succ_pos i))
        · simp only [Fin.cons_succ]
    have hIH := sum_prod_le_of_triangular m (Fin.tail S) Ψ (fun i ↦ B i.succ)
      (fun i y ↦ hΦ _ _) (fun i ↦ hB0 _)
      (fun i y y' h ↦ hdep i.succ _ _ fun j hj ↦ by
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · rfl
        · rw [Fin.cons_succ, Fin.cons_succ]
          exact h j' (Fin.succ_le_succ_iff.mp hj))
      (fun i y hy ↦ by
        have hmem : (Fin.cons z₀ y : Fin (m + 1) → α) ∈ piFinset S :=
          Fin.mem_piFinset_iff_zero_tail.mpr ⟨hz₀, by simpa using hy⟩
        have := hB i.succ _ hmem
        simp only [Ψ, Fin.cons_update]
        exact this)
    calc ∑ y ∈ piFinset (Fin.tail S), ∑ z ∈ S 0,
          ∏ i, Φ i ((Fin.consEquiv fun _ ↦ α).toEmbedding (z, y))
        = ∑ y ∈ piFinset (Fin.tail S), (∏ i, Ψ i y) * ∑ z ∈ S 0, Φ 0 (Fin.cons z y) := by
          refine sum_congr rfl fun y _ ↦ ?_
          rw [mul_sum]
          refine sum_congr rfl fun z _ ↦ ?_
          have hc : (Fin.consEquiv fun _ ↦ α) (z, y) = Fin.cons z y := rfl
          simp only [Equiv.toEmbedding_apply, hc, Fin.prod_univ_succ, hcons]
          ring
      _ ≤ ∑ y ∈ piFinset (Fin.tail S), (∏ i, Ψ i y) * B 0 := by
          refine sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left ?_
            (prod_nonneg fun i _ ↦ hΦ _ _)
          have hmem : (Fin.cons z₀ y : Fin (m + 1) → α) ∈ piFinset S :=
            Fin.mem_piFinset_iff_zero_tail.mpr ⟨hz₀, by simpa using hy⟩
          have := hB 0 _ hmem
          simpa only [Fin.update_cons_zero] using this
      _ = B 0 * ∑ y ∈ piFinset (Fin.tail S), ∏ i, Ψ i y := by rw [← sum_mul, mul_comm]
      _ ≤ B 0 * ∏ i : Fin m, B i.succ := mul_le_mul_of_nonneg_left hIH (hB0 0)
      _ = ∏ i, B i := (Fin.prod_univ_succ B).symm

end WaveTurbulence
