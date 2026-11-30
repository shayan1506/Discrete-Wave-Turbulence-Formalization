/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Set.Card

/-!
# Products of factorials

`a! b! ≤ (a + b - 1)!` for positive integers, hence `∏_{j} a_j! ≤ (∑_j a_j - k + 1)!` for `k`
positive integers `a_j`. This is the factorial bound in eq. (3.30), in the proof of Lemma 3.14
(pairing count by rank). The file also bounds the number of class-preserving bijections.
-/

@[expose] public section

namespace WaveTurbulence

open Finset

/-- `a! b! ≤ (a + b - 1)!` for `a, b ≥ 1`. -/
theorem factorial_mul_factorial_le_pred {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a.factorial * b.factorial ≤ (a + b - 1).factorial := by
  induction a, ha using Nat.le_induction with
  | base => simp
  | succ a ha ih =>
    rw [Nat.factorial_succ, show a + 1 + b - 1 = (a + b - 1) + 1 by omega, Nat.factorial_succ,
      mul_assoc]
    exact Nat.mul_le_mul (by omega) ih

/-- `∏_{j ∈ s} a_j! ≤ (∑_{j ∈ s} a_j - |s| + 1)!` when every `a_j ≥ 1`. -/
theorem prod_factorial_le {ι : Type*} (s : Finset ι) {a : ι → ℕ}
    (ha : ∀ j ∈ s, 1 ≤ a j) :
    ∏ j ∈ s, (a j).factorial ≤ (∑ j ∈ s, a j - s.card + 1).factorial := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hs : ∀ x ∈ s, 1 ≤ a x := fun x hx ↦ ha x (mem_insert_of_mem hx)
    have hcard : s.card ≤ ∑ x ∈ s, a x := by
      calc s.card = ∑ _x ∈ s, 1 := by simp
        _ ≤ ∑ x ∈ s, a x := sum_le_sum hs
    rw [prod_insert hj, sum_insert hj, card_insert_of_notMem hj]
    calc (a j).factorial * ∏ x ∈ s, (a x).factorial
        ≤ (a j).factorial * (∑ x ∈ s, a x - s.card + 1).factorial :=
          Nat.mul_le_mul_left _ (ih hs)
      _ ≤ (a j + (∑ x ∈ s, a x - s.card + 1) - 1).factorial :=
          factorial_mul_factorial_le_pred (ha j (mem_insert_self j s)) (by omega)
      _ = (a j + ∑ x ∈ s, a x - (s.card + 1) + 1).factorial := by
          congr 1
          have := ha j (mem_insert_self j s)
          omega

/-! ### Class-preserving bijections -/

/-- `|(A ≃ B)| ≤ |A|!`. -/
theorem card_equiv_le (A B : Type*) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    Fintype.card (A ≃ B) ≤ (Fintype.card A).factorial := by
  by_cases h : Nonempty (A ≃ B)
  · exact (Fintype.card_equiv h.some).le
  · rw [not_nonempty_iff] at h
    simp

/-- The number of bijections `α ≃ β` preserving classes `c' ∘ e = c` is at most
`∏_κ |c^{-1}(κ)|!`. -/
theorem card_classEquiv_le {α β κ : Type*} [Fintype α] [Fintype β] [Fintype κ] [DecidableEq α]
    [DecidableEq β] [DecidableEq κ] (c : α → κ) (c' : β → κ) :
    Fintype.card {e : α ≃ β // ∀ x, c' (e x) = c x} ≤
      ∏ k, (Fintype.card {x // c x = k}).factorial := by
  classical
  let F : {e : α ≃ β // ∀ x, c' (e x) = c x} → ∀ k, {x // c x = k} ≃ {y // c' y = k} :=
    fun e k ↦ e.1.subtypeEquiv fun x ↦ by rw [e.2 x]
  have hF : Function.Injective F := by
    intro e e' h
    apply Subtype.ext
    apply Equiv.ext
    intro x
    have := congrArg (fun G ↦ (G (c x) ⟨x, rfl⟩).1) h
    simpa [F] using this
  calc Fintype.card {e : α ≃ β // ∀ x, c' (e x) = c x}
      ≤ Fintype.card (∀ k, {x // c x = k} ≃ {y // c' y = k}) := Fintype.card_le_of_injective F hF
    _ = ∏ k, Fintype.card ({x // c x = k} ≃ {y // c' y = k}) := Fintype.card_pi
    _ ≤ ∏ k, (Fintype.card {x // c x = k}).factorial :=
        prod_le_prod fun k _ ↦ card_equiv_le _ _

/-- If at least `k₀` classes are realized in `α`, the number of class-preserving bijections is at
most `(|α| - k₀ + 1)!`. -/
theorem card_classEquiv_le_factorial {α β κ : Type*} [Fintype α] [Fintype β] [Finite κ]
    [DecidableEq α] [DecidableEq β] [DecidableEq κ] (c : α → κ) (c' : β → κ) {k₀ : ℕ}
    (hk : k₀ ≤ (univ.image c).card) :
    Fintype.card {e : α ≃ β // ∀ x, c' (e x) = c x} ≤
      (Fintype.card α - k₀ + 1).factorial := by
  classical
  have := Fintype.ofFinite κ
  set a : κ → ℕ := fun k ↦ Fintype.card {x // c x = k}
  have hR : ∀ k ∈ univ.image c, 1 ≤ a k := by
    intro k hk
    obtain ⟨x, -, rfl⟩ := mem_image.mp hk
    exact Fintype.card_pos_iff.mpr ⟨⟨x, rfl⟩⟩
  have hprod : ∏ k, (a k).factorial = ∏ k ∈ univ.image c, (a k).factorial := by
    refine (prod_subset (subset_univ _) fun k _ hk ↦ ?_).symm
    have : a k = 0 := by
      simp only [a, Fintype.card_eq_zero_iff]
      exact ⟨fun x ↦ hk (mem_image.mpr ⟨x.1, mem_univ _, x.2⟩)⟩
    rw [this, Nat.factorial_zero]
  have hsum : ∑ k ∈ univ.image c, a k = Fintype.card α := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := c) fun x _ ↦ mem_image_of_mem c (mem_univ x)]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [a, Fintype.card_subtype]
  calc Fintype.card {e : α ≃ β // ∀ x, c' (e x) = c x}
      ≤ ∏ k, (a k).factorial := card_classEquiv_le c c'
    _ = ∏ k ∈ univ.image c, (a k).factorial := hprod
    _ ≤ (∑ k ∈ univ.image c, a k - (univ.image c).card + 1).factorial := prod_factorial_le _ hR
    _ ≤ (Fintype.card α - k₀ + 1).factorial := Nat.factorial_le (by rw [hsum]; omega)

/-- `card_classEquiv_le_factorial` in terms of `Nat.card`. -/
theorem natCard_classEquiv_le_factorial {α β κ : Type*} [Finite α] [Finite β] [Finite κ]
    (c : α → κ) (c' : β → κ) {k₀ : ℕ} (hk : k₀ ≤ Nat.card (Set.range c)) :
    Nat.card {e : α ≃ β // ∀ x, c' (e x) = c x} ≤ (Nat.card α - k₀ + 1).factorial := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have := Fintype.ofFinite κ
  have hr : Set.range c = ↑(univ.image c) := by simp
  rw [hr, Nat.card_coe_set_eq, Set.ncard_coe_finset] at hk
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact card_classEquiv_le_factorial c c' hk

end WaveTurbulence
