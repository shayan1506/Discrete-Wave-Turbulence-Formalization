/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Pivot counts for integer linear constraints

The counting step of the volume bound in the proof of Lemma 3.13 (global resolvent bound) of the
paper. Choose independent mismatch rows and pivot variables with an invertible coefficient
matrix; once the remaining variables are fixed, a prescribed tuple of row values determines at
most one pivot tuple.

* `exists_pivots`: for `m` linearly independent rows `f_i ∈ ℚ^ι` there are `m` pivot
  coordinates `Π ⊆ ι` such that a vector supported on `Π` and annihilated by all rows vanishes.
* `card_le_of_rows`: if every `κ ∈ T ⊆ (ℤ^d)^ι` has all coordinates in `B` and the `i`-th row
  value `∑_p h_i(p) κ(p)` in `V_i`, for `m` integer rows independent over `ℚ`, then
  `|T| ≤ |B|^{|ι| - m} ∏_i |V_i|`.
-/

@[expose] public section

namespace WaveTurbulence

open Finset

set_option linter.unusedDecidableInType false in
/-- **Pivots** for linearly independent rows. -/
theorem exists_pivots {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (f : Fin m → ι → ℚ)
    (hf : LinearIndependent ℚ f) :
    ∃ Piv : Finset ι, Piv.card = m ∧ ∀ v : ι → ℚ, (∀ p ∉ Piv, v p = 0) →
      (∀ i, ∑ p, f i p * v p = 0) → v = 0 := by
  classical
  set A : Matrix (Fin m) ι ℚ := Matrix.of f
  have hrow : LinearIndependent ℚ A.row := hf
  have hrank : A.rank = m := by rw [hrow.rank_matrix, Fintype.card_fin]
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℚ A.col
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = m := by
    have h1 := finrank_span_eq_card hli
    rw [hspan, ← Matrix.rank_eq_finrank_span_cols, hrank] at h1
    exact h1.symm
  refine ⟨univ.map ⟨a, ha⟩, by rw [card_map, card_univ, hcard], fun v hv hzero ↦ ?_⟩
  have hsum0 : ∑ p, v p • A.col p = 0 := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← hzero i]
    refine sum_congr rfl fun p _ ↦ ?_
    simp [A, Matrix.col, mul_comm]
  have hsum1 : ∑ k : κ, v (a k) • A.col (a k) = 0 := by
    rw [← hsum0]
    have hmap : ∑ k : κ, v (a k) • A.col (a k) =
        ∑ p ∈ univ.map ⟨a, ha⟩, v p • A.col p :=
      (Finset.sum_map univ ⟨a, ha⟩ (fun p ↦ v p • A.col p)).symm
    rw [hmap]
    refine sum_subset (subset_univ _) fun p _ hp ↦ ?_
    rw [hv p hp, zero_smul]
  have hk := (Fintype.linearIndependent_iff.mp hli) (fun k ↦ v (a k)) hsum1
  funext p
  by_cases hp : p ∈ univ.map ⟨a, ha⟩
  · obtain ⟨k, -, rfl⟩ := mem_map.mp hp
    exact hk k
  · exact hv p hp

set_option linter.unusedDecidableInType false in
/-- **Pivot count.** -/
theorem card_le_of_rows {ι : Type*} [Fintype ι] [DecidableEq ι] {d m : ℕ}
    (h : Fin m → ι → ℤ) (hli : LinearIndependent ℚ (fun i p ↦ (h i p : ℚ)))
    (B : Finset (Fin d → ℤ)) (V : Fin m → Finset (Fin d → ℤ)) (T : Finset (ι → Fin d → ℤ))
    (hT : ∀ κ ∈ T, (∀ p, κ p ∈ B) ∧ ∀ i, ∑ p, h i p • κ p ∈ V i) :
    T.card ≤ B.card ^ (Fintype.card ι - m) * ∏ i, (V i).card := by
  classical
  obtain ⟨Piv, hPv, hpiv⟩ := exists_pivots _ hli
  let φ : (ι → Fin d → ℤ) → ({p // p ∉ Piv} → Fin d → ℤ) × (Fin m → Fin d → ℤ) :=
    fun κ ↦ (fun p ↦ κ p.1, fun i ↦ ∑ p, h i p • κ p)
  have hinj : Set.InjOn φ T := by
    intro κ _ κ' _ hφ
    simp only [φ, Prod.mk.injEq] at hφ
    obtain ⟨h1, h2⟩ := hφ
    funext p c
    have hzero := hpiv (fun p ↦ ((κ p c - κ' p c : ℤ) : ℚ)) (fun p hp ↦ by
      have := congrFun (congrFun h1 ⟨p, hp⟩) c
      simp [this]) (fun i ↦ by
      have := congrFun (congrFun h2 i) c
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      have h3 : ∑ p, h i p * (κ p c - κ' p c) = 0 := by
        simp only [mul_sub, sum_sub_distrib, this, sub_self]
      exact_mod_cast h3)
    have := congrFun hzero p
    simp only [Pi.zero_apply, Int.cast_eq_zero] at this
    linarith
  have hmaps : ∀ κ ∈ T, φ κ ∈ Fintype.piFinset (fun _ : {p // p ∉ Piv} ↦ B) ×ˢ
      Fintype.piFinset V := by
    intro κ hκ
    obtain ⟨hB, hV⟩ := hT κ hκ
    exact mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun p ↦ hB p.1,
      Fintype.mem_piFinset.mpr fun i ↦ hV i⟩
  calc T.card ≤ (Fintype.piFinset (fun _ : {p // p ∉ Piv} ↦ B) ×ˢ Fintype.piFinset V).card :=
        card_le_card_of_injOn φ hmaps hinj
    _ = B.card ^ (Fintype.card ι - m) * ∏ i, (V i).card := by
        rw [card_product, Fintype.card_piFinset, Fintype.card_piFinset, prod_const, card_univ,
          Fintype.card_subtype_compl, Fintype.card_coe, hPv]

end WaveTurbulence
