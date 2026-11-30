/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import Mathlib.Algebra.Group.Int.Units
public import Mathlib.Data.Fin.Basic
public import Mathlib.Tactic.Ring

/-!
# Signed and coloured quintic trees `𝒯_n^{ι,η}`

Definition 2.2 (eq. (2.4)), and the leaf count `|ℒ(T)| = 4n + 1` of Section 2.1.

A tree is a rooted 5-ary tree, with the five children of each node ordered from left to right,
each of whose vertices (leaves and branching nodes) carries a sign `ι ∈ {±}` (`ℤˣ`) and a colour
`η ∈ {0,1}` (`Fin 2`). The trivial tree `(⊥, ι, η)` is `LabelledTree.leaf ι η`, and
`•(T₁,…,T₅)` with root of sign `ι` and colour `η` is `LabelledTree.node ι η T₁ T₂ T₃ T₄ T₅`.

The sets `𝒯_n^{ι,η}` are defined by the recursion (2.4):
`𝒯_0^{ι,η} = {(⊥,ι,η)}` and
`𝒯_{n+1}^{ι,η} = {•(T₁,…,T₅) | T₁ ∈ 𝒯_{n₁}^{ι,η}, T₂ ∈ 𝒯_{n₂}^{-ι,η}, T₃ ∈ 𝒯_{n₃}^{-ι,η},
T₄ ∈ 𝒯_{n₄}^{ι,\bar η}, T₅ ∈ 𝒯_{n₅}^{ι,\bar η}, n₁+⋯+n₅ = n}`, with `\bar η = 1 - η`.
We encode this least solution as the inductive predicate `IsTree`, and prove the two defining
equations `mem_trees_zero` and `mem_trees_succ`.
-/

@[expose] public section

namespace WaveTurbulence

/-- Rooted 5-ary trees whose vertices carry a sign and a colour. -/
inductive LabelledTree
  /-- The trivial tree `(⊥, ι, η)`, consisting only of its root (which is also its leaf). -/
  | leaf (ι : ℤˣ) (η : Fin 2)
  /-- The tree `•(T₁,…,T₅)` whose root `•` has sign `ι` and colour `η`. -/
  | node (ι : ℤˣ) (η : Fin 2) (T₁ T₂ T₃ T₄ T₅ : LabelledTree)
  deriving DecidableEq

namespace LabelledTree

/-- The sign of the root. -/
def sign : LabelledTree → ℤˣ
  | leaf ι _ => ι
  | node ι _ _ _ _ _ _ => ι

/-- The colour of the root. -/
def colour : LabelledTree → Fin 2
  | leaf _ η => η
  | node _ η _ _ _ _ _ => η

/-- The number of branching nodes `|𝒩(T)|`. -/
def numNodes : LabelledTree → ℕ
  | leaf _ _ => 0
  | node _ _ T₁ T₂ T₃ T₄ T₅ =>
      T₁.numNodes + T₂.numNodes + T₃.numNodes + T₄.numNodes + T₅.numNodes + 1

/-- The number of leaves `|ℒ(T)|`. -/
def numLeaves : LabelledTree → ℕ
  | leaf _ _ => 1
  | node _ _ T₁ T₂ T₃ T₄ T₅ =>
      T₁.numLeaves + T₂.numLeaves + T₃.numLeaves + T₄.numLeaves + T₅.numLeaves

/-- The tree obtained from `T` by multiplying all vertex signs by `ι'`, leaving the colours
unchanged (used for the complex conjugation of tree terms). -/
def mulSign (ι' : ℤˣ) : LabelledTree → LabelledTree
  | leaf ι η => leaf (ι' * ι) η
  | node ι η T₁ T₂ T₃ T₄ T₅ =>
      node (ι' * ι) η (T₁.mulSign ι') (T₂.mulSign ι') (T₃.mulSign ι') (T₄.mulSign ι')
        (T₅.mulSign ι')

@[simp]
theorem mulSign_one (T : LabelledTree) : T.mulSign 1 = T := by
  induction T with
  | leaf ι η => simp [mulSign]
  | node ι η T₁ T₂ T₃ T₄ T₅ h₁ h₂ h₃ h₄ h₅ => simp [mulSign, h₁, h₂, h₃, h₄, h₅]

theorem mulSign_mulSign (ι₁ ι₂ : ℤˣ) (T : LabelledTree) :
    (T.mulSign ι₂).mulSign ι₁ = T.mulSign (ι₁ * ι₂) := by
  induction T with
  | leaf ι η => simp [mulSign, mul_assoc]
  | node ι η T₁ T₂ T₃ T₄ T₅ h₁ h₂ h₃ h₄ h₅ => simp [mulSign, h₁, h₂, h₃, h₄, h₅, mul_assoc]

@[simp]
theorem numNodes_mulSign (ι' : ℤˣ) (T : LabelledTree) : (T.mulSign ι').numNodes = T.numNodes := by
  induction T with
  | leaf ι η => rfl
  | node ι η T₁ T₂ T₃ T₄ T₅ h₁ h₂ h₃ h₄ h₅ => simp [mulSign, numNodes, h₁, h₂, h₃, h₄, h₅]

end LabelledTree

open LabelledTree

/-- `IsTree n ι η T` means `T ∈ 𝒯_n^{ι,η}`: the least family of sets satisfying (2.4). -/
inductive IsTree : ℕ → ℤˣ → Fin 2 → LabelledTree → Prop
  | leaf (ι : ℤˣ) (η : Fin 2) : IsTree 0 ι η (leaf ι η)
  | node {ι : ℤˣ} {η : Fin 2} {n₁ n₂ n₃ n₄ n₅ : ℕ} {T₁ T₂ T₃ T₄ T₅ : LabelledTree} :
      IsTree n₁ ι η T₁ → IsTree n₂ (-ι) η T₂ → IsTree n₃ (-ι) η T₃ →
      IsTree n₄ ι (1 - η) T₄ → IsTree n₅ ι (1 - η) T₅ →
      IsTree (n₁ + n₂ + n₃ + n₄ + n₅ + 1) ι η (node ι η T₁ T₂ T₃ T₄ T₅)

/-- The set `𝒯_n^{ι,η}` of signed and coloured trees of order `n`. -/
def trees (n : ℕ) (ι : ℤˣ) (η : Fin 2) : Set LabelledTree := {T | IsTree n ι η T}

theorem mem_trees_zero {ι : ℤˣ} {η : Fin 2} {T : LabelledTree} :
    T ∈ trees 0 ι η ↔ T = leaf ι η := by
  constructor
  · rintro (_ | _)
    rfl
  · rintro rfl
    exact IsTree.leaf ι η

theorem mem_trees_succ {n : ℕ} {ι : ℤˣ} {η : Fin 2} {T : LabelledTree} :
    T ∈ trees (n + 1) ι η ↔
      ∃ (n₁ n₂ n₃ n₄ n₅ : ℕ) (T₁ T₂ T₃ T₄ T₅ : LabelledTree),
        T = node ι η T₁ T₂ T₃ T₄ T₅ ∧ T₁ ∈ trees n₁ ι η ∧ T₂ ∈ trees n₂ (-ι) η ∧
          T₃ ∈ trees n₃ (-ι) η ∧ T₄ ∈ trees n₄ ι (1 - η) ∧ T₅ ∈ trees n₅ ι (1 - η) ∧
          n₁ + n₂ + n₃ + n₄ + n₅ = n := by
  constructor
  · rintro (_ | @⟨_, _, n₁, n₂, n₃, n₄, n₅, T₁, T₂, T₃, T₄, T₅, h₁, h₂, h₃, h₄, h₅⟩)
    exact ⟨n₁, n₂, n₃, n₄, n₅, T₁, T₂, T₃, T₄, T₅, rfl, h₁, h₂, h₃, h₄, h₅, by omega⟩
  · rintro ⟨n₁, n₂, n₃, n₄, n₅, T₁, T₂, T₃, T₄, T₅, rfl, h₁, h₂, h₃, h₄, h₅, rfl⟩
    exact IsTree.node h₁ h₂ h₃ h₄ h₅

namespace IsTree

variable {n : ℕ} {ι : ℤˣ} {η : Fin 2} {T : LabelledTree}

theorem sign_eq (h : IsTree n ι η T) : T.sign = ι := by
  cases h <;> rfl

/-- `n` is the number of branching nodes of `T ∈ 𝒯_n^{ι,η}`. -/
theorem numNodes_eq (h : IsTree n ι η T) : T.numNodes = n := by
  induction h with
  | leaf => rfl
  | node _ _ _ _ _ h₁ h₂ h₃ h₄ h₅ => simp [numNodes, h₁, h₂, h₃, h₄, h₅]

/-- A tree in `𝒯_n^{ι,η}` has `4n + 1` leaves (Section 2.1). -/
theorem numLeaves_eq (h : IsTree n ι η T) : T.numLeaves = 4 * n + 1 := by
  induction h with
  | leaf => rfl
  | node _ _ _ _ _ h₁ h₂ h₃ h₄ h₅ =>
    simp only [numLeaves, h₁, h₂, h₃, h₄, h₅]
    ring

/-- Multiplying all vertex signs by `ι'` maps `𝒯_n^{ι,η}` into `𝒯_n^{ι'ι,η}`. -/
theorem mulSign (ι' : ℤˣ) (h : IsTree n ι η T) : IsTree n (ι' * ι) η (T.mulSign ι') := by
  induction h with
  | leaf ι η => exact IsTree.leaf _ _
  | node _ _ _ _ _ h₁ h₂ h₃ h₄ h₅ =>
    refine IsTree.node h₁ ?_ ?_ h₄ h₅
    · rw [← mul_neg]; exact h₂
    · rw [← mul_neg]; exact h₃

end IsTree

theorem mulSign_mem_trees {n : ℕ} {ι : ℤˣ} {η : Fin 2} {T : LabelledTree} (ι' : ℤˣ)
    (hT : T ∈ trees n ι η) : T.mulSign ι' ∈ trees n (ι' * ι) η :=
  IsTree.mulSign ι' hT

end WaveTurbulence
