/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.Trees
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases

/-!
# Vertices of a tree: positions, nodes `𝒩(T)`, leaves `ℒ(T)`, parentality order

The branching nodes `𝒩(T)` and leaves `ℒ(T)` of Definition 2.2, and the children `C(𝔫)`, the
parent `P(𝔫)` and the parentality order of Definition 2.3.

A vertex of `T` is identified with its *position*: the list of child indices (`Fin 5`, ordered
left to right) on the path from the root. The root is `[]`, and the children of the vertex at
position `p` are at `p ++ [i]`. For vertices `𝔫, 𝔫'`, the parentality order `𝔫 ≤ 𝔫'`
(`𝔫'` is `𝔫` or an ancestor of `𝔫`) is "`𝔫'` is a prefix of `𝔫`" (`List.IsPrefix`); in particular
a leaf `𝔩` satisfies `𝔩 < 𝔫` iff `P(𝔩) ≤ 𝔫` iff `𝔫` is a proper prefix of `𝔩`.
-/

@[expose] public section

namespace WaveTurbulence

namespace LabelledTree

/-- The `i`-th child of a node (left to right); a leaf is returned unchanged (only used at
positions that exist). -/
def child : LabelledTree → Fin 5 → LabelledTree
  | leaf ι η, _ => leaf ι η
  | node _ _ T₀ T₁ T₂ T₃ T₄, i => ![T₀, T₁, T₂, T₃, T₄] i

/-- The vertex of `T` at position `p`, as a subtree. -/
def subtreeAt : LabelledTree → List (Fin 5) → LabelledTree
  | T, [] => T
  | T, i :: p => subtreeAt (T.child i) p

/-- The sign `ι_𝔳` of the vertex at position `p`. -/
def signAt (T : LabelledTree) (p : List (Fin 5)) : ℤˣ := (T.subtreeAt p).sign

/-- The colour `η_𝔳` of the vertex at position `p`. -/
def colourAt (T : LabelledTree) (p : List (Fin 5)) : Fin 2 := (T.subtreeAt p).colour

/-- `(i, p) ↦ i :: p`. -/
def consEmb : (Σ _ : Fin 5, List (Fin 5)) ↪ List (Fin 5) where
  toFun x := x.1 :: x.2
  inj' := by
    rintro ⟨i, p⟩ ⟨j, q⟩ h
    simp only [List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

@[simp]
theorem consEmb_apply (x : Σ _ : Fin 5, List (Fin 5)) : consEmb x = x.1 :: x.2 := rfl

/-- The positions of the branching nodes, `𝒩(T)`. -/
def nodeSet : LabelledTree → Finset (List (Fin 5))
  | leaf _ _ => ∅
  | node _ _ T₀ T₁ T₂ T₃ T₄ => insert []
      ((Finset.univ.sigma ![T₀.nodeSet, T₁.nodeSet, T₂.nodeSet, T₃.nodeSet, T₄.nodeSet]).map
        consEmb)

/-- The positions of the leaves, `ℒ(T)`. -/
def leafSet : LabelledTree → Finset (List (Fin 5))
  | leaf _ _ => {[]}
  | node _ _ T₀ T₁ T₂ T₃ T₄ =>
      (Finset.univ.sigma ![T₀.leafSet, T₁.leafSet, T₂.leafSet, T₃.leafSet, T₄.leafSet]).map
        consEmb

section Node

variable (ι : ℤˣ) (η : Fin 2) (T₀ T₁ T₂ T₃ T₄ : LabelledTree)

theorem child_node (i : Fin 5) :
    (node ι η T₀ T₁ T₂ T₃ T₄).child i = ![T₀, T₁, T₂, T₃, T₄] i := rfl

theorem nodeSet_node :
    (node ι η T₀ T₁ T₂ T₃ T₄).nodeSet = insert []
      ((Finset.univ.sigma fun i ↦ ((node ι η T₀ T₁ T₂ T₃ T₄).child i).nodeSet).map consEmb) := by
  simp only [nodeSet, child_node]
  congr 3
  funext i
  fin_cases i <;> rfl

theorem leafSet_node :
    (node ι η T₀ T₁ T₂ T₃ T₄).leafSet =
      (Finset.univ.sigma fun i ↦ ((node ι η T₀ T₁ T₂ T₃ T₄).child i).leafSet).map consEmb := by
  simp only [leafSet, child_node]
  congr 2
  funext i
  fin_cases i <;> rfl

end Node

theorem nil_not_mem_map_consEmb (s : Finset (Σ _ : Fin 5, List (Fin 5))) :
    [] ∉ s.map consEmb := by
  simp

@[simp]
theorem subtreeAt_nil (T : LabelledTree) : T.subtreeAt [] = T := rfl

@[simp]
theorem subtreeAt_cons (T : LabelledTree) (i : Fin 5) (p : List (Fin 5)) :
    T.subtreeAt (i :: p) = (T.child i).subtreeAt p := rfl

theorem mem_nodeSet_cons {T : LabelledTree} {i : Fin 5} {p : List (Fin 5)} :
    i :: p ∈ T.nodeSet ↔ (∃ ι η T₀ T₁ T₂ T₃ T₄, T = node ι η T₀ T₁ T₂ T₃ T₄) ∧
      p ∈ (T.child i).nodeSet := by
  cases T with
  | leaf => simp [nodeSet]
  | node ι η T₀ T₁ T₂ T₃ T₄ =>
    rw [nodeSet_node]
    simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ, true_and,
      Sigma.exists, consEmb_apply, List.cons.injEq, reduceCtorEq, false_or]
    constructor
    · rintro ⟨a, b, hb, rfl, rfl⟩
      exact ⟨⟨ι, η, T₀, T₁, T₂, T₃, T₄, rfl⟩, hb⟩
    · rintro ⟨-, h⟩
      exact ⟨i, p, h, rfl, rfl⟩

theorem mem_leafSet_cons {T : LabelledTree} {i : Fin 5} {p : List (Fin 5)} :
    i :: p ∈ T.leafSet ↔ (∃ ι η T₀ T₁ T₂ T₃ T₄, T = node ι η T₀ T₁ T₂ T₃ T₄) ∧
      p ∈ (T.child i).leafSet := by
  cases T with
  | leaf => simp [leafSet]
  | node ι η T₀ T₁ T₂ T₃ T₄ =>
    rw [leafSet_node]
    simp only [Finset.mem_map, Finset.mem_sigma, Finset.mem_univ, true_and, Sigma.exists,
      consEmb_apply, List.cons.injEq]
    constructor
    · rintro ⟨a, b, hb, rfl, rfl⟩
      exact ⟨⟨ι, η, T₀, T₁, T₂, T₃, T₄, rfl⟩, hb⟩
    · rintro ⟨-, h⟩
      exact ⟨i, p, h, rfl, rfl⟩

/-- The vertex at a node position is a branching node. -/
theorem exists_node_of_mem_nodeSet {T : LabelledTree} {p : List (Fin 5)} (hp : p ∈ T.nodeSet) :
    ∃ ι η T₀ T₁ T₂ T₃ T₄, T.subtreeAt p = node ι η T₀ T₁ T₂ T₃ T₄ := by
  induction p generalizing T with
  | nil =>
    cases T with
    | leaf => simp [nodeSet] at hp
    | node ι η T₀ T₁ T₂ T₃ T₄ => exact ⟨ι, η, T₀, T₁, T₂, T₃, T₄, rfl⟩
  | cons i p ih =>
    exact ih (mem_nodeSet_cons.mp hp).2

/-- The vertex at a leaf position is a leaf. -/
theorem exists_leaf_of_mem_leafSet {T : LabelledTree} {p : List (Fin 5)} (hp : p ∈ T.leafSet) :
    ∃ ι η, T.subtreeAt p = leaf ι η := by
  induction p generalizing T with
  | nil =>
    cases T with
    | leaf ι η => exact ⟨ι, η, rfl⟩
    | node ι η T₀ T₁ T₂ T₃ T₄ =>
      rw [leafSet_node] at hp
      exact absurd hp (nil_not_mem_map_consEmb _)
  | cons i p ih =>
    exact ih (mem_leafSet_cons.mp hp).2

theorem disjoint_nodeSet_leafSet (T : LabelledTree) : Disjoint T.nodeSet T.leafSet := by
  rw [Finset.disjoint_left]
  intro p hn hl
  obtain ⟨ι, η, T₀, T₁, T₂, T₃, T₄, h₁⟩ := exists_node_of_mem_nodeSet hn
  obtain ⟨ι', η', h₂⟩ := exists_leaf_of_mem_leafSet hl
  rw [h₁] at h₂
  exact LabelledTree.noConfusion h₂

/-- `|𝒩(T)|` is the number of branching nodes. -/
theorem card_nodeSet (T : LabelledTree) : T.nodeSet.card = T.numNodes := by
  induction T with
  | leaf => rfl
  | node ι η T₀ T₁ T₂ T₃ T₄ h₀ h₁ h₂ h₃ h₄ =>
    rw [nodeSet_node, Finset.card_insert_of_notMem (nil_not_mem_map_consEmb _), Finset.card_map,
      Finset.card_sigma, Fin.sum_univ_five]
    simp only [child_node, numNodes]
    simp [h₀, h₁, h₂, h₃, h₄]

/-- `|ℒ(T)|` is the number of leaves. -/
theorem card_leafSet (T : LabelledTree) : T.leafSet.card = T.numLeaves := by
  induction T with
  | leaf => rfl
  | node ι η T₀ T₁ T₂ T₃ T₄ h₀ h₁ h₂ h₃ h₄ =>
    rw [leafSet_node, Finset.card_map, Finset.card_sigma, Fin.sum_univ_five]
    simp only [child_node, numLeaves]
    simp [h₀, h₁, h₂, h₃, h₄]

end LabelledTree

end WaveTurbulence
