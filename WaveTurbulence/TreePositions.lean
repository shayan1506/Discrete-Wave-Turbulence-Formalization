/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.TreeVertices

/-!
# Positions of vertices: children, parents and leaves below a node

Vertices of a tree are positions, i.e. lists of child indices read from the root.
* `v ++ [i]` is the `i`-th child of the node at `v`;
* `p.dropLast` is the parent of `p ≠ []`;
* leaves are maximal: no other vertex lies below a leaf;
* the leaves below a node `v` are partitioned by the children `v ++ [i]`.
-/

@[expose] public section

namespace WaveTurbulence

namespace LabelledTree

/-- The vertices `𝒩(T) ∪ ℒ(T)` as positions. -/
def vtxSet (T : LabelledTree) : Finset (List (Fin 5)) := T.nodeSet ∪ T.leafSet

theorem nil_mem_vtxSet (T : LabelledTree) : [] ∈ T.vtxSet := by
  cases T with
  | leaf => simp [vtxSet, leafSet]
  | node ι η T₀ T₁ T₂ T₃ T₄ => simp [vtxSet, nodeSet_node]

theorem isNode_of_cons_mem_vtxSet {T : LabelledTree} {i : Fin 5} {p : List (Fin 5)}
    (h : i :: p ∈ T.vtxSet) : (∃ ι η T₀ T₁ T₂ T₃ T₄, T = node ι η T₀ T₁ T₂ T₃ T₄) ∧
      p ∈ (T.child i).vtxSet := by
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨hT, hp⟩ := mem_nodeSet_cons.mp h
    exact ⟨hT, Finset.mem_union_left _ hp⟩
  · obtain ⟨hT, hp⟩ := mem_leafSet_cons.mp h
    exact ⟨hT, Finset.mem_union_right _ hp⟩

theorem cons_mem_vtxSet {T : LabelledTree} {i : Fin 5} {p : List (Fin 5)}
    (hT : ∃ ι η T₀ T₁ T₂ T₃ T₄, T = node ι η T₀ T₁ T₂ T₃ T₄) (hp : p ∈ (T.child i).vtxSet) :
    i :: p ∈ T.vtxSet := by
  rcases Finset.mem_union.mp hp with h | h
  · exact Finset.mem_union_left _ (mem_nodeSet_cons.mpr ⟨hT, h⟩)
  · exact Finset.mem_union_right _ (mem_leafSet_cons.mpr ⟨hT, h⟩)

theorem nil_mem_nodeSet_of_isNode {T : LabelledTree}
    (hT : ∃ ι η T₀ T₁ T₂ T₃ T₄, T = node ι η T₀ T₁ T₂ T₃ T₄) : [] ∈ T.nodeSet := by
  obtain ⟨ι, η, T₀, T₁, T₂, T₃, T₄, rfl⟩ := hT
  simp [nodeSet_node]

theorem isNode_of_mem_nodeSet {T : LabelledTree} {p : List (Fin 5)} (h : p ∈ T.nodeSet) :
    ∃ ι η T₀ T₁ T₂ T₃ T₄, T = node ι η T₀ T₁ T₂ T₃ T₄ := by
  cases T with
  | leaf => simp [nodeSet] at h
  | node ι η T₀ T₁ T₂ T₃ T₄ => exact ⟨ι, η, T₀, T₁, T₂, T₃, T₄, rfl⟩

/-- The children of a node are vertices. -/
theorem append_mem_vtxSet : ∀ {T : LabelledTree} {v : List (Fin 5)}, v ∈ T.nodeSet →
    ∀ i : Fin 5, v ++ [i] ∈ T.vtxSet
  | T, [], hv, i => cons_mem_vtxSet (isNode_of_mem_nodeSet hv) (nil_mem_vtxSet _)
  | T, j :: v, hv, i => by
    obtain ⟨hT, hv'⟩ := mem_nodeSet_cons.mp hv
    exact cons_mem_vtxSet hT (append_mem_vtxSet hv' i)

/-- The parent of a non-root vertex is a node. -/
theorem dropLast_mem_nodeSet : ∀ {T : LabelledTree} {p : List (Fin 5)}, p ∈ T.vtxSet → p ≠ [] →
    p.dropLast ∈ T.nodeSet
  | _, [], _, h => absurd rfl h
  | T, [i], hp, _ => by
    simpa using nil_mem_nodeSet_of_isNode (isNode_of_cons_mem_vtxSet hp).1
  | T, i :: j :: q, hp, _ => by
    obtain ⟨hT, hq⟩ := isNode_of_cons_mem_vtxSet hp
    have := dropLast_mem_nodeSet hq (List.cons_ne_nil j q)
    rw [List.dropLast_cons_cons]
    exact mem_nodeSet_cons.mpr ⟨hT, this⟩

/-- Leaves are maximal: no vertex lies strictly below a leaf. -/
theorem eq_of_leaf_prefix : ∀ {T : LabelledTree} {l p : List (Fin 5)}, l ∈ T.leafSet →
    p ∈ T.vtxSet → l <+: p → p = l
  | T, [], p, hl, hp, _ => by
    cases T with
    | leaf =>
      cases p with
      | nil => rfl
      | cons i q => simp [vtxSet, nodeSet, leafSet] at hp
    | node ι η T₀ T₁ T₂ T₃ T₄ =>
      rw [leafSet_node] at hl
      exact absurd hl (nil_not_mem_map_consEmb _)
  | T, i :: l, p, hl, hp, hlp => by
    obtain ⟨r, rfl⟩ := hlp
    obtain ⟨hT, hl'⟩ := mem_leafSet_cons.mp hl
    have hp' := (isNode_of_cons_mem_vtxSet (by simpa using hp)).2
    have := eq_of_leaf_prefix hl' hp' (List.prefix_append l r)
    simp only [List.cons_append, List.cons.injEq, true_and]
    exact this

theorem ne_of_mem_nodeSet_of_mem_leafSet {T : LabelledTree} {v l : List (Fin 5)}
    (hv : v ∈ T.nodeSet) (hl : l ∈ T.leafSet) : v ≠ l := by
  rintro rfl
  exact Finset.disjoint_left.mp (disjoint_nodeSet_leafSet T) hv hl

/-- The leaves below a node `v` are exactly the leaves below its children `v ++ [i]`. -/
theorem prefix_iff_exists_child {T : LabelledTree} {v l : List (Fin 5)} (hv : v ∈ T.nodeSet)
    (hl : l ∈ T.leafSet) : v <+: l ↔ ∃ i : Fin 5, v ++ [i] <+: l := by
  constructor
  · rintro ⟨r, rfl⟩
    cases r with
    | nil => exact absurd (by simp) (ne_of_mem_nodeSet_of_mem_leafSet hv hl)
    | cons i r => exact ⟨i, ⟨r, by simp⟩⟩
  · rintro ⟨i, h⟩
    exact (List.prefix_append v [i]).trans h

theorem child_eq_of_prefix {v l : List (Fin 5)} {i j : Fin 5} (hi : v ++ [i] <+: l)
    (hj : v ++ [j] <+: l) : i = j := by
  obtain ⟨r, rfl⟩ := hi
  obtain ⟨r', hr'⟩ := hj
  simp only [List.append_assoc, List.singleton_append] at hr'
  have := List.append_cancel_left hr'
  simp only [List.cons.injEq] at this
  exact this.1.symm

/-- The vertices whose parent is `v` are the children `v ++ [i]`. -/
theorem dropLast_eq_iff {v p : List (Fin 5)} (hp : p ≠ []) :
    p.dropLast = v ↔ ∃ i : Fin 5, p = v ++ [i] := by
  constructor
  · rintro rfl
    exact ⟨p.getLast hp, (List.dropLast_append_getLast hp).symm⟩
  · rintro ⟨i, rfl⟩
    simp

/-- Two children `v ++ [a]` and `v ++ b :: r` on the way to the same position agree. -/
theorem child_eq_of_prefix_append {v l r : List (Fin 5)} {a b : Fin 5} (ha : v ++ [a] <+: l)
    (hb : v ++ b :: r <+: l) : a = b := by
  have hb' : v ++ [b] <+: l := (List.prefix_append (v ++ [b]) r).trans (by simpa using hb)
  exact child_eq_of_prefix ha hb'

/-- **Descent to a leaf**: from any vertex `p`, following the child `choose w` at every node `w`
reaches a leaf `l` below `p`. -/
theorem exists_descent_leaf (T : LabelledTree) (choose : List (Fin 5) → Fin 5) {p : List (Fin 5)}
    (hp : p ∈ T.vtxSet) :
    ∃ l ∈ T.leafSet, p <+: l ∧
      ∀ w ∈ T.nodeSet, p <+: w → ∀ i : Fin 5, w ++ [i] <+: l → i = choose w := by
  set N := T.vtxSet.sup List.length
  have hN : ∀ q ∈ T.vtxSet, q.length ≤ N := fun q hq ↦ Finset.le_sup (f := List.length) hq
  suffices h : ∀ k, ∀ p ∈ T.vtxSet, N - p.length = k → ∃ l ∈ T.leafSet, p <+: l ∧
      ∀ w ∈ T.nodeSet, p <+: w → ∀ i : Fin 5, w ++ [i] <+: l → i = choose w from
    h _ p hp rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
    intro p hp hk
    rcases Finset.mem_union.mp hp with hnode | hleaf
    · have hp' := append_mem_vtxSet hnode (choose p)
      have hlen : (p ++ [choose p]).length ≤ N := hN _ hp'
      obtain ⟨l, hl, hpl, hw⟩ := IH (N - (p ++ [choose p]).length)
        (by simp at hlen ⊢; omega) _ hp' rfl
      refine ⟨l, hl, (List.prefix_append p _).trans hpl, fun w hw' hpw i hwi ↦ ?_⟩
      obtain ⟨r, rfl⟩ := hpw
      cases r with
      | nil =>
        simp only [List.append_nil] at hwi ⊢
        exact child_eq_of_prefix hwi hpl
      | cons b r =>
        have hb : b = choose p := (child_eq_of_prefix_append hpl
          ((List.prefix_append _ [i]).trans (by simpa using hwi))).symm
        subst hb
        exact hw _ hw' ⟨r, by simp⟩ i hwi
    · refine ⟨p, hleaf, List.prefix_refl p, fun w hw' hpw i hwi ↦ ?_⟩
      have h1 := hpw.length_le
      have h2 := hwi.length_le
      simp at h2
      omega

end LabelledTree

end WaveTurbulence
