/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.FlowSpanningTree
public import WaveTurbulence.TreePositions
public import WaveTurbulence.ElementaryCoupleBound

/-!
# The momentum graph of a couple

The graph on which the library proves the basis part of Proposition 3.5 by a greedy spanning
forest (see `FlowSpanningTree` and `ChangeOfVariables`).

The vertices of a couple `C` are `𝒩(C) ⊔ ℒ(C)` (`Couple.Vtx`), as positions in the two trees.
The momentum map `K_C(𝔳)` is recorded by its coefficient vector `kcoeff 𝔳 ∈ ℤ^{ℒ(C)_+}`:
`K_C(𝔳)(κ) = ∑_𝔪 kcoeff 𝔳 𝔪 κ(𝔪)`.

The momentum graph has the following vertices:
- the nodes;
- one "pair vertex" per positive leaf `𝔪`. This contracts the fusion path
  `𝔪 – v_𝔪 – σ(𝔪)`, which the greedy spanning tree always keeps;
- the root vertex.

For every vertex `𝔳` of `C` there is one edge `e(𝔳)`. It runs from `𝔳` (from its pair vertex if
`𝔳` is a leaf) to the parent `P(𝔳)`; the parent of a root is the root vertex. The flow on `e(𝔳)`
is `K_C(𝔳)`.

Kirchhoff's rule holds at every vertex (`kirchhoff_node_left`, `kirchhoff_node_right`,
`kirchhoff_pair`, `kirchhoff_root`):
- at a node `𝔫`: `K_C(𝔫) = ∑_{children} K_C(𝔫')`;
- at a pair vertex: `K_C(𝔪) + K_C(σ(𝔪)) = 0`;
- at the root vertex: `K_C(r) + K_C(r') = 0`.
-/

@[expose] public section

namespace WaveTurbulence

open LabelledTree Finset

namespace Couple

variable (C : Couple)

/-- The vertices `𝒩(C) ⊔ ℒ(C)` of a couple, as positions in the two trees. -/
abbrev Vtx := ↥C.T.vtxSet ⊕ ↥C.T'.vtxSet

/-- The leaves of the couple lying below (or at) a vertex. -/
def leavesBelow : C.Vtx → Finset (CoupleLeaf C.T C.T')
  | Sum.inl p => (univ.filter fun l : ↥C.T.leafSet ↦ p.1 <+: l.1).map Function.Embedding.inl
  | Sum.inr p => (univ.filter fun l : ↥C.T'.leafSet ↦ p.1 <+: l.1).map Function.Embedding.inr

/-- The coefficient of `κ(𝔪)` in `K_C(x)` for a leaf `x`: `1` if `x = 𝔪`, `-1` if `σ(x) = 𝔪`. -/
def leafCoeff (x : CoupleLeaf C.T C.T') (m : C.PosLeaf) : ℤ :=
  (if x = m.1 then 1 else 0) - (if C.σ x = m.1 then 1 else 0)

/-- The coefficient vector of `K_C(𝔳) = ∑_{𝔩 ≤ 𝔳} K_C(𝔩)`. -/
def kcoeff (v : C.Vtx) : C.PosLeaf → ℤ := fun m ↦ ∑ x ∈ C.leavesBelow v, C.leafCoeff x m

/-- The vertex of a leaf of the couple. -/
def leafVtx : CoupleLeaf C.T C.T' → C.Vtx :=
  Sum.map (fun l ↦ ⟨l.1, mem_union_right _ l.2⟩) (fun l ↦ ⟨l.1, mem_union_right _ l.2⟩)

theorem leavesBelow_leafVtx (x : CoupleLeaf C.T C.T') : C.leavesBelow (C.leafVtx x) = {x} := by
  rcases x with l | l
  · ext y
    rcases y with y | y
    · simp only [leafVtx, leavesBelow, Sum.map_inl, mem_map, mem_filter, mem_univ, true_and,
        Function.Embedding.inl_apply, Sum.inl.injEq, exists_eq_right, mem_singleton]
      constructor
      · intro h
        exact Subtype.ext (eq_of_leaf_prefix l.2 (mem_union_right _ y.2) h)
      · rintro rfl
        exact List.prefix_refl _
    · simp [leafVtx, leavesBelow]
  · ext y
    rcases y with y | y
    · simp [leafVtx, leavesBelow]
    · simp only [leafVtx, leavesBelow, Sum.map_inr, mem_map, mem_filter, mem_univ, true_and,
        Function.Embedding.inr_apply, Sum.inr.injEq, exists_eq_right, mem_singleton]
      constructor
      · intro h
        exact Subtype.ext (eq_of_leaf_prefix l.2 (mem_union_right _ y.2) h)
      · rintro rfl
        exact List.prefix_refl _

theorem kcoeff_leafVtx (x : CoupleLeaf C.T C.T') : C.kcoeff (C.leafVtx x) = C.leafCoeff x := by
  funext m
  simp [kcoeff, leavesBelow_leafVtx]

theorem leafCoeff_pos (m n : C.PosLeaf) : C.leafCoeff m.1 n = if m = n then 1 else 0 := by
  have hσ : C.σ m.1 ≠ n.1 := fun h ↦ by
    have := C.sign_σ_of_pos m.2
    rw [h, n.2] at this
    exact absurd this (by decide)
  simp only [leafCoeff, hσ, ↓reduceIte, sub_zero]
  by_cases hmn : m = n
  · simp [hmn]
  · have hmn' : m.1 ≠ n.1 := fun h ↦ hmn (Subtype.ext h)
    simp [hmn, hmn']

/-- **Kirchhoff at a pair vertex**: `K_C(𝔪) + K_C(σ(𝔪)) = 0`. -/
theorem kirchhoff_pair (m : C.PosLeaf) :
    C.leafCoeff m.1 + C.leafCoeff (C.σ m.1) = 0 := by
  funext n
  have h1 : C.leafCoeff (C.σ m.1) n = -(if m = n then 1 else 0) := by
    have hne : C.σ m.1 ≠ n.1 := fun h ↦ by
      have := C.sign_σ_of_pos m.2
      rw [h, n.2] at this
      exact absurd this (by decide)
    simp only [leafCoeff, hne, ↓reduceIte, C.σ_involutive m.1, zero_sub]
    by_cases hmn : m = n
    · simp [hmn]
    · have hmn' : m.1 ≠ n.1 := fun h ↦ hmn (Subtype.ext h)
      simp [hmn, hmn']
  simp only [Pi.add_apply, leafCoeff_pos, h1, Pi.zero_apply, add_neg_cancel]

/-- `∑_{all leaves x} coeff = 0`: each positive leaf `𝔪` contributes `+1` (from `𝔪`) and `-1`
(from `σ(𝔪)`). -/
theorem sum_leafCoeff (m : C.PosLeaf) : ∑ x, C.leafCoeff x m = 0 := by
  simp only [leafCoeff, sum_sub_distrib]
  have h2 : (∑ x, if C.σ x = m.1 then (1 : ℤ) else 0) = ∑ x, if x = C.σ m.1 then 1 else 0 :=
    sum_congr rfl fun x _ ↦ by
      congr 1
      exact propext ⟨fun h ↦ by rw [← h, C.σ_involutive], fun h ↦ by rw [h, C.σ_involutive]⟩
  rw [h2]
  simp

/-- **Kirchhoff at the root vertex**: `K_C(r) + K_C(r') = 0`. -/
theorem kirchhoff_root :
    C.kcoeff (Sum.inl ⟨[], C.T.nil_mem_vtxSet⟩) + C.kcoeff (Sum.inr ⟨[], C.T'.nil_mem_vtxSet⟩) =
      0 := by
  funext m
  simp only [Pi.add_apply, kcoeff, leavesBelow, List.nil_prefix, filter_true, sum_map,
    Function.Embedding.inl_apply, Function.Embedding.inr_apply, Pi.zero_apply]
  rw [← Fintype.sum_sum_type (f := fun x ↦ C.leafCoeff x m)]
  exact C.sum_leafCoeff m

/-- **Kirchhoff at a node** of the left tree: `K_C(𝔫) = ∑_i K_C(𝔫 ++ [i])`. -/
theorem kirchhoff_node_left (v : ↥C.T.nodeSet) :
    C.kcoeff (Sum.inl ⟨v.1, mem_union_left _ v.2⟩) =
      ∑ i : Fin 5, C.kcoeff (Sum.inl ⟨v.1 ++ [i], append_mem_vtxSet v.2 i⟩) := by
  funext m
  simp only [Finset.sum_apply, kcoeff, leavesBelow, sum_map, Function.Embedding.inl_apply]
  rw [← sum_biUnion]
  · refine sum_congr ?_ fun _ _ ↦ rfl
    ext l
    simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    exact prefix_iff_exists_child v.2 l.2
  · intro i _ j _ hij
    simp only [Function.onFun, disjoint_filter]
    intro l _ hi hj
    exact hij (child_eq_of_prefix hi hj)

/-- **Kirchhoff at a node** of the right tree. -/
theorem kirchhoff_node_right (v : ↥C.T'.nodeSet) :
    C.kcoeff (Sum.inr ⟨v.1, mem_union_left _ v.2⟩) =
      ∑ i : Fin 5, C.kcoeff (Sum.inr ⟨v.1 ++ [i], append_mem_vtxSet v.2 i⟩) := by
  funext m
  simp only [Finset.sum_apply, kcoeff, leavesBelow, sum_map, Function.Embedding.inr_apply]
  rw [← sum_biUnion]
  · refine sum_congr ?_ fun _ _ ↦ rfl
    ext l
    simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    exact prefix_iff_exists_child v.2 l.2
  · intro i _ j _ hij
    simp only [Function.onFun, disjoint_filter]
    intro l _ hi hj
    exact hij (child_eq_of_prefix hi hj)

/-! ### The edges `e(𝔳)` -/

/-- Vertices of the momentum graph: nodes, one pair vertex per positive leaf, the root vertex. -/
abbrev MVert := C.Node ⊕ (C.PosLeaf ⊕ Unit)

/- The default instance search exceeds `synthInstance.maxSize` on the nested sum. -/
instance : DecidableEq C.MVert :=
  letI : DecidableEq (C.PosLeaf ⊕ Unit) := inferInstance
  inferInstanceAs (DecidableEq (C.Node ⊕ (C.PosLeaf ⊕ Unit)))

/-- The positive leaf of the pair `{𝔩, σ(𝔩)}` containing `𝔩`. -/
def pairOf (x : CoupleLeaf C.T C.T') : C.PosLeaf :=
  if h : coupleLeafSign x = 1 then ⟨x, h⟩
  else ⟨C.σ x, C.sign_σ_of_neg ((C.sign_eq_one_or_neg_one x).resolve_left h)⟩

theorem pairOf_eq_iff (x : CoupleLeaf C.T C.T') (m : C.PosLeaf) :
    C.pairOf x = m ↔ x = m.1 ∨ x = C.σ m.1 := by
  unfold pairOf
  split_ifs with h
  · constructor
    · intro hm
      exact Or.inl (congrArg Subtype.val hm)
    · rintro (hx | hx)
      · exact Subtype.ext hx
      · have := C.sign_σ_of_pos m.2
        rw [← hx, h] at this
        exact absurd this (by decide)
  · constructor
    · intro hm
      right
      have := congrArg Subtype.val hm
      simp only at this
      rw [← this, C.σ_involutive]
    · rintro (hx | hx)
      · rw [hx] at h
        exact absurd m.2 h
      · exact Subtype.ext (by simp only; rw [hx, C.σ_involutive])

theorem leaf_of_not_node {T : LabelledTree} (p : ↥T.vtxSet) (h : p.1 ∉ T.nodeSet) :
    p.1 ∈ T.leafSet :=
  (mem_union.mp p.2).resolve_left h

/-- The start of `e(𝔳)`: the node `𝔳`, or the pair vertex of the leaf `𝔳`. -/
def esrc : C.Vtx → C.MVert
  | Sum.inl p => if h : p.1 ∈ C.T.nodeSet then Sum.inl (Sum.inl ⟨p.1, h⟩)
      else Sum.inr (Sum.inl (C.pairOf (Sum.inl ⟨p.1, leaf_of_not_node p h⟩)))
  | Sum.inr p => if h : p.1 ∈ C.T'.nodeSet then Sum.inl (Sum.inr ⟨p.1, h⟩)
      else Sum.inr (Sum.inl (C.pairOf (Sum.inr ⟨p.1, leaf_of_not_node p h⟩)))

/-- The end of `e(𝔳)`: the parent node `P(𝔳)`, or the root vertex if `𝔳` is a root. -/
def etgt : C.Vtx → C.MVert
  | Sum.inl p => if h : p.1 = [] then Sum.inr (Sum.inr ())
      else Sum.inl (Sum.inl ⟨p.1.dropLast, dropLast_mem_nodeSet p.2 h⟩)
  | Sum.inr p => if h : p.1 = [] then Sum.inr (Sum.inr ())
      else Sum.inl (Sum.inr ⟨p.1.dropLast, dropLast_mem_nodeSet p.2 h⟩)

theorem esrc_eq_nodeLeft_iff (x : C.Vtx) (v : ↥C.T.nodeSet) :
    C.esrc x = Sum.inl (Sum.inl v) ↔ x = Sum.inl ⟨v.1, mem_union_left _ v.2⟩ := by
  rcases x with p | p
  · simp only [esrc]
    split_ifs with h
    · simp only [Sum.inl.injEq, Subtype.ext_iff]
    · simp only [false_iff]
      rintro ⟨⟩
      exact h v.2
  · simp only [esrc]
    split_ifs <;> simp

theorem esrc_eq_nodeRight_iff (x : C.Vtx) (v : ↥C.T'.nodeSet) :
    C.esrc x = Sum.inl (Sum.inr v) ↔ x = Sum.inr ⟨v.1, mem_union_left _ v.2⟩ := by
  rcases x with p | p
  · simp only [esrc]
    split_ifs <;> simp
  · simp only [esrc]
    split_ifs with h
    · simp only [Sum.inl.injEq, Sum.inr.injEq, Subtype.ext_iff]
    · simp only [false_iff]
      rintro ⟨⟩
      exact h v.2

theorem leafVtx_inj : Function.Injective C.leafVtx := by
  rintro (x | x) (y | y) h
  · simp only [leafVtx, Sum.map_inl, Sum.inl.injEq] at h
    have h' := congrArg Subtype.val h
    exact congrArg Sum.inl (Subtype.ext h')
  · simp [leafVtx] at h
  · simp [leafVtx] at h
  · simp only [leafVtx, Sum.map_inr, Sum.inr.injEq] at h
    have h' := congrArg Subtype.val h
    exact congrArg Sum.inr (Subtype.ext h')

theorem esrc_leafVtx (y : CoupleLeaf C.T C.T') :
    C.esrc (C.leafVtx y) = Sum.inr (Sum.inl (C.pairOf y)) := by
  rcases y with l | l
  · have h : l.1 ∉ C.T.nodeSet := fun h ↦
      Finset.disjoint_left.mp (disjoint_nodeSet_leafSet _) h l.2
    simp only [leafVtx, Sum.map_inl, esrc, h, ↓reduceDIte]
  · have h : l.1 ∉ C.T'.nodeSet := fun h ↦
      Finset.disjoint_left.mp (disjoint_nodeSet_leafSet _) h l.2
    simp only [leafVtx, Sum.map_inr, esrc, h, ↓reduceDIte]

theorem exists_leafVtx_of_esrc {x : C.Vtx} {m : C.PosLeaf} (h : C.esrc x = Sum.inr (Sum.inl m)) :
    ∃ y, x = C.leafVtx y := by
  rcases x with p | p
  · by_cases hp : p.1 ∈ C.T.nodeSet
    · simp [esrc, hp] at h
    · exact ⟨Sum.inl ⟨p.1, leaf_of_not_node p hp⟩, rfl⟩
  · by_cases hp : p.1 ∈ C.T'.nodeSet
    · simp [esrc, hp] at h
    · exact ⟨Sum.inr ⟨p.1, leaf_of_not_node p hp⟩, rfl⟩

theorem esrc_eq_pair_iff (x : C.Vtx) (m : C.PosLeaf) :
    C.esrc x = Sum.inr (Sum.inl m) ↔ x = C.leafVtx m.1 ∨ x = C.leafVtx (C.σ m.1) := by
  constructor
  · intro h
    obtain ⟨y, rfl⟩ := C.exists_leafVtx_of_esrc h
    rw [esrc_leafVtx, Sum.inr.injEq, Sum.inl.injEq, pairOf_eq_iff] at h
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl) <;> rw [esrc_leafVtx, Sum.inr.injEq, Sum.inl.injEq, pairOf_eq_iff]
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem esrc_ne_root (x : C.Vtx) : C.esrc x ≠ Sum.inr (Sum.inr ()) := by
  rcases x with p | p <;> simp only [esrc] <;> split_ifs <;> simp

theorem etgt_ne_pair (x : C.Vtx) (m : C.PosLeaf) : C.etgt x ≠ Sum.inr (Sum.inl m) := by
  rcases x with p | p <;> simp only [etgt] <;> split_ifs <;> simp

theorem etgt_eq_root_iff (x : C.Vtx) :
    C.etgt x = Sum.inr (Sum.inr ()) ↔
      x = Sum.inl ⟨[], C.T.nil_mem_vtxSet⟩ ∨ x = Sum.inr ⟨[], C.T'.nil_mem_vtxSet⟩ := by
  rcases x with p | p
  · by_cases h : p.1 = []
    · simp only [etgt, h, ↓reduceDIte, true_iff]
      exact Or.inl (congrArg Sum.inl (Subtype.ext h))
    · simp only [etgt, h, ↓reduceDIte]
      constructor
      · intro h'
        simp at h'
      · rintro (h' | h')
        · exact absurd (congrArg Subtype.val (Sum.inl_injective h')) h
        · simp at h'
  · by_cases h : p.1 = []
    · simp only [etgt, h, ↓reduceDIte, true_iff]
      exact Or.inr (congrArg Sum.inr (Subtype.ext h))
    · simp only [etgt, h, ↓reduceDIte]
      constructor
      · intro h'
        simp at h'
      · rintro (h' | h')
        · simp at h'
        · exact absurd (congrArg Subtype.val (Sum.inr_injective h')) h

theorem etgt_eq_nodeLeft_iff (x : C.Vtx) (v : ↥C.T.nodeSet) :
    C.etgt x = Sum.inl (Sum.inl v) ↔
      ∃ i : Fin 5, x = Sum.inl ⟨v.1 ++ [i], append_mem_vtxSet v.2 i⟩ := by
  rcases x with p | p
  · by_cases h : p.1 = []
    · simp only [etgt, h, ↓reduceDIte]
      constructor
      · intro h'
        simp at h'
      · rintro ⟨i, hi⟩
        have := congrArg Subtype.val (Sum.inl_injective hi)
        simp [h] at this
    · simp only [etgt, h, ↓reduceDIte, Sum.inl.injEq]
      constructor
      · intro h'
        have hv : p.1.dropLast = v.1 := congrArg Subtype.val h'
        obtain ⟨i, hi⟩ := (dropLast_eq_iff h).mp hv
        exact ⟨i, Subtype.ext hi⟩
      · rintro ⟨i, hi⟩
        have hp : p.1 = v.1 ++ [i] := congrArg Subtype.val hi
        exact Subtype.ext ((dropLast_eq_iff h).mpr ⟨i, hp⟩)
  · constructor
    · intro h'
      simp only [etgt] at h'
      split_ifs at h'
      simp at h'
    · rintro ⟨i, hi⟩
      simp at hi

theorem etgt_eq_nodeRight_iff (x : C.Vtx) (v : ↥C.T'.nodeSet) :
    C.etgt x = Sum.inl (Sum.inr v) ↔
      ∃ i : Fin 5, x = Sum.inr ⟨v.1 ++ [i], append_mem_vtxSet v.2 i⟩ := by
  rcases x with p | p
  · constructor
    · intro h'
      simp only [etgt] at h'
      split_ifs at h'
      simp at h'
    · rintro ⟨i, hi⟩
      simp at hi
  · by_cases h : p.1 = []
    · simp only [etgt, h, ↓reduceDIte]
      constructor
      · intro h'
        simp at h'
      · rintro ⟨i, hi⟩
        have := congrArg Subtype.val (Sum.inr_injective hi)
        simp [h] at this
    · simp only [etgt, h, ↓reduceDIte, Sum.inl.injEq, Sum.inr.injEq]
      constructor
      · intro h'
        have hv : p.1.dropLast = v.1 := congrArg Subtype.val h'
        obtain ⟨i, hi⟩ := (dropLast_eq_iff h).mp hv
        exact ⟨i, Subtype.ext hi⟩
      · rintro ⟨i, hi⟩
        have hp : p.1 = v.1 ++ [i] := congrArg Subtype.val hi
        exact Subtype.ext ((dropLast_eq_iff h).mpr ⟨i, hp⟩)

/-! ### Kirchhoff's rule, connectivity and the counts -/

theorem leafVtx_ne_leafVtx_σ (m : C.PosLeaf) : C.leafVtx m.1 ≠ C.leafVtx (C.σ m.1) := by
  intro h
  have h' := congrArg coupleLeafSign (C.leafVtx_inj h)
  rw [C.sign_σ_of_pos m.2, m.2] at h'
  exact absurd h' (by decide)

/-- **Kirchhoff's rule** on the vertices of the momentum graph: the flow leaving a vertex equals
the flow entering it. -/
theorem kirchhoff_vtx (w : C.MVert) :
    ∑ x ∈ univ.filter (C.esrc · = w), C.kcoeff x =
      ∑ x ∈ univ.filter (C.etgt · = w), C.kcoeff x := by
  rcases w with (v | v) | (m | ⟨⟩)
  · have h1 : univ.filter (C.esrc · = Sum.inl (Sum.inl v)) =
        {Sum.inl ⟨v.1, mem_union_left _ v.2⟩} := by
      ext x
      simp [esrc_eq_nodeLeft_iff]
    have h2 : univ.filter (C.etgt · = Sum.inl (Sum.inl v)) =
        univ.image fun i : Fin 5 ↦ (Sum.inl ⟨v.1 ++ [i], append_mem_vtxSet v.2 i⟩ : C.Vtx) := by
      ext x
      simp [etgt_eq_nodeLeft_iff, eq_comm]
    rw [h1, h2, sum_singleton, sum_image, kirchhoff_node_left]
    intro i _ j _ h
    simpa using h
  · have h1 : univ.filter (C.esrc · = Sum.inl (Sum.inr v)) =
        {Sum.inr ⟨v.1, mem_union_left _ v.2⟩} := by
      ext x
      simp [esrc_eq_nodeRight_iff]
    have h2 : univ.filter (C.etgt · = Sum.inl (Sum.inr v)) =
        univ.image fun i : Fin 5 ↦ (Sum.inr ⟨v.1 ++ [i], append_mem_vtxSet v.2 i⟩ : C.Vtx) := by
      ext x
      simp [etgt_eq_nodeRight_iff, eq_comm]
    rw [h1, h2, sum_singleton, sum_image, kirchhoff_node_right]
    intro i _ j _ h
    simpa using h
  · have h1 : univ.filter (C.esrc · = Sum.inr (Sum.inl m)) =
        {C.leafVtx m.1, C.leafVtx (C.σ m.1)} := by
      ext x
      simp [esrc_eq_pair_iff]
    have h2 : univ.filter (C.etgt · = Sum.inr (Sum.inl m)) = ∅ := by
      ext x
      simp [etgt_ne_pair]
    rw [h1, h2, sum_pair (C.leafVtx_ne_leafVtx_σ m), kcoeff_leafVtx, kcoeff_leafVtx,
      kirchhoff_pair, sum_empty]
  · have h1 : univ.filter (C.esrc · = Sum.inr (Sum.inr ())) = ∅ := by
      ext x
      simp [esrc_ne_root]
    have h2 : univ.filter (C.etgt · = Sum.inr (Sum.inr ())) =
        {Sum.inl ⟨[], C.T.nil_mem_vtxSet⟩, Sum.inr ⟨[], C.T'.nil_mem_vtxSet⟩} := by
      ext x
      simp [etgt_eq_root_iff]
    rw [h1, h2, sum_empty, sum_pair (by simp), kirchhoff_root]

/-- **Kirchhoff's rule** for the edges `e(f(i))`, enumerated by a bijection `f : Fin m ≃ Vtx`. -/
theorem isKirchhoff {m : ℕ} (f : Fin m ≃ C.Vtx) :
    FlowGraph.IsKirchhoff (C.esrc ∘ f) (C.etgt ∘ f) (C.kcoeff ∘ f) := by
  intro w
  have key : ∀ g : C.Vtx → C.MVert, ∑ i ∈ univ.filter ((g ∘ f) · = w), (C.kcoeff ∘ f) i =
      ∑ x ∈ univ.filter (g · = w), C.kcoeff x := fun g ↦ by
    rw [sum_filter, sum_filter]
    exact Equiv.sum_comp f fun x ↦ if g x = w then C.kcoeff x else 0
  rw [key, key]
  exact C.kirchhoff_vtx w

/-- The root vertex of the momentum graph. -/
abbrev rootVert : C.MVert := Sum.inr (Sum.inr ())

/-- The length of the position of a vertex. -/
def vlen : C.Vtx → ℕ
  | Sum.inl p => p.1.length
  | Sum.inr p => p.1.length

theorem conn_esrc_etgt {m : ℕ} (f : Fin m ≃ C.Vtx) (x : C.Vtx) :
    FlowGraph.Conn (C.esrc ∘ f) (C.etgt ∘ f) Set.univ (C.esrc x) (C.etgt x) := by
  have h := FlowGraph.conn_edge (src := C.esrc ∘ f) (tgt := C.etgt ∘ f) (Set.mem_univ (f.symm x))
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h

theorem conn_etgt_root {m : ℕ} (f : Fin m ≃ C.Vtx) :
    ∀ n (x : C.Vtx), C.vlen x = n →
      FlowGraph.Conn (C.esrc ∘ f) (C.etgt ∘ f) Set.univ (C.etgt x) C.rootVert := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    rintro (p | p) hn
    · by_cases h : p.1 = []
      · simp only [etgt, h, ↓reduceDIte]
        exact FlowGraph.conn_refl _ _
      · have hd := dropLast_mem_nodeSet p.2 h
        let y : C.Vtx := Sum.inl ⟨p.1.dropLast, mem_union_left _ hd⟩
        have hy : C.etgt (Sum.inl p) = C.esrc y := by
          simp [etgt, esrc, y, h, hd]
        have hlen : C.vlen y < n := by
          rw [← hn]
          simp only [vlen, y, List.length_dropLast]
          have := List.length_pos_iff.mpr h
          omega
        rw [hy]
        exact FlowGraph.conn_trans (C.conn_esrc_etgt f y) (IH _ hlen y rfl)
    · by_cases h : p.1 = []
      · simp only [etgt, h, ↓reduceDIte]
        exact FlowGraph.conn_refl _ _
      · have hd := dropLast_mem_nodeSet p.2 h
        let y : C.Vtx := Sum.inr ⟨p.1.dropLast, mem_union_left _ hd⟩
        have hy : C.etgt (Sum.inr p) = C.esrc y := by
          simp [etgt, esrc, y, h, hd]
        have hlen : C.vlen y < n := by
          rw [← hn]
          simp only [vlen, y, List.length_dropLast]
          have := List.length_pos_iff.mpr h
          omega
        rw [hy]
        exact FlowGraph.conn_trans (C.conn_esrc_etgt f y) (IH _ hlen y rfl)

theorem conn_root {m : ℕ} (f : Fin m ≃ C.Vtx) (w : C.MVert) :
    FlowGraph.Conn (C.esrc ∘ f) (C.etgt ∘ f) Set.univ w C.rootVert := by
  have hx : ∀ x : C.Vtx,
      FlowGraph.Conn (C.esrc ∘ f) (C.etgt ∘ f) Set.univ (C.esrc x) C.rootVert :=
    fun x ↦ FlowGraph.conn_trans (C.conn_esrc_etgt f x) (C.conn_etgt_root f _ x rfl)
  rcases w with (v | v) | (m | ⟨⟩)
  · have := hx (Sum.inl ⟨v.1, mem_union_left _ v.2⟩)
    rwa [(C.esrc_eq_nodeLeft_iff _ v).mpr rfl] at this
  · have := hx (Sum.inr ⟨v.1, mem_union_left _ v.2⟩)
    rwa [(C.esrc_eq_nodeRight_iff _ v).mpr rfl] at this
  · have := hx (C.leafVtx m.1)
    rwa [esrc_leafVtx, (C.pairOf_eq_iff _ _).mpr (Or.inl rfl)] at this
  · exact FlowGraph.conn_refl _ _

/-- The momentum graph is connected. -/
theorem conn_univ {m : ℕ} (f : Fin m ≃ C.Vtx) (w w' : C.MVert) :
    FlowGraph.Conn (C.esrc ∘ f) (C.etgt ∘ f) Set.univ w w' :=
  FlowGraph.conn_trans (C.conn_root f w) (FlowGraph.conn_symm (C.conn_root f w'))

/-- The momentum graph has `n(C) + (2n(C) + 1) + 1 = 3n(C) + 2` vertices. -/
theorem card_mvert : Fintype.card C.MVert = 3 * Fintype.card C.Node + 2 := by
  rw [Fintype.card_sum, Fintype.card_sum (α := C.PosLeaf), card_posLeaf, Fintype.card_unit]
  ring

/-- The couple has `|𝒩(C) ⊔ ℒ(C)| = 5n(C) + 2` vertices. -/
theorem card_vtx : Fintype.card C.Vtx = 5 * Fintype.card C.Node + 2 := by
  have hT : ∀ T : LabelledTree, Fintype.card ↥T.vtxSet = 5 * T.numNodes + 1 := fun T ↦ by
    rw [Fintype.card_coe, vtxSet, card_union_of_disjoint (disjoint_nodeSet_leafSet T),
      card_nodeSet, card_leafSet, numLeaves_eq_four_mul_add_one]
    ring
  rw [Fintype.card_sum, hT, hT, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe,
    card_nodeSet, card_nodeSet]
  ring

end Couple

end WaveTurbulence
