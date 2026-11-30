/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.ChangeOfVariables

/-!
# The degree identities of Proposition 3.5

Let `<_f` be a total order on `𝒩(C) ⊔ ℒ(C)` compatible with parentality, with enumeration `f`, and
let `𝒩_{<_f}(C)` be a set of basis vertices with the properties of the three bullets of
Proposition 3.5.
* The degree of a node is `j_𝔫 = |B_𝔫|` with `B_𝔫 = C(𝔫) ∩ 𝒩_{<_f}(C)`, where `C(𝔫)` are its
  children (`degree`).
* `𝒫_i = {𝔫 | j_𝔫 = i}` (`degClass`).

**The remaining claims of Proposition 3.5** (`degree_identities`).
* Exactly one root of `C` lies in `𝒩_{<_f}(C)`.
* `𝒫_5 = ∅`, i.e. `j_𝔫 ≤ 4` for every node.
* `∑_{i=1}^4 i |𝒫_i| = 2n(C)`, i.e. `∑_𝔫 j_𝔫 = 2n(C)` (eq. (3.10)).

They hold for every set with the properties of the three bullets, so no particular choice of
`𝒩_{<_f}(C)` is needed.
-/

@[expose] public section

namespace WaveTurbulence

open LabelledTree Finset

namespace Couple

variable (C : Couple)

/-- The parentality order on vertices: `vtxLE 𝔳 𝔳'` iff `𝔳'` is `𝔳` or an ancestor of `𝔳`. -/
def vtxLE : C.Vtx → C.Vtx → Prop
  | Sum.inl p, Sum.inl q => q.1 <+: p.1
  | Sum.inr p, Sum.inr q => q.1 <+: p.1
  | _, _ => False

/-- The vertex of a node. -/
def nodeVtx : C.Node → C.Vtx
  | Sum.inl v => Sum.inl ⟨v.1, mem_union_left _ v.2⟩
  | Sum.inr v => Sum.inr ⟨v.1, mem_union_left _ v.2⟩

/-- The `i`-th child of a node. -/
def child : C.Node → Fin 5 → C.Vtx
  | Sum.inl v, i => Sum.inl ⟨v.1 ++ [i], append_mem_vtxSet v.2 i⟩
  | Sum.inr v, i => Sum.inr ⟨v.1 ++ [i], append_mem_vtxSet v.2 i⟩

/-- The children `C(𝔫)` of a node. -/
def children (n : C.Node) : Finset C.Vtx := univ.image (C.child n)

/-- The left root `r_C`. -/
def rootL : C.Vtx := Sum.inl ⟨[], C.T.nil_mem_vtxSet⟩

/-- The right root `r_C'`. -/
def rootR : C.Vtx := Sum.inr ⟨[], C.T'.nil_mem_vtxSet⟩

/-- The roots `ℛ(C)` of the two trees. -/
def roots : Finset C.Vtx := {C.rootL, C.rootR}

variable {C}

/-- The degree `j_𝔫 = |C(𝔫) ∩ 𝒩|` of a node, for a set `𝒩` of basis vertices. -/
def degree (N : Finset C.Vtx) (n : C.Node) : ℕ := (C.children n ∩ N).card

/-- The class `𝒫_i = {𝔫 ∈ 𝒩(C) | j_𝔫 = i}`. -/
def degClass (N : Finset C.Vtx) (i : ℕ) : Finset C.Node := univ.filter fun n ↦ degree N n = i

variable (C)

/-! ### Children and parents -/

theorem rootL_ne_rootR : C.rootL ≠ C.rootR := by simp [rootL, rootR]

theorem child_injective (n : C.Node) : Function.Injective (C.child n) := by
  rcases n with v | v <;> intro i j h <;> simpa [child] using h

theorem card_children (n : C.Node) : (C.children n).card = 5 := by
  rw [children, card_image_of_injective _ (C.child_injective n), card_univ, Fintype.card_fin]

theorem child_eq_child_iff {n n' : C.Node} {i j : Fin 5} :
    C.child n i = C.child n' j ↔ n = n' ∧ i = j := by
  constructor
  · rcases n with v | v <;> rcases n' with v' | v' <;> intro h <;>
      simp only [child, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Subtype.mk.injEq] at h
    · obtain ⟨h1, h2⟩ := List.append_inj' h rfl
      simp only [List.cons.injEq, and_true] at h2
      exact ⟨congrArg Sum.inl (Subtype.ext h1), h2⟩
    · obtain ⟨h1, h2⟩ := List.append_inj' h rfl
      simp only [List.cons.injEq, and_true] at h2
      exact ⟨congrArg Sum.inr (Subtype.ext h1), h2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem child_ne_nodeVtx (n : C.Node) (i : Fin 5) : C.child n i ≠ C.nodeVtx n := by
  rcases n with v | v <;> intro h <;> simpa [child, nodeVtx, vlen] using congrArg C.vlen h

theorem vtxLE_child (n : C.Node) (i : Fin 5) : C.vtxLE (C.child n i) (C.nodeVtx n) := by
  rcases n with v | v <;> exact List.prefix_append _ _

theorem child_not_mem_roots (n : C.Node) (i : Fin 5) : C.child n i ∉ C.roots := by
  rcases n with v | v <;> simp [child, roots, rootL, rootR]

/-- Every vertex other than the two roots is a child of a node. -/
theorem exists_child_of_not_mem_roots {x : C.Vtx} (hx : x ∉ C.roots) :
    ∃ n i, x = C.child n i := by
  rcases x with p | p
  · have h : p.1 ≠ [] := fun h ↦ hx (by simp [roots, rootL, ← h])
    obtain ⟨i, hi⟩ := (dropLast_eq_iff h).mp rfl
    exact ⟨Sum.inl ⟨p.1.dropLast, dropLast_mem_nodeSet p.2 h⟩, i, congrArg Sum.inl (Subtype.ext hi)⟩
  · have h : p.1 ≠ [] := fun h ↦ hx (by simp [roots, rootR, ← h])
    obtain ⟨i, hi⟩ := (dropLast_eq_iff h).mp rfl
    exact ⟨Sum.inr ⟨p.1.dropLast, dropLast_mem_nodeSet p.2 h⟩, i, congrArg Sum.inr (Subtype.ext hi)⟩

/-- `∑_𝔫 j_𝔫 = |𝒩 \ ℛ(C)|`: every non-root vertex is a child of exactly one node. -/
theorem sum_degree (N : Finset C.Vtx) :
    ∑ n, degree N n = (N.filter (· ∉ C.roots)).card := by
  classical
  have hU : univ.biUnion (fun n ↦ C.children n ∩ N) = N.filter (· ∉ C.roots) := by
    ext x
    simp only [mem_biUnion, mem_univ, true_and, mem_inter, mem_filter, children, mem_image]
    constructor
    · rintro ⟨n, ⟨i, -, rfl⟩, hx⟩
      exact ⟨hx, C.child_not_mem_roots n i⟩
    · rintro ⟨hx, hr⟩
      obtain ⟨n, i, rfl⟩ := C.exists_child_of_not_mem_roots hr
      exact ⟨n, ⟨i, rfl⟩, hx⟩
  rw [← hU, card_biUnion]
  · rfl
  · intro n _ n' _ hnn'
    simp only [Function.onFun, disjoint_left, mem_inter, children, mem_image, mem_univ,
      true_and]
    rintro _ ⟨⟨i, rfl⟩, -⟩ ⟨⟨j, hj⟩, -⟩
    exact hnn' (C.child_eq_child_iff.mp hj).1.symm

theorem degree_le_five (N : Finset C.Vtx) (n : C.Node) : degree N n ≤ 5 :=
  (card_le_card inter_subset_left).trans (C.card_children n).le

/-! ### Momenta of nodes and roots -/

variable (d : ℕ)

/-- `K_C(𝔫) = ∑_{𝔫' ∈ C(𝔫)} K_C(𝔫')`. -/
theorem momentum_nodeVtx (n : C.Node) :
    C.momentum d (C.nodeVtx n) = ∑ i, C.momentum d (C.child n i) := by
  simp only [momentum_eq_realize, ← map_sum]
  rcases n with v | v
  · exact congrArg (C.realize d) (C.kirchhoff_node_left v)
  · exact congrArg (C.realize d) (C.kirchhoff_node_right v)

/-- `K_C(r_C) + K_C(r_C') = 0`. -/
theorem momentum_rootL_add_rootR : C.momentum d C.rootL + C.momentum d C.rootR = 0 := by
  rw [momentum_eq_realize, momentum_eq_realize, ← map_add]
  change C.realize d (C.kcoeff (Sum.inl ⟨[], C.T.nil_mem_vtxSet⟩) +
    C.kcoeff (Sum.inr ⟨[], C.T'.nil_mem_vtxSet⟩)) = 0
  rw [kirchhoff_root, map_zero]

/-- For `d ≥ 1`, `K_C(r_C) ≠ 0`: some pair of leaves joins the two trees. -/
theorem momentum_rootL_ne_zero (hd : 0 < d) : C.momentum d C.rootL ≠ 0 := by
  classical
  intro h0
  set F : Finset (CoupleLeaf C.T C.T') := univ.map Function.Embedding.inl with hF
  have hzero : ∀ κ : C.Decoration d, ∑ l ∈ F, C.leafWave κ l = 0 := by
    intro κ
    have h := C.momentum_inl_apply d κ ⟨[], C.T.nil_mem_vtxSet⟩
    change C.momentum d C.rootL _ = _ at h
    rw [h0, LinearMap.zero_apply] at h
    have h' : C.nodeWaveLeft κ [] = 0 := by
      funext j
      have := congrFun h j
      simp only [Pi.zero_apply] at this
      exact_mod_cast this.symm
    rw [← h']
    simp [hF, nodeWaveLeft]
  have himage := (C.sum_leafWave_eq_zero_iff hd F).mp hzero
  have hmemF : ∀ x : CoupleLeaf C.T C.T', x ∈ F ↔ x.isLeft := by
    intro x
    rcases x with x | x <;> simp [hF]
  have hσF : ∀ x, x ∈ F → C.σ x ∈ F := fun x hx ↦ himage ▸ mem_image_of_mem C.σ hx
  obtain ⟨l, hl⟩ := C.exists_cross
  by_cases hleft : l.1.isLeft
  · have := (hmemF _).mp (hσF _ ((hmemF _).mpr hleft))
    exact hl (by rw [this, hleft])
  · have hσ : (C.σ l.1).isLeft := by
      cases h : (C.σ l.1).isLeft
      · exact absurd (by rw [h]; simpa using hleft) hl
      · rfl
    have := (hmemF _).mp (hσF _ ((hmemF _).mpr hσ))
    rw [C.σ_involutive] at this
    exact hleft this

theorem momentum_root_ne_zero (hd : 0 < d) {r : C.Vtx} (hr : r ∈ C.roots) :
    C.momentum d r ≠ 0 := by
  rcases mem_insert.mp hr with rfl | hr
  · exact C.momentum_rootL_ne_zero d hd
  · rw [mem_singleton.mp hr]
    have := C.momentum_rootL_add_rootR d
    intro h0
    rw [h0, add_zero] at this
    exact C.momentum_rootL_ne_zero d hd this

variable {C d}

/-- Coefficients with respect to a linearly independent family are unique. -/
theorem coeff_eq_of_sum_eq {N : Finset C.Vtx}
    (hli : LinearIndependent ℝ (fun v : N ↦ C.momentum d v.1)) {a b : C.Vtx → ℝ}
    (h : ∑ v ∈ N, a v • C.momentum d v = ∑ v ∈ N, b v • C.momentum d v) {v : C.Vtx}
    (hv : v ∈ N) : a v = b v := by
  have h0 : ∑ x : N, (a x.1 - b x.1) • C.momentum d x.1 = 0 := by
    simp only [sub_smul, sum_sub_distrib]
    rw [sum_coe_sort N (fun x ↦ a x • C.momentum d x),
      sum_coe_sort N (fun x ↦ b x • C.momentum d x), h, sub_self]
  have := Fintype.linearIndependent_iff.mp hli _ h0 ⟨v, hv⟩
  exact sub_eq_zero.mp this

/-! ### The degree identities -/

/-- **The degree identities of Proposition 3.5.** Let `d ≥ 1` and let `f` enumerate
`𝒩(C) ⊔ ℒ(C)` compatibly with parentality. Let `𝒩` be a set of vertices with the properties of
the three bullets of Proposition 3.5: `|𝒩| = 2n(C) + 1`, `(K_C(𝔳))_{𝔳 ∈ 𝒩}` is linearly
independent, and every `K_C(𝔳)` is a signed combination of the `K_C(𝔳')` with `𝔳 ≤_f 𝔳' ∈ 𝒩`.
(The spanning property of the basis is not needed.) Then
* exactly one root of `C` lies in `𝒩`;
* `𝒫_5 = ∅`, i.e. `j_𝔫 ≤ 4` for every node;
* `∑_{i=1}^4 i |𝒫_i| = 2n(C)`, i.e. `∑_𝔫 j_𝔫 = 2n(C)` (eq. (3.10)). -/
theorem degree_identities (C : Couple) {d : ℕ} (hd : 0 < d)
    (f : Fin (5 * Fintype.card C.Node + 2) ≃ C.Vtx)
    (hf : ∀ a b, C.vtxLE a b → f.symm a ≤ f.symm b)
    (N : Finset C.Vtx)
    (hcard : N.card = 2 * Fintype.card C.Node + 1)
    (hli : LinearIndependent ℝ (fun v : N ↦ C.momentum d v.1))
    (hsigned : ∀ v : C.Vtx, ∃ s : C.Vtx → ℝ, (∀ v', s v' = -1 ∨ s v' = 0 ∨ s v' = 1) ∧
      C.momentum d v = ∑ v' ∈ N with f.symm v ≤ f.symm v', s v' • C.momentum d v') :
    (C.roots ∩ N).card = 1 ∧ degClass N 5 = ∅ ∧
      ∑ i ∈ Icc 1 4, i * (degClass N i).card = 2 * Fintype.card C.Node := by
  classical
  -- strict order between a child and its parent
  have hlt : ∀ n i, f.symm (C.child n i) < f.symm (C.nodeVtx n) := fun n i ↦
    lt_of_le_of_ne (hf _ _ (C.vtxLE_child n i))
      (fun h ↦ C.child_ne_nodeVtx n i (f.symm.injective h))
  -- the last vertex is a root
  set last : Fin (5 * Fintype.card C.Node + 2) := ⟨5 * Fintype.card C.Node + 1, by omega⟩
  have hlast : ∀ i, i ≤ last := fun i ↦ Fin.le_iff_val_le_val.mpr (by
    change i.val ≤ 5 * Fintype.card C.Node + 1
    have := i.2
    omega)
  set r := f last with hr
  have hrroot : r ∈ C.roots := by
    by_contra hnot
    obtain ⟨n, i, hni⟩ := C.exists_child_of_not_mem_roots hnot
    have h1 := hlt n i
    rw [← hni, hr, Equiv.symm_apply_apply] at h1
    exact absurd (hlast _) (not_le.mpr h1)
  -- the last root lies in `𝒩`
  have hrN : r ∈ N := by
    by_contra hrN
    obtain ⟨s, -, hs⟩ := hsigned r
    have hempty : N.filter (fun v' ↦ f.symm r ≤ f.symm v') = ∅ := by
      ext v'
      simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hv' hle
      have hrl : f.symm r = last := by rw [hr, Equiv.symm_apply_apply]
      have : f.symm v' = f.symm r := le_antisymm (hrl ▸ hlast _) hle
      exact hrN (f.symm.injective this ▸ hv')
    rw [hempty, sum_empty] at hs
    exact C.momentum_root_ne_zero d hd hrroot hs
  -- the other root does not
  have hroots : C.roots ∩ N = {r} := by
    ext x
    simp only [mem_inter, mem_singleton]
    constructor
    · rintro ⟨hx, hxN⟩
      by_contra hxr
      have hsum : C.momentum d r + C.momentum d x = 0 := by
        rcases mem_insert.mp hrroot with h | h <;> rcases mem_insert.mp hx with h' | h'
        · exact absurd (h'.trans h.symm) hxr
        · rw [h, mem_singleton.mp h', momentum_rootL_add_rootR]
        · rw [mem_singleton.mp h, h', add_comm, momentum_rootL_add_rootR]
        · exact absurd ((mem_singleton.mp h').trans (mem_singleton.mp h).symm) hxr
      have := coeff_eq_of_sum_eq (a := fun v ↦ if v = r ∨ v = x then 1 else 0) (b := 0) hli
        (by
          simp only [ite_smul, one_smul, zero_smul, Pi.zero_apply, sum_const_zero]
          rw [← sum_filter]
          have : N.filter (fun v ↦ v = r ∨ v = x) = {r, x} := by
            ext v
            simp only [mem_filter, mem_insert, mem_singleton]
            constructor
            · exact fun h ↦ h.2
            · rintro (rfl | rfl)
              · exact ⟨hrN, Or.inl rfl⟩
              · exact ⟨hxN, Or.inr rfl⟩
          rw [this, sum_pair (Ne.symm hxr), hsum]) hrN
      simp at this
    · rintro rfl
      exact ⟨hrroot, hrN⟩
  -- no node has five children in `𝒩`
  have hP5 : degClass N 5 = ∅ := by
    refine eq_empty_of_forall_notMem fun n hn ↦ ?_
    have h5 : (C.children n ∩ N).card = 5 := (mem_filter.mp hn).2
    have hsub : C.children n ⊆ N := by
      have := eq_of_subset_of_card_le (inter_subset_left (s₁ := C.children n) (s₂ := N))
        (by rw [h5, card_children])
      rw [← this]
      exact inter_subset_right
    obtain ⟨s, -, hs⟩ := hsigned (C.nodeVtx n)
    have hc0 : C.child n 0 ∈ N := hsub (mem_image_of_mem _ (mem_univ 0))
    have := coeff_eq_of_sum_eq (a := fun v ↦ if v ∈ C.children n then 1 else 0)
      (b := fun v ↦ if f.symm (C.nodeVtx n) ≤ f.symm v then s v else 0) hli
      (by
        simp only [ite_smul, one_smul, zero_smul]
        rw [← sum_filter, ← sum_filter, ← hs, filter_mem_eq_inter, inter_eq_right.mpr hsub,
          children, sum_image fun i _ j _ h ↦ C.child_injective n h, momentum_nodeVtx]) hc0
    have hc0' : ¬f.symm (C.nodeVtx n) ≤ f.symm (C.child n 0) := not_le.mpr (hlt n 0)
    simp [hc0', mem_image_of_mem _ (mem_univ (0 : Fin 5)), children] at this
  refine ⟨by rw [hroots, card_singleton], hP5, ?_⟩
  -- the counting identity
  have hdeg : ∑ n, degree N n = 2 * Fintype.card C.Node := by
    rw [C.sum_degree N]
    have hsplit := card_filter_add_card_filter_not (s := N) (· ∈ C.roots)
    have h1 : (N.filter (· ∈ C.roots)).card = 1 := by
      rw [filter_mem_eq_inter, inter_comm, hroots, card_singleton]
    omega
  have hfib : ∑ n, degree N n = ∑ i ∈ range 6, i * (degClass N i).card := by
    rw [← sum_fiberwise_of_maps_to (g := degree N) (t := range 6)
      fun n _ ↦ mem_range.mpr (Nat.lt_succ_of_le (C.degree_le_five N n))]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [degClass, sum_congr rfl fun n hn ↦ (mem_filter.mp hn).2, sum_const, smul_eq_mul,
      mul_comm]
  rw [hfib] at hdeg
  simp only [sum_range_succ, sum_range_zero, hP5, card_empty] at hdeg
  have hI : Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
  rw [hI, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  omega

end Couple

end WaveTurbulence
