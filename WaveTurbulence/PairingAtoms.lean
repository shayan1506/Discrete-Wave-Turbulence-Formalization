/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.CutRankMismatch

/-!
# Selected pairs, signatures and atoms

This file formalizes the first step of the proof of Lemma 3.14 (pairing count by rank) of the
paper: the selected sets `Off(u) ⊔ Off(v)` are laminar, and removing from each its maximal proper
selected subsets, and the maximal selected sets from `ℒ(C)`, gives `s + 1` nonempty atoms.

A *pair pattern* `(Sel, p)` selects pairs `(𝔫, i)` of children `𝔫ᵢ`, `𝔫_{p(i)}`, disjoint at
each node (`Couple.ValidPat`); `S_t = Off(𝔫ᵢ) ⊔ Off(𝔫_{p(i)})` (`Couple.selSet`).
* `psig l` is the signature of a leaf: the selected pairs whose set contains `l`.
* `exists_escape`: at every node some child lies in no selected pair.
* `exists_marked_leaf'`: for each `t ∈ Sel` some leaf has `t` in its signature, and otherwise only
  pairs at strict ancestors.
* `exists_free_leaf'`: some leaf has empty signature.
* `Couple.atom l` is the deepest pair of the signature (`none` if empty). Leaves with the same
  atom have the same signature (`psig_eq_of_atom_eq`), and every `x : Option Sel` is an atom
  (`exists_atom_eq`). The atoms are the fibres of `atom`, `s + 1` in number.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree Finset

namespace Couple

variable (C : Couple)

/-- A valid pair pattern: the pairs `{i, p(i)}` are proper and pairwise disjoint at each node. -/
def ValidPat (sel : Finset (C.Node × Fin 5)) (par : C.Node → Fin 5 → Fin 5) : Prop :=
  (∀ t ∈ sel, par t.1 t.2 ≠ t.2) ∧
    ∀ t ∈ sel, ∀ t' ∈ sel, t.1 = t'.1 → t ≠ t' →
      t.2 ≠ par t'.1 t'.2 ∧ par t.1 t.2 ≠ t'.2 ∧ par t.1 t.2 ≠ par t'.1 t'.2

/-- The selected set `S_t = Off(𝔫ᵢ) ⊔ Off(𝔫_{p(i)})` of a pair `t = (𝔫, i)`. -/
def selSet (par : C.Node → Fin 5 → Fin 5) (t : C.Node × Fin 5) :
    Finset (CoupleLeaf C.T C.T') :=
  C.leavesBelow (C.child t.1 t.2) ∪ C.leavesBelow (C.child t.1 (par t.1 t.2))

/-- The signature of a leaf: the selected pairs whose set contains it. -/
def psig (sel : Finset (C.Node × Fin 5)) (par : C.Node → Fin 5 → Fin 5)
    (l : CoupleLeaf C.T C.T') : Finset (C.Node × Fin 5) :=
  sel.filter fun t ↦ l ∈ C.selSet par t

variable {C}

theorem mem_psig {sel : Finset (C.Node × Fin 5)} {par : C.Node → Fin 5 → Fin 5}
    {l : CoupleLeaf C.T C.T'} {t : C.Node × Fin 5} :
    t ∈ C.psig sel par l ↔ t ∈ sel ∧ (l ∈ C.leavesBelow (C.child t.1 t.2) ∨
      l ∈ C.leavesBelow (C.child t.1 (par t.1 t.2))) := by
  simp [psig, selSet]

/-! ### Escape children and descents -/

/-- At every node some child lies in no selected pair. -/
theorem exists_escape {sel : Finset (C.Node × Fin 5)} {par : C.Node → Fin 5 → Fin 5}
    (hv : C.ValidPat sel par) (w : C.Node) :
    ∃ c : Fin 5, ∀ t ∈ sel, t.1 = w → c ≠ t.2 ∧ c ≠ par t.1 t.2 := by
  classical
  set P := sel.filter fun t ↦ t.1 = w
  set U := P.biUnion fun t ↦ ({t.2, par t.1 t.2} : Finset (Fin 5))
  have hcardU : U.card = 2 * P.card := by
    rw [card_biUnion]
    · rw [sum_congr rfl fun t ht ↦ card_pair (hv.1 t (mem_filter.mp ht).1).symm, sum_const,
        smul_eq_mul, mul_comm]
    · intro t ht t' ht' hne
      obtain ⟨htS, hw⟩ := mem_filter.mp ht
      obtain ⟨ht'S, hw'⟩ := mem_filter.mp ht'
      obtain ⟨h1, h2, h3⟩ := hv.2 t htS t' ht'S (hw.trans hw'.symm) hne
      have h0 : t.2 ≠ t'.2 := by
        intro h
        exact hne (Prod.ext (hw.trans hw'.symm) h)
      rw [Function.onFun, disjoint_left]
      intro x hx hx'
      simp only [mem_insert, mem_singleton] at hx hx'
      rcases hx with rfl | rfl <;> rcases hx' with h | h
      · exact h0 h
      · exact h1 h
      · exact h2 h
      · exact h3 h
  have hU5 : U.card ≤ 5 := (card_le_univ U).trans (by simp)
  have hU4 : U.card < 5 := by omega
  obtain ⟨c, hc⟩ : ∃ c : Fin 5, c ∉ U := by
    by_contra h
    push Not at h
    have : (univ : Finset (Fin 5)) ⊆ U := fun c _ ↦ h c
    have := card_le_card this
    simp at this
    omega
  refine ⟨c, fun t ht hw ↦ ?_⟩
  have hmem : t ∈ P := mem_filter.mpr ⟨ht, hw⟩
  constructor
  · rintro rfl
    exact hc (mem_biUnion.mpr ⟨t, hmem, by simp⟩)
  · rintro rfl
    exact hc (mem_biUnion.mpr ⟨t, hmem, by simp⟩)

/-- **Descent** following a prescribed child at every node. -/
theorem exists_descent' (esc : C.Node → Fin 5) (x : C.Vtx) :
    ∃ l, l ∈ C.leavesBelow x ∧ ∀ w : C.Node, w.isLeft = x.isLeft → C.vpos x <+: C.npos w →
      ∀ i, l ∈ C.leavesBelow (C.child w i) → i = esc w := by
  classical
  rcases x with p | p
  · let ch : List (Fin 5) → Fin 5 := fun q ↦
      if h : q ∈ C.T.nodeSet then esc (Sum.inl ⟨q, h⟩) else 0
    obtain ⟨l, hl, hpl, hdesc⟩ := C.T.exists_descent_leaf ch p.2
    refine ⟨Sum.inl ⟨l, hl⟩, C.mem_leavesBelow_inl.mpr ⟨_, rfl, hpl⟩, ?_⟩
    rintro (w | w) hside hpw i hli
    · have := hdesc w.1 w.2 hpw i (by simpa [C.mem_leavesBelow_iff, lpos] using hli)
      simpa [ch, w.2] using this
    · simp at hside
  · let ch : List (Fin 5) → Fin 5 := fun q ↦
      if h : q ∈ C.T'.nodeSet then esc (Sum.inr ⟨q, h⟩) else 0
    obtain ⟨l, hl, hpl, hdesc⟩ := C.T'.exists_descent_leaf ch p.2
    refine ⟨Sum.inr ⟨l, hl⟩, C.mem_leavesBelow_inr.mpr ⟨_, rfl, hpl⟩, ?_⟩
    rintro (w | w) hside hpw i hli
    · simp at hside
    · have := hdesc w.1 w.2 hpw i (by simpa [C.mem_leavesBelow_iff, lpos] using hli)
      simpa [ch, w.2] using this

/-- The escape function of a valid pattern. -/
def escFun {sel : Finset (C.Node × Fin 5)} {par : C.Node → Fin 5 → Fin 5}
    (hv : C.ValidPat sel par) (w : C.Node) : Fin 5 :=
  (exists_escape hv w).choose

theorem escFun_spec {sel : Finset (C.Node × Fin 5)} {par : C.Node → Fin 5 → Fin 5}
    (hv : C.ValidPat sel par) {t : C.Node × Fin 5} (ht : t ∈ sel) :
    escFun hv t.1 ≠ t.2 ∧ escFun hv t.1 ≠ par t.1 t.2 :=
  (exists_escape hv t.1).choose_spec t ht rfl

/-- A leaf in a selected pair at `w` lies below a child `𝔫_a` of `w` with `a` in the pair. -/
theorem exists_index_of_mem_psig {sel : Finset (C.Node × Fin 5)} {par : C.Node → Fin 5 → Fin 5}
    {l : CoupleLeaf C.T C.T'} {t : C.Node × Fin 5} (h : t ∈ C.psig sel par l) :
    ∃ a, (a = t.2 ∨ a = par t.1 t.2) ∧ l ∈ C.leavesBelow (C.child t.1 a) := by
  rcases (mem_psig.mp h).2 with h | h
  · exact ⟨_, Or.inl rfl, h⟩
  · exact ⟨_, Or.inr rfl, h⟩

/-- **Marked leaves**: for every selected pair `t`, some leaf has `t` in its signature and
otherwise only pairs at strict ancestors of the node of `t`. -/
theorem exists_marked_leaf' {sel : Finset (C.Node × Fin 5)} {par : C.Node → Fin 5 → Fin 5}
    (hv : C.ValidPat sel par) {t : C.Node × Fin 5} (ht : t ∈ sel) :
    ∃ l, t ∈ C.psig sel par l ∧ ∀ t' ∈ C.psig sel par l, t' = t ∨ C.NodeAnc t'.1 t.1 := by
  obtain ⟨w, i⟩ := t
  obtain ⟨l, hlx, hdesc⟩ := exists_descent' (escFun hv) (C.child w i)
  refine ⟨l, mem_psig.mpr ⟨ht, Or.inl hlx⟩, ?_⟩
  rintro ⟨w', j'⟩ hwj
  have ht' := (mem_psig.mp hwj).1
  obtain ⟨a, ha, hla⟩ := exists_index_of_mem_psig hwj
  have hesc := escFun_spec hv ht'
  have ha4 : a ≠ escFun hv w' := by
    rcases ha with rfl | rfl
    · exact hesc.1.symm
    · exact hesc.2.symm
  rw [C.mem_leavesBelow_iff] at hlx hla
  simp only [isLeft_child, vpos_child] at hlx hla
  have hside : w'.isLeft = w.isLeft := hla.1.symm.trans hlx.1
  by_cases hc : C.npos w ++ [i] <+: C.npos w'
  · have := hdesc w' (by simpa using hside) (by simpa using hc) a
      ((C.mem_leavesBelow_iff).mpr ⟨by simpa using hla.1, by simpa using hla.2⟩)
    exact absurd this ha4
  · have hwl : C.npos w' <+: C.lpos l := (List.prefix_append _ _).trans hla.2
    have hlen : (C.npos w').length ≤ (C.npos w).length := by
      by_contra hlt
      exact hc (List.prefix_of_prefix_length_le hlx.2 hwl (by simp; omega))
    have hwv : C.npos w' <+: C.npos w :=
      List.prefix_of_prefix_length_le hwl ((List.prefix_append _ _).trans hlx.2) hlen
    by_cases heq : C.npos w' = C.npos w
    · have hw : w' = w := C.node_eq_of hside heq
      subst hw
      have hab : a = i := child_eq_of_prefix hla.2 hlx.2
      left
      by_contra hne
      obtain ⟨-, h2, -⟩ := hv.2 _ ht' _ ht rfl hne
      rcases ha with ha | ha
      · simp only at ha
        exact hne (by rw [← ha, hab])
      · simp only at ha h2
        exact h2 (by rw [← ha, hab])
    · exact Or.inr ⟨hside, hwv, heq⟩

/-- A leaf in no selected set. -/
theorem exists_free_leaf' {sel : Finset (C.Node × Fin 5)} {par : C.Node → Fin 5 → Fin 5}
    (hv : C.ValidPat sel par) : ∃ l, C.psig sel par l = ∅ := by
  obtain ⟨l, hl, hdesc⟩ := exists_descent' (escFun hv) C.rootL
  refine ⟨l, eq_empty_of_forall_notMem ?_⟩
  rintro ⟨w', j'⟩ hwj
  have ht' := (mem_psig.mp hwj).1
  obtain ⟨a, ha, hla⟩ := exists_index_of_mem_psig hwj
  have hesc := escFun_spec hv ht'
  have ha4 : a ≠ escFun hv w' := by
    rcases ha with rfl | rfl
    · exact hesc.1.symm
    · exact hesc.2.symm
  have h1 := (C.mem_leavesBelow_iff).mp hl
  have h2 := (C.mem_leavesBelow_iff).mp hla
  simp only [isLeft_child] at h2
  have hside : w'.isLeft = (C.rootL).isLeft := h2.1.symm.trans h1.1
  exact ha4 (hdesc w' hside (by simp [rootL]) a hla)

/-! ### Atoms -/

/-- Two selected pairs in the signature of a leaf have comparable nodes on the same side. -/
theorem psig_nodes_comparable {sel : Finset (C.Node × Fin 5)} {par : C.Node → Fin 5 → Fin 5}
    {l : CoupleLeaf C.T C.T'} {t t' : C.Node × Fin 5} (ht : t ∈ C.psig sel par l)
    (ht' : t' ∈ C.psig sel par l) (hlen : (C.npos t'.1).length ≤ (C.npos t.1).length) :
    t'.1.isLeft = t.1.isLeft ∧ C.npos t'.1 <+: C.npos t.1 := by
  obtain ⟨a, -, hla⟩ := exists_index_of_mem_psig ht
  obtain ⟨a', -, hla'⟩ := exists_index_of_mem_psig ht'
  rw [C.mem_leavesBelow_iff] at hla hla'
  simp only [isLeft_child, vpos_child] at hla hla'
  refine ⟨hla'.1.symm.trans hla.1, ?_⟩
  exact List.prefix_of_prefix_length_le ((List.prefix_append _ _).trans hla'.2)
    ((List.prefix_append _ _).trans hla.2) hlen

/-- Two selected pairs of the same depth in a signature coincide. -/
theorem psig_eq_of_length_eq {sel : Finset (C.Node × Fin 5)} {par : C.Node → Fin 5 → Fin 5}
    (hv : C.ValidPat sel par) {l : CoupleLeaf C.T C.T'} {t t' : C.Node × Fin 5}
    (ht : t ∈ C.psig sel par l) (ht' : t' ∈ C.psig sel par l)
    (hlen : (C.npos t'.1).length = (C.npos t.1).length) : t' = t := by
  obtain ⟨hs, hp⟩ := psig_nodes_comparable ht ht' hlen.le
  have hw : t'.1 = t.1 := C.node_eq_of hs (hp.eq_of_length hlen)
  by_contra hne
  obtain ⟨a, ha, hla⟩ := exists_index_of_mem_psig ht
  obtain ⟨a', ha', hla'⟩ := exists_index_of_mem_psig ht'
  rw [hw] at hla'
  have hab : a' = a := by
    rw [C.mem_leavesBelow_iff] at hla hla'
    simp only [vpos_child] at hla hla'
    exact child_eq_of_prefix hla'.2 hla.2
  obtain ⟨h1, h2, h3⟩ := hv.2 _ (mem_psig.mp ht').1 _ (mem_psig.mp ht).1 hw hne
  have h0 : t'.2 ≠ t.2 := fun h ↦ hne (Prod.ext hw h)
  rw [hw] at h2 h3 ha'
  rcases ha with ha | ha <;> rcases ha' with ha' | ha'
  · exact h0 (by rw [← ha', hab, ha])
  · exact h2 (by rw [← ha', hab, ha])
  · exact h1 (by rw [← ha', hab, ha])
  · exact h3 (by rw [← ha', hab, ha])

open Classical in
/-- The atom of a leaf: the deepest pair of its signature, or `none`. -/
def atom (sel : Finset (C.Node × Fin 5)) (par : C.Node → Fin 5 → Fin 5)
    (l : CoupleLeaf C.T C.T') : Option (C.Node × Fin 5) :=
  if h : (C.psig sel par l).Nonempty then
    some (exists_max_image (C.psig sel par l) (fun t ↦ (C.npos t.1).length) h).choose
  else none

theorem atom_eq_none_iff {sel : Finset (C.Node × Fin 5)} {par : C.Node → Fin 5 → Fin 5}
    {l : CoupleLeaf C.T C.T'} : C.atom sel par l = none ↔ C.psig sel par l = ∅ := by
  unfold atom
  split_ifs with h
  · simp only [false_iff]
    exact h.ne_empty
  · simpa [not_nonempty_iff_eq_empty] using h

theorem atom_spec {sel : Finset (C.Node × Fin 5)} {par : C.Node → Fin 5 → Fin 5}
    {l : CoupleLeaf C.T C.T'} {t : C.Node × Fin 5} (h : C.atom sel par l = some t) :
    t ∈ C.psig sel par l ∧ ∀ t' ∈ C.psig sel par l, (C.npos t'.1).length ≤ (C.npos t.1).length := by
  unfold atom at h
  split_ifs at h with hne
  · obtain ⟨h1, h2⟩ := (exists_max_image (C.psig sel par l) (fun t ↦ (C.npos t.1).length)
      hne).choose_spec
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨h1, h2⟩

theorem atom_eq_some {sel : Finset (C.Node × Fin 5)} {par : C.Node → Fin 5 → Fin 5}
    (hv : C.ValidPat sel par) {l : CoupleLeaf C.T C.T'} {t : C.Node × Fin 5}
    (ht : t ∈ C.psig sel par l)
    (hmax : ∀ t' ∈ C.psig sel par l, (C.npos t'.1).length ≤ (C.npos t.1).length) :
    C.atom sel par l = some t := by
  have hne : (C.psig sel par l).Nonempty := ⟨t, ht⟩
  cases h : C.atom sel par l with
  | none => exact absurd (atom_eq_none_iff.mp h) hne.ne_empty
  | some t' =>
    obtain ⟨h1, h2⟩ := atom_spec h
    congr 1
    exact psig_eq_of_length_eq hv ht h1 (le_antisymm (hmax t' h1) (h2 t ht))

/-- **Leaves with the same atom have the same signature.** -/
theorem psig_eq_of_atom_eq {sel : Finset (C.Node × Fin 5)} {par : C.Node → Fin 5 → Fin 5}
    (hv : C.ValidPat sel par) {l l' : CoupleLeaf C.T C.T'}
    (h : C.atom sel par l = C.atom sel par l') : C.psig sel par l = C.psig sel par l' := by
  cases ha : C.atom sel par l with
  | none =>
    rw [ha] at h
    rw [atom_eq_none_iff.mp ha, atom_eq_none_iff.mp h.symm]
  | some t =>
    rw [ha] at h
    -- one inclusion, for any two leaves with atom `t`
    have key : ∀ {l₁ l₂ : CoupleLeaf C.T C.T'}, C.atom sel par l₁ = some t →
        C.atom sel par l₂ = some t → C.psig sel par l₁ ⊆ C.psig sel par l₂ := by
      intro l₁ l₂ h₁ h₂ t' ht'
      obtain ⟨ht₁, hmax₁⟩ := atom_spec h₁
      obtain ⟨ht₂, -⟩ := atom_spec h₂
      obtain ⟨hs, hp⟩ := psig_nodes_comparable ht₁ ht' (hmax₁ t' ht')
      by_cases heq : C.npos t'.1 = C.npos t.1
      · have := psig_eq_of_length_eq hv ht₁ ht' (by rw [heq])
        rw [this]
        exact ht₂
      · refine mem_psig.mpr ⟨(mem_psig.mp ht').1, ?_⟩
        obtain ⟨a', ha', hla'⟩ := exists_index_of_mem_psig ht'
        obtain ⟨a₁, -, hla₁⟩ := exists_index_of_mem_psig ht₁
        obtain ⟨a₂, -, hla₂⟩ := exists_index_of_mem_psig ht₂
        rw [C.mem_leavesBelow_iff] at hla' hla₁ hla₂
        simp only [isLeft_child, vpos_child] at hla' hla₁ hla₂
        -- the child of `t'.1` towards `t.1`
        obtain ⟨r, hr⟩ := hp
        have hr0 : r ≠ [] := fun h0 ↦ heq (by rw [← hr, h0, List.append_nil])
        obtain ⟨b, r', rfl⟩ := List.exists_cons_of_ne_nil hr0
        have hb1 : C.npos t'.1 ++ [b] <+: C.npos t.1 := ⟨r', by rw [← hr]; simp⟩
        have hab : a' = b := child_eq_of_prefix hla'.2
          (hb1.trans ((List.prefix_append _ _).trans hla₁.2))
        have hl₂ : C.npos t'.1 ++ [a'] <+: C.lpos l₂ := by
          rw [hab]
          exact hb1.trans ((List.prefix_append _ _).trans hla₂.2)
        have hside₂ : l₂.isLeft = t'.1.isLeft := hla₂.1.trans hs.symm
        rcases ha' with h' | h'
        · left
          rw [C.mem_leavesBelow_iff]
          simp only [isLeft_child, vpos_child]
          exact ⟨hside₂, by rw [← h']; exact hl₂⟩
        · right
          rw [C.mem_leavesBelow_iff]
          simp only [isLeft_child, vpos_child]
          exact ⟨hside₂, by rw [← h']; exact hl₂⟩
    exact Subset.antisymm (key ha h.symm) (key h.symm ha)

/-- Every `x : Option Sel` is an atom. -/
theorem exists_atom_eq {sel : Finset (C.Node × Fin 5)} {par : C.Node → Fin 5 → Fin 5}
    (hv : C.ValidPat sel par) (x : Option sel) :
    ∃ l, C.atom sel par l = x.map Subtype.val := by
  cases x with
  | none =>
    obtain ⟨l, hl⟩ := exists_free_leaf' hv
    exact ⟨l, atom_eq_none_iff.mpr hl⟩
  | some t =>
    obtain ⟨l, htl, hanc⟩ := exists_marked_leaf' hv t.2
    refine ⟨l, atom_eq_some hv htl fun t' ht' ↦ ?_⟩
    rcases hanc t' ht' with rfl | h
    · exact le_rfl
    · exact h.2.1.length_le

theorem atom_mem {sel : Finset (C.Node × Fin 5)} {par : C.Node → Fin 5 → Fin 5}
    {l : CoupleLeaf C.T C.T'} {t : C.Node × Fin 5} (h : C.atom sel par l = some t) : t ∈ sel :=
  (mem_psig.mp (atom_spec h).1).1

end Couple

end WaveTurbulence
