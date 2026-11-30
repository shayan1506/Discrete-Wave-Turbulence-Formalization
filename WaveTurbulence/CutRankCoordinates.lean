/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.ResonantCount

/-!
# Coordinates for the weighted cut-rank estimate

This file sets up the coordinates used in Section 3.2 of the paper (the order `<_f` fixed before
Definition 3.9, on which Lemmas 3.11–3.13 rest).

For a node-time order `<'` with enumeration `e'`, the edges `e(𝔳)` of the momentum graph are
processed in the following order:
* the five child edges of each node consecutively, in the order `<'`: child `i` of the node
  `e'(a)` has index `5a + i`;
* then the two root edges, the left root first (the paper's order `<_f` lists the right root
  first).

This file defines this enumeration (`Couple.edgeEnum`) and shows that it is compatible with
parentality (`edgeEnum_compatible`).
-/

@[expose] public section

namespace WaveTurbulence

open LabelledTree Finset

namespace Couple

variable (C : Couple)

/-- Every vertex is a child `(𝔫, i)` of a unique node, or one of the two roots. -/
def childOrRootFun : (C.Node × Fin 5) ⊕ Fin 2 → C.Vtx
  | Sum.inl (v, i) => C.child v i
  | Sum.inr r => if r = 0 then C.rootL else C.rootR

theorem childOrRootFun_bijective : Function.Bijective C.childOrRootFun := by
  constructor
  · rintro (⟨v, i⟩ | r) (⟨v', i'⟩ | r') h
    · simp only [childOrRootFun] at h
      obtain ⟨rfl, rfl⟩ := C.child_eq_child_iff.mp h
      rfl
    · exfalso
      simp only [childOrRootFun] at h
      apply C.child_not_mem_roots v i
      rw [h]
      split_ifs <;> simp [roots]
    · exfalso
      simp only [childOrRootFun] at h
      apply C.child_not_mem_roots v' i'
      rw [← h]
      split_ifs <;> simp [roots]
    · simp only [childOrRootFun] at h
      congr 1
      fin_cases r <;> fin_cases r' <;> simp_all [C.rootL_ne_rootR, C.rootL_ne_rootR.symm]
  · intro x
    by_cases hx : x ∈ C.roots
    · rcases mem_insert.mp hx with rfl | hx
      · exact ⟨Sum.inr 0, by simp [childOrRootFun]⟩
      · rw [mem_singleton.mp hx]
        exact ⟨Sum.inr 1, by simp [childOrRootFun]⟩
    · obtain ⟨v, i, rfl⟩ := C.exists_child_of_not_mem_roots hx
      exact ⟨Sum.inl (v, i), rfl⟩

/-- The vertices as children or roots. -/
noncomputable def childOrRoot : (C.Node × Fin 5) ⊕ Fin 2 ≃ C.Vtx :=
  Equiv.ofBijective _ C.childOrRootFun_bijective

/-- The index of a child `(𝔫, i)` (`5 e'⁻¹(𝔫) + i`) or of a root (`5n`, `5n + 1`). -/
def edgeIndex (e' : Fin (Fintype.card C.Node) ≃ C.Node) :
    (C.Node × Fin 5) ⊕ Fin 2 ≃ Fin (5 * Fintype.card C.Node + 2) :=
  ((e'.symm.prodCongr (Equiv.refl (Fin 5))).sumCongr (Equiv.refl (Fin 2))).trans
    ((finProdFinEquiv.sumCongr (Equiv.refl (Fin 2))).trans
      (finSumFinEquiv.trans (finCongr (by ring))))

@[simp] theorem edgeIndex_inl_val (e' : Fin (Fintype.card C.Node) ≃ C.Node) (v : C.Node)
    (i : Fin 5) : (C.edgeIndex e' (Sum.inl (v, i))).val = 5 * (e'.symm v).val + i.val := by
  simp [edgeIndex, finProdFinEquiv]
  ring

@[simp] theorem edgeIndex_inr_val (e' : Fin (Fintype.card C.Node) ≃ C.Node) (r : Fin 2) :
    (C.edgeIndex e' (Sum.inr r)).val = 5 * Fintype.card C.Node + r.val := by
  simp [edgeIndex]

/-- **The edge enumeration** `f_{<'}`: child edges node by node in the order `<'`, then roots. -/
noncomputable def edgeEnum (e' : Fin (Fintype.card C.Node) ≃ C.Node) :
    Fin (5 * Fintype.card C.Node + 2) ≃ C.Vtx :=
  (C.childOrRoot.symm.trans (C.edgeIndex e')).symm

theorem edgeEnum_symm_child (e' : Fin (Fintype.card C.Node) ≃ C.Node) (v : C.Node)
    (i : Fin 5) : ((C.edgeEnum e').symm (C.child v i)).val = 5 * (e'.symm v).val + i.val := by
  have : C.childOrRoot.symm (C.child v i) = Sum.inl (v, i) :=
    C.childOrRoot.symm_apply_eq.mpr rfl
  simp [edgeEnum, this]

theorem edgeEnum_symm_rootL (e' : Fin (Fintype.card C.Node) ≃ C.Node) :
    ((C.edgeEnum e').symm C.rootL).val = 5 * Fintype.card C.Node := by
  have : C.childOrRoot.symm C.rootL = Sum.inr 0 :=
    C.childOrRoot.symm_apply_eq.mpr (by simp [childOrRoot, childOrRootFun])
  simp [edgeEnum, this]

theorem edgeEnum_symm_rootR (e' : Fin (Fintype.card C.Node) ≃ C.Node) :
    ((C.edgeEnum e').symm C.rootR).val = 5 * Fintype.card C.Node + 1 := by
  have : C.childOrRoot.symm C.rootR = Sum.inr 1 :=
    C.childOrRoot.symm_apply_eq.mpr (by simp [childOrRoot, childOrRootFun])
  simp [edgeEnum, this]

/-! ### Compatibility with parentality -/

@[simp] theorem vpos_nodeVtx (p : C.Node) : C.vpos (C.nodeVtx p) = C.npos p := by
  rcases p with p | p <;> rfl

@[simp] theorem isLeft_nodeVtx (p : C.Node) : (C.nodeVtx p).isLeft = p.isLeft := by
  rcases p with p | p <;> rfl

theorem vtxLE_iff {a b : C.Vtx} : C.vtxLE a b ↔ a.isLeft = b.isLeft ∧ C.vpos b <+: C.vpos a := by
  rcases a with a | a <;> rcases b with b | b <;> simp [vtxLE]

theorem nodeLE_iff {p q : C.Node} : C.nodeLE p q ↔ p.isLeft = q.isLeft ∧ C.npos q <+: C.npos p := by
  rcases p with p | p <;> rcases q with q | q <;> simp [nodeLE, LabelledTree.nodeLE]

theorem vtx_eq_of {a b : C.Vtx} (hs : a.isLeft = b.isLeft) (hp : C.vpos a = C.vpos b) : a = b := by
  rcases a with a | a <;> rcases b with b | b <;> simp at hs
  · exact congrArg Sum.inl (Subtype.ext hp)
  · exact congrArg Sum.inr (Subtype.ext hp)

theorem vpos_eq_nil_of_mem_roots {x : C.Vtx} (hx : x ∈ C.roots) : C.vpos x = [] := by
  rcases mem_insert.mp hx with rfl | hx
  · rfl
  · rw [mem_singleton.mp hx]
    rfl

theorem compatible_of_mem {e' : Fin (Fintype.card C.Node) ≃ C.Node}
    (he' : e' ∈ C.compatibleOrders) {a b : C.Node} (hab : C.nodeLE a b) :
    e'.symm a ≤ e'.symm b :=
  (mem_filter.mp he').2 a b hab

/-- Each child edge comes before the edge of its parent. -/
theorem edgeEnum_child_lt {e' : Fin (Fintype.card C.Node) ≃ C.Node}
    (he' : e' ∈ C.compatibleOrders) (p : C.Node) (i : Fin 5) :
    (C.edgeEnum e').symm (C.child p i) < (C.edgeEnum e').symm (C.nodeVtx p) := by
  rw [Fin.lt_def, edgeEnum_symm_child]
  have hp := (e'.symm p).2
  by_cases hr : C.nodeVtx p ∈ C.roots
  · rcases mem_insert.mp hr with h | h
    · rw [h, edgeEnum_symm_rootL]
      omega
    · rw [mem_singleton.mp h, edgeEnum_symm_rootR]
      omega
  · obtain ⟨q, i', hq⟩ := C.exists_child_of_not_mem_roots hr
    rw [hq, edgeEnum_symm_child]
    have hpos : C.npos p = C.npos q ++ [i'] := by
      have := congrArg C.vpos hq
      simpa using this
    have hside : p.isLeft = q.isLeft := by
      have := congrArg Sum.isLeft hq
      simpa using this
    have hle : C.nodeLE p q := C.nodeLE_iff.mpr ⟨hside, by rw [hpos]; exact List.prefix_append _ _⟩
    have hne : p ≠ q := by
      rintro rfl
      have := congrArg List.length hpos
      simp at this
    have hlt : e'.symm p < e'.symm q :=
      lt_of_le_of_ne (C.compatible_of_mem he' hle) (fun h ↦ hne (e'.symm.injective h))
    rw [Fin.lt_def] at hlt
    omega

/-- **Compatibility**: the edge enumeration lists descendants before ancestors. -/
theorem edgeEnum_compatible {e' : Fin (Fintype.card C.Node) ≃ C.Node}
    (he' : e' ∈ C.compatibleOrders) :
    ∀ a b, C.vtxLE a b → (C.edgeEnum e').symm a ≤ (C.edgeEnum e').symm b := by
  suffices h : ∀ k, ∀ a b, (C.vpos a).length = k → C.vtxLE a b →
      (C.edgeEnum e').symm a ≤ (C.edgeEnum e').symm b from fun a b ↦ h _ a b rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
    intro a b hk hab
    obtain ⟨hs, hpre⟩ := C.vtxLE_iff.mp hab
    by_cases heq : C.vpos b = C.vpos a
    · rw [C.vtx_eq_of hs heq.symm]
    · have hra : a ∉ C.roots := fun hr ↦ heq (by
        rw [C.vpos_eq_nil_of_mem_roots hr] at hpre ⊢
        exact List.prefix_nil.mp hpre)
      obtain ⟨p, i, rfl⟩ := C.exists_child_of_not_mem_roots hra
      simp only [vpos_child] at hpre heq hk
      have hbp : C.vpos b <+: C.npos p := by
        refine List.prefix_of_prefix_length_le hpre (List.prefix_append _ _) ?_
        have h1 := hpre.length_le
        have h2 : (C.vpos b).length ≠ (C.npos p ++ [i]).length := fun h ↦
          heq (List.IsPrefix.eq_of_length hpre h)
        simp at h1 h2 ⊢
        omega
      have hlen : (C.vpos (C.nodeVtx p)).length < k := by simp [← hk]
      have hab' : C.vtxLE (C.nodeVtx p) b :=
        C.vtxLE_iff.mpr ⟨by simpa using hs, by simpa using hbp⟩
      exact (C.edgeEnum_child_lt he' p i).le.trans (IH _ hlen _ _ rfl hab')

/-! ### Free coordinates -/

section Coordinates

variable {m : ℕ} (f : Fin m ≃ C.Vtx)

open Classical in
/-- The coefficient of the free coordinate `K_C(g)` in `K_C(v)`. -/
noncomputable def coord (v g : C.Vtx) : ℤ :=
  if v ∈ C.freeSet f then (if v = g then 1 else 0)
  else FlowGraph.cutCoeff (C.esrc ∘ f) (C.etgt ∘ f) (f.symm v) (f.symm g)

theorem coord_of_mem {v : C.Vtx} (hv : v ∈ C.freeSet f) (g : C.Vtx) :
    C.coord f v g = if v = g then 1 else 0 := by
  classical
  simp [coord, hv]

theorem coord_of_notMem {v : C.Vtx} (hv : v ∉ C.freeSet f) (g : C.Vtx) :
    C.coord f v g = FlowGraph.cutCoeff (C.esrc ∘ f) (C.etgt ∘ f) (f.symm v) (f.symm g) := by
  classical
  simp [coord, hv]

/-- Only free vertices `g` with `f⁻¹v ≤ f⁻¹g` occur. -/
theorem coord_ne_zero {v g : C.Vtx} (h : C.coord f v g ≠ 0) :
    g ∈ C.freeSet f ∧ f.symm v ≤ f.symm g := by
  classical
  by_cases hv : v ∈ C.freeSet f
  · rw [C.coord_of_mem f hv] at h
    split_ifs at h with hvg
    · subst hvg
      exact ⟨hv, le_rfl⟩
    · exact absurd rfl h
  · rw [C.coord_of_notMem f hv] at h
    have htree : FlowGraph.IsTree (C.esrc ∘ f) (C.etgt ∘ f) (f.symm v) := by
      by_contra hn
      exact hv (C.mem_freeSet.mpr hn)
    obtain ⟨h1, h2⟩ := FlowGraph.cutCoeff_ne_zero htree h
    exact ⟨C.mem_freeSet.mpr (by simpa using h1), h2⟩

/-- **Free coordinates**: `K_C(v) = ∑_g c(v, g) K_C(g)` (coefficient vectors). -/
theorem kcoeff_eq_sum_coord (v : C.Vtx) : C.kcoeff v = ∑ g, C.coord f v g • C.kcoeff g := by
  classical
  by_cases hv : v ∈ C.freeSet f
  · simp_rw [C.coord_of_mem f hv]
    simp
  · have htree : FlowGraph.IsTree (C.esrc ∘ f) (C.etgt ∘ f) (f.symm v) := by
      by_contra hn
      exact hv (C.mem_freeSet.mpr hn)
    have := FlowGraph.flow_eq_sum_cutCoeff (C.isKirchhoff f) htree
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
    rw [this, ← Equiv.sum_comp f.symm]
    simp_rw [C.coord_of_notMem f hv]
    simp

/-- The coefficients are unique on the free vertices. -/
theorem coord_unique {a b : C.Vtx → ℤ}
    (h : ∑ g ∈ C.freeSet f, a g • C.kcoeff g = ∑ g ∈ C.freeSet f, b g • C.kcoeff g)
    {g : C.Vtx} (hg : g ∈ C.freeSet f) : a g = b g := by
  have hli := (C.freeSet_spec 1 Nat.one_pos f).2.1
  have h0 : ∑ x : C.freeSet f, ((a x.1 - b x.1 : ℤ) : ℝ) • C.momentum 1 x.1 = 0 := by
    have hr := congrArg (C.realize 1) (sub_eq_zero.mpr h)
    rw [map_sub, map_zero, sub_eq_zero, realize_sum_zsmul, realize_sum_zsmul] at hr
    simp_rw [← momentum_eq_realize] at hr
    simp only [Int.cast_sub, sub_smul, sum_sub_distrib]
    rw [sum_coe_sort (C.freeSet f) (fun x ↦ (a x : ℝ) • C.momentum 1 x),
      sum_coe_sort (C.freeSet f) (fun x ↦ (b x : ℝ) • C.momentum 1 x), hr, sub_self]
  have h1 : ((a g - b g : ℤ) : ℝ) = 0 := Fintype.linearIndependent_iff.mp hli _ h0 ⟨g, hg⟩
  exact sub_eq_zero.mp (by exact_mod_cast h1)

end Coordinates

/-! ### Partners -/

theorem etgt_child (v : C.Node) (i : Fin 5) : C.etgt (C.child v i) = Sum.inl v := by
  rcases v with v | v
  · simp [child, etgt]
  · simp [child, etgt]

theorem kcoeff_nodeVtx (v : C.Node) : C.kcoeff (C.nodeVtx v) = ∑ i, C.kcoeff (C.child v i) := by
  rcases v with v | v
  · exact C.kirchhoff_node_left v
  · exact C.kirchhoff_node_right v

theorem coord_eq_sum_children {m : ℕ} (f : Fin m ≃ C.Vtx) (v : C.Node) {g : C.Vtx}
    (hg : g ∈ C.freeSet f) : C.coord f (C.nodeVtx v) g = ∑ i, C.coord f (C.child v i) g := by
  classical
  have hzero : ∀ (x h : C.Vtx), h ∉ C.freeSet f → C.coord f x h = 0 := fun x h hh ↦ by
    by_contra hne
    exact hh (C.coord_ne_zero f hne).1
  have hrestrict : ∀ x : C.Vtx,
      C.kcoeff x = ∑ h ∈ C.freeSet f, C.coord f x h • C.kcoeff h := fun x ↦ by
    rw [C.kcoeff_eq_sum_coord f x]
    exact (sum_subset (subset_univ _) fun h _ hh ↦ by rw [hzero x h hh, zero_smul]).symm
  have hk := C.kcoeff_nodeVtx v
  rw [hrestrict (C.nodeVtx v), sum_congr rfl fun i _ ↦ hrestrict (C.child v i)] at hk
  rw [sum_comm] at hk
  simp_rw [← sum_smul] at hk
  exact C.coord_unique f hk hg

/-- **Partners**: a free child edge `g` of a node `𝔫` has exactly one kept sibling with
coefficient `-1` on `K_C(g)`; all other siblings and `𝔫` have coefficient `0`. -/
theorem exists_partner {e' : Fin (Fintype.card C.Node) ≃ C.Node}
    (he' : e' ∈ C.compatibleOrders) {v : C.Node} {i : Fin 5}
    (hg : C.child v i ∈ C.freeSet (C.edgeEnum e')) :
    ∃ i', i' ≠ i ∧ C.child v i' ∉ C.freeSet (C.edgeEnum e') ∧
      C.coord (C.edgeEnum e') (C.child v i') (C.child v i) = -1 ∧
      ∀ i'', i'' ≠ i → i'' ≠ i' → C.coord (C.edgeEnum e') (C.child v i'') (C.child v i) = 0 := by
  classical
  set f := C.edgeEnum e'
  set g := C.child v i
  set src := C.esrc ∘ f
  set tgt := C.etgt ∘ f
  set c : Fin 5 → ℤ := fun i'' ↦ C.coord f (C.child v i'') g with hc
  -- the coefficient of the node vanishes
  have hnode : C.coord f (C.nodeVtx v) g = 0 := by
    by_contra hne
    have := (C.coord_ne_zero f hne).2
    exact absurd (C.edgeEnum_child_lt he' v i) (not_lt.mpr this)
  have hsum : ∑ i'', c i'' = 0 := by
    rw [← C.coord_eq_sum_children f v hg, hnode]
  have hci : c i = 1 := by
    simp only [hc, C.coord_of_mem f hg, ↓reduceIte, g]
  -- kept siblings have coefficient `0` or `-1`; free siblings `0`
  have htree : ∀ i'', C.child v i'' ∉ C.freeSet f →
      FlowGraph.IsTree src tgt (f.symm (C.child v i'')) := fun i'' hi ↦ by
    by_contra hn
    exact hi (C.mem_freeSet.mpr hn)
  have htgt : ∀ i'', tgt (f.symm (C.child v i'')) = Sum.inl v := fun i'' ↦ by
    simp [tgt, etgt_child]
  have hval : ∀ i'', i'' ≠ i → c i'' = 0 ∨ c i'' = -1 := by
    intro i'' hne
    by_cases hfree : C.child v i'' ∈ C.freeSet f
    · left
      simp only [hc, C.coord_of_mem f hfree]
      exact ite_eq_right_iff.mpr fun h ↦ absurd ((C.child_injective v) h) hne
    · simp only [hc, C.coord_of_notMem f hfree, FlowGraph.cutCoeff]
      have hge : f.symm g ≠ f.symm (C.child v i'') := fun h ↦
        hne ((C.child_injective v) (f.symm.injective h)).symm
      have hnot : tgt (f.symm g) ∉ FlowGraph.cutSide src tgt (f.symm (C.child v i'')) := by
        rw [htgt i, ← htgt i'']
        exact FlowGraph.tgt_notMem_cutSide (htree i'' hfree)
      simp only [hge, ↓reduceIte]
      split_ifs <;> simp
  have hunique : ∀ i₁ i₂, i₁ ≠ i → i₂ ≠ i → i₁ ≠ i₂ → c i₁ = 0 ∨ c i₂ = 0 := by
    intro i₁ i₂ h₁ h₂ h₁₂
    by_cases hf₁ : C.child v i₁ ∈ C.freeSet f
    · rcases hval i₁ h₁ with h | h
      · exact Or.inl h
      · simp only [hc, C.coord_of_mem f hf₁] at h
        split_ifs at h
    by_cases hf₂ : C.child v i₂ ∈ C.freeSet f
    · rcases hval i₂ h₂ with h | h
      · exact Or.inr h
      · simp only [hc, C.coord_of_mem f hf₂] at h
        split_ifs at h
    simp only [hc, C.coord_of_notMem f hf₁, C.coord_of_notMem f hf₂]
    refine FlowGraph.cutCoeff_eq_zero_or (htree i₁ hf₁) (htree i₂ hf₂) ?_ ?_ ?_
    · exact fun h ↦ h₁₂ ((C.child_injective v) (f.symm.injective h))
    · exact (htgt i₁).trans (htgt i₂).symm
    · exact (htgt i).trans (htgt i₁).symm
  -- the remaining coefficients sum to `-1`
  have hrest : ∑ i'' ∈ univ.erase i, c i'' = -1 := by
    have := hsum
    rw [← add_sum_erase _ _ (mem_univ i), hci] at this
    linarith
  obtain ⟨i', hi', hci'⟩ : ∃ i' ∈ univ.erase i, c i' ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [sum_eq_zero hcon] at hrest
    exact absurd hrest (by decide)
  have hne' : i' ≠ i := ne_of_mem_erase hi'
  have hm1 : c i' = -1 := (hval i' hne').resolve_left hci'
  refine ⟨i', hne', fun hf ↦ ?_, hm1, fun i'' h1 h2 ↦ ?_⟩
  · have := hval i' hne'
    simp only [hc, C.coord_of_mem f hf] at hm1
    split_ifs at hm1
  · rcases hunique i'' i' h1 hne' h2 with h | h
    · exact h
    · exact absurd h hci'

end Couple

end WaveTurbulence
