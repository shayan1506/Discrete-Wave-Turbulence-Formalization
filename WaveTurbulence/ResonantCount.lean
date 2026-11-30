/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.ResonantNodes
public import WaveTurbulence.FactorialBounds
public import WaveTurbulence.TreeCounting

/-!
# Counting couples with `q` resonant nodes

This file counts the couples with exactly `q` resonant nodes (Definition 3.6):
`c_{n,q} ≤ Λ^{n+1} (2(n-q)+1)!` with `Λ` uniform in `n` and `q` (`resonant_couple_count`). The
paper only needs the case `q = n`, the bound `|ℛ_n| ≤ Λ^n` on the number of fully resonant couples
in the proof of Proposition 3.16 (summed couple estimate), which it derives from Lemma 3.14.

The offspring set `Off(v) = {𝔩 ∈ ℒ(C) | 𝔩 ≤ v}` of Section 3.2 is `Couple.leavesBelow v`.

* `invariant_of_momentum_add_eq_zero`: for `d ≥ 1` and disjoint `Off(u), Off(v)`,
  `K_C(u) + K_C(v) = 0` implies `σ(Off(u) ⊔ Off(v)) = Off(u) ⊔ Off(v)`. This is the direction of
  Remark 3.7 (resonance and self coupling) used in the count.
-/

@[expose] public section

namespace WaveTurbulence

open LabelledTree Finset

namespace Couple

variable (C : Couple) {d : ℕ}

theorem mem_leavesBelow_inl {p : ↥C.T.vtxSet} {x : CoupleLeaf C.T C.T'} :
    x ∈ C.leavesBelow (Sum.inl p) ↔ ∃ l : ↥C.T.leafSet, x = Sum.inl l ∧ p.1 <+: l.1 := by
  simp only [leavesBelow, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.inl_apply]
  exact ⟨fun ⟨l, hl, hx⟩ ↦ ⟨l, hx.symm, hl⟩, fun ⟨l, hx, hl⟩ ↦ ⟨l, hl, hx.symm⟩⟩

theorem mem_leavesBelow_inr {p : ↥C.T'.vtxSet} {x : CoupleLeaf C.T C.T'} :
    x ∈ C.leavesBelow (Sum.inr p) ↔ ∃ l : ↥C.T'.leafSet, x = Sum.inr l ∧ p.1 <+: l.1 := by
  simp only [leavesBelow, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.inr_apply]
  exact ⟨fun ⟨l, hl, hx⟩ ↦ ⟨l, hx.symm, hl⟩, fun ⟨l, hx, hl⟩ ↦ ⟨l, hl, hx.symm⟩⟩

/-- The offspring sets of distinct children are disjoint. -/
theorem disjoint_leavesBelow_child (n : C.Node) {i j : Fin 5} (hij : i ≠ j) :
    Disjoint (C.leavesBelow (C.child n i)) (C.leavesBelow (C.child n j)) := by
  rw [disjoint_left]
  intro x hi hj
  rcases n with v | v
  · obtain ⟨l, rfl, hl⟩ := C.mem_leavesBelow_inl.mp hi
    obtain ⟨l', hl'x, hl'⟩ := C.mem_leavesBelow_inl.mp hj
    obtain rfl := Sum.inl_injective hl'x
    exact hij (child_eq_of_prefix hl hl')
  · obtain ⟨l, rfl, hl⟩ := C.mem_leavesBelow_inr.mp hi
    obtain ⟨l', hl'x, hl'⟩ := C.mem_leavesBelow_inr.mp hj
    obtain rfl := Sum.inr_injective hl'x
    exact hij (child_eq_of_prefix hl hl')

theorem realize_eq_zero (hd : 0 < d) {c : C.PosLeaf → ℤ} (h : C.realize d c = 0) : c = 0 := by
  have h' : ∑ m, (c m : ℝ) • (LinearMap.proj m : (C.PosLeaf → Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) =
      0 := h
  have := Fintype.linearIndependent_iff.mp (C.linearIndependent_proj d hd) (fun m ↦ (c m : ℝ)) h'
  funext m
  exact_mod_cast this m

theorem sum_leafCoeff_finset (F : Finset (CoupleLeaf C.T C.T')) (m : C.PosLeaf) :
    ∑ x ∈ F, C.leafCoeff x m = (if m.1 ∈ F then 1 else 0) - (if C.σ m.1 ∈ F then 1 else 0) := by
  have hσ : ∀ x, (C.σ x = m.1 ↔ x = C.σ m.1) := fun x ↦
    ⟨fun h ↦ by rw [← h, C.σ_involutive], fun h ↦ by rw [h, C.σ_involutive]⟩
  simp only [leafCoeff, sum_sub_distrib, hσ, sum_ite_eq']

/-- **Self-coupled offspring sets**: if `d ≥ 1`, `Off(u) ∩ Off(v) = ∅` and
`K_C(u) + K_C(v) = 0`, then `Off(u) ⊔ Off(v)` is self-coupled. -/
theorem invariant_of_momentum_add_eq_zero (hd : 0 < d) {u v : C.Vtx}
    (huv : Disjoint (C.leavesBelow u) (C.leavesBelow v))
    (h : C.momentum d u + C.momentum d v = 0) (x : CoupleLeaf C.T C.T') :
    x ∈ C.leavesBelow u ∪ C.leavesBelow v ↔ C.σ x ∈ C.leavesBelow u ∪ C.leavesBelow v := by
  set F := C.leavesBelow u ∪ C.leavesBelow v
  have hk : C.kcoeff u + C.kcoeff v = 0 := by
    apply C.realize_eq_zero hd
    rw [map_add, ← momentum_eq_realize, ← momentum_eq_realize, h]
  have hm : ∀ m : C.PosLeaf, (m.1 ∈ F ↔ C.σ m.1 ∈ F) := by
    intro m
    have h0 := congrFun hk m
    simp only [Pi.add_apply, Pi.zero_apply, kcoeff] at h0
    rw [← sum_union huv, sum_leafCoeff_finset] at h0
    by_cases h1 : m.1 ∈ F <;> by_cases h2 : C.σ m.1 ∈ F
    · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
    · simp [F, h1, h2] at h0
    · simp [F, h1, h2] at h0
    · exact ⟨fun h ↦ absurd h h1, fun h ↦ absurd h h2⟩
  rcases C.sign_eq_one_or_neg_one x with hx | hx
  · exact hm ⟨x, hx⟩
  · have := hm ⟨C.σ x, C.sign_σ_of_neg hx⟩
    simp only [C.σ_involutive x] at this
    exact this.symm

/-! ### Positions and sides -/

/-- The position of a vertex in its tree. -/
def vpos : C.Vtx → List (Fin 5) := Sum.elim (·.1) (·.1)

/-- The position of a leaf in its tree. -/
def lpos : CoupleLeaf C.T C.T' → List (Fin 5) := Sum.elim (·.1) (·.1)

/-- The position of a node in its tree. -/
def npos : C.Node → List (Fin 5) := Sum.elim (·.1) (·.1)

@[simp] theorem npos_inl (w : ↥C.T.nodeSet) : C.npos (Sum.inl w) = w.1 := rfl
@[simp] theorem npos_inr (w : ↥C.T'.nodeSet) : C.npos (Sum.inr w) = w.1 := rfl
@[simp] theorem vpos_inl (p : ↥C.T.vtxSet) : C.vpos (Sum.inl p) = p.1 := rfl
@[simp] theorem vpos_inr (p : ↥C.T'.vtxSet) : C.vpos (Sum.inr p) = p.1 := rfl
@[simp] theorem lpos_inl (l : ↥C.T.leafSet) : C.lpos (Sum.inl l) = l.1 := rfl
@[simp] theorem lpos_inr (l : ↥C.T'.leafSet) : C.lpos (Sum.inr l) = l.1 := rfl

theorem mem_leavesBelow_iff {x : C.Vtx} {l : CoupleLeaf C.T C.T'} :
    l ∈ C.leavesBelow x ↔ l.isLeft = x.isLeft ∧ C.vpos x <+: C.lpos l := by
  rcases x with p | p <;> rcases l with l | l
  · simp [C.mem_leavesBelow_inl, vpos, lpos]
  · simp [C.mem_leavesBelow_inl]
  · simp [C.mem_leavesBelow_inr]
  · simp [C.mem_leavesBelow_inr, vpos, lpos]

@[simp] theorem vpos_child (w : C.Node) (i : Fin 5) : C.vpos (C.child w i) = C.npos w ++ [i] := by
  rcases w with w | w <;> rfl

@[simp] theorem isLeft_child (w : C.Node) (i : Fin 5) : (C.child w i).isLeft = w.isLeft := by
  rcases w with w | w <;> rfl

theorem node_eq_of {w w' : C.Node} (hs : w.isLeft = w'.isLeft) (hp : C.npos w = C.npos w') :
    w = w' := by
  rcases w with w | w <;> rcases w' with w' | w' <;> simp at hs
  · exact congrArg Sum.inl (Subtype.ext hp)
  · exact congrArg Sum.inr (Subtype.ext hp)

/-! ### Marked nodes, their pair sets and signatures -/

/-- The first index of the `j`-th pair: `(0, 1)` and `(2, 3)`. -/
def pairFst : Fin 2 → Fin 5 := ![0, 2]

/-- The second index of the `j`-th pair. -/
def pairSnd : Fin 2 → Fin 5 := ![1, 3]

/-- The `j`-th selected set `S_{v,j} = Off(u_{v,j}) ⊔ Off(v_{v,j})` for the labelling `π`. -/
def pairSet (π : C.Node → Equiv.Perm (Fin 5)) (v : C.Node) (j : Fin 2) :
    Finset (CoupleLeaf C.T C.T') :=
  C.leavesBelow (C.child v (π v (pairFst j))) ∪ C.leavesBelow (C.child v (π v (pairSnd j)))

/-- The signature of a leaf: the marked pairs `(v, j)` with `l ∈ S_{v,j}`. -/
def signature (M : Finset C.Node) (π : C.Node → Equiv.Perm (Fin 5)) (l : CoupleLeaf C.T C.T') :
    Finset (C.Node × Fin 2) :=
  (M ×ˢ univ).filter fun vj ↦ l ∈ C.pairSet π vj.1 vj.2

/-- Strict ancestry of nodes. -/
def NodeAnc (w v : C.Node) : Prop :=
  w.isLeft = v.isLeft ∧ C.npos w <+: C.npos v ∧ C.npos w ≠ C.npos v

/-- **Descent** avoiding the marked pairs: from a vertex `x`, there is a leaf `l ≤ x` such that
at every marked node `w ≤ x` on the way to `l`, the path continues through the fifth child
`π_w(4)`. -/
theorem exists_descent (M : Finset C.Node) (π : C.Node → Equiv.Perm (Fin 5)) (x : C.Vtx) :
    ∃ l, l ∈ C.leavesBelow x ∧ ∀ w ∈ M, w.isLeft = x.isLeft → C.vpos x <+: C.npos w →
      ∀ i, l ∈ C.leavesBelow (C.child w i) → i = π w 4 := by
  classical
  rcases x with p | p
  · let ch : List (Fin 5) → Fin 5 := fun q ↦
      if h : q ∈ C.T.nodeSet then (if (Sum.inl ⟨q, h⟩ : C.Node) ∈ M then
        π (Sum.inl ⟨q, h⟩) 4 else 0) else 0
    obtain ⟨l, hl, hpl, hdesc⟩ := C.T.exists_descent_leaf ch p.2
    refine ⟨Sum.inl ⟨l, hl⟩, C.mem_leavesBelow_inl.mpr ⟨_, rfl, hpl⟩, ?_⟩
    rintro (w | w) hwM hside hpw i hli
    · have := hdesc w.1 w.2 hpw i (by simpa [C.mem_leavesBelow_iff, lpos] using hli)
      simpa [ch, w.2, hwM] using this
    · simp at hside
  · let ch : List (Fin 5) → Fin 5 := fun q ↦
      if h : q ∈ C.T'.nodeSet then (if (Sum.inr ⟨q, h⟩ : C.Node) ∈ M then
        π (Sum.inr ⟨q, h⟩) 4 else 0) else 0
    obtain ⟨l, hl, hpl, hdesc⟩ := C.T'.exists_descent_leaf ch p.2
    refine ⟨Sum.inr ⟨l, hl⟩, C.mem_leavesBelow_inr.mpr ⟨_, rfl, hpl⟩, ?_⟩
    rintro (w | w) hwM hside hpw i hli
    · simp at hside
    · have := hdesc w.1 w.2 hpw i (by simpa [C.mem_leavesBelow_iff, lpos] using hli)
      simpa [ch, w.2, hwM] using this

theorem pairFst_ne_four (j : Fin 2) : pairFst j ≠ 4 := by fin_cases j <;> decide
theorem pairSnd_ne_four (j : Fin 2) : pairSnd j ≠ 4 := by fin_cases j <;> decide
theorem pairSnd_ne_pairFst (j j' : Fin 2) : pairSnd j' ≠ pairFst j := by
  fin_cases j <;> fin_cases j' <;> decide
theorem pairFst_injective : Function.Injective pairFst := by
  intro j j' h
  fin_cases j <;> fin_cases j' <;> simp_all [pairFst]

theorem mem_signature {M : Finset C.Node} {π : C.Node → Equiv.Perm (Fin 5)}
    {l : CoupleLeaf C.T C.T'} {v : C.Node} {j : Fin 2} :
    (v, j) ∈ C.signature M π l ↔ v ∈ M ∧ (l ∈ C.leavesBelow (C.child v (π v (pairFst j))) ∨
      l ∈ C.leavesBelow (C.child v (π v (pairSnd j)))) := by
  simp [signature, pairSet]

/-- A leaf for the marked pair `(v, j)`: its signature contains `(v, j)`, and otherwise only
pairs of strict ancestors of `v`. -/
theorem exists_marked_leaf (M : Finset C.Node) (π : C.Node → Equiv.Perm (Fin 5)) {v : C.Node}
    (hv : v ∈ M) (j : Fin 2) :
    ∃ l, (v, j) ∈ C.signature M π l ∧
      ∀ vj' ∈ C.signature M π l, vj' = (v, j) ∨ C.NodeAnc vj'.1 v := by
  obtain ⟨l, hlx, hdesc⟩ := C.exists_descent M π (C.child v (π v (pairFst j)))
  refine ⟨l, C.mem_signature.mpr ⟨hv, Or.inl hlx⟩, ?_⟩
  rintro ⟨w, j'⟩ hwj
  obtain ⟨hwM, hl'⟩ := C.mem_signature.mp hwj
  obtain ⟨a, ha, hla⟩ : ∃ a, (a = pairFst j' ∨ a = pairSnd j') ∧
      l ∈ C.leavesBelow (C.child w (π w a)) := by
    rcases hl' with h | h
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr rfl, h⟩
  have ha4 : a ≠ 4 := by
    rcases ha with rfl | rfl
    · exact pairFst_ne_four j'
    · exact pairSnd_ne_four j'
  rw [C.mem_leavesBelow_iff] at hlx hla
  simp only [isLeft_child, vpos_child] at hlx hla
  have hside : w.isLeft = v.isLeft := hla.1.symm.trans hlx.1
  by_cases hc : C.npos v ++ [π v (pairFst j)] <+: C.npos w
  · have := hdesc w hwM (by simpa using hside) (by simpa using hc) (π w a)
      ((C.mem_leavesBelow_iff).mpr ⟨by simpa using hla.1, by simpa using hla.2⟩)
    exact absurd ((π w).injective this) ha4
  · have hwl : C.npos w <+: C.lpos l := (List.prefix_append _ _).trans hla.2
    have hlen : (C.npos w).length ≤ (C.npos v).length := by
      by_contra hlt
      exact hc (List.prefix_of_prefix_length_le hlx.2 hwl (by simp; omega))
    have hwv : C.npos w <+: C.npos v :=
      List.prefix_of_prefix_length_le hwl ((List.prefix_append _ _).trans hlx.2) hlen
    by_cases heq : C.npos w = C.npos v
    · have hw : w = v := C.node_eq_of hside heq
      subst hw
      have hab := child_eq_of_prefix hla.2 hlx.2
      have ha' := (π w).injective hab
      left
      rcases ha with rfl | rfl
      · rw [pairFst_injective ha']
      · exact absurd ha' (pairSnd_ne_pairFst j j')
    · exact Or.inr ⟨hside, hwv, heq⟩

/-- A leaf in no selected set. -/
theorem exists_free_leaf (M : Finset C.Node) (π : C.Node → Equiv.Perm (Fin 5)) :
    ∃ l, C.signature M π l = ∅ := by
  obtain ⟨l, hl, hdesc⟩ := C.exists_descent M π C.rootL
  refine ⟨l, eq_empty_of_forall_notMem ?_⟩
  rintro ⟨w, j'⟩ hwj
  obtain ⟨hwM, hl'⟩ := C.mem_signature.mp hwj
  obtain ⟨a, ha, hla⟩ : ∃ a, (a = pairFst j' ∨ a = pairSnd j') ∧
      l ∈ C.leavesBelow (C.child w (π w a)) := by
    rcases hl' with h | h
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr rfl, h⟩
  have ha4 : a ≠ 4 := by
    rcases ha with rfl | rfl
    · exact pairFst_ne_four j'
    · exact pairSnd_ne_four j'
  have h1 := (C.mem_leavesBelow_iff).mp hl
  have h2 := (C.mem_leavesBelow_iff).mp hla
  simp only [isLeft_child] at h2
  have hside : w.isLeft = (C.rootL).isLeft := h2.1.symm.trans h1.1
  have := hdesc w hwM hside (by simp [rootL]) (π w a) hla
  exact ha4 ((π w).injective this)

theorem not_nodeAnc_and {w v : C.Node} (h1 : C.NodeAnc w v) (h2 : C.NodeAnc v w) : False :=
  h1.2.2 (List.IsPrefix.eq_of_length h1.2.1 (le_antisymm h1.2.1.length_le h2.2.1.length_le))

/-- **At least `2q + 1` signatures** are realized by the leaves. -/
theorem card_image_signature (M : Finset C.Node) (π : C.Node → Equiv.Perm (Fin 5)) :
    2 * M.card + 1 ≤ (univ.image (C.signature M π)).card := by
  classical
  obtain ⟨l₀, hl₀⟩ := C.exists_free_leaf M π
  let lf : C.Node × Fin 2 → CoupleLeaf C.T C.T' := fun vj ↦
    if h : vj.1 ∈ M then (C.exists_marked_leaf M π h vj.2).choose else l₀
  have hlf : ∀ vj ∈ M ×ˢ (univ : Finset (Fin 2)), vj ∈ C.signature M π (lf vj) ∧
      ∀ vj' ∈ C.signature M π (lf vj), vj' = vj ∨ C.NodeAnc vj'.1 vj.1 := by
    rintro ⟨v, j⟩ hvj
    have hv : v ∈ M := (mem_product.mp hvj).1
    simp only [lf, hv, dite_true]
    exact (C.exists_marked_leaf M π hv j).choose_spec
  have hinj : Set.InjOn (fun vj ↦ C.signature M π (lf vj)) ↑(M ×ˢ (univ : Finset (Fin 2))) := by
    intro vj hvj vj' hvj' heq
    by_contra hne
    simp only at heq
    have h1 := (hlf vj' hvj').2 vj (heq ▸ (hlf vj hvj).1)
    have h2 := (hlf vj hvj).2 vj' (heq.symm ▸ (hlf vj' hvj').1)
    rcases h1 with h1 | h1
    · exact hne h1
    rcases h2 with h2 | h2
    · exact hne h2.symm
    · exact C.not_nodeAnc_and h1 h2
  have hnot : ∅ ∉ (M ×ˢ (univ : Finset (Fin 2))).image (fun vj ↦ C.signature M π (lf vj)) := by
    intro hmem
    obtain ⟨vj, hvj, h⟩ := mem_image.mp hmem
    have := (hlf vj hvj).1
    rw [h] at this
    exact notMem_empty _ this
  have hsub : insert ∅ ((M ×ˢ (univ : Finset (Fin 2))).image
      (fun vj ↦ C.signature M π (lf vj))) ⊆ univ.image (C.signature M π) := by
    intro s hs
    rcases mem_insert.mp hs with rfl | hs
    · exact mem_image.mpr ⟨l₀, mem_univ _, hl₀⟩
    · obtain ⟨vj, -, rfl⟩ := mem_image.mp hs
      exact mem_image_of_mem _ (mem_univ _)
  calc 2 * M.card + 1 = (insert ∅ ((M ×ˢ (univ : Finset (Fin 2))).image
        (fun vj ↦ C.signature M π (lf vj)))).card := by
        rw [card_insert_of_notMem hnot, card_image_of_injOn hinj, card_product, card_univ,
          Fintype.card_fin, mul_comm]
    _ ≤ _ := card_le_card hsub

/-! ### Coupling maps preserving the selected sets -/

/-- Coupling maps on the leaves of `C`. -/
abbrev CouplingMaps := {σ : CoupleLeaf C.T C.T' → CoupleLeaf C.T C.T' // IsCouplingMap σ}

/-- The couple with the trees of `C` and the coupling map `σ`. -/
def withσ (σ : C.CouplingMaps) : Couple := ⟨C.T, C.T', σ.1, σ.2⟩

/-- The negative leaves `ℒ(C)_-`. -/
abbrev NegLeaf := {l : CoupleLeaf C.T C.T' // coupleLeafSign l = -1}

/-- A coupling map as a bijection `ℒ(C)_+ ≃ ℒ(C)_-`. -/
def toEquivPN (σ : C.CouplingMaps) : C.PosLeaf ≃ C.NegLeaf where
  toFun p := ⟨σ.1 p.1, (C.withσ σ).sign_σ_of_pos p.2⟩
  invFun m := ⟨σ.1 m.1, (C.withσ σ).sign_σ_of_neg m.2⟩
  left_inv p := Subtype.ext (σ.2.1 p.1)
  right_inv m := Subtype.ext (σ.2.1 m.1)

theorem toEquivPN_injective : Function.Injective C.toEquivPN := by
  intro σ σ' h
  have hpos : ∀ x, coupleLeafSign x = 1 → σ.1 x = σ'.1 x := fun x hx ↦
    congrArg Subtype.val (Equiv.congr_fun h ⟨x, hx⟩)
  apply Subtype.ext
  funext x
  rcases C.sign_eq_one_or_neg_one x with hx | hx
  · exact hpos x hx
  · have hσx : coupleLeafSign (σ.1 x) = 1 := (C.withσ σ).sign_σ_of_neg hx
    have := hpos _ hσx
    rw [σ.2.1 x] at this
    calc σ.1 x = σ'.1 (σ'.1 (σ.1 x)) := (σ'.2.1 _).symm
      _ = σ'.1 x := by rw [← this]

/-- **Count of coupling maps preserving the selected sets** of `|M| = q` marked nodes:
at most `(2(n - q) + 1)!`. -/
theorem card_preserving_le (M : Finset C.Node) (π : C.Node → Equiv.Perm (Fin 5)) :
    Nat.card {σ : C.CouplingMaps //
        ∀ x, C.signature M π (σ.1 x) = C.signature M π x} ≤
      (2 * (Fintype.card C.Node - M.card) + 1).factorial := by
  classical
  set c : C.PosLeaf → Finset (C.Node × Fin 2) := fun p ↦ C.signature M π p.1
  set c' : C.NegLeaf → Finset (C.Node × Fin 2) := fun m ↦ C.signature M π m.1
  have hM : M.card ≤ Fintype.card C.Node := card_le_univ M
  by_cases hne : Nonempty {σ : C.CouplingMaps //
      ∀ x, C.signature M π (σ.1 x) = C.signature M π x}
  · obtain ⟨σ₀, hσ₀⟩ := hne
    -- every realized signature is realized by a positive leaf
    have hk : 2 * M.card + 1 ≤ Nat.card (Set.range c) := by
      have hr : Set.range c = ↑(univ.image c) := by simp
      rw [hr, Nat.card_coe_set_eq, Set.ncard_coe_finset]
      refine (C.card_image_signature M π).trans (card_le_card ?_)
      intro s hs
      obtain ⟨l, -, rfl⟩ := mem_image.mp hs
      rcases C.sign_eq_one_or_neg_one l with hl | hl
      · exact mem_image.mpr ⟨⟨l, hl⟩, mem_univ _, rfl⟩
      · refine mem_image.mpr ⟨⟨σ₀.1 l, (C.withσ σ₀).sign_σ_of_neg hl⟩, mem_univ _, ?_⟩
        exact hσ₀ l
    let F : {σ : C.CouplingMaps // ∀ x, C.signature M π (σ.1 x) = C.signature M π x} →
        {e : C.PosLeaf ≃ C.NegLeaf // ∀ p, c' (e p) = c p} :=
      fun σ ↦ ⟨C.toEquivPN σ.1, fun p ↦ σ.2 p.1⟩
    have hF : Function.Injective F := fun σ σ' h ↦
      Subtype.ext (C.toEquivPN_injective (congrArg Subtype.val h))
    calc Nat.card {σ : C.CouplingMaps //
          ∀ x, C.signature M π (σ.1 x) = C.signature M π x}
        ≤ Nat.card {e : C.PosLeaf ≃ C.NegLeaf // ∀ p, c' (e p) = c p} :=
          Nat.card_le_card_of_injective F hF
      _ ≤ (Nat.card C.PosLeaf - (2 * M.card + 1) + 1).factorial :=
          natCard_classEquiv_le_factorial c c' hk
      _ = (2 * (Fintype.card C.Node - M.card) + 1).factorial := by
          rw [Nat.card_eq_fintype_card, card_posLeaf]
          congr 1
          omega
  · rw [not_nonempty_iff] at hne
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

/-! ### The union bound for fixed trees -/

open Classical in
/-- The resonant nodes `𝒩_res(C)`. -/
noncomputable def resSet (d : ℕ) (C : Couple) : Finset C.Node := univ.filter (C.IsResonant d)

/-- `n_res(C) = |𝒩_res(C)|`, the number of resonant nodes. -/
noncomputable def resCount (d : ℕ) (C : Couple) : ℕ := (resSet d C).card

theorem mem_resSet {v : C.Node} : v ∈ resSet d C ↔ C.IsResonant d v := by
  classical
  simp [resSet]

theorem withσ_pairSet (σ : C.CouplingMaps) (π : C.Node → Equiv.Perm (Fin 5)) (v : C.Node)
    (j : Fin 2) : (C.withσ σ).pairSet π v j = C.pairSet π v j := by
  rcases v with v | v <;> rfl

/-- A resonant node's selected sets are self-coupled, for the labelling of its children given by
the definition of resonance. -/
theorem pairSet_invariant (hd : 0 < d) {π : C.Node → Equiv.Perm (Fin 5)} {v : C.Node}
    (h : ((C.vtxSign (C.child v (π v 0)) : ℤ) + C.vtxSign (C.child v (π v 1)) = 0 ∧
      C.momentum d (C.child v (π v 0)) + C.momentum d (C.child v (π v 1)) = 0) ∧
      ((C.vtxSign (C.child v (π v 2)) : ℤ) + C.vtxSign (C.child v (π v 3)) = 0 ∧
      C.momentum d (C.child v (π v 2)) + C.momentum d (C.child v (π v 3)) = 0))
    (j : Fin 2) (x : CoupleLeaf C.T C.T') :
    x ∈ C.pairSet π v j ↔ C.σ x ∈ C.pairSet π v j := by
  fin_cases j
  · exact C.invariant_of_momentum_add_eq_zero hd
      (C.disjoint_leavesBelow_child v ((π v).injective.ne (by decide))) h.1.2 x
  · exact C.invariant_of_momentum_add_eq_zero hd
      (C.disjoint_leavesBelow_child v ((π v).injective.ne (by decide))) h.2.2 x

/-- **Union bound** for fixed trees: the number of coupling maps with exactly `q` resonant nodes
is at most `binom(n, q) · 120^n · (2(n-q)+1)!`. -/
theorem card_resCount_le (hd : 0 < d) (q : ℕ) :
    Nat.card {σ : C.CouplingMaps // resCount d (C.withσ σ) = q} ≤
      (Fintype.card C.Node).choose q * 120 ^ Fintype.card C.Node *
        (2 * (Fintype.card C.Node - q) + 1).factorial := by
  classical
  set I : Finset (Finset C.Node × (C.Node → Equiv.Perm (Fin 5))) :=
    (univ.powersetCard q) ×ˢ univ
  -- the marked nodes and labellings of a coupling map
  let Mσ : C.CouplingMaps → Finset C.Node := fun σ ↦ resSet d (C.withσ σ)
  let πσ : C.CouplingMaps → C.Node → Equiv.Perm (Fin 5) := fun σ v ↦
    if h : (C.withσ σ).IsResonant d v then h.choose else 1
  have hpres : ∀ σ : C.CouplingMaps, ∀ x,
      C.signature (Mσ σ) (πσ σ) (σ.1 x) = C.signature (Mσ σ) (πσ σ) x := by
    intro σ x
    refine filter_congr fun vj hvj ↦ ?_
    have hv : (C.withσ σ).IsResonant d vj.1 := (C.withσ σ).mem_resSet.mp (mem_product.mp hvj).1
    have hπ : πσ σ vj.1 = hv.choose := by simp [πσ, hv]
    have := (C.withσ σ).pairSet_invariant hd (π := πσ σ) (v := vj.1)
      (by rw [hπ]; exact hv.choose_spec) vj.2 x
    rw [withσ_pairSet] at this
    exact this.symm
  let F : {σ : C.CouplingMaps // resCount d (C.withσ σ) = q} →
      Σ i : I, {σ : C.CouplingMaps //
        ∀ x, C.signature i.1.1 i.1.2 (σ.1 x) = C.signature i.1.1 i.1.2 x} :=
    fun σ ↦ ⟨⟨(Mσ σ.1, πσ σ.1), mem_product.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _, σ.2⟩, mem_univ _⟩⟩, ⟨σ.1, hpres σ.1⟩⟩
  have hF : Function.Injective F := by
    intro σ σ' h
    exact Subtype.ext (congrArg (fun z ↦ z.2.1) h)
  have hI : ∀ i : I, i.1.1.card = q := fun i ↦ (mem_powersetCard.mp (mem_product.mp i.2).1).2
  calc Nat.card {σ : C.CouplingMaps // resCount d (C.withσ σ) = q}
      ≤ Nat.card (Σ i : I, {σ : C.CouplingMaps //
          ∀ x, C.signature i.1.1 i.1.2 (σ.1 x) = C.signature i.1.1 i.1.2 x}) :=
        Nat.card_le_card_of_injective F hF
    _ = ∑ i : I, Nat.card {σ : C.CouplingMaps //
          ∀ x, C.signature i.1.1 i.1.2 (σ.1 x) = C.signature i.1.1 i.1.2 x} := Nat.card_sigma
    _ ≤ ∑ _i : I, (2 * (Fintype.card C.Node - q) + 1).factorial :=
        sum_le_sum fun i _ ↦ (C.card_preserving_le i.1.1 i.1.2).trans (by rw [hI i])
    _ = (Fintype.card C.Node).choose q * 120 ^ Fintype.card C.Node *
          (2 * (Fintype.card C.Node - q) + 1).factorial := by
        rw [sum_const, card_univ, Fintype.card_coe, smul_eq_mul, card_product, card_powersetCard,
          card_univ, card_univ, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin]
        rfl

end Couple

/-! ### Summing over pairs of trees -/

/-- For fixed trees, the coupling maps with exactly `q` resonant nodes number at most
`binom(n, q) · 120^n · (2(n-q)+1)!`, with `n` the total number of nodes. -/
theorem card_couplingMaps_resCount_le {d : ℕ} (hd : 0 < d) (T T' : LabelledTree) (q : ℕ) :
    Nat.card {σ : {σ : CoupleLeaf T T' → CoupleLeaf T T' // IsCouplingMap σ} //
        Couple.resCount d ⟨T, T', σ.1, σ.2⟩ = q} ≤
      (T.numNodes + T'.numNodes).choose q * 120 ^ (T.numNodes + T'.numNodes) *
        (2 * (T.numNodes + T'.numNodes - q) + 1).factorial := by
  by_cases hne : Nonempty {σ : CoupleLeaf T T' → CoupleLeaf T T' // IsCouplingMap σ}
  · obtain ⟨σ₀⟩ := hne
    let C₀ : Couple := ⟨T, T', σ₀.1, σ₀.2⟩
    have hn : Fintype.card C₀.Node = T.numNodes + T'.numNodes := by
      simp only [C₀, Couple.Node, Fintype.card_sum, Fintype.card_coe, card_nodeSet]
    have := C₀.card_resCount_le hd q
    rw [hn] at this
    exact this
  · rw [not_nonempty_iff] at hne
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

/-- For fixed classes, `|{C ∈ 𝒞_{n₁,n₂}^{η,η',ι,ι'} | n_res(C) = q}|` is at most
`|𝒯_{n₁}^{ι,η}| |𝒯_{n₂}^{ι',η'}| binom(n, q) 120^n (2(n-q)+1)!` with `n = n₁ + n₂`. -/
theorem card_coupleFinset_resCount_le {d : ℕ} (hd : 0 < d) (n₁ n₂ : ℕ) (η η' : Fin 2)
    (ι ι' : ℤˣ) (q : ℕ) :
    ((coupleFinset n₁ n₂ η η' ι ι').filter fun C ↦ Couple.resCount d C = q).card ≤
      (treesFinset n₁ ι η).card * (treesFinset n₂ ι' η').card *
        ((n₁ + n₂).choose q * 120 ^ (n₁ + n₂) * (2 * (n₁ + n₂ - q) + 1).factorial) := by
  classical
  set s := treesFinset n₁ ι η ×ˢ treesFinset n₂ ι' η'
  set S := {p : LabelledTree × LabelledTree // p ∈ s}
  set B := (n₁ + n₂).choose q * 120 ^ (n₁ + n₂) * (2 * (n₁ + n₂ - q) + 1).factorial
  let CM : S → Type := fun p ↦ {σ : CoupleLeaf p.1.1 p.1.2 → CoupleLeaf p.1.1 p.1.2 //
    IsCouplingMap σ}
  let Φ : (Σ p : S, CM p) → Couple := fun x ↦ ⟨x.1.1.1, x.1.1.2, x.2.1, x.2.2⟩
  set D := (coupleFinset n₁ n₂ η η' ι ι').filter fun C ↦ Couple.resCount d C = q
  have hmem : ∀ x : Σ p : S, CM p, Couple.resCount d (Φ x) = q → Φ x ∈ D := by
    intro x hx
    refine mem_filter.mpr ⟨mem_coupleFinset.mpr ?_, hx⟩
    obtain ⟨h1, h2⟩ := mem_product.mp x.1.2
    exact ⟨mem_treesFinset.mp h1, mem_treesFinset.mp h2⟩
  let g : {x : Σ p : S, CM p // Couple.resCount d (Φ x) = q} → D :=
    fun x ↦ ⟨Φ x.1, hmem x.1 x.2⟩
  have hg : Function.Surjective g := by
    rintro ⟨C, hC⟩
    obtain ⟨hC1, hC2⟩ := mem_filter.mp hC
    obtain ⟨hT, hT'⟩ := mem_coupleFinset.mp hC1
    refine ⟨⟨⟨⟨(C.T, C.T'), mem_product.mpr ⟨mem_treesFinset.mpr hT, mem_treesFinset.mpr hT'⟩⟩,
      ⟨C.σ, C.isCouplingMap⟩⟩, hC2⟩, rfl⟩
  let e : {x : Σ p : S, CM p // Couple.resCount d (Φ x) = q} ≃
      Σ p : S, {σ : CM p // Couple.resCount d (Φ ⟨p, σ⟩) = q} :=
    { toFun := fun x ↦ ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hp : ∀ p : S, Nat.card {σ : CM p // Couple.resCount d (Φ ⟨p, σ⟩) = q} ≤ B := by
    intro p
    obtain ⟨h1, h2⟩ := mem_product.mp p.2
    have := card_couplingMaps_resCount_le hd p.1.1 p.1.2 q
    rwa [numNodes_eq_of_mem_treesFinset h1, numNodes_eq_of_mem_treesFinset h2] at this
  calc D.card = Nat.card D := (Nat.card_eq_finsetCard D).symm
    _ ≤ Nat.card {x : Σ p : S, CM p // Couple.resCount d (Φ x) = q} :=
        Nat.card_le_card_of_surjective g hg
    _ = Nat.card (Σ p : S, {σ : CM p // Couple.resCount d (Φ ⟨p, σ⟩) = q}) := Nat.card_congr e
    _ = ∑ p : S, Nat.card {σ : CM p // Couple.resCount d (Φ ⟨p, σ⟩) = q} := Nat.card_sigma
    _ ≤ ∑ _p : S, B := sum_le_sum fun p _ ↦ hp p
    _ = (treesFinset n₁ ι η).card * (treesFinset n₂ ι' η').card * B := by
        rw [sum_const, card_univ, Fintype.card_coe, card_product, smul_eq_mul]

/-- **The number of couples with `q` resonant nodes**, with `Λ` uniform in `n` and `q`. For
`d ≥ 1` there is `Λ > 0` such that for all `n` and `0 ≤ q ≤ n`,
`c_{n,q} = |⊔_{n₁+n₂=n} {C ∈ 𝒞_{n₁,n₂} | n_res(C) = q}| ≤ Λ^{n+1} (2(n-q)+1)!`.
Here `𝒞_{n₁,n₂} = ⊔_{η,η',ι,ι'} 𝒞_{n₁,n₂}^{η,η',ι,ι'}`, so the cardinality of the disjoint union is
the sum of the cardinalities. The case `q = n` bounds the number `|ℛ_n|` of fully resonant
couples, as needed in the proof of Proposition 3.16. -/
theorem resonant_couple_count {d : ℕ} (hd : 0 < d) :
    ∃ Λ > 0, ∀ n q : ℕ, q ≤ n →
      ((∑ n₁ ∈ range (n + 1), ∑ η : Fin 2, ∑ η' : Fin 2, ∑ ι : ℤˣ, ∑ ι' : ℤˣ,
        ((coupleFinset n₁ (n - n₁) η η' ι ι').filter fun C ↦ Couple.resCount d C = q).card :
          ℕ) : ℝ) ≤ Λ ^ (n + 1) * (2 * (n - q) + 1).factorial := by
  set X : ℝ := 40 * Real.exp 1 with hXdef
  have hX1 : 1 ≤ X := by
    have := Real.add_one_le_exp 1
    rw [hXdef]
    linarith
  refine ⟨16 * 480 * X ^ 2, by positivity, fun n q hq ↦ ?_⟩
  set a : ℕ → ℕ := fun m ↦ ∑ ι : ℤˣ, ∑ η : Fin 2, (treesFinset m ι η).card with hadef
  have ha : ∀ m, (a m : ℝ) ≤ X ^ (m + 1) := fun m ↦ by
    have h := card_trees_le m
    have h1 : (a m : ℝ) ≤ (4 * (5 * m + 1).choose m : ℕ) := by exact_mod_cast h.1
    push_cast at h1
    exact h1.trans h.2
  have hA : ∀ m ι η, (treesFinset m ι η).card ≤ a m := fun m ι η ↦
    (single_le_sum (f := fun η ↦ (treesFinset m ι η).card) (fun _ _ ↦ Nat.zero_le _)
      (mem_univ η)).trans
      (single_le_sum (f := fun ι ↦ ∑ η : Fin 2, (treesFinset m ι η).card)
        (fun _ _ ↦ Nat.zero_le _) (mem_univ ι))
  set F := (2 * (n - q) + 1).factorial
  set B := n.choose q * 120 ^ n * F
  have hterm : ∀ n₁ ∈ range (n + 1), ∀ (η η' : Fin 2) (ι ι' : ℤˣ),
      ((coupleFinset n₁ (n - n₁) η η' ι ι').filter fun C ↦ Couple.resCount d C = q).card ≤
        a n₁ * a (n - n₁) * B := by
    intro n₁ hn₁ η η' ι ι'
    have hle : n₁ ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hn₁)
    have := card_coupleFinset_resCount_le hd n₁ (n - n₁) η η' ι ι' q
    rw [show n₁ + (n - n₁) = n by omega] at this
    exact this.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (hA _ _ _) (hA _ _ _)))
  have hcard : Fintype.card ℤˣ = 2 := Fintype.card_units_int
  have hsum : (∑ n₁ ∈ range (n + 1), ∑ η : Fin 2, ∑ η' : Fin 2, ∑ ι : ℤˣ, ∑ ι' : ℤˣ,
      ((coupleFinset n₁ (n - n₁) η η' ι ι').filter fun C ↦ Couple.resCount d C = q).card) ≤
      ∑ n₁ ∈ range (n + 1), 16 * (a n₁ * a (n - n₁) * B) := by
    refine sum_le_sum fun n₁ hn₁ ↦ ?_
    calc ∑ η : Fin 2, ∑ η' : Fin 2, ∑ ι : ℤˣ, ∑ ι' : ℤˣ,
          ((coupleFinset n₁ (n - n₁) η η' ι ι').filter fun C ↦ Couple.resCount d C = q).card
        ≤ ∑ _η : Fin 2, ∑ _η' : Fin 2, ∑ _ι : ℤˣ, ∑ _ι' : ℤˣ, a n₁ * a (n - n₁) * B :=
          sum_le_sum fun η _ ↦ sum_le_sum fun η' _ ↦ sum_le_sum fun ι _ ↦
            sum_le_sum fun ι' _ ↦ hterm n₁ hn₁ η η' ι ι'
      _ = 16 * (a n₁ * a (n - n₁) * B) := by
          simp only [sum_const, card_univ, Fintype.card_fin, hcard, smul_eq_mul]
          ring
  have hB : (B : ℝ) ≤ 2 ^ n * 120 ^ n * F := by
    have h2 : (n.choose q : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.choose_le_two_pow n q
    have : (B : ℝ) = n.choose q * 120 ^ n * F := by simp only [B]; push_cast; ring
    rw [this]
    gcongr
  have hF0 : (0 : ℝ) ≤ F := by positivity
  have hn2 : ((n : ℝ) + 1) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
  clear_value a B F X
  have hR : (((∑ n₁ ∈ range (n + 1), 16 * (a n₁ * a (n - n₁) * B) : ℕ)) : ℝ) ≤
      (16 * 480 * X ^ 2) ^ (n + 1) * F := by
    rw [Nat.cast_sum]
    calc ∑ n₁ ∈ range (n + 1), ((16 * (a n₁ * a (n - n₁) * B) : ℕ) : ℝ)
        = ∑ n₁ ∈ range (n + 1), 16 * ((a n₁ : ℝ) * a (n - n₁) * B) := by
          refine sum_congr rfl fun n₁ _ ↦ ?_
          push_cast
          ring
      _ ≤ ∑ n₁ ∈ range (n + 1), 16 * (X ^ (n₁ + 1) * X ^ (n - n₁ + 1) * B) := by
          refine sum_le_sum fun n₁ _ ↦ ?_
          have h1 := ha n₁
          have h2 := ha (n - n₁)
          have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
          have ha0 : (0 : ℝ) ≤ a n₁ := Nat.cast_nonneg _
          gcongr
      _ = ∑ _n₁ ∈ range (n + 1), 16 * (X ^ (n + 2) * B) := by
          refine sum_congr rfl fun n₁ hn₁ ↦ ?_
          have hle : n₁ ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hn₁)
          rw [← pow_add, show n₁ + 1 + (n - n₁ + 1) = n + 2 by omega]
      _ = ((n : ℝ) + 1) * 16 * X ^ (n + 2) * B := by
          rw [sum_const, card_range, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ 2 ^ n * 16 * X ^ (n + 2) * (2 ^ n * 120 ^ n * F) := by
          have hX0 : (0 : ℝ) ≤ X ^ (n + 2) := by positivity
          gcongr
      _ = 16 * 480 ^ n * X ^ (n + 2) * F := by
          rw [show (480 : ℝ) = 2 * 2 * 120 by norm_num, mul_pow, mul_pow]
          ring
      _ ≤ 16 ^ (n + 1) * 480 ^ (n + 1) * X ^ (2 * (n + 1)) * F := by
          have h1 : (16 : ℝ) ≤ 16 ^ (n + 1) := le_self_pow₀ (by norm_num) (by omega)
          have h2 : (480 : ℝ) ^ n ≤ 480 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          have h3 : X ^ (n + 2) ≤ X ^ (2 * (n + 1)) := pow_le_pow_right₀ hX1 (by omega)
          have hX0 : (0 : ℝ) ≤ X := by linarith
          exact mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
            (by positivity) (by positivity)) le_rfl hF0 (by positivity)
      _ = (16 * 480 * X ^ 2) ^ (n + 1) * F := by
          rw [mul_pow, mul_pow, ← pow_mul]
  exact (Nat.cast_le.mpr hsum).trans hR

end WaveTurbulence
