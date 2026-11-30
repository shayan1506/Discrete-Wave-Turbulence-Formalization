/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.ResonantSplit

/-!
# Properties of resonant nodes (Lemma 5.1)

The library's form of Lemma 5.1, `properties_of_resonant_nodes_core`. The paper's statement, with
the uniqueness of the carried leaf, is `properties_of_resonant_nodes`
(`WaveTurbulence.Paper.Section5Resonant`). The couple is assumed to lie in a class
`𝒞_{n,n'}^{η,η',ι,ι'}`, as every couple of the paper does.

* In a signed tree the children of a node of sign `s` have the signs `(s, -s, -s, s, s)`; hence the
  unpaired child of a resonant labelling has the sign of the node and sits at position `1`, `4` or
  `5` (Lean `0, 3, 4`).
* Below a node all of whose descendant nodes are resonant, every child carries a leaf of its own
  sign and momentum (`exists_carried_leaf`, strong induction on the number of leaves below).
* The carried leaves of a cancelling pair are coupled by `σ`, and the momenta of distinct pairs are
  `±` distinct coordinate projections, hence linearly independent.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal ComplexConjugate
open MeasureTheory Filter Topology Set

set_option autoImplicit false

namespace WaveTurbulence

open LabelledTree Torus ResGlue

/-! ### Signs of children in signed trees -/

theorem signAt_append_of_isTree (p : List (Fin 5)) :
    ∀ {n : ℕ} {ι : ℤˣ} {η : Fin 2} {T : LabelledTree}, IsTree n ι η T → p ∈ T.nodeSet →
      ∀ i : Fin 5, T.signAt (p ++ [i]) = childSign (T.signAt p) i := by
  induction p with
  | nil =>
    intro n ι η T hT hp i
    cases hT with
    | leaf => simp [nodeSet] at hp
    | node h₁ h₂ h₃ h₄ h₅ => exact signAt_child_nil (IsTree.node h₁ h₂ h₃ h₄ h₅) i
  | cons a q ih =>
    intro n ι η T hT hp i
    cases hT with
    | leaf => simp [nodeSet] at hp
    | node h₁ h₂ h₃ h₄ h₅ =>
      have hq := (mem_nodeSet_cons.mp hp).2
      fin_cases a
      · exact ih h₁ hq i
      · exact ih h₂ hq i
      · exact ih h₃ hq i
      · exact ih h₄ hq i
      · exact ih h₅ hq i

theorem sgnPat_ne_of_add_eq_zero {s : ℤˣ} {a b : Fin 5}
    (h : ((childSign s a : ℤˣ) : ℤ) + childSign s b = 0) : sgnPat a ≠ sgnPat b := by
  intro hab
  rw [childSign_eq_sgnPat, childSign_eq_sgnPat, hab] at h
  rcases Int.units_eq_one_or s with rfl | rfl <;> split_ifs at h <;> simp at h

theorem unpaired_of_pairs : ∀ a b c e u : Fin 5, a ≠ b → a ≠ c → a ≠ e → a ≠ u → b ≠ c →
    b ≠ e → b ≠ u → c ≠ e → c ≠ u → e ≠ u → sgnPat a ≠ sgnPat b → sgnPat c ≠ sgnPat e →
    sgnPat u = true ∧ (u = 0 ∨ u = 3 ∨ u = 4) := by
  decide

theorem fin5_cases (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  fin_cases i <;> simp

namespace Couple

variable {C : Couple} {d : ℕ}

theorem vtxSign_child_of_mem {n n' : ℕ} {η η' : Fin 2} {ι ι' : ℤˣ}
    (hCm : C ∈ couples n n' η η' ι ι') (v : C.Node) (i : Fin 5) :
    C.vtxSign (C.child v i) = childSign (C.nodeSign v) i := by
  rcases v with v | v
  · exact signAt_append_of_isTree v.1 hCm.1 v.2 i
  · exact signAt_append_of_isTree v.1 hCm.2 v.2 i

/-- **The first claim of Lemma 5.1, for one labelling** (signed trees). -/
theorem unpaired_sign_pos {n n' : ℕ} {η η' : Fin 2} {ι ι' : ℤˣ}
    (hCm : C ∈ couples n n' η η' ι ι') {v : C.Node} {π : Equiv.Perm (Fin 5)}
    (hπ : C.IsResonantLabelling d v π) :
    C.vtxSign (C.child v (π 4)) = C.nodeSign v ∧ π 4 ∈ ({0, 3, 4} : Finset (Fin 5)) := by
  obtain ⟨⟨hs1, -⟩, ⟨hs2, -⟩⟩ := hπ
  rw [vtxSign_child_of_mem hCm, vtxSign_child_of_mem hCm] at hs1 hs2
  have hπi : ∀ a b : Fin 5, a ≠ b → π a ≠ π b := fun a b h ↦ π.injective.ne h
  obtain ⟨h1, h2⟩ := unpaired_of_pairs (π 0) (π 1) (π 2) (π 3) (π 4) (hπi 0 1 (by decide))
    (hπi 0 2 (by decide)) (hπi 0 3 (by decide)) (hπi 0 4 (by decide)) (hπi 1 2 (by decide))
    (hπi 1 3 (by decide)) (hπi 1 4 (by decide)) (hπi 2 3 (by decide)) (hπi 2 4 (by decide))
    (hπi 3 4 (by decide)) (sgnPat_ne_of_add_eq_zero hs1) (sgnPat_ne_of_add_eq_zero hs2)
  refine ⟨?_, ?_⟩
  · rw [vtxSign_child_of_mem hCm, childSign_eq_sgnPat, ite_eq_left h1]
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    exact h2

/-! ### Vertices, leaves and the carried leaf -/

theorem vtx_node_or_leaf (x : C.Vtx) : (∃ μ, x = C.nodeVtx μ) ∨ ∃ ℓ, x = C.leafVtx ℓ := by
  rcases x with ⟨p, hp⟩ | ⟨p, hp⟩
  · rcases Finset.mem_union.mp hp with h | h
    · exact Or.inl ⟨Sum.inl ⟨p, h⟩, rfl⟩
    · exact Or.inr ⟨Sum.inl ⟨p, h⟩, rfl⟩
  · rcases Finset.mem_union.mp hp with h | h
    · exact Or.inl ⟨Sum.inr ⟨p, h⟩, rfl⟩
    · exact Or.inr ⟨Sum.inr ⟨p, h⟩, rfl⟩

theorem vtxLE_refl (x : C.Vtx) : C.vtxLE x x := by
  rcases x with p | p <;> exact List.prefix_refl _

theorem vtxLE_trans {x y z : C.Vtx} (h₁ : C.vtxLE x y) (h₂ : C.vtxLE y z) : C.vtxLE x z := by
  rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;>
    first | exact absurd h₁ id | exact absurd h₂ id | exact h₂.trans h₁

theorem nodeLE_of_vtxLE_child {μ v : C.Node} {a : Fin 5}
    (h : C.vtxLE (C.nodeVtx μ) (C.child v a)) : C.nodeLE μ v := by
  rcases μ with μ | μ <;> rcases v with v | v
  · exact (List.prefix_append _ _).trans h
  · exact absurd h id
  · exact absurd h id
  · exact (List.prefix_append _ _).trans h

theorem leavesBelow_child_subset (μ : C.Node) (i : Fin 5) :
    C.leavesBelow (C.child μ i) ⊆ C.leavesBelow (C.nodeVtx μ) := by
  intro l hl
  rw [mem_leavesBelow_iff] at hl ⊢
  rw [isLeft_child, vpos_child] at hl
  rcases μ with μ | μ
  · exact ⟨hl.1, (List.prefix_append _ _).trans hl.2⟩
  · exact ⟨hl.1, (List.prefix_append _ _).trans hl.2⟩

theorem leavesBelow_nonempty (x : C.Vtx) : (C.leavesBelow x).Nonempty := by
  rcases x with ⟨p, hp⟩ | ⟨p, hp⟩
  · obtain ⟨l, hl, hpl, -⟩ := C.T.exists_descent_leaf (fun _ ↦ 0) hp
    exact ⟨Sum.inl ⟨l, hl⟩, C.mem_leavesBelow_inl.mpr ⟨⟨l, hl⟩, rfl, hpl⟩⟩
  · obtain ⟨l, hl, hpl, -⟩ := C.T'.exists_descent_leaf (fun _ ↦ 0) hp
    exact ⟨Sum.inr ⟨l, hl⟩, C.mem_leavesBelow_inr.mpr ⟨⟨l, hl⟩, rfl, hpl⟩⟩

theorem card_leavesBelow_child_lt (μ : C.Node) {i j : Fin 5} (hij : i ≠ j) :
    (C.leavesBelow (C.child μ i)).card < (C.leavesBelow (C.nodeVtx μ)).card := by
  refine Finset.card_lt_card ⟨C.leavesBelow_child_subset μ i, fun hsup ↦ ?_⟩
  obtain ⟨l, hl⟩ := C.leavesBelow_nonempty (C.child μ j)
  exact Finset.disjoint_left.mp (C.disjoint_leavesBelow_child μ hij)
    (hsup (C.leavesBelow_child_subset μ j hl)) hl

/-- **The carried leaf** (proof of Lemma 5.1): below a vertex all of whose descendant nodes are
resonant there is a leaf of the same sign and momentum. -/
theorem exists_carried_leaf {n n' : ℕ} {η η' : Fin 2} {ι ι' : ℤˣ}
    (hCm : C ∈ couples n n' η η' ι ι') (x : C.Vtx)
    (hx : ∀ μ : C.Node, C.vtxLE (C.nodeVtx μ) x → C.IsResonant d μ) :
    ∃ ℓ ∈ C.leavesBelow x, coupleLeafSign ℓ = C.vtxSign x ∧
      C.momentum d x = C.momentum d (C.leafVtx ℓ) := by
  suffices h : ∀ N, ∀ x : C.Vtx, (C.leavesBelow x).card = N →
      (∀ μ : C.Node, C.vtxLE (C.nodeVtx μ) x → C.IsResonant d μ) →
      ∃ ℓ ∈ C.leavesBelow x, coupleLeafSign ℓ = C.vtxSign x ∧
        C.momentum d x = C.momentum d (C.leafVtx ℓ) from h _ x rfl hx
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
    intro x hN hx
    rcases vtx_node_or_leaf x with ⟨μ, rfl⟩ | ⟨ℓ, rfl⟩
    · obtain ⟨π, hπ⟩ := hx μ (vtxLE_refl _)
      have hsign := (unpaired_sign_pos hCm hπ).1
      have hmom := momentum_fifth_eq hπ.1.2 hπ.2.2
      have hne : π 4 ≠ π 0 := π.injective.ne (by decide)
      obtain ⟨ℓ, hℓ, hs, hm⟩ := IH _ (hN ▸ C.card_leavesBelow_child_lt μ hne)
        (C.child μ (π 4)) rfl fun μ' h ↦ hx μ' (vtxLE_trans h (C.vtxLE_child μ (π 4)))
      refine ⟨ℓ, C.leavesBelow_child_subset μ (π 4) hℓ, ?_, hmom.symm.trans hm⟩
      rw [hs, hsign]
      rcases μ with μ | μ <;> rfl
    · refine ⟨ℓ, by rw [leavesBelow_leafVtx]; exact Finset.mem_singleton_self _, ?_, rfl⟩
      rcases ℓ with l | l <;> rfl

/-! ### Coupled pairs and independent momenta -/

theorem σ_eq_of_momentum_add (hd : 0 < d) {a b : CoupleLeaf C.T C.T'} (hab : a ≠ b)
    (h : C.momentum d (C.leafVtx a) + C.momentum d (C.leafVtx b) = 0) : C.σ a = b := by
  have hdisj : Disjoint (C.leavesBelow (C.leafVtx a)) (C.leavesBelow (C.leafVtx b)) := by
    rw [leavesBelow_leafVtx, leavesBelow_leafVtx]
    exact Finset.disjoint_singleton.mpr hab
  have hmem : a ∈ C.leavesBelow (C.leafVtx a) ∪ C.leavesBelow (C.leafVtx b) := by
    rw [leavesBelow_leafVtx]
    exact Finset.mem_union_left _ (Finset.mem_singleton_self a)
  have h' := (C.invariant_of_momentum_add_eq_zero hd hdisj h a).mp hmem
  rw [leavesBelow_leafVtx, leavesBelow_leafVtx, Finset.mem_union, Finset.mem_singleton,
    Finset.mem_singleton] at h'
  rcases h' with h1 | h1
  · exfalso
    have hs := C.sign_σ a
    rw [h1] at hs
    rcases C.sign_eq_one_or_neg_one a with h2 | h2 <;> rw [h2] at hs <;> exact absurd hs (by decide)
  · exact h1

/-- The positive leaf of the pair `{ℓ, σ ℓ}`. -/
def posRep (C : Couple) (ℓ : CoupleLeaf C.T C.T') : C.PosLeaf :=
  if h : coupleLeafSign ℓ = 1 then ⟨ℓ, h⟩
  else ⟨C.σ ℓ, C.sign_σ_of_neg ((C.sign_eq_one_or_neg_one ℓ).resolve_left h)⟩

/-- The sign `±1` with `K_C(ℓ) = ± κ(posRep ℓ)`. -/
def sgnUnit (C : Couple) (ℓ : CoupleLeaf C.T C.T') : ℝˣ :=
  if coupleLeafSign ℓ = 1 then 1 else -1

theorem leafMomentum_eq_smul (C : Couple) (d : ℕ) (ℓ : CoupleLeaf C.T C.T') :
    C.leafMomentum d ℓ = C.sgnUnit ℓ • LinearMap.proj (C.posRep ℓ) := by
  unfold leafMomentum sgnUnit posRep
  split_ifs with h
  · rw [one_smul]
  · rw [Units.smul_def, Units.val_neg, Units.val_one]
    exact (neg_one_smul ℝ _).symm

theorem posRep_val (ℓ : CoupleLeaf C.T C.T') :
    (C.posRep ℓ).1 = ℓ ∨ (C.posRep ℓ).1 = C.σ ℓ := by
  unfold posRep
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem eq_or_eq_σ_of_posRep_eq {ℓ ℓ' : CoupleLeaf C.T C.T'} (h : C.posRep ℓ = C.posRep ℓ') :
    ℓ' = ℓ ∨ ℓ' = C.σ ℓ := by
  have h' := congrArg Subtype.val h
  rcases posRep_val ℓ with h1 | h1 <;> rcases posRep_val ℓ' with h2 | h2 <;> rw [h1, h2] at h'
  · exact Or.inl h'.symm
  · exact Or.inr (by rw [h', C.σ_involutive])
  · exact Or.inr h'.symm
  · exact Or.inl (C.σ_involutive.injective h').symm

theorem linearIndependent_leafMomentum (hd : 0 < d) {κ : Type*} (ℓ : κ → CoupleLeaf C.T C.T')
    (h : Function.Injective fun i ↦ C.posRep (ℓ i)) :
    LinearIndependent ℝ fun i ↦ C.leafMomentum d (ℓ i) := by
  have := ((C.linearIndependent_proj d hd).comp _ h).units_smul fun i ↦ C.sgnUnit (ℓ i)
  convert this using 1
  funext i
  rw [leafMomentum_eq_smul]
  rfl

end Couple

/-! ### Lemma 5.1 -/

/-- **Lemma 5.1, library form.** For `d ≥ 1` and a couple `C` of signed trees: (1) in any choice
of the two cancelling child pairs, the unpaired child has sign `ι_𝔫` and occupies position `1`,
`4` or `5` (Lean `0, 3, 4`); (2) if every branching node `μ ≤ 𝔫` is resonant, for every such
labelling there are leaves `𝔩ᵢ` below (or equal to) the children `𝔫ᵢ` with `ι_{𝔩ᵢ} = ι_{𝔫ᵢ}`,
`K_C(𝔫ᵢ) = K_C(𝔩ᵢ)`, `σ(𝔩₁) = 𝔩₂`, `σ(𝔩₃) = 𝔩₄`, `K_C(𝔫₅) = K_C(𝔫)`, the maps
`K_C(𝔫₁), K_C(𝔫₃), K_C(𝔫₅)` are linearly independent, and so are `K_C(𝔫ᵢ), K_C(𝔫₅)`. -/
theorem properties_of_resonant_nodes_core {d : ℕ} (hd : 0 < d) (C : Couple) {n n' : ℕ}
    {η η' : Fin 2} {ι ι' : ℤˣ} (hCm : C ∈ couples n n' η η' ι ι') (v : C.Node) :
    (∀ π : Equiv.Perm (Fin 5), C.IsResonantLabelling d v π →
      C.vtxSign (C.child v (π 4)) = C.nodeSign v ∧ π 4 ∈ ({0, 3, 4} : Finset (Fin 5))) ∧
    ((∀ μ : C.Node, C.nodeLE μ v → C.IsResonant d μ) →
      ∀ π : Equiv.Perm (Fin 5), C.IsResonantLabelling d v π →
        ∃ ℓ : Fin 5 → CoupleLeaf C.T C.T',
          (∀ i, ℓ i ∈ C.leavesBelow (C.child v (π i))) ∧
          (∀ i, coupleLeafSign (ℓ i) = C.vtxSign (C.child v (π i))) ∧
          (∀ i, C.momentum d (C.child v (π i)) = C.momentum d (C.leafVtx (ℓ i))) ∧
          C.σ (ℓ 0) = ℓ 1 ∧ C.σ (ℓ 2) = ℓ 3 ∧
          C.momentum d (C.child v (π 4)) = C.momentum d (C.nodeVtx v) ∧
          LinearIndependent ℝ ![C.momentum d (C.child v (π 0)), C.momentum d (C.child v (π 2)),
            C.momentum d (C.child v (π 4))] ∧
          ∀ i : Fin 4, LinearIndependent ℝ
            ![C.momentum d (C.child v (π i.castSucc)), C.momentum d (C.child v (π 4))]) := by
  refine ⟨fun π hπ ↦ Couple.unpaired_sign_pos hCm hπ, fun hres π hπ ↦ ?_⟩
  have hx : ∀ i, ∀ μ : C.Node, C.vtxLE (C.nodeVtx μ) (C.child v (π i)) → C.IsResonant d μ :=
    fun i μ h ↦ hres μ (Couple.nodeLE_of_vtxLE_child h)
  choose ℓ hℓmem hℓsign hℓmom using fun i ↦
    Couple.exists_carried_leaf hCm (C.child v (π i)) (hx i)
  have hdist : ∀ i j, i ≠ j → ℓ i ≠ ℓ j := fun i j hij h ↦
    Finset.disjoint_left.mp (C.disjoint_leavesBelow_child v (π.injective.ne hij)) (hℓmem i)
      (h ▸ hℓmem j)
  have hlm : ∀ i, C.momentum d (C.child v (π i)) = C.leafMomentum d (ℓ i) := fun i ↦
    (hℓmom i).trans (C.momentum_leafVtx d _)
  obtain ⟨⟨-, hm1⟩, ⟨-, hm2⟩⟩ := hπ
  have hσ01 : C.σ (ℓ 0) = ℓ 1 := Couple.σ_eq_of_momentum_add hd (hdist 0 1 (by decide))
    (by rw [← hℓmom, ← hℓmom]; exact hm1)
  have hσ23 : C.σ (ℓ 2) = ℓ 3 := Couple.σ_eq_of_momentum_add hd (hdist 2 3 (by decide))
    (by rw [← hℓmom, ← hℓmom]; exact hm2)
  have hσ10 : C.σ (ℓ 1) = ℓ 0 := by rw [← hσ01, C.σ_involutive]
  have hσ32 : C.σ (ℓ 3) = ℓ 2 := by rw [← hσ23, C.σ_involutive]
  have hP4 : ∀ i : Fin 5, i ≠ 4 → C.posRep (ℓ i) ≠ C.posRep (ℓ 4) := by
    intro i hi h
    rcases Couple.eq_or_eq_σ_of_posRep_eq h with h' | h'
    · exact hdist 4 i (Ne.symm hi) h'
    · rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
      · rw [hσ01] at h'
        exact hdist 4 1 (by decide) h'
      · rw [hσ10] at h'
        exact hdist 4 0 (by decide) h'
      · rw [hσ23] at h'
        exact hdist 4 3 (by decide) h'
      · rw [hσ32] at h'
        exact hdist 4 2 (by decide) h'
      · exact hi rfl
  have hP02 : C.posRep (ℓ 0) ≠ C.posRep (ℓ 2) := by
    intro h
    rcases Couple.eq_or_eq_σ_of_posRep_eq h with h' | h'
    · exact hdist 2 0 (by decide) h'
    · rw [hσ01] at h'
      exact hdist 2 1 (by decide) h'
  refine ⟨ℓ, hℓmem, hℓsign, hℓmom, hσ01, hσ23, Couple.momentum_fifth_eq hm1 hm2, ?_,
    fun i ↦ ?_⟩
  · have e : ![C.momentum d (C.child v (π 0)), C.momentum d (C.child v (π 2)),
        C.momentum d (C.child v (π 4))] = fun k ↦ C.leafMomentum d (![ℓ 0, ℓ 2, ℓ 4] k) := by
      funext k
      fin_cases k
      · exact hlm 0
      · exact hlm 2
      · exact hlm 4
    rw [e]
    refine Couple.linearIndependent_leafMomentum hd _ fun a b h ↦ ?_
    fin_cases a <;> fin_cases b
    all_goals first
      | rfl
      | exact absurd h hP02
      | exact absurd h.symm hP02
      | exact absurd h (hP4 0 (by decide))
      | exact absurd h.symm (hP4 0 (by decide))
      | exact absurd h (hP4 2 (by decide))
      | exact absurd h.symm (hP4 2 (by decide))
  · have hi : i.castSucc ≠ (4 : Fin 5) := by
      intro h
      have := Fin.castSucc_lt_last i
      rw [h] at this
      exact absurd this (by decide)
    have e : ![C.momentum d (C.child v (π i.castSucc)), C.momentum d (C.child v (π 4))] =
        fun k ↦ C.leafMomentum d (![ℓ i.castSucc, ℓ 4] k) := by
      funext k
      fin_cases k
      · exact hlm _
      · exact hlm 4
    rw [e]
    refine Couple.linearIndependent_leafMomentum hd _ fun a b h ↦ ?_
    fin_cases a <;> fin_cases b
    all_goals first
      | rfl
      | exact absurd h (hP4 _ hi)
      | exact absurd h.symm (hP4 _ hi)

end WaveTurbulence
