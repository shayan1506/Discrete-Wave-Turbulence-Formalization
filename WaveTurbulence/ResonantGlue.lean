/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.ResonantDefs

/-!
# The resonant gluing: the converse of Lemma 5.2, and parts of Lemma 5.3

The gluing of three fully resonant subcouples along one of the six configurations of Lemma 5.2,
and the parts of Lemma 5.3 that concern decorations, the branching root and the zero order.

* The gluing API. For `Couple.ofLeafEquiv`, leaf wave numbers, leaf momenta and the coupling
  map transport along the leaf regrouping (`leafWave_ofLeafEquiv`, `leafMomentum_ofLeafEquiv`).
  For the left/right gluings `glueL`/`glueR`, signs, wave numbers and momenta of vertices of the
  branching tree and of the other tree transport to the slot vertices of the subcouples
  (`slotVtx`, `slotNode`, `slotWave`).
* `all_types_of_resonant_nodes_glue`: gluing gives a member of `Res_{n+1}` branching at `τ` (the
  converse of Lemma 5.2, used in the proof of Proposition 5.4).
* `resonant_decoration_factorization_a`: the decoration bijection eq. (5.6);
  `resonant_decoration_factorization_b`: the coefficient of the branching root, which gives the
  case distinction of eq. (5.5); `resonant_decoration_factorization_c`: the zero-order values
  eq. (5.4).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal ComplexConjugate
open MeasureTheory Filter Topology Set

set_option autoImplicit false

namespace WaveTurbulence

open LabelledTree Torus ResGlue

/-! ## The gluing API -/

namespace ResGlue

open Finset

/-! ### Couples glued along a leaf regrouping -/

section OfLeafEquiv

variable {T T' : LabelledTree} (C : Fin 3 → Couple)
  (e : CoupleLeaf T T' ≃ Σ m, CoupleLeaf (C m).T (C m).T')
  (he : ∀ x, coupleLeafSign (e x).2 = coupleLeafSign x)

/-- The positive leaves of `Couple.ofLeafEquiv C e he`, regrouped by subcouple. -/
def ofLeafPosEquiv : (Couple.ofLeafEquiv C e he).PosLeaf ≃ Σ m, (C m).PosLeaf :=
  (Equiv.subtypeEquiv e fun x ↦ by rw [he]; rfl).trans (posRegroup C)

/-- Restriction of real decorations to the `m`-th subcouple. -/
def restrLin (d : ℕ) (m : Fin 3) :
    ((Couple.ofLeafEquiv C e he).PosLeaf → Fin d → ℝ) →ₗ[ℝ] ((C m).PosLeaf → Fin d → ℝ) :=
  LinearMap.funLeft ℝ (Fin d → ℝ) fun l ↦ (ofLeafPosEquiv C e he).symm ⟨m, l⟩

variable {C e}

include he in
theorem coupleLeafSign_symm (m : Fin 3) (y : CoupleLeaf (C m).T (C m).T') :
    coupleLeafSign (e.symm ⟨m, y⟩) = coupleLeafSign y := by
  have h := he (e.symm ⟨m, y⟩)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

theorem ofLeafEquiv_σ_symm (m : Fin 3) (y : CoupleLeaf (C m).T (C m).T') :
    (Couple.ofLeafEquiv C e he).σ (e.symm ⟨m, y⟩) = e.symm ⟨m, (C m).σ y⟩ := by
  change e.symm (Sigma.map id (fun m ↦ (C m).σ) (e (e.symm ⟨m, y⟩))) = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem leafWave_ofLeafEquiv {d : ℕ} (κ : (Couple.ofLeafEquiv C e he).Decoration d) (m : Fin 3)
    (y : CoupleLeaf (C m).T (C m).T') :
    (Couple.ofLeafEquiv C e he).leafWave κ (e.symm ⟨m, y⟩) =
      (C m).leafWave (fun l ↦ κ ((ofLeafPosEquiv C e he).symm ⟨m, l⟩)) y := by
  have hs := coupleLeafSign_symm he m y
  unfold Couple.leafWave
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hs.symm.trans h1) h2
  · exact absurd (hs.trans h2) h1
  · congr 2
    exact Subtype.ext (ofLeafEquiv_σ_symm he m y)

theorem leafMomentum_ofLeafEquiv (d : ℕ) (m : Fin 3) (y : CoupleLeaf (C m).T (C m).T') :
    (Couple.ofLeafEquiv C e he).leafMomentum d (e.symm ⟨m, y⟩) =
      ((C m).leafMomentum d y).comp (restrLin C e he d m) := by
  have hs := coupleLeafSign_symm he m y
  unfold Couple.leafMomentum
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hs.symm.trans h1) h2
  · exact absurd (hs.trans h2) h1
  · rw [LinearMap.neg_comp]
    congr 1
    refine LinearMap.ext fun κ ↦ ?_
    change κ _ = κ _
    exact congrArg κ (Subtype.ext (ofLeafEquiv_σ_symm he m y))

end OfLeafEquiv

theorem comp_sum_lin {ιs M N P : Type*} [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
    [Module ℝ M] [Module ℝ N] [Module ℝ P] (s : Finset ιs) (f : ιs → N →ₗ[ℝ] P)
    (g : M →ₗ[ℝ] N) : (∑ i ∈ s, f i).comp g = ∑ i ∈ s, (f i).comp g := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.sum_apply]

/-! ### Slots -/

section Slots

variable (C : Fin 3 → Couple)

/-- The leaf of the subcouple `C x.1` at a leaf of the slot tree `subTree C x`. -/
def slotLeaf (x : Fin 3 × Bool) (l : ↥(subTree C x).leafSet) : CoupleLeaf (C x.1).T (C x.1).T' :=
  (slotRegroup C ⟨x, l⟩).2

/-- The vertex of the subcouple `C x.1` at a vertex of the slot tree `subTree C x`. -/
def slotVtx : (x : Fin 3 × Bool) → (q : List (Fin 5)) → q ∈ (subTree C x).vtxSet → (C x.1).Vtx
  | (_, false), q, hq => Sum.inl ⟨q, hq⟩
  | (_, true), q, hq => Sum.inr ⟨q, hq⟩

/-- The node of the subcouple `C x.1` at a node of the slot tree `subTree C x`. -/
def slotNode : (x : Fin 3 × Bool) → (q : List (Fin 5)) → q ∈ (subTree C x).nodeSet → (C x.1).Node
  | (_, false), q, hq => Sum.inl ⟨q, hq⟩
  | (_, true), q, hq => Sum.inr ⟨q, hq⟩

/-- The wave number at position `q` of the slot tree `x`, for decorations `κs` of the subcouples. -/
def slotWave {d : ℕ} (κs : ∀ m, (C m).Decoration d) (x : Fin 3 × Bool) (q : List (Fin 5)) :
    Fin d → ℤ :=
  bif x.2 then (C x.1).nodeWaveRight (κs x.1) q else (C x.1).nodeWaveLeft (κs x.1) q

variable {C}

theorem slotRegroup_mk (x : Fin 3 × Bool) (l : ↥(subTree C x).leafSet) :
    slotRegroup C ⟨x, l⟩ = ⟨x.1, slotLeaf C x l⟩ := rfl

theorem sum_filter_slotLeaf {A : Type*} [AddCommMonoid A] (x : Fin 3 × Bool)
    (f : CoupleLeaf (C x.1).T (C x.1).T' → A) (q : List (Fin 5))
    (hq : q ∈ (subTree C x).vtxSet) :
    ∑ l ∈ univ.filter (fun l : ↥(subTree C x).leafSet ↦ q <+: l.1), f (slotLeaf C x l) =
      ∑ l ∈ (C x.1).leavesBelow (slotVtx C x q hq), f l := by
  rcases x with ⟨m, _ | _⟩ <;> simp only [slotVtx, Couple.leavesBelow, sum_map] <;> rfl

theorem sum_filter_slotLeaf_leafWave {d : ℕ} (κs : ∀ m, (C m).Decoration d) (x : Fin 3 × Bool)
    (q : List (Fin 5)) :
    ∑ l ∈ univ.filter (fun l : ↥(subTree C x).leafSet ↦ q <+: l.1),
        (C x.1).leafWave (κs x.1) (slotLeaf C x l) = slotWave C κs x q := by
  rcases x with ⟨m, _ | _⟩ <;> rfl

theorem vtxSign_slotVtx (x : Fin 3 × Bool) (q : List (Fin 5)) (hq : q ∈ (subTree C x).vtxSet) :
    (C x.1).vtxSign (slotVtx C x q hq) = (subTree C x).signAt q := by
  rcases x with ⟨m, _ | _⟩ <;> rfl

theorem child_slotNode (x : Fin 3 × Bool) (q : List (Fin 5)) (hq : q ∈ (subTree C x).nodeSet)
    (a : Fin 5) :
    (C x.1).child (slotNode C x q hq) a = slotVtx C x (q ++ [a]) (append_mem_vtxSet hq a) := by
  rcases x with ⟨m, _ | _⟩ <;> rfl

theorem slotWave_root_add {d : ℕ} (κs : ∀ m, (C m).Decoration d) (m : Fin 3) :
    slotWave C κs (m, false) [] + slotWave C κs (m, true) [] = 0 :=
  (C m).nodeWaveLeft_add_nodeWaveRight_root (κs m)

end Slots

/-! ### The branching tree -/

section Branch

variable (ιs : ℤˣ) (ηs : Fin 2) (j : Fin 6) (C : Fin 3 → Couple)

theorem branchLeafEquiv_symm_val (i : Fin 5) (l : ↥(subTree C (resPattern j i)).leafSet) :
    ((branchLeafEquiv ιs ηs j C).symm ⟨i, l⟩).1 = i :: l.1 := rfl

theorem sum_resBranch_leaf {A : Type*} [AddCommMonoid A]
    (F : ↥(resBranch ιs ηs j C).leafSet → A) :
    ∑ l, F l = ∑ i, ∑ l : ↥(subTree C (resPattern j i)).leafSet,
      F ((branchLeafEquiv ιs ηs j C).symm ⟨i, l⟩) := by
  rw [← (branchLeafEquiv ιs ηs j C).symm.sum_comp, Fintype.sum_sigma]

theorem sum_filter_resBranch_cons {A : Type*} [AddCommMonoid A]
    (F : ↥(resBranch ιs ηs j C).leafSet → A) (i : Fin 5) (q : List (Fin 5)) :
    ∑ l ∈ univ.filter (fun l : ↥(resBranch ιs ηs j C).leafSet ↦ i :: q <+: l.1), F l =
      ∑ l ∈ univ.filter (fun l : ↥(subTree C (resPattern j i)).leafSet ↦ q <+: l.1),
        F ((branchLeafEquiv ιs ηs j C).symm ⟨i, l⟩) := by
  rw [sum_filter, sum_filter, sum_resBranch_leaf, Finset.sum_eq_single i]
  · simp only [branchLeafEquiv_symm_val, List.cons_prefix_cons, true_and]
  · intro b _ hb
    refine sum_eq_zero fun l _ ↦ ?_
    simp only [branchLeafEquiv_symm_val, List.cons_prefix_cons]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h.1.symm hb
  · simp

variable {ιs ηs j C}

theorem mem_vtxSet_slot {i : Fin 5} {q : List (Fin 5)}
    (h : i :: q ∈ (resBranch ιs ηs j C).vtxSet) : q ∈ (subTree C (resPattern j i)).vtxSet := by
  rw [← child_resBranch ιs ηs j C i]
  exact (isNode_of_cons_mem_vtxSet h).2

theorem mem_nodeSet_slot {i : Fin 5} {q : List (Fin 5)}
    (h : i :: q ∈ (resBranch ιs ηs j C).nodeSet) : q ∈ (subTree C (resPattern j i)).nodeSet := by
  rw [← child_resBranch ιs ηs j C i]
  exact (mem_nodeSet_cons.mp h).2

theorem signAt_resBranch_cons (i : Fin 5) (q : List (Fin 5)) :
    (resBranch ιs ηs j C).signAt (i :: q) = (subTree C (resPattern j i)).signAt q := by
  change ((resBranch ιs ηs j C).child i).signAt q = _
  rw [child_resBranch]

theorem colourAt_resBranch_cons (i : Fin 5) (q : List (Fin 5)) :
    (resBranch ιs ηs j C).colourAt (i :: q) = (subTree C (resPattern j i)).colourAt q := by
  change ((resBranch ιs ηs j C).child i).colourAt q = _
  rw [child_resBranch]

theorem leftLeafEquiv_inl (i : Fin 5) (l : ↥(subTree C (resPattern j i)).leafSet) :
    leftLeafEquiv ιs ηs j C (Sum.inl ((branchLeafEquiv ιs ηs j C).symm ⟨i, l⟩)) =
      ⟨(resPattern j i).1, slotLeaf C (resPattern j i) l⟩ := rfl

theorem leftLeafEquiv_inr (l : ↥(C 2).T'.leafSet) :
    leftLeafEquiv ιs ηs j C (Sum.inr l) = ⟨2, Sum.inr l⟩ := rfl

theorem rightLeafEquiv_inr (i : Fin 5) (l : ↥(subTree C (resPattern j i)).leafSet) :
    rightLeafEquiv ιs ηs j C (Sum.inr ((branchLeafEquiv ιs ηs j C).symm ⟨i, l⟩)) =
      ⟨(resPattern j i).1, slotLeaf C (resPattern j i) l⟩ := rfl

theorem rightLeafEquiv_inl (l : ↥(C 2).T'.leafSet) :
    rightLeafEquiv ιs ηs j C (Sum.inl l) = ⟨2, Sum.inr l⟩ := rfl

end Branch

/-! ### Left and right gluing: transport of signs, wave numbers and momenta -/

section Glue

variable {ιs : ℤˣ} {ηs : Fin 2} {j : Fin 6} {C : Fin 3 → Couple}

theorem sum_filter_resBranch_nil {A : Type*} [AddCommMonoid A]
    (F : ↥(resBranch ιs ηs j C).leafSet → A) :
    ∑ l ∈ univ.filter (fun l : ↥(resBranch ιs ηs j C).leafSet ↦ [] <+: l.1), F l =
      ∑ i, ∑ l ∈ univ.filter (fun l : ↥(subTree C (resPattern j i)).leafSet ↦ [] <+: l.1),
        F ((branchLeafEquiv ιs ηs j C).symm ⟨i, l⟩) := by
  simp only [List.nil_prefix, filter_true]
  exact sum_resBranch_leaf ιs ηs j C F

theorem leftLeafEquiv_symm_slot (i : Fin 5) (l : ↥(subTree C (resPattern j i)).leafSet) :
    (leftLeafEquiv ιs ηs j C).symm ⟨(resPattern j i).1, slotLeaf C (resPattern j i) l⟩ =
      Sum.inl ((branchLeafEquiv ιs ηs j C).symm ⟨i, l⟩) := by
  rw [← leftLeafEquiv_inl]
  exact Equiv.symm_apply_apply _ _

theorem leftLeafEquiv_symm_other (l : ↥(C 2).T'.leafSet) :
    (leftLeafEquiv ιs ηs j C).symm ⟨2, Sum.inr l⟩ = Sum.inr l := by
  rw [← leftLeafEquiv_inr (ιs := ιs) (ηs := ηs) (j := j)]
  exact Equiv.symm_apply_apply _ _

theorem rightLeafEquiv_symm_slot (i : Fin 5) (l : ↥(subTree C (resPattern j i)).leafSet) :
    (rightLeafEquiv ιs ηs j C).symm ⟨(resPattern j i).1, slotLeaf C (resPattern j i) l⟩ =
      Sum.inr ((branchLeafEquiv ιs ηs j C).symm ⟨i, l⟩) := by
  rw [← rightLeafEquiv_inr]
  exact Equiv.symm_apply_apply _ _

theorem rightLeafEquiv_symm_other (l : ↥(C 2).T'.leafSet) :
    (rightLeafEquiv ιs ηs j C).symm ⟨2, Sum.inr l⟩ = Sum.inl l := by
  rw [← rightLeafEquiv_inl (ιs := ιs) (ηs := ηs) (j := j)]
  exact Equiv.symm_apply_apply _ _

/-- The restriction of a decoration of `glueL` to the subcouples. -/
abbrev restrL {d : ℕ} (κ : (glueL ιs ηs j C).Decoration d) (m : Fin 3) : (C m).Decoration d :=
  fun l ↦ κ ((ofLeafPosEquiv C (leftLeafEquiv ιs ηs j C) (leftLeafEquiv_sign ιs ηs j C)).symm
    ⟨m, l⟩)

/-- The restriction of a decoration of `glueR` to the subcouples. -/
abbrev restrR {d : ℕ} (κ : (glueR ιs ηs j C).Decoration d) (m : Fin 3) : (C m).Decoration d :=
  fun l ↦ κ ((ofLeafPosEquiv C (rightLeafEquiv ιs ηs j C) (rightLeafEquiv_sign ιs ηs j C)).symm
    ⟨m, l⟩)

theorem leafWave_glueL_slot {d : ℕ} (κ : (glueL ιs ηs j C).Decoration d) (i : Fin 5)
    (l : ↥(subTree C (resPattern j i)).leafSet) :
    (glueL ιs ηs j C).leafWave κ (Sum.inl ((branchLeafEquiv ιs ηs j C).symm ⟨i, l⟩)) =
      (C (resPattern j i).1).leafWave (restrL κ (resPattern j i).1)
        (slotLeaf C (resPattern j i) l) :=
  (congrArg ((glueL ιs ηs j C).leafWave κ) (leftLeafEquiv_symm_slot i l)).symm.trans
    (leafWave_ofLeafEquiv _ κ _ _)

theorem leafWave_glueL_other {d : ℕ} (κ : (glueL ιs ηs j C).Decoration d)
    (l : ↥(C 2).T'.leafSet) :
    (glueL ιs ηs j C).leafWave κ (Sum.inr l) = (C 2).leafWave (restrL κ 2) (Sum.inr l) :=
  (congrArg ((glueL ιs ηs j C).leafWave κ) (leftLeafEquiv_symm_other l)).symm.trans
    (leafWave_ofLeafEquiv _ κ _ _)

theorem leafWave_glueR_slot {d : ℕ} (κ : (glueR ιs ηs j C).Decoration d) (i : Fin 5)
    (l : ↥(subTree C (resPattern j i)).leafSet) :
    (glueR ιs ηs j C).leafWave κ (Sum.inr ((branchLeafEquiv ιs ηs j C).symm ⟨i, l⟩)) =
      (C (resPattern j i).1).leafWave (restrR κ (resPattern j i).1)
        (slotLeaf C (resPattern j i) l) :=
  (congrArg ((glueR ιs ηs j C).leafWave κ) (rightLeafEquiv_symm_slot i l)).symm.trans
    (leafWave_ofLeafEquiv _ κ _ _)

theorem leafWave_glueR_other {d : ℕ} (κ : (glueR ιs ηs j C).Decoration d)
    (l : ↥(C 2).T'.leafSet) :
    (glueR ιs ηs j C).leafWave κ (Sum.inl l) = (C 2).leafWave (restrR κ 2) (Sum.inr l) :=
  (congrArg ((glueR ιs ηs j C).leafWave κ) (rightLeafEquiv_symm_other l)).symm.trans
    (leafWave_ofLeafEquiv _ κ _ _)

theorem leafMomentum_glueL_slot (d : ℕ) (i : Fin 5) (l : ↥(subTree C (resPattern j i)).leafSet) :
    (glueL ιs ηs j C).leafMomentum d (Sum.inl ((branchLeafEquiv ιs ηs j C).symm ⟨i, l⟩)) =
      ((C (resPattern j i).1).leafMomentum d (slotLeaf C (resPattern j i) l)).comp
        (restrLin C _ (leftLeafEquiv_sign ιs ηs j C) d (resPattern j i).1) :=
  (congrArg ((glueL ιs ηs j C).leafMomentum d) (leftLeafEquiv_symm_slot i l)).symm.trans
    (leafMomentum_ofLeafEquiv _ d _ _)

theorem leafMomentum_glueL_other (d : ℕ) (l : ↥(C 2).T'.leafSet) :
    (glueL ιs ηs j C).leafMomentum d (Sum.inr l) =
      ((C 2).leafMomentum d (Sum.inr l)).comp (restrLin C _ (leftLeafEquiv_sign ιs ηs j C) d 2) :=
  (congrArg ((glueL ιs ηs j C).leafMomentum d) (leftLeafEquiv_symm_other l)).symm.trans
    (leafMomentum_ofLeafEquiv _ d _ _)

theorem leafMomentum_glueR_slot (d : ℕ) (i : Fin 5) (l : ↥(subTree C (resPattern j i)).leafSet) :
    (glueR ιs ηs j C).leafMomentum d (Sum.inr ((branchLeafEquiv ιs ηs j C).symm ⟨i, l⟩)) =
      ((C (resPattern j i).1).leafMomentum d (slotLeaf C (resPattern j i) l)).comp
        (restrLin C _ (rightLeafEquiv_sign ιs ηs j C) d (resPattern j i).1) :=
  (congrArg ((glueR ιs ηs j C).leafMomentum d) (rightLeafEquiv_symm_slot i l)).symm.trans
    (leafMomentum_ofLeafEquiv _ d _ _)

theorem leafMomentum_glueR_other (d : ℕ) (l : ↥(C 2).T'.leafSet) :
    (glueR ιs ηs j C).leafMomentum d (Sum.inl l) =
      ((C 2).leafMomentum d (Sum.inr l)).comp (restrLin C _ (rightLeafEquiv_sign ιs ηs j C) d 2) :=
  (congrArg ((glueR ιs ηs j C).leafMomentum d) (rightLeafEquiv_symm_other l)).symm.trans
    (leafMomentum_ofLeafEquiv _ d _ _)

/-! #### Wave numbers -/

theorem nodeWaveLeft_glueL_cons {d : ℕ} (κ : (glueL ιs ηs j C).Decoration d) (i : Fin 5)
    (q : List (Fin 5)) :
    (glueL ιs ηs j C).nodeWaveLeft κ (i :: q) = slotWave C (restrL κ) (resPattern j i) q := by
  change ∑ l ∈ univ.filter (fun l : ↥(resBranch ιs ηs j C).leafSet ↦ i :: q <+: l.1),
    (glueL ιs ηs j C).leafWave κ (Sum.inl l) = _
  rw [sum_filter_resBranch_cons, ← sum_filter_slotLeaf_leafWave]
  exact sum_congr rfl fun l _ ↦ leafWave_glueL_slot κ i l

theorem nodeWaveRight_glueR_cons {d : ℕ} (κ : (glueR ιs ηs j C).Decoration d) (i : Fin 5)
    (q : List (Fin 5)) :
    (glueR ιs ηs j C).nodeWaveRight κ (i :: q) = slotWave C (restrR κ) (resPattern j i) q := by
  change ∑ l ∈ univ.filter (fun l : ↥(resBranch ιs ηs j C).leafSet ↦ i :: q <+: l.1),
    (glueR ιs ηs j C).leafWave κ (Sum.inr l) = _
  rw [sum_filter_resBranch_cons, ← sum_filter_slotLeaf_leafWave]
  exact sum_congr rfl fun l _ ↦ leafWave_glueR_slot κ i l

theorem nodeWaveLeft_glueL_nil {d : ℕ} (κ : (glueL ιs ηs j C).Decoration d) :
    (glueL ιs ηs j C).nodeWaveLeft κ [] = ∑ i, slotWave C (restrL κ) (resPattern j i) [] := by
  change ∑ l ∈ univ.filter (fun l : ↥(resBranch ιs ηs j C).leafSet ↦ [] <+: l.1),
    (glueL ιs ηs j C).leafWave κ (Sum.inl l) = _
  rw [sum_filter_resBranch_nil]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_filter_slotLeaf_leafWave]
  exact sum_congr rfl fun l _ ↦ leafWave_glueL_slot κ i l

theorem nodeWaveRight_glueL {d : ℕ} (κ : (glueL ιs ηs j C).Decoration d) (q : List (Fin 5)) :
    (glueL ιs ηs j C).nodeWaveRight κ q = (C 2).nodeWaveRight (restrL κ 2) q :=
  sum_congr rfl fun l _ ↦ leafWave_glueL_other κ l

theorem nodeWaveLeft_glueR {d : ℕ} (κ : (glueR ιs ηs j C).Decoration d) (q : List (Fin 5)) :
    (glueR ιs ηs j C).nodeWaveLeft κ q = (C 2).nodeWaveRight (restrR κ 2) q :=
  sum_congr rfl fun l _ ↦ leafWave_glueR_other κ l

/-- The five branch slots and the other tree exhaust the six trees of the subcouples. -/
theorem sum_slotWave_resPattern {d : ℕ} (κs : ∀ m, (C m).Decoration d) :
    ∑ i, slotWave C κs (resPattern j i) [] = slotWave C κs (2, false) [] := by
  have h1 := (slotEquiv j).sum_comp fun x ↦ slotWave C κs x []
  rw [Fintype.sum_sum_type] at h1
  have h2 : ∑ x : Fin 3 × Bool, slotWave C κs x [] = 0 := by
    rw [Fintype.sum_prod_type]
    refine sum_eq_zero fun m _ ↦ ?_
    rw [Fintype.sum_bool, add_comm]
    exact slotWave_root_add κs m
  have h3 := slotWave_root_add κs 2
  change ∑ i, slotWave C κs (resPattern j i) [] + ∑ _u : Unit, slotWave C κs (2, true) [] =
    _ at h1
  have h4 : ∑ _u : Unit, slotWave C κs (2, true) [] = slotWave C κs (2, true) [] :=
    Fintype.sum_unique _
  rw [h2, h4] at h1
  rw [eq_neg_of_add_eq_zero_left h1, eq_neg_of_add_eq_zero_left h3]

/-! #### Momenta and signs -/

theorem momentum_glueL_branch (d : ℕ) (i : Fin 5) (q : List (Fin 5))
    (h : i :: q ∈ (resBranch ιs ηs j C).vtxSet) :
    (glueL ιs ηs j C).momentum d (Sum.inl ⟨i :: q, h⟩) =
      ((C (resPattern j i).1).momentum d (slotVtx C (resPattern j i) q (mem_vtxSet_slot h))).comp
        (restrLin C _ (leftLeafEquiv_sign ιs ηs j C) d (resPattern j i).1) := by
  have hL : (glueL ιs ηs j C).momentum d (Sum.inl ⟨i :: q, h⟩) =
      ∑ l ∈ univ.filter (fun l : ↥(resBranch ιs ηs j C).leafSet ↦ i :: q <+: l.1),
        (glueL ιs ηs j C).leafMomentum d (Sum.inl l) := by
    simp only [Couple.momentum, Couple.leavesBelow, sum_map, Function.Embedding.inl_apply]
    rfl
  rw [hL, sum_filter_resBranch_cons, Couple.momentum,
    ← sum_filter_slotLeaf _ _ q (mem_vtxSet_slot h), comp_sum_lin]
  exact sum_congr rfl fun l _ ↦ leafMomentum_glueL_slot d i l

theorem momentum_glueR_branch (d : ℕ) (i : Fin 5) (q : List (Fin 5))
    (h : i :: q ∈ (resBranch ιs ηs j C).vtxSet) :
    (glueR ιs ηs j C).momentum d (Sum.inr ⟨i :: q, h⟩) =
      ((C (resPattern j i).1).momentum d (slotVtx C (resPattern j i) q (mem_vtxSet_slot h))).comp
        (restrLin C _ (rightLeafEquiv_sign ιs ηs j C) d (resPattern j i).1) := by
  have hL : (glueR ιs ηs j C).momentum d (Sum.inr ⟨i :: q, h⟩) =
      ∑ l ∈ univ.filter (fun l : ↥(resBranch ιs ηs j C).leafSet ↦ i :: q <+: l.1),
        (glueR ιs ηs j C).leafMomentum d (Sum.inr l) := by
    simp only [Couple.momentum, Couple.leavesBelow, sum_map, Function.Embedding.inr_apply]
    rfl
  rw [hL, sum_filter_resBranch_cons, Couple.momentum,
    ← sum_filter_slotLeaf _ _ q (mem_vtxSet_slot h), comp_sum_lin]
  exact sum_congr rfl fun l _ ↦ leafMomentum_glueR_slot d i l

theorem momentum_glueL_other (d : ℕ) (p : ↥(C 2).T'.vtxSet) :
    (glueL ιs ηs j C).momentum d (Sum.inr p) =
      ((C 2).momentum d (Sum.inr p)).comp (restrLin C _ (leftLeafEquiv_sign ιs ηs j C) d 2) := by
  simp only [Couple.momentum, Couple.leavesBelow, sum_map, Function.Embedding.inr_apply,
    comp_sum_lin]
  exact sum_congr rfl fun l _ ↦ leafMomentum_glueL_other d l

theorem momentum_glueR_other (d : ℕ) (p : ↥(C 2).T'.vtxSet) :
    (glueR ιs ηs j C).momentum d (Sum.inl p) =
      ((C 2).momentum d (Sum.inr p)).comp (restrLin C _ (rightLeafEquiv_sign ιs ηs j C) d 2) := by
  simp only [Couple.momentum, Couple.leavesBelow, sum_map, Function.Embedding.inl_apply,
    Function.Embedding.inr_apply, comp_sum_lin]
  exact sum_congr rfl fun l _ ↦ leafMomentum_glueR_other d l

theorem vtxSign_glueL_branch (i : Fin 5) (q : List (Fin 5))
    (h : i :: q ∈ (resBranch ιs ηs j C).vtxSet) :
    (glueL ιs ηs j C).vtxSign (Sum.inl ⟨i :: q, h⟩) =
      (C (resPattern j i).1).vtxSign (slotVtx C (resPattern j i) q (mem_vtxSet_slot h)) := by
  rw [vtxSign_slotVtx]
  exact signAt_resBranch_cons i q

theorem vtxSign_glueR_branch (i : Fin 5) (q : List (Fin 5))
    (h : i :: q ∈ (resBranch ιs ηs j C).vtxSet) :
    (glueR ιs ηs j C).vtxSign (Sum.inr ⟨i :: q, h⟩) =
      (C (resPattern j i).1).vtxSign (slotVtx C (resPattern j i) q (mem_vtxSet_slot h)) := by
  rw [vtxSign_slotVtx]
  exact signAt_resBranch_cons i q

end Glue

end ResGlue

/-! ### Resonance of glued couples -/

/-- A node whose children have the signs of the children of a resonant node `w` of `C'` and whose
child momenta are those of `w` composed with a linear map is resonant. -/
theorem isResonant_of_transport {d : ℕ} {G C' : Couple}
    (r : (G.PosLeaf → Fin d → ℝ) →ₗ[ℝ] (C'.PosLeaf → Fin d → ℝ)) {v : G.Node} {w : C'.Node}
    (hs : ∀ a, G.vtxSign (G.child v a) = C'.vtxSign (C'.child w a))
    (hm : ∀ a, G.momentum d (G.child v a) = (C'.momentum d (C'.child w a)).comp r)
    (hw : C'.IsResonant d w) : G.IsResonant d v := by
  obtain ⟨π, ⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hw
  refine ⟨π, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hs, hs]
    exact h1
  · rw [hm, hm, ← LinearMap.add_comp, h2, LinearMap.zero_comp]
  · rw [hs, hs]
    exact h3
  · rw [hm, hm, ← LinearMap.add_comp, h4, LinearMap.zero_comp]

/-- The positions of the cancelling pairs at the branching root: `resPerm j k` carries the slot
`canonSlot k` (`A₁, A'₁, A₂, A'₂, A₃`). -/
def resPermFun : Fin 6 → Fin 5 → Fin 5 :=
  ![![3, 1, 4, 2, 0], ![3, 2, 4, 1, 0], ![0, 1, 4, 2, 3], ![0, 2, 4, 1, 3], ![0, 1, 3, 2, 4],
    ![0, 2, 3, 1, 4]]

/-- The slots `A₁, A'₁, A₂, A'₂, A₃` in the order of a resonant labelling. -/
def canonSlot : Fin 5 → Fin 3 × Bool := ![(0, false), (0, true), (1, false), (1, true), (2, false)]

theorem resPermFun_bijective (j : Fin 6) : Function.Bijective (resPermFun j) := by
  revert j; decide

/-- The resonant labelling of the branching root. -/
def resPerm (j : Fin 6) : Equiv.Perm (Fin 5) :=
  Equiv.ofBijective (resPermFun j) (resPermFun_bijective j)

theorem resPattern_resPerm (j : Fin 6) (k : Fin 5) : resPattern j (resPerm j k) = canonSlot k := by
  change resPattern j (resPermFun j k) = canonSlot k
  revert j k; decide

namespace ResGlue

open Finset

section Resonance

variable {ιs : ℤˣ} {ηs : Fin 2} {j : Fin 6} {C : Fin 3 → Couple}

theorem isResonant_glueL_root {d : ℕ} (hs : ∀ m, ((C m).T.sign : ℤ) + (C m).T'.sign = 0)
    (h : [] ∈ (resBranch ιs ηs j C).nodeSet) :
    (glueL ιs ηs j C).IsResonant d (Sum.inl ⟨[], h⟩) := by
  have key : ∀ a x (hx : resPattern j a = x),
      (glueL ιs ηs j C).momentum d ((glueL ιs ηs j C).child (Sum.inl ⟨[], h⟩) a) =
        ((C x.1).momentum d (slotVtx C x [] (nil_mem_vtxSet _))).comp
          (restrLin C _ (leftLeafEquiv_sign ιs ηs j C) d x.1) ∧
      (glueL ιs ηs j C).vtxSign ((glueL ιs ηs j C).child (Sum.inl ⟨[], h⟩) a) =
        (C x.1).vtxSign (slotVtx C x [] (nil_mem_vtxSet _)) := by
    intro a x hx
    subst hx
    exact ⟨momentum_glueL_branch d a [] _, vtxSign_glueL_branch a [] _⟩
  refine ⟨resPerm j, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [(key _ _ (resPattern_resPerm j 0)).2, (key _ _ (resPattern_resPerm j 1)).2]
    exact hs 0
  · rw [(key _ _ (resPattern_resPerm j 0)).1, (key _ _ (resPattern_resPerm j 1)).1]
    refine LinearMap.ext fun κ ↦ ?_
    change (C 0).momentum d (C 0).rootL (restrLin C _ (leftLeafEquiv_sign ιs ηs j C) d 0 κ) +
      (C 0).momentum d (C 0).rootR (restrLin C _ (leftLeafEquiv_sign ιs ηs j C) d 0 κ) = 0
    rw [← LinearMap.add_apply, (C 0).momentum_rootL_add_rootR d, LinearMap.zero_apply]
  · rw [(key _ _ (resPattern_resPerm j 2)).2, (key _ _ (resPattern_resPerm j 3)).2]
    exact hs 1
  · rw [(key _ _ (resPattern_resPerm j 2)).1, (key _ _ (resPattern_resPerm j 3)).1]
    refine LinearMap.ext fun κ ↦ ?_
    change (C 1).momentum d (C 1).rootL (restrLin C _ (leftLeafEquiv_sign ιs ηs j C) d 1 κ) +
      (C 1).momentum d (C 1).rootR (restrLin C _ (leftLeafEquiv_sign ιs ηs j C) d 1 κ) = 0
    rw [← LinearMap.add_apply, (C 1).momentum_rootL_add_rootR d, LinearMap.zero_apply]

theorem isResonant_glueR_root {d : ℕ} (hs : ∀ m, ((C m).T.sign : ℤ) + (C m).T'.sign = 0)
    (h : [] ∈ (resBranch ιs ηs j C).nodeSet) :
    (glueR ιs ηs j C).IsResonant d (Sum.inr ⟨[], h⟩) := by
  have key : ∀ a x (hx : resPattern j a = x),
      (glueR ιs ηs j C).momentum d ((glueR ιs ηs j C).child (Sum.inr ⟨[], h⟩) a) =
        ((C x.1).momentum d (slotVtx C x [] (nil_mem_vtxSet _))).comp
          (restrLin C _ (rightLeafEquiv_sign ιs ηs j C) d x.1) ∧
      (glueR ιs ηs j C).vtxSign ((glueR ιs ηs j C).child (Sum.inr ⟨[], h⟩) a) =
        (C x.1).vtxSign (slotVtx C x [] (nil_mem_vtxSet _)) := by
    intro a x hx
    subst hx
    exact ⟨momentum_glueR_branch d a [] _, vtxSign_glueR_branch a [] _⟩
  refine ⟨resPerm j, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [(key _ _ (resPattern_resPerm j 0)).2, (key _ _ (resPattern_resPerm j 1)).2]
    exact hs 0
  · rw [(key _ _ (resPattern_resPerm j 0)).1, (key _ _ (resPattern_resPerm j 1)).1]
    refine LinearMap.ext fun κ ↦ ?_
    change (C 0).momentum d (C 0).rootL (restrLin C _ (rightLeafEquiv_sign ιs ηs j C) d 0 κ) +
      (C 0).momentum d (C 0).rootR (restrLin C _ (rightLeafEquiv_sign ιs ηs j C) d 0 κ) = 0
    rw [← LinearMap.add_apply, (C 0).momentum_rootL_add_rootR d, LinearMap.zero_apply]
  · rw [(key _ _ (resPattern_resPerm j 2)).2, (key _ _ (resPattern_resPerm j 3)).2]
    exact hs 1
  · rw [(key _ _ (resPattern_resPerm j 2)).1, (key _ _ (resPattern_resPerm j 3)).1]
    refine LinearMap.ext fun κ ↦ ?_
    change (C 1).momentum d (C 1).rootL (restrLin C _ (rightLeafEquiv_sign ιs ηs j C) d 1 κ) +
      (C 1).momentum d (C 1).rootR (restrLin C _ (rightLeafEquiv_sign ιs ηs j C) d 1 κ) = 0
    rw [← LinearMap.add_apply, (C 1).momentum_rootL_add_rootR d, LinearMap.zero_apply]

theorem isFullyResonant_glueL {d : ℕ} (hC : ∀ m, (C m).IsFullyResonant d)
    (hs : ∀ m, ((C m).T.sign : ℤ) + (C m).T'.sign = 0) :
    (glueL ιs ηs j C).IsFullyResonant d := by
  rintro (⟨p, hp⟩ | ⟨q, hq⟩)
  · cases p with
    | nil => exact isResonant_glueL_root hs hp
    | cons i q =>
      refine isResonant_of_transport (restrLin C _ (leftLeafEquiv_sign ιs ηs j C) d _)
        (w := slotNode C (resPattern j i) q (mem_nodeSet_slot hp)) (fun a ↦ ?_) (fun a ↦ ?_)
        (hC _ _)
      · rw [child_slotNode]
        exact vtxSign_glueL_branch i (q ++ [a]) _
      · rw [child_slotNode]
        exact momentum_glueL_branch d i (q ++ [a]) _
  · exact isResonant_of_transport (restrLin C _ (leftLeafEquiv_sign ιs ηs j C) d 2)
      (w := Sum.inr ⟨q, hq⟩) (fun a ↦ rfl) (fun a ↦ momentum_glueL_other d _) (hC 2 _)

theorem isFullyResonant_glueR {d : ℕ} (hC : ∀ m, (C m).IsFullyResonant d)
    (hs : ∀ m, ((C m).T.sign : ℤ) + (C m).T'.sign = 0) :
    (glueR ιs ηs j C).IsFullyResonant d := by
  rintro (⟨q, hq⟩ | ⟨p, hp⟩)
  · exact isResonant_of_transport (restrLin C _ (rightLeafEquiv_sign ιs ηs j C) d 2)
      (w := Sum.inr ⟨q, hq⟩) (fun a ↦ rfl) (fun a ↦ momentum_glueR_other d _) (hC 2 _)
  · cases p with
    | nil => exact isResonant_glueR_root hs hp
    | cons i q =>
      refine isResonant_of_transport (restrLin C _ (rightLeafEquiv_sign ιs ηs j C) d _)
        (w := slotNode C (resPattern j i) q (mem_nodeSet_slot hp)) (fun a ↦ ?_) (fun a ↦ ?_)
        (hC _ _)
      · rw [child_slotNode]
        exact vtxSign_glueR_branch i (q ++ [a]) _
      · rw [child_slotNode]
        exact momentum_glueR_branch d i (q ++ [a]) _

end Resonance

/-! ### Tree membership of the branching tree -/

theorem isTree_of_eq {n n' : ℕ} {ι : ℤˣ} {η : Fin 2} {T : LabelledTree} (h : IsTree n ι η T)
    (hn : n = n') : IsTree n' ι η T := hn ▸ h

theorem subColours_two_snd (j : Fin 6) (ηs ηo : Fin 2) : (subColours j ηs ηo 2).2 = ηo := by
  unfold subColours
  split_ifs <;> rfl

theorem isTree_resBranch (ιs : ℤˣ) (ηs ηo : Fin 2) (j : Fin 6) (C : Fin 3 → Couple)
    (a m : Fin 3 → ℕ) (ha : ∀ i, a i ≤ m i)
    (hT : ∀ i, (C i).T ∈ trees (a i) ιs (subColours j ηs ηo i).1)
    (hT' : ∀ i, (C i).T' ∈ trees (m i - a i) (-ιs) (subColours j ηs ηo i).2) :
    IsTree (m 0 + m 1 + a 2 + 1) ιs ηs (resBranch ιs ηs j C) := by
  have h0 := ha 0
  have h1 := ha 1
  fin_cases j
  · exact isTree_of_eq (IsTree.node (hT 2) (hT' 0) (hT' 1) (hT 0) (hT 1)) (by omega)
  · exact isTree_of_eq (IsTree.node (hT 2) (hT' 1) (hT' 0) (hT 0) (hT 1)) (by omega)
  · exact isTree_of_eq (IsTree.node (hT 0) (hT' 0) (hT' 1) (hT 2) (hT 1)) (by omega)
  · exact isTree_of_eq (IsTree.node (hT 0) (hT' 1) (hT' 0) (hT 2) (hT 1)) (by omega)
  · exact isTree_of_eq (IsTree.node (hT 0) (hT' 0) (hT' 1) (hT 1) (hT 2)) (by omega)
  · exact isTree_of_eq (IsTree.node (hT 0) (hT' 1) (hT' 0) (hT 1) (hT 2)) (by omega)

end ResGlue

open ResGlue

/-! ## Gluing gives fully resonant couples -/

/-- **Gluing, the converse of Lemma 5.2** (first conjunct of `all_types_of_resonant_nodes`):
gluing fully resonant subcouples of the types of the table eq. (5.1) with any of the six ordered
patterns gives a couple of `Res_{n+1}(ι, η, η')` branching at `τ`. (No hypothesis on `d` is
needed.) -/
theorem all_types_of_resonant_nodes_glue {d : ℕ} (n : ℕ) (ι : ℤˣ) (η η' : Fin 2) (τ : Bool) :
    ∀ (j : Fin 6) (C : Fin 3 → Couple) (m : Fin 3 → ℕ), m 0 + m 1 + m 2 = n →
      (∀ i, C i ∈ resonantFinset d (m i) (rootSign τ ι) (-rootSign τ ι)
        (subColours j (rootColour τ η η') (otherColour τ η η') i).1
        (subColours j (rootColour τ η η') (otherColour τ η η') i).2) →
      resGlue τ ι η η' j C ∈ resonantFinset d (n + 1) ι (-ι) η η' ∧
        (resGlue τ ι η η' j C).SideIsNode τ := by
  intro j C m hm hC
  have hC' := fun i ↦ mem_resonantFinset.mp (hC i)
  choose a ha hcpl using fun i ↦ (hC' i).1
  have hres : ∀ i, (C i).IsFullyResonant d := fun i ↦ (hC' i).2
  have hT := fun i ↦ (hcpl i).1
  have hT' := fun i ↦ (hcpl i).2
  have hs : ∀ i, ((C i).T.sign : ℤ) + (C i).T'.sign = 0 := by
    intro i
    rw [IsTree.sign_eq (hT i), IsTree.sign_eq (hT' i), Units.val_neg, add_neg_cancel]
  have hbr := isTree_resBranch _ _ _ j C a m ha hT hT'
  have h2 := hT' 2
  rw [subColours_two_snd] at h2
  have h02 := ha 2
  cases τ with
  | false =>
    refine ⟨mem_resonantFinset.mpr ⟨⟨m 0 + m 1 + a 2 + 1, by omega, hbr, ?_⟩,
      isFullyResonant_glueL hres hs⟩, Nat.succ_pos _⟩
    exact isTree_of_eq h2 (by omega)
  | true =>
    refine ⟨mem_resonantFinset.mpr ⟨⟨m 2 - a 2, by omega, ?_, ?_⟩,
      isFullyResonant_glueR hres hs⟩, Nat.succ_pos _⟩
    · have h2' : IsTree (m 2 - a 2) (-rootSign true ι) η (C 2).T' := h2
      rwa [rootSign, Bool.cond_true, neg_neg] at h2'
    · exact isTree_of_eq hbr (by omega)

/-! ## Decorations, the branching root and the zero order (Lemma 5.3) -/

namespace ResGlue

theorem slotWave_eq_slotMomentum {d : ℕ} {C : Fin 3 → Couple} (κs : ∀ m, (C m).Decoration d)
    (x : Fin 3 × Bool) (hx : x ≠ (2, true)) :
    slotWave C κs x [] = slotMomentum ((C 0).nodeWaveRight (κs 0) [])
      ((C 1).nodeWaveRight (κs 1) []) ((C 2).nodeWaveLeft (κs 2) []) x := by
  rcases x with ⟨m, _ | _⟩ <;> fin_cases m
  · exact eq_neg_of_add_eq_zero_left ((C 0).nodeWaveLeft_add_nodeWaveRight_root (κs 0))
  · exact eq_neg_of_add_eq_zero_left ((C 1).nodeWaveLeft_add_nodeWaveRight_root (κs 1))
  · rfl
  · rfl
  · rfl
  · exact absurd rfl hx

theorem resPattern_ne (j : Fin 6) (i : Fin 5) : resPattern j i ≠ (2, true) := by
  revert j i; decide

end ResGlue

/-- **The decoration bijection eq. (5.6)**: restriction of decorations of a glued couple to its
three subcouples is a bijection, under which `K_C(r_C) = k` iff `K_{C₃}(r_{A₃}) = k_*`. -/
theorem resonant_decoration_factorization_a {d : ℕ} :
    ∀ (τ : Bool) (ι : ℤˣ) (η η' : Fin 2) (j : Fin 6) (C : Fin 3 → Couple),
      Function.Bijective (resGlueRestrict (d := d) τ ι η η' j C) ∧
      ∀ (κ : (resGlue τ ι η η' j C).Decoration d) (k : Fin d → ℤ),
        (resGlue τ ι η η' j C).nodeWaveLeft κ [] = k ↔
          (C 2).nodeWaveLeft (resGlueRestrict τ ι η η' j C κ 2) [] = kStar τ k := by
  intro τ ι η η' j C
  refine ⟨⟨fun κ κ' h ↦ ?_, fun F ↦ ?_⟩, fun κ k ↦ ?_⟩
  · funext p
    have := congrFun (congrFun h ((resGluePosEquiv τ ι η η' j C) p).1)
      ((resGluePosEquiv τ ι η η' j C) p).2
    simpa only [resGlueRestrict, Sigma.eta, Equiv.symm_apply_apply] using this
  · refine ⟨fun p ↦ F ((resGluePosEquiv τ ι η η' j C) p).1 ((resGluePosEquiv τ ι η η' j C) p).2,
      ?_⟩
    funext m l
    simp only [resGlueRestrict]
    rw [Equiv.apply_symm_apply]
  · cases τ with
    | false =>
      have h1 : (resGlue false ι η η' j C).nodeWaveLeft κ [] =
          (C 2).nodeWaveLeft (resGlueRestrict false ι η η' j C κ 2) [] :=
        (nodeWaveLeft_glueL_nil (ιs := ι) (ηs := η) κ).trans (sum_slotWave_resPattern _)
      rw [h1]
      rfl
    | true =>
      have h1 : (resGlue true ι η η' j C).nodeWaveLeft κ [] =
          (C 2).nodeWaveRight (resGlueRestrict true ι η η' j C κ 2) [] :=
        nodeWaveLeft_glueR (ιs := -ι) (ηs := η') κ []
      rw [h1, ← neg_eq_of_add_eq_zero_right ((C 2).nodeWaveLeft_add_nodeWaveRight_root _),
        neg_eq_iff_eq_neg]
      rfl

/-- **The coefficient of the branching root**: for a glued couple it is `Q_{ι_*}^{η_*}(p₁,…,p₅)`
with the slot momenta `resSlots`, and it equals the slice `ζ` given by the case distinction of
eq. (5.5). -/
theorem resonant_decoration_factorization_b {d : ℕ} {L : ℝ} (Q : Fin 2 → Multiplier d) :
    (∀ (τ : Bool) (ι : ℤˣ) (η η' : Fin 2) (j : Fin 6) (C : Fin 3 → Couple)
      (κ : (resGlue τ ι η η' j C).Decoration d),
      (resGlue τ ι η η' j C).nodeWeight L Q κ (resGlueRoot τ ι η η' j C) =
        signedMultiplier (Q (rootColour τ η η')) (rootSign τ ι) (fun i ↦ freq L
          (resSlots j ((C 0).nodeWaveRight (resGlueRestrict τ ι η η' j C κ 0) [])
            ((C 1).nodeWaveRight (resGlueRestrict τ ι η η' j C κ 1) [])
            ((C 2).nodeWaveLeft (resGlueRestrict τ ι η η' j C κ 2) []) i))) ∧
    (∀ (ηs : Fin 2) (ιs : ℤˣ) (j : Fin 6) (k₁ k₂ ks : Fin d → ℤ),
      signedMultiplier (Q ηs) ιs (fun i ↦ freq L (resSlots j k₁ k₂ ks i)) =
        resLookup L Q ηs ιs j k₁ k₂ ks) := by
  refine ⟨fun τ ι η η' j C κ ↦ ?_, fun ηs ιs j k₁ k₂ ks ↦ resSlots_lookup L Q ηs ιs j k₁ k₂ ks⟩
  cases τ with
  | false =>
    change signedMultiplier (Q η) ι (fun i ↦ freq L ((glueL ι η j C).nodeWaveLeft κ [i])) = _
    congr 1
    funext i
    congr 1
    exact (nodeWaveLeft_glueL_cons κ i []).trans
      (slotWave_eq_slotMomentum _ _ (resPattern_ne j i))
  | true =>
    change signedMultiplier (Q η') (-ι) (fun i ↦ freq L ((glueR (-ι) η' j C).nodeWaveRight κ [i]))
      = _
    congr 1
    funext i
    congr 1
    exact (nodeWaveRight_glueR_cons κ i []).trans
      (slotWave_eq_slotMomentum _ _ (resPattern_ne j i))

namespace ResGlue

theorem colourAt_leaf (ι : ℤˣ) (η : Fin 2) : ∀ p, (LabelledTree.leaf ι η).colourAt p = η
  | [] => rfl
  | _ :: p => colourAt_leaf ι η p

instance subsingleton_leafSet_leaf (ι : ℤˣ) (η : Fin 2) :
    Subsingleton ↥(LabelledTree.leaf ι η).leafSet :=
  ⟨fun a b ↦ Subtype.ext ((Finset.mem_singleton.mp a.2).trans (Finset.mem_singleton.mp b.2).symm)⟩

/-- The leaf of the trivial tree. -/
def leaf₀ (ι : ℤˣ) (η : Fin 2) : ↥(LabelledTree.leaf ι η).leafSet :=
  ⟨[], Finset.mem_singleton_self _⟩

end ResGlue

/-- **The zero-order values eq. (5.4)**. -/
theorem resonant_decoration_factorization_c {d : ℕ} {L : ℝ} (Q : Fin 2 → Multiplier d)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) :
    ∀ (ι : ℤˣ) (η η' : Fin 2), ∀ C ∈ resonantFinset d 0 ι (-ι) η η', ∀ k : Fin d → ℤ,
      C.resCoeff L Q M k = if ι = 1 then M η η' (freq L k) else M η' η (freq L (-k)) := by
  intro ι η η' C hC k
  obtain ⟨⟨n₁, hn₁, hT, hT'⟩, -⟩ := mem_resonantFinset.mp hC
  obtain rfl : n₁ = 0 := by omega
  rw [mem_trees_zero] at hT hT'
  obtain ⟨T, T', σ, hσ⟩ := C
  dsimp only at hT hT'
  subst hT hT'
  set C₀ : Couple := ⟨LabelledTree.leaf ι η, LabelledTree.leaf (-ι) η', σ, hσ⟩ with hC₀
  have hcard : Fintype.card C₀.Node = 0 := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    rfl
  have : IsEmpty C₀.Node := Fintype.card_eq_zero_iff.mp hcard
  have hsignl : ∀ l : ↥(LabelledTree.leaf ι η).leafSet,
      coupleLeafSign (T := C₀.T) (T' := C₀.T') (Sum.inl l) = ι :=
    fun l ↦ TernTree.signAt_leaf ι η l.1
  have hsignr : ∀ l : ↥(LabelledTree.leaf (-ι) η').leafSet,
      coupleLeafSign (T := C₀.T) (T' := C₀.T') (Sum.inr l) = -ι :=
    fun l ↦ TernTree.signAt_leaf (-ι) η' l.1
  have hne : ι ≠ -ι := by
    rcases Int.units_eq_one_or ι with rfl | rfl <;> decide
  -- `σ` exchanges the two leaves
  have hσl : C₀.σ (Sum.inl (leaf₀ ι η)) = Sum.inr (leaf₀ (-ι) η') := by
    have hs := C₀.sign_σ (Sum.inl (leaf₀ ι η))
    rcases h : C₀.σ (Sum.inl (leaf₀ ι η)) with x | x
    · rw [h, hsignl, hsignl] at hs
      exact absurd hs hne
    · exact congrArg Sum.inr (Subsingleton.elim _ _)
  have hroot : ∀ κ : C₀.Decoration d,
      C₀.nodeWaveLeft κ [] = C₀.leafWave κ (Sum.inl (leaf₀ ι η)) := by
    intro κ
    simp only [Couple.nodeWaveLeft, List.nil_prefix, Finset.filter_true]
    exact Fintype.sum_subsingleton _ _
  have hres : C₀.resCoeff L Q M k = ∑' κ : C₀.Decorations d k,
      ∏ l : C₀.PosLeaf, M (C₀.leafColour l.1) (C₀.leafColour (C₀.σ l.1)) (freq L (κ.1 l)) := by
    simp only [Couple.resCoeff, hcard, pow_zero, mul_zero, inv_one, one_mul,
      Finset.univ_eq_empty, Finset.prod_empty]
  rw [hres]
  rcases Int.units_eq_one_or ι with rfl | rfl
  · -- `ι = +`: the positive leaf is the left root
    let p₀ : C₀.PosLeaf := ⟨Sum.inl (leaf₀ 1 η), hsignl _⟩
    have hp : ∀ p : C₀.PosLeaf, p = p₀ := by
      rintro ⟨x | x, hx⟩
      · exact Subtype.ext (congrArg Sum.inl (Subsingleton.elim _ _))
      · exact absurd (hx.symm.trans (hsignr x)) (by decide)
    have hval : ∀ κ : C₀.Decoration d, C₀.nodeWaveLeft κ [] = κ p₀ := fun κ ↦
      (hroot κ).trans (C₀.leafWave_pos κ p₀)
    let κ₀ : C₀.Decorations d k := ⟨fun _ ↦ k, (hval _)⟩
    have huniq : ∀ κ : C₀.Decorations d k, κ = κ₀ := by
      intro κ
      refine Subtype.ext (funext fun p ↦ ?_)
      rw [hp p]
      exact (hval κ.1).symm.trans κ.2
    have : Subsingleton C₀.PosLeaf := ⟨fun a b ↦ (hp a).trans (hp b).symm⟩
    rw [tsum_eq_single κ₀ fun κ hκ ↦ absurd (huniq κ) hκ, Fintype.prod_subsingleton _ p₀,
      ite_eq_left rfl]
    change M (C₀.leafColour (Sum.inl (leaf₀ 1 η))) (C₀.leafColour (C₀.σ (Sum.inl (leaf₀ 1 η))))
      (freq L k) = _
    rw [hσl]
    simp only [Couple.leafColour, Sum.elim_inl, Sum.elim_inr, colourAt_leaf, hC₀]
  · -- `ι = -`: the positive leaf is the right root
    have hpos : coupleLeafSign (T := C₀.T) (T' := C₀.T') (Sum.inr (leaf₀ (-(-1)) η')) = 1 := by
      rw [hsignr]
      decide
    let p₀ : C₀.PosLeaf := ⟨Sum.inr (leaf₀ (-(-1)) η'), hpos⟩
    have hp : ∀ p : C₀.PosLeaf, p = p₀ := by
      rintro ⟨x | x, hx⟩
      · exact absurd (hx.symm.trans (hsignl x)) (by decide)
      · exact Subtype.ext (congrArg Sum.inr (Subsingleton.elim _ _))
    have hval : ∀ κ : C₀.Decoration d, C₀.nodeWaveLeft κ [] = -κ p₀ := by
      intro κ
      rw [hroot κ]
      have h := C₀.leafWave_add_leafWave_σ κ (Sum.inl (leaf₀ (-1) η))
      rw [hσl] at h
      rw [eq_neg_of_add_eq_zero_left h]
      exact congrArg Neg.neg (C₀.leafWave_pos κ p₀)
    let κ₀ : C₀.Decorations d k := ⟨fun _ ↦ -k, (hval _).trans (neg_neg k)⟩
    have huniq : ∀ κ : C₀.Decorations d k, κ = κ₀ := by
      intro κ
      refine Subtype.ext (funext fun p ↦ ?_)
      rw [hp p]
      change κ.1 p₀ = -k
      have h := κ.2
      rw [hval] at h
      exact neg_eq_iff_eq_neg.mp h
    have hσr : C₀.σ (Sum.inr (leaf₀ (-(-1)) η')) = Sum.inl (leaf₀ (-1) η) := by
      rw [← hσl]
      exact C₀.σ_involutive _
    have : Subsingleton C₀.PosLeaf := ⟨fun a b ↦ (hp a).trans (hp b).symm⟩
    rw [tsum_eq_single κ₀ fun κ hκ ↦ absurd (huniq κ) hκ, Fintype.prod_subsingleton _ p₀,
      ite_eq_right (by decide)]
    change M (C₀.leafColour (Sum.inr (leaf₀ (-(-1)) η')))
      (C₀.leafColour (C₀.σ (Sum.inr (leaf₀ (-(-1)) η')))) (freq L (-k)) = _
    rw [hσr]
    simp only [Couple.leafColour, Sum.elim_inl, Sum.elim_inr, colourAt_leaf, hC₀]

end WaveTurbulence
