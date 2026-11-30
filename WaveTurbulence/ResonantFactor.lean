/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.ResonantGlue

/-!
# The factorization of the resonant coefficient (Lemma 5.3)

The factorization eq. (5.5) of Lemma 5.3, for a glued couple `C = resGlue τ ι η η' j (C₀, C₁, C₂)`:
* the node factor `∏_𝔫 ι_𝔫 Q_𝔫` splits into the branching root and the three subcouples
  (`prod_node_resGlue`), and so does the pairing factor `∏_{ℒ_+} M` (`prod_posLeaf_resGlue`);
  `n(C) = n(C₀) + n(C₁) + n(C₂) + 1` (`card_node_resGlue`);
* since `M` is supported in `B_R`, `\tilde J_C(k)` is a finite sum over decorations with values
  in `B_R` (`resCoeff_eq_resFinSum`);
* the factorization, with the coefficient of the branching root at the slot momenta
  (`resonant_decoration_factorization_d`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal ComplexConjugate
open MeasureTheory Filter Topology Set

set_option autoImplicit false

namespace WaveTurbulence

open LabelledTree Torus ResGlue

namespace ResGlue

open Finset

/-! ### Reindexing over the six slots -/

/-- The five branch slots and the other tree are the six trees of the subcouples. -/
@[to_additive /-- The five branch slots and the other tree are the six trees of the
subcouples. -/]
theorem prod_slots {M : Type*} [CommMonoid M] (j : Fin 6) (f : Fin 3 × Bool → M) :
    (∏ i, f (resPattern j i)) * f (2, true) = ∏ x, f x := by
  have h := (slotEquiv j).prod_comp f
  rw [Fintype.prod_sum_type] at h
  have hu : ∏ u : Unit, f (slotEquiv j (Sum.inr u)) = f (2, true) :=
    Fintype.prod_unique (fun u : Unit ↦ f (slotEquiv j (Sum.inr u)))
  rw [hu] at h
  exact h

@[to_additive]
theorem prod_slots_pair {M : Type*} [CommMonoid M] (f : Fin 3 × Bool → M) :
    ∏ x, f x = ∏ m, (f (m, false) * f (m, true)) := by
  rw [Fintype.prod_prod_type]
  refine prod_congr rfl fun m _ ↦ ?_
  rw [Fintype.prod_bool, mul_comm]

/-! ### Nodes -/

section Nodes

variable {d : ℕ} (L : ℝ) (Q : Fin 2 → Multiplier d) {C : Fin 3 → Couple}

/-- The node factor `ι_𝔫 Q_𝔫` of the slot tree `x` at position `p`. -/
def slotTerm (κs : ∀ m, (C m).Decoration d) (x : Fin 3 × Bool) (p : List (Fin 5)) : ℂ :=
  (((subTree C x).signAt p : ℤ) : ℂ) *
    signedMultiplier (Q ((subTree C x).colourAt p)) ((subTree C x).signAt p)
      fun a ↦ freq L (slotWave C κs x (p ++ [a]))

theorem prod_node_sub (κs : ∀ m, (C m).Decoration d) (m : Fin 3) :
    ∏ w : (C m).Node, (((C m).nodeSign w : ℤ) : ℂ) * (C m).nodeWeight L Q (κs m) w =
      (∏ p ∈ (C m).T.nodeSet, slotTerm L Q κs (m, false) p) *
        ∏ p ∈ (C m).T'.nodeSet, slotTerm L Q κs (m, true) p := by
  rw [Fintype.prod_sum_type, ← prod_coe_sort (C m).T.nodeSet, ← prod_coe_sort (C m).T'.nodeSet]
  rfl

theorem prod_slotTerm (κs : ∀ m, (C m).Decoration d) :
    ∏ x, ∏ p ∈ (subTree C x).nodeSet, slotTerm L Q κs x p =
      ∏ m, ∏ w : (C m).Node, (((C m).nodeSign w : ℤ) : ℂ) * (C m).nodeWeight L Q (κs m) w := by
  rw [prod_slots_pair]
  exact prod_congr rfl fun m _ ↦ (prod_node_sub L Q κs m).symm

variable {ιs : ℤˣ} {ηs : Fin 2} {j : Fin 6}

theorem nodeSet_resBranch :
    (resBranch ιs ηs j C).nodeSet =
      insert [] ((univ.sigma fun i ↦ (subTree C (resPattern j i)).nodeSet).map consEmb) := by
  simp only [resBranch, nodeSet_node]
  congr 3
  funext i
  exact congrArg LabelledTree.nodeSet (child_resBranch ιs ηs j C i)

/-- The node factor of the branching tree at a position, as a function of the position. -/
theorem prod_resBranch_nodeSet (h : List (Fin 5) → ℂ) :
    ∏ p ∈ (resBranch ιs ηs j C).nodeSet, h p =
      h [] * ∏ i, ∏ p ∈ (subTree C (resPattern j i)).nodeSet, h (i :: p) := by
  rw [nodeSet_resBranch, prod_insert (nil_not_mem_map_consEmb _), prod_map, prod_sigma]
  rfl

theorem prod_node_glueL (κ : (glueL ιs ηs j C).Decoration d) :
    ∏ v : (glueL ιs ηs j C).Node,
        (((glueL ιs ηs j C).nodeSign v : ℤ) : ℂ) * (glueL ιs ηs j C).nodeWeight L Q κ v =
      ((ιs : ℤ) : ℂ) * (glueL ιs ηs j C).nodeWeight L Q κ (Sum.inl ⟨[], nil_mem_nodeSet_node⟩) *
        ∏ x, ∏ p ∈ (subTree C x).nodeSet, slotTerm L Q (restrL κ) x p := by
  rw [Fintype.prod_sum_type,
    ← prod_slots j fun x ↦ ∏ p ∈ (subTree C x).nodeSet, slotTerm L Q (restrL κ) x p, ← mul_assoc]
  congr 1
  · have h1 := prod_resBranch_nodeSet (ιs := ιs) (ηs := ηs) (j := j) (C := C) fun p ↦
      (((resBranch ιs ηs j C).signAt p : ℤ) : ℂ) *
        signedMultiplier (Q ((resBranch ιs ηs j C).colourAt p)) ((resBranch ιs ηs j C).signAt p)
          fun i ↦ freq L ((glueL ιs ηs j C).nodeWaveLeft κ (p ++ [i]))
    rw [← prod_coe_sort] at h1
    refine h1.trans ?_
    congr 1
    refine prod_congr rfl fun i _ ↦ prod_congr rfl fun p _ ↦ ?_
    simp only [slotTerm, signAt_resBranch_cons, colourAt_resBranch_cons, List.cons_append,
      nodeWaveLeft_glueL_cons]
  · refine (Fintype.prod_congr _
      (fun v : ↥(C 2).T'.nodeSet ↦ slotTerm L Q (restrL κ) (2, true) v.1) fun v ↦ ?_).trans
      (prod_coe_sort (C 2).T'.nodeSet _)
    change (((C 2).T'.signAt v.1 : ℤ) : ℂ) * signedMultiplier (Q ((C 2).T'.colourAt v.1))
        ((C 2).T'.signAt v.1) (fun a ↦ freq L ((glueL ιs ηs j C).nodeWaveRight κ (v.1 ++ [a]))) =
      (((C 2).T'.signAt v.1 : ℤ) : ℂ) * signedMultiplier (Q ((C 2).T'.colourAt v.1))
        ((C 2).T'.signAt v.1) (fun a ↦ freq L ((C 2).nodeWaveRight (restrL κ 2) (v.1 ++ [a])))
    simp only [nodeWaveRight_glueL]

theorem prod_node_glueR (κ : (glueR ιs ηs j C).Decoration d) :
    ∏ v : (glueR ιs ηs j C).Node,
        (((glueR ιs ηs j C).nodeSign v : ℤ) : ℂ) * (glueR ιs ηs j C).nodeWeight L Q κ v =
      ((ιs : ℤ) : ℂ) * (glueR ιs ηs j C).nodeWeight L Q κ (Sum.inr ⟨[], nil_mem_nodeSet_node⟩) *
        ∏ x, ∏ p ∈ (subTree C x).nodeSet, slotTerm L Q (restrR κ) x p := by
  rw [Fintype.prod_sum_type,
    ← prod_slots j fun x ↦ ∏ p ∈ (subTree C x).nodeSet, slotTerm L Q (restrR κ) x p, mul_comm,
    ← mul_assoc]
  congr 1
  · have h1 := prod_resBranch_nodeSet (ιs := ιs) (ηs := ηs) (j := j) (C := C) fun p ↦
      (((resBranch ιs ηs j C).signAt p : ℤ) : ℂ) *
        signedMultiplier (Q ((resBranch ιs ηs j C).colourAt p)) ((resBranch ιs ηs j C).signAt p)
          fun i ↦ freq L ((glueR ιs ηs j C).nodeWaveRight κ (p ++ [i]))
    rw [← prod_coe_sort] at h1
    refine h1.trans ?_
    congr 1
    refine prod_congr rfl fun i _ ↦ prod_congr rfl fun p _ ↦ ?_
    simp only [slotTerm, signAt_resBranch_cons, colourAt_resBranch_cons, List.cons_append,
      nodeWaveRight_glueR_cons]
  · refine (Fintype.prod_congr _
      (fun v : ↥(C 2).T'.nodeSet ↦ slotTerm L Q (restrR κ) (2, true) v.1) fun v ↦ ?_).trans
      (prod_coe_sort (C 2).T'.nodeSet _)
    change (((C 2).T'.signAt v.1 : ℤ) : ℂ) * signedMultiplier (Q ((C 2).T'.colourAt v.1))
        ((C 2).T'.signAt v.1) (fun a ↦ freq L ((glueR ιs ηs j C).nodeWaveLeft κ (v.1 ++ [a]))) =
      (((C 2).T'.signAt v.1 : ℤ) : ℂ) * signedMultiplier (Q ((C 2).T'.colourAt v.1))
        ((C 2).T'.signAt v.1) (fun a ↦ freq L ((C 2).nodeWaveRight (restrR κ 2) (v.1 ++ [a])))
    simp only [nodeWaveLeft_glueR]

end Nodes

/-! ### Leaves, colours and the number of nodes -/

section Leaves

variable {ιs : ℤˣ} {ηs : Fin 2} {j : Fin 6} {C : Fin 3 → Couple}

theorem leafColour_slotLeaf (x : Fin 3 × Bool) (l : ↥(subTree C x).leafSet) :
    (C x.1).leafColour (slotLeaf C x l) = (subTree C x).colourAt l.1 := by
  rcases x with ⟨m, _ | _⟩ <;> rfl

theorem leafColour_glueL (z : CoupleLeaf (glueL ιs ηs j C).T (glueL ιs ηs j C).T') :
    (glueL ιs ηs j C).leafColour z =
      (C (leftLeafEquiv ιs ηs j C z).1).leafColour (leftLeafEquiv ιs ηs j C z).2 := by
  rcases z with l | l
  · obtain ⟨⟨i, l'⟩, rfl⟩ := (branchLeafEquiv ιs ηs j C).symm.surjective l
    change (resBranch ιs ηs j C).colourAt (i :: l'.1) =
      (C (resPattern j i).1).leafColour (slotLeaf C (resPattern j i) l')
    rw [colourAt_resBranch_cons, leafColour_slotLeaf]
  · rfl

theorem leafColour_glueR (z : CoupleLeaf (glueR ιs ηs j C).T (glueR ιs ηs j C).T') :
    (glueR ιs ηs j C).leafColour z =
      (C (rightLeafEquiv ιs ηs j C z).1).leafColour (rightLeafEquiv ιs ηs j C z).2 := by
  rcases z with l | l
  · rfl
  · obtain ⟨⟨i, l'⟩, rfl⟩ := (branchLeafEquiv ιs ηs j C).symm.surjective l
    change (resBranch ιs ηs j C).colourAt (i :: l'.1) =
      (C (resPattern j i).1).leafColour (slotLeaf C (resPattern j i) l')
    rw [colourAt_resBranch_cons, leafColour_slotLeaf]

theorem card_node_eq (C' : Couple) : Fintype.card C'.Node = C'.T.numNodes + C'.T'.numNodes := by
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, card_nodeSet, card_nodeSet]

theorem numNodes_resBranch :
    (resBranch ιs ηs j C).numNodes = ∑ i, (subTree C (resPattern j i)).numNodes + 1 := by
  rw [Fin.sum_univ_five]
  rfl

theorem sum_numNodes_slots :
    ∑ i, (subTree C (resPattern j i)).numNodes + (C 2).T'.numNodes =
      Fintype.card (C 0).Node + Fintype.card (C 1).Node + Fintype.card (C 2).Node := by
  refine (sum_slots j fun x ↦ (subTree C x).numNodes).trans ?_
  rw [sum_slots_pair, Fin.sum_univ_three, card_node_eq, card_node_eq, card_node_eq]
  rfl

end Leaves

end ResGlue

open ResGlue

section ResGlueAPI

variable {d : ℕ} (τ : Bool) (ι : ℤˣ) (η η' : Fin 2) (j : Fin 6) (C : Fin 3 → Couple)

theorem card_node_resGlue :
    Fintype.card (resGlue τ ι η η' j C).Node =
      Fintype.card (C 0).Node + Fintype.card (C 1).Node + Fintype.card (C 2).Node + 1 := by
  rw [← sum_numNodes_slots (j := j)]
  cases τ with
  | false =>
    rw [card_node_eq]
    change (resBranch ι η j C).numNodes + (C 2).T'.numNodes = _
    rw [numNodes_resBranch]
    ring
  | true =>
    rw [card_node_eq]
    change (C 2).T'.numNodes + (resBranch (-ι) η' j C).numNodes = _
    rw [numNodes_resBranch]
    ring

theorem σ_resGlue_symm (m : Fin 3) (y : CoupleLeaf (C m).T (C m).T') :
    (resGlue τ ι η η' j C).σ ((resGlueLeafEquiv τ ι η η' j C).symm ⟨m, y⟩) =
      (resGlueLeafEquiv τ ι η η' j C).symm ⟨m, (C m).σ y⟩ := by
  cases τ with
  | false => exact ofLeafEquiv_σ_symm (leftLeafEquiv_sign _ _ j C) m y
  | true => exact ofLeafEquiv_σ_symm (rightLeafEquiv_sign _ _ j C) m y

theorem leafColour_resGlue_symm (m : Fin 3) (y : CoupleLeaf (C m).T (C m).T') :
    (resGlue τ ι η η' j C).leafColour ((resGlueLeafEquiv τ ι η η' j C).symm ⟨m, y⟩) =
      (C m).leafColour y := by
  cases τ with
  | false =>
    have h := leafColour_glueL (ιs := ι) (ηs := η) (j := j) (C := C)
      ((leftLeafEquiv ι η j C).symm ⟨m, y⟩)
    rw [Equiv.apply_symm_apply] at h
    exact h
  | true =>
    have h := leafColour_glueR (ιs := -ι) (ηs := η') (j := j) (C := C)
      ((rightLeafEquiv (-ι) η' j C).symm ⟨m, y⟩)
    rw [Equiv.apply_symm_apply] at h
    exact h

/-- The pairing factor `∏_{𝔩 ∈ ℒ(C)_+} M^{η_𝔩, η_{σ(𝔩)}}(κ(𝔩))` of a glued couple splits over the
three subcouples. -/
theorem prod_posLeaf_resGlue (L : ℝ) (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ)
    (κ : (resGlue τ ι η η' j C).Decoration d) :
    ∏ l : (resGlue τ ι η η' j C).PosLeaf, M ((resGlue τ ι η η' j C).leafColour l.1)
        ((resGlue τ ι η η' j C).leafColour ((resGlue τ ι η η' j C).σ l.1)) (freq L (κ l)) =
      ∏ m, ∏ l : (C m).PosLeaf, M ((C m).leafColour l.1) ((C m).leafColour ((C m).σ l.1))
        (freq L (resGlueRestrict τ ι η η' j C κ m l)) := by
  rw [← (resGluePosEquiv τ ι η η' j C).symm.prod_comp, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun m _ ↦ Finset.prod_congr rfl fun l _ ↦ ?_
  change M ((resGlue τ ι η η' j C).leafColour ((resGlueLeafEquiv τ ι η η' j C).symm ⟨m, l.1⟩))
    ((resGlue τ ι η η' j C).leafColour ((resGlue τ ι η η' j C).σ
      ((resGlueLeafEquiv τ ι η η' j C).symm ⟨m, l.1⟩)))
    (freq L (resGlueRestrict τ ι η η' j C κ m l)) = _
  rw [σ_resGlue_symm, leafColour_resGlue_symm, leafColour_resGlue_symm]

/-- The node factor `∏_𝔫 ι_𝔫 Q_𝔫(κ)` of a glued couple splits into the branching root and the three
subcouples. -/
theorem prod_node_resGlue (L : ℝ) (Q : Fin 2 → Multiplier d)
    (κ : (resGlue τ ι η η' j C).Decoration d) :
    ∏ v : (resGlue τ ι η η' j C).Node, (((resGlue τ ι η η' j C).nodeSign v : ℤ) : ℂ) *
        (resGlue τ ι η η' j C).nodeWeight L Q κ v =
      ((rootSign τ ι : ℤ) : ℂ) *
          (resGlue τ ι η η' j C).nodeWeight L Q κ (resGlueRoot τ ι η η' j C) *
        ∏ m, ∏ w : (C m).Node, (((C m).nodeSign w : ℤ) : ℂ) *
          (C m).nodeWeight L Q (resGlueRestrict τ ι η η' j C κ m) w := by
  cases τ with
  | false =>
    exact (prod_node_glueL (ιs := ι) (ηs := η) (j := j) (C := C) L Q κ).trans
      (congrArg _ (prod_slotTerm L Q _))
  | true =>
    exact (prod_node_glueR (ιs := -ι) (ηs := η') (j := j) (C := C) L Q κ).trans
      (congrArg _ (prod_slotTerm L Q _))

end ResGlueAPI


/-! ### `\tilde J_C(k)` as a finite sum -/

namespace Couple

variable (C : Couple) {d : ℕ} (L : ℝ) (Q : Fin 2 → Multiplier d)
  (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ)

/-- The summand `∏_𝔫 ι_𝔫 Q_𝔫(κ) ∏_{𝔩 ∈ ℒ(C)_+} M^{η_𝔩, η_{σ(𝔩)}}(κ(𝔩))` of `\tilde J_C(k)`. -/
def resSummand (κ : C.Decoration d) : ℂ :=
  (∏ v : C.Node, ((C.nodeSign v : ℤ) : ℂ) * C.nodeWeight L Q κ v) *
    ∏ l : C.PosLeaf, M (C.leafColour l.1) (C.leafColour (C.σ l.1)) (freq L (κ l))

/-- The decorations with all values in `B_R ∩ ℤ_L^d`. -/
def ballDeco (d : ℕ) (R : ℝ) : Finset (C.Decoration d) :=
  Fintype.piFinset fun _ ↦ ballFinset L |R| d

/-- `∑_{κ ∈ 𝒟_k(C), κ ∈ B_R} ∏_𝔫 ι_𝔫 Q_𝔫(κ) ∏ M`. -/
def resFinSum (R : ℝ) (k : Fin d → ℤ) : ℂ :=
  ∑ κ ∈ C.ballDeco L d R, if C.nodeWaveLeft κ [] = k then C.resSummand L Q M κ else 0

variable {C L Q M}

theorem resSummand_eq_zero {R : ℝ} (hL : 0 < L) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    {κ : C.Decoration d} (hκ : κ ∉ C.ballDeco L d R) : C.resSummand L Q M κ = 0 := by
  rw [ballDeco, Fintype.mem_piFinset] at hκ
  simp only [not_forall] at hκ
  obtain ⟨l, hl⟩ := hκ
  rw [mem_ballFinset hL (abs_nonneg R), not_le, sq_abs] at hl
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ l) (hM _ _ _ hl))

/-- Since `M` is supported in `B_R`, `\tilde J_C(k)` is a finite sum. -/
theorem resCoeff_eq_resFinSum {R : ℝ} (hL : 0 < L)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) (k : Fin d → ℤ) :
    C.resCoeff L Q M k = (-Complex.I) ^ Fintype.card C.Node *
      ((L : ℂ) ^ (2 * d * Fintype.card C.Node))⁻¹ * C.resFinSum L Q M R k := by
  classical
  rw [Couple.resCoeff, resFinSum, ← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter]
  congr 1
  refine tsum_eq_sum fun κ hκ ↦ resSummand_eq_zero hL hM fun h ↦ hκ ?_
  exact Finset.mem_subtype.mpr h

theorem resFinSum_eq_zero {R : ℝ} {k : Fin d → ℤ}
    (hk : -k ∉ (C.ballDeco L d R).image fun κ ↦ C.nodeWaveRight κ []) :
    C.resFinSum L Q M R k = 0 := by
  refine Finset.sum_eq_zero fun κ hκ ↦ ite_eq_right fun h ↦ hk (Finset.mem_image.mpr ⟨κ, hκ, ?_⟩)
  rw [← h]
  exact (neg_eq_of_add_eq_zero_right (C.nodeWaveLeft_add_nodeWaveRight_root κ)).symm

end Couple

open ResGlue

section Factorization

variable {d : ℕ} (τ : Bool) (ι : ℤˣ) (η η' : Fin 2) (j : Fin 6) (C : Fin 3 → Couple)

theorem resSummand_resGlue (L : ℝ) (Q : Fin 2 → Multiplier d)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) (κ : (resGlue τ ι η η' j C).Decoration d) :
    (resGlue τ ι η η' j C).resSummand L Q M κ =
      ((rootSign τ ι : ℤ) : ℂ) * signedMultiplier (Q (rootColour τ η η')) (rootSign τ ι)
        (fun i ↦ freq L (resSlots j ((C 0).nodeWaveRight (resGlueRestrict τ ι η η' j C κ 0) [])
          ((C 1).nodeWaveRight (resGlueRestrict τ ι η η' j C κ 1) [])
          ((C 2).nodeWaveLeft (resGlueRestrict τ ι η η' j C κ 2) []) i)) *
        ∏ m, (C m).resSummand L Q M (resGlueRestrict τ ι η η' j C κ m) := by
  rw [Couple.resSummand, prod_node_resGlue, prod_posLeaf_resGlue,
    (resonant_decoration_factorization_b (L := L) Q).1, mul_assoc, ← Finset.prod_mul_distrib]
  rfl

/-- The restriction of decorations as an equivalence (eq. (5.6)). -/
def resGlueRestrictEquiv :
    (resGlue τ ι η η' j C).Decoration d ≃ ∀ m, (C m).Decoration d :=
  Equiv.ofBijective _ (resonant_decoration_factorization_a (d := d) τ ι η η' j C).1

theorem mem_ballDeco_resGlue (L R : ℝ) (κ : (resGlue τ ι η η' j C).Decoration d) :
    κ ∈ (resGlue τ ι η η' j C).ballDeco L d R ↔
      resGlueRestrictEquiv τ ι η η' j C κ ∈
        Fintype.piFinset fun m ↦ (C m).ballDeco L d R := by
  simp only [Couple.ballDeco, Fintype.mem_piFinset]
  constructor
  · exact fun h m l ↦ h _
  · intro h p
    have := h ((resGluePosEquiv τ ι η η' j C) p).1 ((resGluePosEquiv τ ι η η' j C) p).2
    simpa only [resGlueRestrictEquiv, Equiv.ofBijective_apply, resGlueRestrict, Sigma.eta,
      Equiv.symm_apply_apply] using this

/-- The branching-root coefficient as a function of the two pairing momenta. -/
abbrev rootQ (L : ℝ) (Q : Fin 2 → Multiplier d) (k : Fin d → ℤ) (q : (Fin d → ℤ) × (Fin d → ℤ)) :
    ℂ :=
  signedMultiplier (Q (rootColour τ η η')) (rootSign τ ι)
    (fun i ↦ freq L (resSlots j q.1 q.2 (kStar τ k) i))

theorem resFinSum_resGlue (L R : ℝ) (Q : Fin 2 → Multiplier d)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) (k : Fin d → ℤ) :
    (resGlue τ ι η η' j C).resFinSum L Q M R k =
      ∑ κs ∈ Fintype.piFinset (fun m ↦ (C m).ballDeco L d R),
        if (C 2).nodeWaveLeft (κs 2) [] = kStar τ k then
          ((rootSign τ ι : ℤ) : ℂ) * rootQ τ ι η η' j L Q k
            ((C 0).nodeWaveRight (κs 0) [], (C 1).nodeWaveRight (κs 1) []) *
            ∏ m, (C m).resSummand L Q M (κs m)
        else 0 := by
  refine Finset.sum_equiv (resGlueRestrictEquiv τ ι η η' j C)
    (mem_ballDeco_resGlue τ ι η η' j C L R) fun κ _ ↦ ?_
  have hiff := (resonant_decoration_factorization_a (d := d) τ ι η η' j C).2 κ k
  simp only [resGlueRestrictEquiv, Equiv.ofBijective_apply]
  by_cases h : (C 2).nodeWaveLeft (resGlueRestrict τ ι η η' j C κ 2) [] = kStar τ k
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, resSummand_resGlue, h]
  · rw [ite_eq_right (fun h' ↦ h (hiff.mp h')), ite_eq_right h]

end Factorization


/-! ### The factorization -/

theorem const_resGlue {d : ℕ} (L : ℝ) (a b c : ℕ) :
    (-Complex.I) ^ (a + b + c + 1) * ((L : ℂ) ^ (2 * d * (a + b + c + 1)))⁻¹ =
      -Complex.I * ((L : ℂ) ^ (2 * d))⁻¹ * ((-Complex.I) ^ a * ((L : ℂ) ^ (2 * d * a))⁻¹) *
        ((-Complex.I) ^ b * ((L : ℂ) ^ (2 * d * b))⁻¹) *
        ((-Complex.I) ^ c * ((L : ℂ) ^ (2 * d * c))⁻¹) := by
  rw [show 2 * d * (a + b + c + 1) = 2 * d * a + 2 * d * b + 2 * d * c + 2 * d by ring]
  simp only [pow_add, pow_one, mul_inv]
  ring

/-- **The factorization eq. (5.5)** (for arbitrary subcouples, with the coefficient
`Q_{ι_*}^{η_*}(p₁,…,p₅)` of the branching root at the slot momenta): for `L > 0` and `M` supported
in `B_R`,
`\tilde J_C(k) = -i ι_* L^{-2d} ∑_{q} Q_{ι_*}^{η_*}(p₁,…,p₅) \tilde J_{C₁}(-q₁) \tilde J_{C₂}(-q₂)
\tilde J_{C₃}(k_*)`. -/
theorem resonant_decoration_factorization_d {d : ℕ} {L : ℝ} (hL : 0 < L)
    (Q : Fin 2 → Multiplier d) (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {R : ℝ}
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) :
    ∀ (τ : Bool) (ι : ℤˣ) (η η' : Fin 2) (j : Fin 6) (C : Fin 3 → Couple) (k : Fin d → ℤ),
      (resGlue τ ι η η' j C).resCoeff L Q M k =
        -Complex.I * ((rootSign τ ι : ℤ) : ℂ) * ((L : ℂ) ^ (2 * d))⁻¹ *
          ∑' q : (Fin d → ℤ) × (Fin d → ℤ),
            signedMultiplier (Q (rootColour τ η η')) (rootSign τ ι)
                (fun i ↦ freq L (resSlots j q.1 q.2 (kStar τ k) i)) *
              (C 0).resCoeff L Q M (-q.1) * (C 1).resCoeff L Q M (-q.2) *
              (C 2).resCoeff L Q M (kStar τ k) := by
  classical
  intro τ ι η η' j C k
  set B : ∀ m, Finset ((C m).Decoration d) := fun m ↦ (C m).ballDeco L d R with hB
  set W : Finset ((Fin d → ℤ) × (Fin d → ℤ)) :=
    ((B 0).image fun κ ↦ (C 0).nodeWaveRight κ []) ×ˢ
      ((B 1).image fun κ ↦ (C 1).nodeWaveRight κ []) with hW
  set ks := kStar τ k with hks
  set ιs : ℂ := ((rootSign τ ι : ℤ) : ℂ) with hιs
  -- the subcouple factors
  let g : (Fin d → ℤ) × (Fin d → ℤ) → ∀ m, (C m).Decoration d → ℂ := fun q m κ ↦
    if (C m).nodeWaveLeft κ [] = ![-q.1, -q.2, ks] m then (C m).resSummand L Q M κ else 0
  have hKR : ∀ m (κ : (C m).Decoration d),
      (C m).nodeWaveLeft κ [] = -(C m).nodeWaveRight κ [] := fun m κ ↦
    eq_neg_of_add_eq_zero_left ((C m).nodeWaveLeft_add_nodeWaveRight_root κ)
  have hterm : ∀ κs ∈ Fintype.piFinset B,
      (if (C 2).nodeWaveLeft (κs 2) [] = ks then
        ιs * rootQ τ ι η η' j L Q k
          ((C 0).nodeWaveRight (κs 0) [], (C 1).nodeWaveRight (κs 1) []) *
          ∏ m, (C m).resSummand L Q M (κs m)
      else 0) = ∑ q ∈ W, ιs * rootQ τ ι η η' j L Q k q * ∏ m, g q m (κs m) := by
    intro κs hκs
    rw [Fintype.mem_piFinset] at hκs
    rw [Finset.sum_eq_single ((C 0).nodeWaveRight (κs 0) [], (C 1).nodeWaveRight (κs 1) [])]
    · simp only [g, Fin.prod_univ_three]
      have h0 : (C 0).nodeWaveLeft (κs 0) [] = ![-(C 0).nodeWaveRight (κs 0) [],
          -(C 1).nodeWaveRight (κs 1) [], ks] 0 := hKR 0 (κs 0)
      have h1 : (C 1).nodeWaveLeft (κs 1) [] = ![-(C 0).nodeWaveRight (κs 0) [],
          -(C 1).nodeWaveRight (κs 1) [], ks] 1 := hKR 1 (κs 1)
      rw [ite_eq_left h0, ite_eq_left h1]
      by_cases h2 : (C 2).nodeWaveLeft (κs 2) [] = ks
      · have h2' : (C 2).nodeWaveLeft (κs 2) [] = ![-(C 0).nodeWaveRight (κs 0) [],
            -(C 1).nodeWaveRight (κs 1) [], ks] 2 := h2
        rw [ite_eq_left h2, ite_eq_left h2']
      · have h2' : ¬(C 2).nodeWaveLeft (κs 2) [] = ![-(C 0).nodeWaveRight (κs 0) [],
            -(C 1).nodeWaveRight (κs 1) [], ks] 2 := h2
        rw [ite_eq_right h2, ite_eq_right h2', mul_zero, mul_zero]
    · intro q _ hq
      have hne : q.1 ≠ (C 0).nodeWaveRight (κs 0) [] ∨ q.2 ≠ (C 1).nodeWaveRight (κs 1) [] := by
        by_contra hc
        push Not at hc
        exact hq (Prod.ext hc.1 hc.2)
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero_iff.mpr ?_)
      rcases hne with h | h
      · refine ⟨0, Finset.mem_univ _, ite_eq_right fun h' ↦ h ?_⟩
        have h'' : (C 0).nodeWaveLeft (κs 0) [] = -q.1 := h'
        rw [hKR, neg_inj] at h''
        exact h''.symm
      · refine ⟨1, Finset.mem_univ _, ite_eq_right fun h' ↦ h ?_⟩
        have h'' : (C 1).nodeWaveLeft (κs 1) [] = -q.2 := h'
        rw [hKR, neg_inj] at h''
        exact h''.symm
    · intro hq
      exact absurd (Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨κs 0, hκs 0, rfl⟩,
        Finset.mem_image.mpr ⟨κs 1, hκs 1, rfl⟩⟩) hq
  -- the left-hand side
  have hL' : (resGlue τ ι η η' j C).resFinSum L Q M R k =
      ∑ q ∈ W, ιs * rootQ τ ι η η' j L Q k q *
        ((C 0).resFinSum L Q M R (-q.1) * (C 1).resFinSum L Q M R (-q.2) *
          (C 2).resFinSum L Q M R ks) := by
    rw [resFinSum_resGlue, Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.mul_sum, ← Finset.prod_univ_sum, Fin.prod_univ_three]
    rfl
  -- the right-hand side is a finite sum over `W`
  have hR' : ∑' q : (Fin d → ℤ) × (Fin d → ℤ),
      signedMultiplier (Q (rootColour τ η η')) (rootSign τ ι)
          (fun i ↦ freq L (resSlots j q.1 q.2 (kStar τ k) i)) *
        (C 0).resCoeff L Q M (-q.1) * (C 1).resCoeff L Q M (-q.2) *
        (C 2).resCoeff L Q M (kStar τ k) =
      ∑ q ∈ W, rootQ τ ι η η' j L Q k q *
        (C 0).resCoeff L Q M (-q.1) * (C 1).resCoeff L Q M (-q.2) *
        (C 2).resCoeff L Q M ks := by
    refine tsum_eq_sum fun q hq ↦ ?_
    rw [Finset.mem_product, not_and_or] at hq
    rcases hq with h | h
    · rw [(C 0).resCoeff_eq_resFinSum hL hM, Couple.resFinSum_eq_zero (by rwa [neg_neg])]
      ring
    · rw [(C 1).resCoeff_eq_resFinSum hL hM, Couple.resFinSum_eq_zero (by rwa [neg_neg])]
      ring
  rw [hR', (resGlue τ ι η η' j C).resCoeff_eq_resFinSum hL hM, hL', card_node_resGlue,
    const_resGlue, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [(C 0).resCoeff_eq_resFinSum hL hM, (C 1).resCoeff_eq_resFinSum hL hM,
    (C 2).resCoeff_eq_resFinSum hL hM]
  ring

end WaveTurbulence
