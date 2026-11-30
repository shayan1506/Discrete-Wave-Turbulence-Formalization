/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.ResonantFactor

/-!
# Decomposition into resonant subcouples (Lemma 5.2)

Every fully resonant couple branching at a chosen root splits uniquely into three fully resonant
subcouples glued along one of the six configurations of Lemma 5.2 (`all_types_of_resonant_nodes`,
in bijection form together with the converse gluing).

* Couples are determined by their trees and by the action of `σ` on leaf positions
  (`Couple.ext_of_σPos`).
* A set of leaves closed under `σ` has even cardinality, while every tree has `4n+1` leaves; hence
  the gluing pattern of a glued couple is unique.
* Existence: the resonant labelling of the branching root pairs the five children into two
  `σ`-closed pairs, which determines the pattern; the subcouples are the restrictions of `σ`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal ComplexConjugate
open MeasureTheory Filter Topology Set

set_option autoImplicit false

namespace WaveTurbulence

open LabelledTree Torus ResGlue

/-! ### Couples are determined by trees and positions -/

namespace Couple

/-- Side (`false`: left tree) and position of a leaf. -/
def leafPos {T T' : LabelledTree} : CoupleLeaf T T' → Bool × List (Fin 5) :=
  Sum.elim (fun l ↦ (false, l.1)) (fun l ↦ (true, l.1))

theorem leafPos_injective {T T' : LabelledTree} :
    Function.Injective (leafPos (T := T) (T' := T')) := by
  rintro (a | a) (b | b) h <;> simp only [leafPos, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq,
    Bool.false_eq_true, Bool.true_eq_false, false_and, true_and] at h
  · exact congrArg Sum.inl (Subtype.ext h)
  · exact congrArg Sum.inr (Subtype.ext h)

theorem exists_leafPos_iff {T T' : LabelledTree} (q : Bool × List (Fin 5)) :
    (∃ x : CoupleLeaf T T', leafPos x = q) ↔
      (q.1 = false ∧ q.2 ∈ T.leafSet) ∨ (q.1 = true ∧ q.2 ∈ T'.leafSet) := by
  constructor
  · rintro ⟨x | x, rfl⟩
    · exact Or.inl ⟨rfl, x.2⟩
    · exact Or.inr ⟨rfl, x.2⟩
  · rcases q with ⟨b, p⟩
    rintro (⟨rfl, hp⟩ | ⟨rfl, hp⟩)
    · exact ⟨Sum.inl ⟨p, hp⟩, rfl⟩
    · exact ⟨Sum.inr ⟨p, hp⟩, rfl⟩

/-- The coupling map on positions (the identity off the leaves). -/
def σPos (C : Couple) (q : Bool × List (Fin 5)) : Bool × List (Fin 5) :=
  if h : ∃ x : CoupleLeaf C.T C.T', leafPos x = q then leafPos (C.σ h.choose) else q

theorem σPos_leafPos (C : Couple) (x : CoupleLeaf C.T C.T') :
    C.σPos (leafPos x) = leafPos (C.σ x) := by
  have h : ∃ y : CoupleLeaf C.T C.T', leafPos y = leafPos x := ⟨x, rfl⟩
  rw [σPos, dite_eq_left h, leafPos_injective h.choose_spec]

/-- **Couples are determined by their trees and by `σ` on positions.** -/
theorem ext_of_σPos {C₁ C₂ : Couple} (hT : C₁.T = C₂.T) (hT' : C₁.T' = C₂.T')
    (hσ : C₁.σPos = C₂.σPos) : C₁ = C₂ := by
  obtain ⟨T, T', σ₁, h₁⟩ := C₁
  obtain ⟨T₂, T₂', σ₂, h₂⟩ := C₂
  dsimp only at hT hT'
  subst hT hT'
  have : σ₁ = σ₂ := funext fun x ↦ leafPos_injective (by
    have := congrFun hσ (leafPos x)
    rwa [σPos_leafPos ⟨T, T', σ₁, h₁⟩, σPos_leafPos ⟨T, T', σ₂, h₂⟩] at this)
  subst this
  rfl

/-- Equality of the position maps from their values at the leaves of `C₁`. -/
theorem σPos_eq_of {C₁ C₂ : Couple} (hT : C₁.T = C₂.T) (hT' : C₁.T' = C₂.T')
    (h : ∀ x : CoupleLeaf C₁.T C₁.T', C₂.σPos (leafPos x) = leafPos (C₁.σ x)) :
    C₁.σPos = C₂.σPos := by
  funext q
  by_cases hq : ∃ x : CoupleLeaf C₁.T C₁.T', leafPos x = q
  · obtain ⟨x, rfl⟩ := hq
    rw [σPos_leafPos, h]
  · have hq' : ¬∃ x : CoupleLeaf C₂.T C₂.T', leafPos x = q := by
      rw [exists_leafPos_iff, ← hT, ← hT', ← exists_leafPos_iff]
      exact hq
    rw [σPos, dite_eq_right hq, σPos, dite_eq_right hq']

/-! ### Parity -/

/-- A `σ`-closed set of leaves has even cardinality. -/
theorem even_card_of_closed (C : Couple) (S : Finset (CoupleLeaf C.T C.T'))
    (hS : ∀ x ∈ S, C.σ x ∈ S) : Even S.card := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := S) (fun x ↦ coupleLeafSign x = 1)
  have hbij : (S.filter fun x ↦ coupleLeafSign x = 1).card =
      (S.filter fun x ↦ ¬coupleLeafSign x = 1).card := by
    refine Finset.card_nbij' C.σ C.σ (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      (fun x _ ↦ C.σ_involutive x) (fun x _ ↦ C.σ_involutive x)
    · simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx ⊢
      refine ⟨hS x hx.1, ?_⟩
      rw [C.sign_σ_of_pos hx.2]
      decide
    · simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx ⊢
      refine ⟨hS x hx.1, C.sign_σ_of_neg ((C.sign_eq_one_or_neg_one x).resolve_left hx.2)⟩
  rw [← hsplit, hbij]
  exact ⟨_, rfl⟩

end Couple

theorem numLeaves_eq_numNodes (T : LabelledTree) : T.numLeaves = 4 * T.numNodes + 1 := by
  induction T with
  | leaf => rfl
  | node ι η T₀ T₁ T₂ T₃ T₄ h₀ h₁ h₂ h₃ h₄ =>
    simp only [numLeaves, numNodes, h₀, h₁, h₂, h₃, h₄]
    ring

theorem odd_card_leafSet (T : LabelledTree) : Odd T.leafSet.card := by
  rw [card_leafSet, numLeaves_eq_numNodes]
  exact ⟨2 * T.numNodes, by ring⟩

/-! ### Restriction of a couple to a `σ`-closed set of leaves -/

namespace Couple

variable (C : Couple) {A A' : LabelledTree} (f : CoupleLeaf A A' → CoupleLeaf C.T C.T')
  (hf : Function.Injective f) (hs : ∀ y, coupleLeafSign (f y) = coupleLeafSign y)
  (hc : ∀ y, C.σ (f y) ∈ Set.range f)

/-- The coupling map restricted along `f`. -/
def restrictσ (y : CoupleLeaf A A') : CoupleLeaf A A' := (hc y).choose

theorem f_restrictσ (y : CoupleLeaf A A') : f (C.restrictσ f hc y) = C.σ (f y) :=
  (hc y).choose_spec

include hf hs in
theorem restrictσ_isCouplingMap : IsCouplingMap (C.restrictσ f hc) := by
  have hinv : Function.Involutive (C.restrictσ f hc) := fun y ↦
    hf (by rw [C.f_restrictσ f hc, C.f_restrictσ f hc, C.σ_involutive])
  have hsign : ∀ y, coupleLeafSign (C.restrictσ f hc y) = -coupleLeafSign y := fun y ↦ by
    rw [← hs, C.f_restrictσ f hc, C.sign_σ, hs]
  refine ⟨hinv, Set.ext fun y ↦ ⟨?_, fun hy ↦ ⟨C.restrictσ f hc y, ?_, hinv y⟩⟩⟩
  · rintro ⟨x, hx, rfl⟩
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [hsign, hx]
  · simp only [Set.mem_ofPred_eq] at hy ⊢
    rw [hsign, hy, neg_neg]

/-- The couple `(A, A', f⁻¹ ∘ σ ∘ f)`. -/
def restrict : Couple where
  T := A
  T' := A'
  σ := C.restrictσ f hc
  isCouplingMap := C.restrictσ_isCouplingMap f hf hs hc

end Couple


/-! ### Positions in a left-glued couple -/

namespace ResGlue

open Couple

/-- The index of a slot in the canonical order `A₁, A'₁, A₂, A'₂, A₃` (`A'₃ ↦ 4`, unused). -/
def canonIdx (x : Fin 3 × Bool) : Fin 5 :=
  ![![0, 1], ![2, 3], ![4, 4]] x.1 (if x.2 then 1 else 0)

/-- The child of the branching root carrying the slot `x ≠ (2, true)`. -/
def invPat (j : Fin 6) (x : Fin 3 × Bool) : Fin 5 := resPermFun j (canonIdx x)

theorem resPattern_invPat :
    ∀ (j : Fin 6) (x : Fin 3 × Bool), x ≠ (2, true) → resPattern j (invPat j x) = x := by
  decide

theorem invPat_resPattern : ∀ (j : Fin 6) (i : Fin 5), invPat j (resPattern j i) = i := by
  decide

theorem invPat_inj : ∀ (j : Fin 6) (m : Fin 3) (b b' : Bool), ¬(m = 2 ∧ b = true) →
    ¬(m = 2 ∧ b' = true) → invPat j (m, b) = invPat j (m, b') → b = b' := by
  decide

/-- The global position, in a left-glued couple, of the position `q` of the subcouple `m`. -/
def glob (j : Fin 6) (m : Fin 3) (q : Bool × List (Fin 5)) : Bool × List (Fin 5) :=
  if m = 2 ∧ q.1 = true then (true, q.2) else (false, invPat j (m, q.1) :: q.2)

theorem glob_injective (j : Fin 6) (m : Fin 3) : Function.Injective (glob j m) := by
  rintro ⟨b, p⟩ ⟨b', p'⟩ h
  simp only [glob] at h
  split_ifs at h with h1 h2 h2
  · have hp : p = p' := (Prod.mk.inj h).2
    rw [h1.2, h2.2, hp]
  · simp at h
  · simp at h
  · simp only [Prod.mk.injEq, List.cons.injEq, true_and] at h
    rw [invPat_inj j m b b' h1 h2 h.1, h.2]

variable {ιs : ℤˣ} {ηs : Fin 2} {j : Fin 6} {C : Fin 3 → Couple}

theorem leafPos_leftLeafEquiv_symm (m : Fin 3) (y : CoupleLeaf (C m).T (C m).T') :
    leafPos (T := (glueL ιs ηs j C).T) (T' := (glueL ιs ηs j C).T')
        ((leftLeafEquiv ιs ηs j C).symm ⟨m, y⟩) = glob j m (leafPos y) := by
  have key : ∀ (i : Fin 5) (x : Fin 3 × Bool) (hx : resPattern j i = x)
      (l : ↥(subTree C x).leafSet),
      leafPos (T := (glueL ιs ηs j C).T) (T' := (glueL ιs ηs j C).T')
        ((leftLeafEquiv ιs ηs j C).symm ⟨x.1, slotLeaf C x l⟩) = (false, i :: l.1) := by
    intro i x hx l
    subst hx
    rw [leftLeafEquiv_symm_slot]
    rfl
  rcases y with l | l
  · have h := key (invPat j (m, false)) (m, false) (resPattern_invPat j _ (by simp)) l
    refine h.trans ?_
    simp [glob, leafPos]
  · by_cases hm : m = 2
    · subst hm
      rw [leftLeafEquiv_symm_other]
      change (true, l.1) = glob j 2 (true, l.1)
      simp [glob]
    · have h := key (invPat j (m, true)) (m, true) (resPattern_invPat j _ (by simp [hm])) l
      refine h.trans ?_
      simp [glob, leafPos, hm]

theorem σPos_glueL_glob (m : Fin 3) (y : CoupleLeaf (C m).T (C m).T') :
    (glueL ιs ηs j C).σPos (glob j m (leafPos y)) = glob j m (leafPos ((C m).σ y)) := by
  calc (glueL ιs ηs j C).σPos (glob j m (leafPos y))
      = (glueL ιs ηs j C).σPos (leafPos (T := (glueL ιs ηs j C).T)
          (T' := (glueL ιs ηs j C).T') ((leftLeafEquiv ιs ηs j C).symm ⟨m, y⟩)) := by
        rw [leafPos_leftLeafEquiv_symm]
    _ = leafPos ((glueL ιs ηs j C).σ ((leftLeafEquiv ιs ηs j C).symm ⟨m, y⟩)) :=
        σPos_leafPos _ _
    _ = leafPos (T := (glueL ιs ηs j C).T) (T' := (glueL ιs ηs j C).T')
          ((leftLeafEquiv ιs ηs j C).symm ⟨m, (C m).σ y⟩) :=
        congrArg leafPos (ofLeafEquiv_σ_symm (leftLeafEquiv_sign ιs ηs j C) m y)
    _ = glob j m (leafPos ((C m).σ y)) := leafPos_leftLeafEquiv_symm m _

/-! ### Blocks -/

/-- The slot of a position of a left-glued couple. -/
def slotPos (q : Bool × List (Fin 5)) : Fin 5 ⊕ Unit :=
  if q.1 then Sum.inr () else Sum.inl (q.2.headD 0)

theorem blockOf_leftLeafEquiv (x : CoupleLeaf (glueL ιs ηs j C).T (glueL ιs ηs j C).T') :
    (slotOf j (slotPos (leafPos x))).1 = (leftLeafEquiv ιs ηs j C x).1 := by
  rcases x with l | l
  · obtain ⟨⟨i, l'⟩, rfl⟩ := (branchLeafEquiv ιs ηs j C).symm.surjective l
    rfl
  · rfl

theorem blockOf_glueL_σ (x : CoupleLeaf (glueL ιs ηs j C).T (glueL ιs ηs j C).T') :
    (slotOf j (slotPos (leafPos ((glueL ιs ηs j C).σ x)))).1 =
      (slotOf j (slotPos (leafPos x))).1 := by
  rw [blockOf_leftLeafEquiv, blockOf_leftLeafEquiv]
  change ((leftLeafEquiv ιs ηs j C) ((leftLeafEquiv ιs ηs j C).symm
    (Sigma.map id (fun m ↦ (C m).σ) ((leftLeafEquiv ιs ηs j C) x)))).1 = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem slot_sep : ∀ j₁ j₂ : Fin 6, j₁ ≠ j₂ → ∃ s : Fin 5 ⊕ Unit, ∀ s',
    (slotOf j₁ s').1 = (slotOf j₁ s).1 → (slotOf j₂ s').1 = (slotOf j₂ s).1 → s' = s := by
  decide

theorem card_slot_odd (s : Fin 5 ⊕ Unit) :
    Odd (Finset.univ.filter fun x : CoupleLeaf (glueL ιs ηs j C).T (glueL ιs ηs j C).T' ↦
      slotPos (leafPos x) = s).card := by
  classical
  rw [Finset.card_filter, Fintype.sum_sum_type]
  rcases s with i | u
  · have h2 : ∀ l : ↥(glueL ιs ηs j C).T'.leafSet,
        (if slotPos (leafPos (T := (glueL ιs ηs j C).T) (Sum.inr l)) = Sum.inl i then 1 else 0)
          = 0 := fun l ↦ ite_eq_right (by simp [slotPos, leafPos])
    rw [Finset.sum_congr rfl fun l _ ↦ h2 l, Finset.sum_const_zero, add_zero]
    change Odd (∑ l : ↥(resBranch ιs ηs j C).leafSet,
      if slotPos (leafPos (T' := (C 2).T') (Sum.inl l)) = Sum.inl i then 1 else 0)
    rw [sum_resBranch_leaf, Finset.sum_eq_single i]
    · simp only [slotPos, leafPos, Sum.elim_inl, branchLeafEquiv_symm_val, List.headD_cons,
        Bool.false_eq_true, ite_false, ite_true, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        mul_one, Fintype.card_coe]
      exact odd_card_leafSet _
    · intro b _ hb
      refine Finset.sum_eq_zero fun l _ ↦ ite_eq_right ?_
      simp only [slotPos, leafPos, Sum.elim_inl, branchLeafEquiv_symm_val, List.headD_cons,
        Bool.false_eq_true, ite_false, Sum.inl.injEq]
      exact hb
    · simp
  · have h1 : ∀ l : ↥(glueL ιs ηs j C).T.leafSet,
        (if slotPos (leafPos (T' := (glueL ιs ηs j C).T') (Sum.inl l)) = Sum.inr u then 1 else 0)
          = 0 := fun l ↦ ite_eq_right (by simp [slotPos, leafPos])
    rw [Finset.sum_congr rfl fun l _ ↦ h1 l, Finset.sum_const_zero, zero_add]
    have h2 : ∀ l : ↥(glueL ιs ηs j C).T'.leafSet,
        (if slotPos (leafPos (T := (glueL ιs ηs j C).T) (Sum.inr l)) = Sum.inr u then 1 else 0)
          = 1 := fun l ↦ ite_eq_left rfl
    rw [Finset.sum_congr rfl fun l _ ↦ h2 l, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_one, Fintype.card_coe]
    exact odd_card_leafSet _

/-- **Uniqueness of the pattern**: two left gluings with the same result have the same
pattern (a single slot tree would otherwise be `σ`-closed, but it has an odd number of leaves). -/
theorem pattern_eq_of_glueL_eq {j₁ j₂ : Fin 6} {C₁ C₂ : Fin 3 → Couple}
    (h : glueL ιs ηs j₁ C₁ = glueL ιs ηs j₂ C₂) : j₁ = j₂ := by
  classical
  by_contra hne
  obtain ⟨s, hs⟩ := slot_sep j₁ j₂ hne
  have P₂ : ∀ x : CoupleLeaf (glueL ιs ηs j₁ C₁).T (glueL ιs ηs j₁ C₁).T',
      (slotOf j₂ (slotPos (leafPos ((glueL ιs ηs j₁ C₁).σ x)))).1 =
        (slotOf j₂ (slotPos (leafPos x))).1 := by
    rw [h]
    exact blockOf_glueL_σ
  set S := Finset.univ.filter fun x : CoupleLeaf (glueL ιs ηs j₁ C₁).T (glueL ιs ηs j₁ C₁).T' ↦
    slotPos (leafPos x) = s with hS
  have hclosed : ∀ x ∈ S, (glueL ιs ηs j₁ C₁).σ x ∈ S := by
    intro x hx
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    refine hs _ ?_ ?_
    · rw [blockOf_glueL_σ, hx]
    · rw [P₂, hx]
  exact (Nat.not_even_iff_odd.mpr (card_slot_odd (ιs := ιs) (ηs := ηs) (j := j₁) (C := C₁) s))
    ((glueL ιs ηs j₁ C₁).even_card_of_closed S hclosed)

theorem subTree_eq_of_glueL_eq {C₁ C₂ : Fin 3 → Couple}
    (h : glueL ιs ηs j C₁ = glueL ιs ηs j C₂) (x : Fin 3 × Bool) :
    subTree C₁ x = subTree C₂ x := by
  by_cases hx : x = (2, true)
  · subst hx
    have h' := congrArg Couple.T' h
    exact h'
  · have hT := congrArg (fun G : Couple ↦ G.T.child (invPat j x)) h
    change (resBranch ιs ηs j C₁).child (invPat j x) = (resBranch ιs ηs j C₂).child (invPat j x)
      at hT
    rw [child_resBranch, child_resBranch, resPattern_invPat j x hx] at hT
    exact hT

/-- **Uniqueness of the subcouples** for a fixed pattern. -/
theorem eq_of_glueL_eq {C₁ C₂ : Fin 3 → Couple} (h : glueL ιs ηs j C₁ = glueL ιs ηs j C₂) :
    C₁ = C₂ := by
  funext m
  have hT : (C₁ m).T = (C₂ m).T := subTree_eq_of_glueL_eq h (m, false)
  have hT' : (C₁ m).T' = (C₂ m).T' := subTree_eq_of_glueL_eq h (m, true)
  refine ext_of_σPos hT hT' (σPos_eq_of hT hT' fun y ↦ glob_injective j m ?_)
  obtain ⟨y₂, hy₂⟩ : ∃ y₂ : CoupleLeaf (C₂ m).T (C₂ m).T', leafPos y₂ = leafPos y := by
    rw [exists_leafPos_iff, ← hT, ← hT', ← exists_leafPos_iff]
    exact ⟨y, rfl⟩
  rw [← σPos_glueL_glob (ιs := ιs) (ηs := ηs), ← hy₂, σPos_leafPos, ← σPos_glueL_glob, h, hy₂]

/-! ### Finite facts on the patterns -/

/-- The signs of the children of a branching node: `true` for `ι`, `false` for `-ι`. -/
def sgnPat : Fin 5 → Bool := ![true, false, false, true, true]

theorem childSign_eq_sgnPat (ι : ℤˣ) (k : Fin 5) :
    childSign ι k = if sgnPat k then ι else -ι := by
  fin_cases k <;> rfl

theorem pattern_of_pairs : ∀ a b c e : Fin 5, a ≠ b → a ≠ c → a ≠ e → b ≠ c → b ≠ e → c ≠ e →
    sgnPat a ≠ sgnPat b → sgnPat c ≠ sgnPat e → ∃ j : Fin 6, ∀ m : Fin 3, m ≠ 2 →
      (invPat j (m, false) = a ∧ invPat j (m, true) = b) ∨
      (invPat j (m, false) = b ∧ invPat j (m, true) = a) ∨
      (invPat j (m, false) = c ∧ invPat j (m, true) = e) ∨
      (invPat j (m, false) = e ∧ invPat j (m, true) = c) := by
  decide

theorem slotOf_fst_eq_iff : ∀ (j : Fin 6) (m : Fin 3) (s : Fin 5 ⊕ Unit), m ≠ 2 →
    ((slotOf j s).1 = m ↔
      s = Sum.inl (invPat j (m, false)) ∨ s = Sum.inl (invPat j (m, true))) := by
  decide

theorem slotOf_fst_two_iff : ∀ (j : Fin 6) (s : Fin 5 ⊕ Unit),
    ((slotOf j s).1 = 2 ↔ s = Sum.inl (invPat j (2, false)) ∨ s = Sum.inr ()) := by
  decide

theorem invPat_ne :
    ∀ (j : Fin 6) (m : Fin 3), m ≠ 2 → invPat j (m, false) ≠ invPat j (m, true) := by
  decide

/-! ### Splitting a couple whose left tree is a node -/

open Couple

section Split

variable {ι : ℤˣ} {η : Fin 2} {c₀ c₁ c₂ c₃ c₄ T' : LabelledTree}

local notation "𝐓" => LabelledTree.node ι η c₀ c₁ c₂ c₃ c₄

theorem slotPos_inr (l : ↥T'.leafSet) :
    slotPos (leafPos (Sum.inr l : CoupleLeaf 𝐓 T')) = Sum.inr () := rfl

theorem slotPos_inl_leafIncl (p : Fin 5) (l : ↥(𝐓.child p).leafSet) :
    slotPos (leafPos (Sum.inl (leafIncl p l) : CoupleLeaf 𝐓 T')) = Sum.inl p := rfl

theorem exists_leafIncl_of_slotPos {l : ↥𝐓.leafSet} {p : Fin 5}
    (h : slotPos (leafPos (Sum.inl l : CoupleLeaf 𝐓 T')) = Sum.inl p) :
    ∃ l' : ↥(𝐓.child p).leafSet, l = leafIncl p l' := by
  obtain ⟨a, t, hat⟩ := List.exists_cons_of_ne_nil (ne_nil_of_mem_leafSet_node l.2)
  have ha : a = p := by
    have h' : (Sum.inl (l.1.headD 0) : Fin 5 ⊕ Unit) = Sum.inl p := h
    rw [hat, List.headD_cons] at h'
    exact Sum.inl_injective h'
  subst ha
  have hmem : a :: t ∈ 𝐓.leafSet := hat ▸ l.2
  exact ⟨⟨t, (mem_leafSet_cons.mp hmem).2⟩, Subtype.ext hat⟩

/-- The embedding of the leaves of `(𝐓_p, 𝐓_q)`. -/
def pairEmb (p q : Fin 5) : CoupleLeaf (𝐓.child p) (𝐓.child q) → CoupleLeaf 𝐓 T' :=
  Sum.elim (fun l ↦ Sum.inl (leafIncl p l)) (fun l ↦ Sum.inl (leafIncl q l))

/-- The embedding of the leaves of `(𝐓_u, T')`. -/
def carEmb (u : Fin 5) : CoupleLeaf (𝐓.child u) T' → CoupleLeaf 𝐓 T' :=
  Sum.elim (fun l ↦ Sum.inl (leafIncl u l)) Sum.inr

theorem pairEmb_injective {p q : Fin 5} (hpq : p ≠ q) :
    Function.Injective (pairEmb (T' := T') (ι := ι) (η := η) (c₀ := c₀) (c₁ := c₁) (c₂ := c₂)
      (c₃ := c₃) (c₄ := c₄) p q) := by
  rintro (a | a) (b | b) h <;>
    simp only [pairEmb, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Subtype.ext_iff, leafIncl,
      List.cons.injEq] at h
  · exact congrArg Sum.inl (Subtype.ext h.2)
  · exact absurd h.1 hpq
  · exact absurd h.1.symm hpq
  · exact congrArg Sum.inr (Subtype.ext h.2)

theorem carEmb_injective (u : Fin 5) :
    Function.Injective (carEmb (T' := T') (ι := ι) (η := η) (c₀ := c₀) (c₁ := c₁) (c₂ := c₂)
      (c₃ := c₃) (c₄ := c₄) u) := by
  rintro (a | a) (b | b) h <;>
    simp only [carEmb, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq, Subtype.ext_iff,
      leafIncl, List.cons.injEq, reduceCtorEq] at h
  · exact congrArg Sum.inl (Subtype.ext h.2)
  · exact congrArg Sum.inr (Subtype.ext h)

theorem pairEmb_sign (p q : Fin 5) (y : CoupleLeaf (𝐓.child p) (𝐓.child q)) :
    coupleLeafSign (pairEmb (T' := T') p q y) = coupleLeafSign y := by
  rcases y with l | l <;> rfl

theorem carEmb_sign (u : Fin 5) (y : CoupleLeaf (𝐓.child u) T') :
    coupleLeafSign (carEmb u y) = coupleLeafSign y := by
  rcases y with l | l <;> rfl

theorem leafPos_pairEmb (j : Fin 6) (m : Fin 3) (hm : m ≠ 2)
    (y : CoupleLeaf (𝐓.child (invPat j (m, false))) (𝐓.child (invPat j (m, true)))) :
    leafPos (pairEmb (T' := T') (invPat j (m, false)) (invPat j (m, true)) y) =
      glob j m (leafPos y) := by
  rcases y with l | l
  · simp [pairEmb, leafPos, glob, leafIncl]
  · simp [pairEmb, leafPos, glob, leafIncl, hm]

theorem leafPos_carEmb (j : Fin 6) (y : CoupleLeaf (𝐓.child (invPat j (2, false))) T') :
    leafPos (carEmb (invPat j (2, false)) y) = glob j 2 (leafPos y) := by
  rcases y with l | l
  · simp [carEmb, leafPos, glob, leafIncl]
  · simp [carEmb, leafPos, glob]

/-- The couple `(𝐓, T', σ)`. -/
abbrev mkCouple (σ : CoupleLeaf 𝐓 T' → CoupleLeaf 𝐓 T') (hσ : IsCouplingMap σ) : Couple :=
  ⟨𝐓, T', σ, hσ⟩

/-- The block of a leaf for the pattern `j`. -/
abbrev blk (j : Fin 6) (x : CoupleLeaf 𝐓 T') : Fin 3 := (slotOf j (slotPos (leafPos x))).1

theorem pairEmb_closed {σ : CoupleLeaf 𝐓 T' → CoupleLeaf 𝐓 T'} {j : Fin 6}
    (hβ : ∀ x, blk j (σ x) = blk j x) (m : Fin 3) (hm : m ≠ 2)
    (y : CoupleLeaf (𝐓.child (invPat j (m, false))) (𝐓.child (invPat j (m, true)))) :
    σ (pairEmb (T' := T') (invPat j (m, false)) (invPat j (m, true)) y) ∈
      Set.range (pairEmb (T' := T') (invPat j (m, false)) (invPat j (m, true))) := by
  have hy : blk j (pairEmb (T' := T') (invPat j (m, false)) (invPat j (m, true)) y) = m := by
    refine (slotOf_fst_eq_iff j m _ hm).mpr ?_
    rcases y with l | l
    · exact Or.inl rfl
    · exact Or.inr rfl
  have h := (slotOf_fst_eq_iff j m _ hm).mp ((hβ _).trans hy)
  rcases hz : σ (pairEmb (T' := T') (invPat j (m, false)) (invPat j (m, true)) y) with l | l
  · rw [hz] at h
    rcases h with h | h
    · obtain ⟨l', rfl⟩ := exists_leafIncl_of_slotPos h
      exact ⟨Sum.inl l', rfl⟩
    · obtain ⟨l', rfl⟩ := exists_leafIncl_of_slotPos h
      exact ⟨Sum.inr l', rfl⟩
  · rw [hz] at h
    rcases h with h | h <;> exact absurd h (by simp [slotPos_inr])

theorem carEmb_closed {σ : CoupleLeaf 𝐓 T' → CoupleLeaf 𝐓 T'} {j : Fin 6}
    (hβ : ∀ x, blk j (σ x) = blk j x)
    (y : CoupleLeaf (𝐓.child (invPat j (2, false))) T') :
    σ (carEmb (invPat j (2, false)) y) ∈ Set.range (carEmb (invPat j (2, false))) := by
  have hy : blk j (carEmb (invPat j (2, false)) y) = 2 := by
    refine (slotOf_fst_two_iff j _).mpr ?_
    rcases y with l | l
    · exact Or.inl rfl
    · exact Or.inr rfl
  have h := (slotOf_fst_two_iff j _).mp ((hβ _).trans hy)
  rcases hz : σ (carEmb (invPat j (2, false)) y) with l | l
  · rw [hz] at h
    rcases h with h | h
    · obtain ⟨l', rfl⟩ := exists_leafIncl_of_slotPos h
      exact ⟨Sum.inl l', rfl⟩
    · exact absurd h (by simp [slotPos, leafPos])
  · exact ⟨Sum.inr l, rfl⟩

/-- The three subcouples of `(𝐓, T', σ)` for a pattern `j` whose blocks are `σ`-closed. -/
def splitCouples {σ : CoupleLeaf 𝐓 T' → CoupleLeaf 𝐓 T'} (hσ : IsCouplingMap σ) (j : Fin 6)
    (hβ : ∀ x, blk j (σ x) = blk j x) : Fin 3 → Couple :=
  ![(mkCouple σ hσ).restrict (pairEmb (invPat j (0, false)) (invPat j (0, true)))
      (pairEmb_injective (invPat_ne j 0 (by decide))) (pairEmb_sign _ _)
      (pairEmb_closed hβ 0 (by decide)),
    (mkCouple σ hσ).restrict (pairEmb (invPat j (1, false)) (invPat j (1, true)))
      (pairEmb_injective (invPat_ne j 1 (by decide))) (pairEmb_sign _ _)
      (pairEmb_closed hβ 1 (by decide)),
    (mkCouple σ hσ).restrict (carEmb (invPat j (2, false))) (carEmb_injective _) (carEmb_sign _)
      (carEmb_closed hβ)]

theorem σPos_mk_glob_pair {σ : CoupleLeaf 𝐓 T' → CoupleLeaf 𝐓 T'} (hσ : IsCouplingMap σ)
    {j : Fin 6} (m : Fin 3) (hm : m ≠ 2)
    (hinj : Function.Injective (pairEmb (T' := T') (invPat j (m, false)) (invPat j (m, true))))
    (hc : ∀ y, σ (pairEmb (T' := T') (invPat j (m, false)) (invPat j (m, true)) y) ∈
      Set.range (pairEmb (T' := T') (invPat j (m, false)) (invPat j (m, true))))
    (y : CoupleLeaf (𝐓.child (invPat j (m, false))) (𝐓.child (invPat j (m, true)))) :
    (mkCouple σ hσ).σPos (glob j m (leafPos y)) =
      glob j m (leafPos (((mkCouple σ hσ).restrict _ hinj (pairEmb_sign _ _) hc).σ y)) := by
  rw [← leafPos_pairEmb j m hm, σPos_leafPos, ← (mkCouple σ hσ).f_restrictσ _ hc y]
  exact leafPos_pairEmb j m hm _

theorem σPos_mk_glob_car {σ : CoupleLeaf 𝐓 T' → CoupleLeaf 𝐓 T'} (hσ : IsCouplingMap σ)
    {j : Fin 6}
    (hc : ∀ y, σ (carEmb (invPat j (2, false)) y) ∈ Set.range (carEmb (invPat j (2, false))))
    (y : CoupleLeaf (𝐓.child (invPat j (2, false))) T') :
    (mkCouple σ hσ).σPos (glob j 2 (leafPos y)) =
      glob j 2 (leafPos (((mkCouple σ hσ).restrict _ (carEmb_injective _) (carEmb_sign _)
        hc).σ y)) := by
  rw [← leafPos_carEmb j, σPos_leafPos, ← (mkCouple σ hσ).f_restrictσ _ hc y]
  exact leafPos_carEmb j _

theorem subTree_splitCouples {σ : CoupleLeaf 𝐓 T' → CoupleLeaf 𝐓 T'} (hσ : IsCouplingMap σ)
    {j : Fin 6} (hβ : ∀ x, blk j (σ x) = blk j x) (x : Fin 3 × Bool) (hx : x ≠ (2, true)) :
    subTree (splitCouples hσ j hβ) x = 𝐓.child (invPat j x) := by
  rcases x with ⟨m, b⟩
  fin_cases m <;> cases b
  all_goals first | rfl | exact absurd rfl hx

/-- **Existence of the splitting**: gluing the split subcouples returns the couple. -/
theorem glueL_splitCouples {σ : CoupleLeaf 𝐓 T' → CoupleLeaf 𝐓 T'} (hσ : IsCouplingMap σ)
    {j : Fin 6} (hβ : ∀ x, blk j (σ x) = blk j x) :
    glueL ι η j (splitCouples hσ j hβ) = mkCouple σ hσ := by
  have hc : ∀ i, subTree (splitCouples hσ j hβ) (resPattern j i) = 𝐓.child i := fun i ↦
    (subTree_splitCouples hσ hβ _ (resPattern_ne j i)).trans (by rw [invPat_resPattern])
  have hT : (glueL ι η j (splitCouples hσ j hβ)).T = (mkCouple σ hσ).T := by
    change node ι η (subTree (splitCouples hσ j hβ) (resPattern j 0))
      (subTree (splitCouples hσ j hβ) (resPattern j 1))
      (subTree (splitCouples hσ j hβ) (resPattern j 2))
      (subTree (splitCouples hσ j hβ) (resPattern j 3))
      (subTree (splitCouples hσ j hβ) (resPattern j 4)) = 𝐓
    rw [hc 0, hc 1, hc 2, hc 3, hc 4]
    rfl
  have hT' : (glueL ι η j (splitCouples hσ j hβ)).T' = (mkCouple σ hσ).T' := rfl
  refine ext_of_σPos hT hT' (σPos_eq_of hT hT' fun x ↦ ?_)
  obtain ⟨⟨m, y⟩, rfl⟩ := (leftLeafEquiv ι η j (splitCouples hσ j hβ)).symm.surjective x
  rw [leafPos_leftLeafEquiv_symm]
  have hσx := ofLeafEquiv_σ_symm (leftLeafEquiv_sign ι η j (splitCouples hσ j hβ)) m y
  rw [show (glueL ι η j (splitCouples hσ j hβ)).σ ((leftLeafEquiv ι η j
      (splitCouples hσ j hβ)).symm ⟨m, y⟩) = _ from hσx, leafPos_leftLeafEquiv_symm]
  fin_cases m
  · exact σPos_mk_glob_pair hσ 0 (by decide) (pairEmb_injective (invPat_ne j 0 (by decide)))
      (pairEmb_closed hβ 0 (by decide)) y
  · exact σPos_mk_glob_pair hσ 1 (by decide) (pairEmb_injective (invPat_ne j 1 (by decide)))
      (pairEmb_closed hβ 1 (by decide)) y
  · exact σPos_mk_glob_car hσ (carEmb_closed hβ) y

theorem mem_leavesBelow_root_child {σ : CoupleLeaf 𝐓 T' → CoupleLeaf 𝐓 T'} (hσ : IsCouplingMap σ)
    (x : CoupleLeaf 𝐓 T') (a : Fin 5) :
    x ∈ (mkCouple σ hσ).leavesBelow
        ((mkCouple σ hσ).child (Sum.inl ⟨[], nil_mem_nodeSet_node⟩) a) ↔
      slotPos (leafPos x) = Sum.inl a := by
  rw [Couple.mem_leavesBelow_iff, isLeft_child, vpos_child]
  rcases x with l | l
  · obtain ⟨b, t, hbt⟩ := List.exists_cons_of_ne_nil (ne_nil_of_mem_leafSet_node l.2)
    change (true = true ∧ [] ++ [a] <+: l.1) ↔ (Sum.inl (l.1.headD 0) : Fin 5 ⊕ Unit) = Sum.inl a
    rw [hbt, List.headD_cons, List.nil_append, List.cons_prefix_cons]
    simp only [List.nil_prefix, and_true, true_and, Sum.inl.injEq]
    exact eq_comm
  · change (false = true ∧ _) ↔ (Sum.inr () : Fin 5 ⊕ Unit) = Sum.inl a
    simp

/-- The resonant labelling of the branching root gives a pattern whose blocks are `σ`-closed. -/
theorem exists_pattern {d : ℕ} (hd : 0 < d) {σ : CoupleLeaf 𝐓 T' → CoupleLeaf 𝐓 T'}
    (hσ : IsCouplingMap σ) (hsgn : ∀ i : Fin 5, (𝐓.child i).sign = childSign ι i)
    (hres : (mkCouple σ hσ).IsResonant d (Sum.inl ⟨[], nil_mem_nodeSet_node⟩)) :
    ∃ j : Fin 6, ∀ x, blk j (σ x) = blk j x := by
  obtain ⟨π, ⟨hs1, hm1⟩, ⟨hs2, hm2⟩⟩ := hres
  have hv : ∀ i, (mkCouple σ hσ).vtxSign
      ((mkCouple σ hσ).child (Sum.inl ⟨[], nil_mem_nodeSet_node⟩) i) = childSign ι i := hsgn
  rw [hv, hv] at hs1 hs2
  have hneq : ∀ a b : Fin 5, ((childSign ι a : ℤ) + childSign ι b = 0) → sgnPat a ≠ sgnPat b := by
    intro a b h hab
    rw [childSign_eq_sgnPat, childSign_eq_sgnPat, hab] at h
    rcases Int.units_eq_one_or ι with rfl | rfl <;> split_ifs at h <;> simp at h
  have hπ : ∀ a b : Fin 5, a ≠ b → π a ≠ π b := fun a b h ↦ π.injective.ne h
  obtain ⟨j, hj⟩ := pattern_of_pairs (π 0) (π 1) (π 2) (π 3) (hπ 0 1 (by decide))
    (hπ 0 2 (by decide)) (hπ 0 3 (by decide)) (hπ 1 2 (by decide)) (hπ 1 3 (by decide))
    (hπ 2 3 (by decide)) (hneq _ _ hs1) (hneq _ _ hs2)
  -- the two pairs are `σ`-closed
  have hpair : ∀ a b : Fin 5, a ≠ b →
      (mkCouple σ hσ).momentum d ((mkCouple σ hσ).child (Sum.inl ⟨[], nil_mem_nodeSet_node⟩) a) +
        (mkCouple σ hσ).momentum d
          ((mkCouple σ hσ).child (Sum.inl ⟨[], nil_mem_nodeSet_node⟩) b) = 0 →
      ∀ x, (slotPos (leafPos (σ x)) = Sum.inl a ∨ slotPos (leafPos (σ x)) = Sum.inl b) ↔
        (slotPos (leafPos x) = Sum.inl a ∨ slotPos (leafPos x) = Sum.inl b) := by
    intro a b hab hm x
    have h := (mkCouple σ hσ).invariant_of_momentum_add_eq_zero hd
      ((mkCouple σ hσ).disjoint_leavesBelow_child _ hab) hm x
    simp only [Finset.mem_union] at h
    have e := fun y : CoupleLeaf 𝐓 T' ↦
      or_congr (mem_leavesBelow_root_child hσ y a) (mem_leavesBelow_root_child hσ y b)
    exact (e (σ x)).symm.trans (h.symm.trans (e x))
  have h01 := hpair _ _ (hπ 0 1 (by decide)) hm1
  have h23 := hpair _ _ (hπ 2 3 (by decide)) hm2
  have hβm : ∀ m : Fin 3, m ≠ 2 → ∀ x, blk j (σ x) = m ↔ blk j x = m := by
    intro m hm x
    simp only [blk]
    rw [slotOf_fst_eq_iff j m _ hm, slotOf_fst_eq_iff j m _ hm]
    rcases hj m hm with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    · exact h01 x
    · rw [or_comm, or_comm (a := slotPos (leafPos x) = _)]
      exact h01 x
    · exact h23 x
    · rw [or_comm, or_comm (a := slotPos (leafPos x) = _)]
      exact h23 x
  refine ⟨j, fun x ↦ ?_⟩
  have h0 := hβm 0 (by decide) x
  have h1 := hβm 1 (by decide) x
  generalize blk j (σ x) = u at h0 h1
  generalize blk j x = w at h0 h1
  fin_cases u <;> fin_cases w <;> simp_all

end Split

/-! ### Resonance of the subcouples -/

theorem isResonant_of_transport_rev {d : ℕ} {G C' : Couple}
    (r : (G.PosLeaf → Fin d → ℝ) →ₗ[ℝ] (C'.PosLeaf → Fin d → ℝ)) (hr : Function.Surjective r)
    {v : G.Node} {w : C'.Node}
    (hs : ∀ a, G.vtxSign (G.child v a) = C'.vtxSign (C'.child w a))
    (hm : ∀ a, G.momentum d (G.child v a) = (C'.momentum d (C'.child w a)).comp r)
    (hv : G.IsResonant d v) : C'.IsResonant d w := by
  have key : ∀ a b, G.momentum d (G.child v a) + G.momentum d (G.child v b) = 0 →
      C'.momentum d (C'.child w a) + C'.momentum d (C'.child w b) = 0 := by
    intro a b h
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨x, rfl⟩ := hr y
    have := LinearMap.congr_fun h x
    rw [hm, hm] at this
    exact this
  obtain ⟨π, ⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hv
  refine ⟨π, ⟨?_, key _ _ h2⟩, ⟨?_, key _ _ h4⟩⟩
  · rw [← hs, ← hs]
    exact h1
  · rw [← hs, ← hs]
    exact h3

theorem restrLin_surjective {T T' : LabelledTree} {C : Fin 3 → Couple}
    {e : CoupleLeaf T T' ≃ Σ m, CoupleLeaf (C m).T (C m).T'}
    (he : ∀ x, coupleLeafSign (e x).2 = coupleLeafSign x) (d : ℕ) (m : Fin 3) :
    Function.Surjective (restrLin C e he d m) :=
  LinearMap.funLeft_surjective_of_injective _ _ _ fun a b h ↦ by
    have := (ofLeafPosEquiv C e he).symm.injective h
    exact eq_of_heq (Sigma.mk.inj this).2

section SubResonance

variable {d : ℕ} {ιs : ℤˣ} {ηs : Fin 2} {j : Fin 6} {C : Fin 3 → Couple}

theorem isResonant_slot_glueL (hG : (glueL ιs ηs j C).IsFullyResonant d) (i : Fin 5)
    (x : Fin 3 × Bool) (hx : resPattern j i = x) (q : List (Fin 5))
    (hq : q ∈ (subTree C x).nodeSet) : (C x.1).IsResonant d (slotNode C x q hq) := by
  subst hx
  have h : i :: q ∈ (resBranch ιs ηs j C).nodeSet :=
    mem_nodeSet_cons.mpr ⟨⟨_, _, _, _, _, _, _, rfl⟩, by rw [child_resBranch]; exact hq⟩
  refine isResonant_of_transport_rev (restrLin C _ (leftLeafEquiv_sign ιs ηs j C) d _)
    (restrLin_surjective _ d _) (v := Sum.inl ⟨i :: q, h⟩) (fun a ↦ ?_) (fun a ↦ ?_) (hG _)
  · rw [child_slotNode]
    exact vtxSign_glueL_branch i (q ++ [a]) _
  · rw [child_slotNode]
    exact momentum_glueL_branch d i (q ++ [a]) _

theorem isFullyResonant_sub_glueL (hG : (glueL ιs ηs j C).IsFullyResonant d) (m : Fin 3) :
    (C m).IsFullyResonant d := by
  rintro (⟨q, hq⟩ | ⟨q, hq⟩)
  · exact isResonant_slot_glueL hG (invPat j (m, false)) (m, false)
      (resPattern_invPat j _ (by simp)) q hq
  · by_cases hm : m = 2
    · subst hm
      exact isResonant_of_transport_rev (restrLin C _ (leftLeafEquiv_sign ιs ηs j C) d 2)
        (restrLin_surjective _ d 2) (v := Sum.inr ⟨q, hq⟩) (fun a ↦ rfl)
        (fun a ↦ momentum_glueL_other d _) (hG _)
    · exact isResonant_slot_glueL hG (invPat j (m, true)) (m, true)
        (resPattern_invPat j _ (by simp [hm])) q hq

end SubResonance

/-! ### Existence and uniqueness for the left branching side -/

theorem invPat_sign_colour (ι : ℤˣ) (η η' : Fin 2) (j : Fin 6) (m : Fin 3) (hm : m ≠ 2) :
    childSign ι (invPat j (m, false)) = ι ∧
      childColour η (invPat j (m, false)) = (subColours j η η' m).1 ∧
      childSign ι (invPat j (m, true)) = -ι ∧
      childColour η (invPat j (m, true)) = (subColours j η η' m).2 := by
  fin_cases j <;> fin_cases m
  all_goals first | exact absurd rfl hm | exact ⟨rfl, rfl, rfl, rfl⟩

theorem invPat_sign_colour_two (ι : ℤˣ) (η η' : Fin 2) (j : Fin 6) :
    childSign ι (invPat j (2, false)) = ι ∧
      childColour η (invPat j (2, false)) = (subColours j η η' 2).1 := by
  fin_cases j <;> exact ⟨rfl, rfl⟩

theorem sum_invPat (a : Fin 5 → ℕ) (j : Fin 6) :
    a (invPat j (0, false)) + a (invPat j (0, true)) +
        (a (invPat j (1, false)) + a (invPat j (1, true))) + a (invPat j (2, false)) =
      a 0 + a 1 + a 2 + a 3 + a 4 := by
  fin_cases j <;> simp [invPat, resPermFun, canonIdx] <;> omega

theorem exists_glueL {d : ℕ} (hd : 0 < d) {n : ℕ} {ι : ℤˣ} {η η' : Fin 2} {C : Couple}
    (hC : C ∈ resonantFinset d (n + 1) ι (-ι) η η') (hside : 0 < C.T.numNodes) :
    ∃ x : Fin 6 × (Fin 3 → Couple),
      (∃ m : Fin 3 → ℕ, m 0 + m 1 + m 2 = n ∧ ∀ i, x.2 i ∈ resonantFinset d (m i) ι (-ι)
        (subColours x.1 η η' i).1 (subColours x.1 η η' i).2) ∧ glueL ι η x.1 x.2 = C := by
  obtain ⟨⟨n₁, hn₁, hT, hT'⟩, hres⟩ := mem_resonantFinset.mp hC
  have hn₁pos : 0 < n₁ := (IsTree.numNodes_eq hT) ▸ hside
  obtain ⟨k, rfl⟩ : ∃ k, n₁ = k + 1 := ⟨n₁ - 1, by omega⟩
  obtain ⟨a₀, a₁, a₂, a₃, a₄, c₀, c₁, c₂, c₃, c₄, hTe, h₀, h₁, h₂, h₃, h₄, hsum⟩ :=
    mem_trees_succ.mp hT
  obtain ⟨T, T', σ, hσ⟩ := C
  dsimp only at hTe hT'
  subst hTe
  set a : Fin 5 → ℕ := ![a₀, a₁, a₂, a₃, a₄] with ha
  have hc : ∀ i : Fin 5, (node ι η c₀ c₁ c₂ c₃ c₄).child i ∈
      trees (a i) (childSign ι i) (childColour η i) := by
    intro i
    fin_cases i
    exacts [h₀, h₁, h₂, h₃, h₄]
  have hsgn : ∀ i, ((node ι η c₀ c₁ c₂ c₃ c₄).child i).sign = childSign ι i :=
    fun i ↦ IsTree.sign_eq (hc i)
  obtain ⟨j, hβ⟩ := exists_pattern hd hσ hsgn (hres _)
  have hG := glueL_splitCouples hσ hβ
  have hGres : (glueL ι η j (splitCouples hσ j hβ)).IsFullyResonant d := by
    rw [hG]
    exact hres
  have hpair : ∀ m : Fin 3, m ≠ 2 → splitCouples hσ j hβ m ∈ resonantFinset d
      (a (invPat j (m, false)) + a (invPat j (m, true))) ι (-ι)
      (subColours j η η' m).1 (subColours j η η' m).2 := by
    intro m hm
    obtain ⟨s1, c1, s2, c2⟩ := invPat_sign_colour ι η η' j m hm
    have t1 := hc (invPat j (m, false))
    have t2 := hc (invPat j (m, true))
    rw [s1, c1] at t1
    rw [s2, c2] at t2
    refine mem_resonantFinset.mpr ⟨⟨a (invPat j (m, false)), by omega, ?_, ?_⟩,
      isFullyResonant_sub_glueL hGres m⟩
    · fin_cases m
      · exact t1
      · exact t1
      · exact absurd rfl hm
    · rw [Nat.add_sub_cancel_left]
      fin_cases m
      · exact t2
      · exact t2
      · exact absurd rfl hm
  have hcar : splitCouples hσ j hβ 2 ∈ resonantFinset d
      (a (invPat j (2, false)) + (n + 1 - (k + 1))) ι (-ι)
      (subColours j η η' 2).1 (subColours j η η' 2).2 := by
    obtain ⟨s1, c1⟩ := invPat_sign_colour_two ι η η' j
    have t1 := hc (invPat j (2, false))
    rw [s1, c1] at t1
    refine mem_resonantFinset.mpr ⟨⟨a (invPat j (2, false)), by omega, t1, ?_⟩,
      isFullyResonant_sub_glueL hGres 2⟩
    rw [Nat.add_sub_cancel_left, subColours_two_snd]
    exact hT'
  refine ⟨(j, splitCouples hσ j hβ), ⟨![a (invPat j (0, false)) + a (invPat j (0, true)),
    a (invPat j (1, false)) + a (invPat j (1, true)),
    a (invPat j (2, false)) + (n + 1 - (k + 1))], ?_, fun i ↦ ?_⟩, hG⟩
  · have hs := sum_invPat a j
    have e : a 0 + a 1 + a 2 + a 3 + a 4 = a₀ + a₁ + a₂ + a₃ + a₄ := rfl
    change a (invPat j (0, false)) + a (invPat j (0, true)) +
      (a (invPat j (1, false)) + a (invPat j (1, true))) +
      (a (invPat j (2, false)) + (n + 1 - (k + 1))) = n
    omega
  · fin_cases i
    · exact hpair 0 (by decide)
    · exact hpair 1 (by decide)
    · exact hcar

end ResGlue

open ResGlue

/-- **The splitting for `τ = l`** (second conjunct of `all_types_of_resonant_nodes` at
`τ = false`). -/
theorem all_types_of_resonant_nodes_split_left {d : ℕ} (hd : 0 < d) (n : ℕ) (ι : ℤˣ)
    (η η' : Fin 2) :
    ∀ C ∈ resonantFinset d (n + 1) ι (-ι) η η', C.SideIsNode false →
      ∃! x : Fin 6 × (Fin 3 → Couple),
        (∃ m : Fin 3 → ℕ, m 0 + m 1 + m 2 = n ∧
          ∀ i, x.2 i ∈ resonantFinset d (m i) (rootSign false ι) (-rootSign false ι)
            (subColours x.1 (rootColour false η η') (otherColour false η η') i).1
            (subColours x.1 (rootColour false η η') (otherColour false η η') i).2) ∧
        resGlue false ι η η' x.1 x.2 = C := by
  intro C hC hside
  obtain ⟨x, hx, hxC⟩ := exists_glueL hd hC hside
  refine ⟨x, ⟨hx, hxC⟩, fun y hy ↦ ?_⟩
  have h : glueL ι η y.1 y.2 = glueL ι η x.1 x.2 := hy.2.trans hxC.symm
  have hj := pattern_eq_of_glueL_eq h
  obtain ⟨j₁, C₁⟩ := y
  obtain ⟨j₂, C₂⟩ := x
  dsimp only at hj h
  subst hj
  rw [eq_of_glueL_eq h]

/-! ### The right branching side, by swapping the two trees -/

namespace Couple

theorem coupleLeafSign_swap {T T' : LabelledTree} (x : CoupleLeaf T T') :
    coupleLeafSign (Sum.swap x) = coupleLeafSign x := by
  rcases x with l | l <;> rfl

/-- The couple `(T', T, swap ∘ σ ∘ swap)`. -/
def swap (C : Couple) : Couple where
  T := C.T'
  T' := C.T
  σ := fun x ↦ Sum.swap (C.σ (Sum.swap x))
  isCouplingMap := by
    have hinv : Function.Involutive fun x : CoupleLeaf C.T' C.T ↦ Sum.swap (C.σ (Sum.swap x)) :=
      fun x ↦ by simp only [Sum.swap_swap, C.σ_involutive (Sum.swap x)]
    have hsign : ∀ x : CoupleLeaf C.T' C.T,
        coupleLeafSign (Sum.swap (C.σ (Sum.swap x))) = -coupleLeafSign x := fun x ↦ by
      rw [coupleLeafSign_swap, C.sign_σ, coupleLeafSign_swap]
    refine ⟨hinv, Set.ext fun y ↦ ⟨?_, fun hy ↦ ⟨Sum.swap (C.σ (Sum.swap y)), ?_, hinv y⟩⟩⟩
    · rintro ⟨x, hx, rfl⟩
      simp only [Set.mem_ofPred_eq] at hx ⊢
      rw [hsign, hx]
    · simp only [Set.mem_ofPred_eq] at hy ⊢
      rw [hsign, hy, neg_neg]

theorem swap_swap (C : Couple) : C.swap.swap = C := by
  obtain ⟨T, T', σ, hσ⟩ := C
  simp only [swap, Sum.swap_swap]

variable (C : Couple) (d : ℕ)

/-- Decorations of `C.swap` restricted to `C` (a bijection). -/
def swapLin : (C.swap.PosLeaf → Fin d → ℝ) →ₗ[ℝ] (C.PosLeaf → Fin d → ℝ) :=
  LinearMap.funLeft ℝ (Fin d → ℝ) fun p ↦ ⟨Sum.swap p.1, (coupleLeafSign_swap p.1).trans p.2⟩

theorem leafMomentum_swap (x : CoupleLeaf C.T C.T') :
    C.swap.leafMomentum d (Sum.swap x) = (C.leafMomentum d x).comp (C.swapLin d) := by
  unfold Couple.leafMomentum
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ((coupleLeafSign_swap x).symm.trans h1) h2
  · exact absurd ((coupleLeafSign_swap x).trans h2) h1
  · rw [LinearMap.neg_comp]
    congr 1
    refine LinearMap.ext fun κ ↦ ?_
    change κ _ = κ _
    refine congrArg κ (Subtype.ext ?_)
    change Sum.swap (C.σ (Sum.swap (Sum.swap x))) = Sum.swap (C.σ x)
    rw [Sum.swap_swap]

theorem momentum_swap (v : C.Vtx) :
    C.swap.momentum d (Sum.swap v) = (C.momentum d v).comp (C.swapLin d) := by
  rcases v with p | p
  · change C.swap.momentum d (Sum.inr p) = _
    simp only [Couple.momentum, Couple.leavesBelow, Finset.sum_map,
      Function.Embedding.inl_apply, Function.Embedding.inr_apply, ResGlue.comp_sum_lin]
    exact Finset.sum_congr rfl fun l _ ↦ C.leafMomentum_swap d (Sum.inl l)
  · change C.swap.momentum d (Sum.inl p) = _
    simp only [Couple.momentum, Couple.leavesBelow, Finset.sum_map,
      Function.Embedding.inl_apply, Function.Embedding.inr_apply, ResGlue.comp_sum_lin]
    exact Finset.sum_congr rfl fun l _ ↦ C.leafMomentum_swap d (Sum.inr l)

theorem isFullyResonant_swap {C : Couple} {d : ℕ} (h : C.IsFullyResonant d) :
    C.swap.IsFullyResonant d := by
  intro v'
  rw [← Sum.swap_swap v']
  refine isResonant_of_transport (C.swapLin d) (w := Sum.swap v') (fun a ↦ ?_) (fun a ↦ ?_)
    (h _)
  · rcases v' with v | v <;> rfl
  · have hc : C.swap.child (Sum.swap (Sum.swap v')) a = Sum.swap (C.child (Sum.swap v') a) := by
      rcases v' with v | v <;> rfl
    rw [hc]
    exact momentum_swap C d _

theorem mem_resonantFinset_swap {d n : ℕ} {ι : ℤˣ} {η η' : Fin 2} {C : Couple}
    (hC : C ∈ resonantFinset d (n + 1) ι (-ι) η η') :
    C.swap ∈ resonantFinset d (n + 1) (-ι) (-(-ι)) η' η := by
  obtain ⟨⟨n₁, hn₁, hT, hT'⟩, hres⟩ := mem_resonantFinset.mp hC
  refine mem_resonantFinset.mpr ⟨⟨n + 1 - n₁, by omega, hT', ?_⟩, isFullyResonant_swap hres⟩
  rw [neg_neg, show n + 1 - (n + 1 - n₁) = n₁ by omega]
  exact hT

end Couple

theorem resGlue_true_eq (ι : ℤˣ) (η η' : Fin 2) (j : Fin 6) (C : Fin 3 → Couple) :
    resGlue true ι η η' j C = (resGlue false (-ι) η' η j C).swap := rfl

/-- **The splitting for `τ = r`**, from the left case applied to the swapped couple. -/
theorem all_types_of_resonant_nodes_split_right {d : ℕ} (hd : 0 < d) (n : ℕ) (ι : ℤˣ)
    (η η' : Fin 2) :
    ∀ C ∈ resonantFinset d (n + 1) ι (-ι) η η', C.SideIsNode true →
      ∃! x : Fin 6 × (Fin 3 → Couple),
        (∃ m : Fin 3 → ℕ, m 0 + m 1 + m 2 = n ∧
          ∀ i, x.2 i ∈ resonantFinset d (m i) (rootSign true ι) (-rootSign true ι)
            (subColours x.1 (rootColour true η η') (otherColour true η η') i).1
            (subColours x.1 (rootColour true η η') (otherColour true η η') i).2) ∧
        resGlue true ι η η' x.1 x.2 = C := by
  intro C hC hside
  have h := all_types_of_resonant_nodes_split_left hd n (-ι) η' η C.swap
    (Couple.mem_resonantFinset_swap hC) hside
  refine (existsUnique_congr fun x ↦ and_congr Iff.rfl ?_).mpr h
  rw [resGlue_true_eq]
  constructor
  · intro hx
    rw [← hx, Couple.swap_swap]
  · intro hx
    rw [hx, Couple.swap_swap]

/-- **Lemma 5.2 in bijection form**: gluing (`all_types_of_resonant_nodes_glue`) and the unique
splitting (`all_types_of_resonant_nodes_split_left`, `all_types_of_resonant_nodes_split_right`)
of the fully resonant couples branching at `τ`, with the subcouple types of the table eq. (5.1). -/
theorem all_types_of_resonant_nodes {d : ℕ} (hd : 0 < d) (n : ℕ) (ι : ℤˣ) (η η' : Fin 2)
    (τ : Bool) :
    (∀ (j : Fin 6) (C : Fin 3 → Couple) (m : Fin 3 → ℕ), m 0 + m 1 + m 2 = n →
      (∀ i, C i ∈ resonantFinset d (m i) (rootSign τ ι) (-rootSign τ ι)
        (subColours j (rootColour τ η η') (otherColour τ η η') i).1
        (subColours j (rootColour τ η η') (otherColour τ η η') i).2) →
      resGlue τ ι η η' j C ∈ resonantFinset d (n + 1) ι (-ι) η η' ∧
        (resGlue τ ι η η' j C).SideIsNode τ) ∧
    (∀ C ∈ resonantFinset d (n + 1) ι (-ι) η η', C.SideIsNode τ →
      ∃! x : Fin 6 × (Fin 3 → Couple),
        (∃ m : Fin 3 → ℕ, m 0 + m 1 + m 2 = n ∧
          ∀ i, x.2 i ∈ resonantFinset d (m i) (rootSign τ ι) (-rootSign τ ι)
            (subColours x.1 (rootColour τ η η') (otherColour τ η η') i).1
            (subColours x.1 (rootColour τ η η') (otherColour τ η η') i).2) ∧
        resGlue τ ι η η' x.1 x.2 = C) := by
  refine ⟨all_types_of_resonant_nodes_glue n ι η η' τ, ?_⟩
  cases τ with
  | false => exact all_types_of_resonant_nodes_split_left hd n ι η η'
  | true => exact all_types_of_resonant_nodes_split_right hd n ι η η'

end WaveTurbulence
