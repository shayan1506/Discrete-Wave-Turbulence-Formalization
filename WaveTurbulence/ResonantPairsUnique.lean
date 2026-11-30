/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.ResonantSplit

/-!
# The cancelling pairs of a resonant node are unique

Lemma 5.2 states that, for `C = (A, A', σ) ∈ Res_n(ι, η, η')` and a branching root `𝔫_*`, the two
pairs of children of `𝔫_*` satisfying eq. (3.11) are uniquely determined by `σ`.

A cancelling pair is a pair of children `(𝔫_a, 𝔫_b)` with `ι_{𝔫_a} + ι_{𝔫_b} = 0` and
`K_C(𝔫_a) + K_C(𝔫_b) = 0` (Definition 3.6 and Remark 3.7); a resonant labelling `π`
(`Couple.IsResonantLabelling`) exhibits the two pairs `{π 0, π 1}`, `{π 2, π 3}`.

`Couple.cancellingPairs_unique`: two resonant labellings at the same node of the same couple
(trees and `σ`) have the same two unordered pairs and the same unpaired child.

The proof: the leaves below a cancelling pair form a `σ`-closed set
(`Couple.invariant_of_momentum_add_eq_zero`). Two cancelling pairs sharing exactly one child would
make the leaf set of that child `σ`-closed, hence of even cardinality; but a child subtree has
`4m + 1` leaves. So the cancelling pairs form a partial matching of the five children, which is
then the one given by any resonant labelling.

The uniqueness holds at every node of every couple, not only at a branching root of a fully
resonant couple. `d > 0` is needed: for `d = 0` all momentum maps vanish and the opposite-sign
pairing is not unique.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree Finset

namespace LabelledTree

/-- The leaves of `T` below the vertex at position `p` are the leaves of the subtree at `p`. -/
theorem card_filter_prefix_leafSet :
    ∀ (p : List (Fin 5)) (T : LabelledTree), p ∈ T.vtxSet →
      (T.leafSet.filter fun l ↦ p <+: l).card = (T.subtreeAt p).leafSet.card
  | [], T, _ => by
    rw [filter_true_of_mem fun l _ ↦ List.nil_prefix, subtreeAt_nil]
  | i :: p, T, hp => by
    obtain ⟨⟨ι, η, T₀, T₁, T₂, T₃, T₄, rfl⟩, hp'⟩ := isNode_of_cons_mem_vtxSet hp
    have hmap : ((node ι η T₀ T₁ T₂ T₃ T₄).leafSet.filter fun l ↦ i :: p <+: l) =
        (((node ι η T₀ T₁ T₂ T₃ T₄).child i).leafSet.filter fun l ↦ p <+: l).map
          ⟨List.cons i, List.cons_injective⟩ := by
      ext l
      rcases l with _ | ⟨j, l⟩
      · simp
      · simp only [mem_filter, mem_map, Function.Embedding.coeFn_mk, List.cons.injEq,
          List.cons_prefix_cons, mem_leafSet_cons]
        constructor
        · rintro ⟨⟨-, hl⟩, rfl, hpl⟩
          exact ⟨l, ⟨hl, hpl⟩, rfl, rfl⟩
        · rintro ⟨l', ⟨hl', hpl'⟩, rfl, rfl⟩
          exact ⟨⟨⟨ι, η, T₀, T₁, T₂, T₃, T₄, rfl⟩, hl'⟩, rfl, hpl'⟩
    rw [hmap, card_map, card_filter_prefix_leafSet p _ hp', subtreeAt_cons]

end LabelledTree

namespace Couple

variable (C : Couple) {d : ℕ}

/-- Every vertex of a couple has an odd number of leaves below it. -/
theorem odd_card_leavesBelow (x : C.Vtx) : Odd (C.leavesBelow x).card := by
  rcases x with ⟨p, hp⟩ | ⟨p, hp⟩
  · rw [leavesBelow, card_map]
    have h : (univ.filter fun l : ↥C.T.leafSet ↦ p <+: l.1).card =
        (C.T.leafSet.filter fun l ↦ p <+: l).card := by
      refine card_bij (fun l _ ↦ l.1) (fun l hl ↦ ?_) (fun a _ b _ h ↦ Subtype.ext h)
        (fun y hy ↦ ?_)
      · exact mem_filter.mpr ⟨l.2, (mem_filter.mp hl).2⟩
      · exact ⟨⟨y, (mem_filter.mp hy).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩, rfl⟩
    rw [h, card_filter_prefix_leafSet p _ hp]
    exact odd_card_leafSet _
  · rw [leavesBelow, card_map]
    have h : (univ.filter fun l : ↥C.T'.leafSet ↦ p <+: l.1).card =
        (C.T'.leafSet.filter fun l ↦ p <+: l).card := by
      refine card_bij (fun l _ ↦ l.1) (fun l hl ↦ ?_) (fun a _ b _ h ↦ Subtype.ext h)
        (fun y hy ↦ ?_)
      · exact mem_filter.mpr ⟨l.2, (mem_filter.mp hl).2⟩
      · exact ⟨⟨y, (mem_filter.mp hy).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩, rfl⟩
    rw [h, card_filter_prefix_leafSet p _ hp]
    exact odd_card_leafSet _

/-- A child cancels with at most one other child: if `K_C(𝔫_a) + K_C(𝔫_b) = 0` and
`K_C(𝔫_a) + K_C(𝔫_c) = 0` with `a ≠ b`, `a ≠ c`, then `b = c`. -/
theorem eq_of_momentum_child_add_eq_zero (hd : 0 < d) (v : C.Node) {a b c : Fin 5}
    (hab : a ≠ b) (hac : a ≠ c)
    (h₁ : C.momentum d (C.child v a) + C.momentum d (C.child v b) = 0)
    (h₂ : C.momentum d (C.child v a) + C.momentum d (C.child v c) = 0) : b = c := by
  by_contra hbc
  have hcl : ∀ x ∈ C.leavesBelow (C.child v a), C.σ x ∈ C.leavesBelow (C.child v a) := by
    intro x hx
    have e₁ := (C.invariant_of_momentum_add_eq_zero hd (C.disjoint_leavesBelow_child v hab) h₁
      x).mp (mem_union_left _ hx)
    have e₂ := (C.invariant_of_momentum_add_eq_zero hd (C.disjoint_leavesBelow_child v hac) h₂
      x).mp (mem_union_left _ hx)
    rcases mem_union.mp e₁ with h | h
    · exact h
    rcases mem_union.mp e₂ with h' | h'
    · exact h'
    exact absurd h' (disjoint_left.mp (C.disjoint_leavesBelow_child v hbc) h)
  exact (Nat.not_even_iff_odd.mpr (C.odd_card_leavesBelow _)) (C.even_card_of_closed _ hcl)

end Couple

/-- A partial matching of `Fin 5` containing the pairs `{π 0, π 1}` and `{π 2, π 3}`: every
matched pair is one of these two. -/
theorem sym2_eq_of_matching {P : Fin 5 → Fin 5 → Prop} (hsymm : ∀ a b, P a b → P b a)
    (huniq : ∀ a b c, a ≠ b → a ≠ c → P a b → P a c → b = c) {π : Equiv.Perm (Fin 5)}
    (h₁ : P (π 0) (π 1)) (h₂ : P (π 2) (π 3)) {a b : Fin 5} (hab : a ≠ b) (hP : P a b) :
    s(a, b) = s(π 0, π 1) ∨ s(a, b) = s(π 2, π 3) := by
  obtain ⟨i, rfl⟩ := π.surjective a
  obtain ⟨j, rfl⟩ := π.surjective b
  have key : ∀ i j k : Fin 5, i ≠ j → i ≠ k → P (π i) (π j) → P (π i) (π k) → j = k :=
    fun i j k hij hik h h' ↦
      π.injective (huniq _ _ _ (π.injective.ne hij) (π.injective.ne hik) h h')
  have h₁' := hsymm _ _ h₁
  have h₂' := hsymm _ _ h₂
  have hP' := hsymm _ _ hP
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hab
    | exact Or.inl rfl
    | exact Or.inr rfl
    | exact Or.inl Sym2.eq_swap
    | exact Or.inr Sym2.eq_swap
    | exact absurd (key _ _ _ (by decide) (by decide) hP h₁) (by decide)
    | exact absurd (key _ _ _ (by decide) (by decide) hP h₁') (by decide)
    | exact absurd (key _ _ _ (by decide) (by decide) hP h₂) (by decide)
    | exact absurd (key _ _ _ (by decide) (by decide) hP h₂') (by decide)
    | exact absurd (key _ _ _ (by decide) (by decide) hP' h₁) (by decide)
    | exact absurd (key _ _ _ (by decide) (by decide) hP' h₁') (by decide)
    | exact absurd (key _ _ _ (by decide) (by decide) hP' h₂) (by decide)
    | exact absurd (key _ _ _ (by decide) (by decide) hP' h₂') (by decide)

/-- Two labellings of a partial matching of `Fin 5` by two pairs give the same pairs and the
same unmatched element. -/
theorem pairs_eq_of_matching {P : Fin 5 → Fin 5 → Prop} (hsymm : ∀ a b, P a b → P b a)
    (huniq : ∀ a b c, a ≠ b → a ≠ c → P a b → P a c → b = c) {π π' : Equiv.Perm (Fin 5)}
    (h₁ : P (π 0) (π 1)) (h₂ : P (π 2) (π 3)) (h₁' : P (π' 0) (π' 1)) (h₂' : P (π' 2) (π' 3)) :
    ({s(π 0, π 1), s(π 2, π 3)} : Finset (Sym2 (Fin 5))) = {s(π' 0, π' 1), s(π' 2, π' 3)} ∧
      π 4 = π' 4 := by
  have m₁ := sym2_eq_of_matching hsymm huniq h₁ h₂ (π'.injective.ne (by decide)) h₁'
  have m₂ := sym2_eq_of_matching hsymm huniq h₁ h₂ (π'.injective.ne (by decide)) h₂'
  have hne : ∀ σ : Equiv.Perm (Fin 5), s(σ 0, σ 1) ≠ s(σ 2, σ 3) := by
    intro σ h
    rcases Sym2.eq_iff.mp h with ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd (σ.injective h) (by decide)
    · exact absurd (σ.injective h) (by decide)
  -- the two pairs of `π'` are those of `π`, in some order
  have hpairs : (s(π' 0, π' 1) = s(π 0, π 1) ∧ s(π' 2, π' 3) = s(π 2, π 3)) ∨
      (s(π' 0, π' 1) = s(π 2, π 3) ∧ s(π' 2, π' 3) = s(π 0, π 1)) := by
    rcases m₁ with e₁ | e₁ <;> rcases m₂ with e₂ | e₂
    · exact absurd (e₁.trans e₂.symm) (hne π')
    · exact Or.inl ⟨e₁, e₂⟩
    · exact Or.inr ⟨e₁, e₂⟩
    · exact absurd (e₁.trans e₂.symm) (hne π')
  refine ⟨?_, ?_⟩
  · rcases hpairs with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · rw [e₁, e₂]
    · rw [e₁, e₂, pair_comm]
  · -- `π 4` lies in neither pair of `π`, hence in neither pair of `π'`
    have hout : ∀ z, z ∈ s(π' 0, π' 1) ∨ z ∈ s(π' 2, π' 3) →
        z ∈ s(π 0, π 1) ∨ z ∈ s(π 2, π 3) := by
      intro z hz
      rcases hpairs with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · rwa [e₁, e₂] at hz
      · rw [e₁, e₂] at hz
        exact hz.symm
    obtain ⟨j, hj⟩ := π'.surjective (π 4)
    have h4 : ¬(π 4 ∈ s(π 0, π 1) ∨ π 4 ∈ s(π 2, π 3)) := by
      simp only [Sym2.mem_iff, π.injective.eq_iff]
      decide
    rw [← hj]
    fin_cases j
    · exact absurd (hout _ (Or.inl (Sym2.mem_mk_left _ _))) (hj ▸ h4)
    · exact absurd (hout _ (Or.inl (Sym2.mem_mk_right _ _))) (hj ▸ h4)
    · exact absurd (hout _ (Or.inr (Sym2.mem_mk_left _ _))) (hj ▸ h4)
    · exact absurd (hout _ (Or.inr (Sym2.mem_mk_right _ _))) (hj ▸ h4)
    · rfl

namespace Couple

variable {C : Couple} {d : ℕ}

/-- **The cancelling pairs are unique** (Lemma 5.2). Two resonant labellings `π, π'` at the same
node `v` of the same couple `C` have the same two unordered cancelling pairs of children,
`{π 0, π 1}` and `{π 2, π 3}`, and the same unpaired child `π 4`. This is stated at every node of
every couple, which is stronger than the statement at a branching root. -/
theorem cancellingPairs_unique (hd : 0 < d) (v : C.Node) {π π' : Equiv.Perm (Fin 5)}
    (hπ : C.IsResonantLabelling d v π) (hπ' : C.IsResonantLabelling d v π') :
    ({s(π 0, π 1), s(π 2, π 3)} : Finset (Sym2 (Fin 5))) = {s(π' 0, π' 1), s(π' 2, π' 3)} ∧
      π 4 = π' 4 := by
  refine pairs_eq_of_matching (P := fun a b ↦
      C.momentum d (C.child v a) + C.momentum d (C.child v b) = 0)
    (fun a b h ↦ by rw [add_comm]; exact h) (fun a b c hab hac h₁ h₂ ↦
      C.eq_of_momentum_child_add_eq_zero hd v hab hac h₁ h₂)
    hπ.1.2 hπ.2.2 hπ'.1.2 hπ'.2.2

end Couple

end WaveTurbulence
