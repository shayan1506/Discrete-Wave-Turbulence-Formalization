/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.PairingRank

/-!
# Counting Wick pairings by mismatch rank

This file proves the pairing count of Lemma 3.14 (pairing count by rank) of the paper with a
slightly weaker constant, following its proof. The paper's constant is obtained in
`CutRankExactCount.lean`.

For fixed trees and a valid pair pattern with `s` selected pairs, the number of coupling maps
of mismatch rank `r` is at most `((s+1)² + 1)^r ((2n+1) - (s+1-r) + 1)!` (`card_patRank_eq_le`).

* The classes of the atom relation are encoded by the representative function `repFun σ` on the
  `s + 1` atoms; it has at most `r` non-fixed points (`patRank_add_card_fixed`). Such functions
  are encoded injectively by `r` optional pairs, giving `((s+1)²+1)^r` possibilities
  (`card_few_nonfixed_le`). The paper encodes the equivalence relations by `r` identifications
  and gets `(s+1)^{2r}` (eq. (3.29)); the difference is a factor `≤ 2^r`.
* For a fixed representative function with `c` fixed points, the coupling maps match positive
  and negative leaves within classes. Every class contains a positive leaf, so there are at most
  `(2n+1 - c + 1)!` of them (`card_repFun_eq_le`, from `natCard_classEquiv_le_factorial`); this
  is eq. (3.30).
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree Finset

/-- Functions `X → X` with at most `r` non-fixed points number at most `(|X|² + 1)^r`. -/
theorem card_few_nonfixed_le {X : Type*} [Fintype X] [DecidableEq X] (r : ℕ) :
    (univ.filter fun f : X → X ↦ (univ.filter fun x ↦ f x ≠ x).card ≤ r).card ≤
      (Fintype.card X ^ 2 + 1) ^ r := by
  classical
  set F := univ.filter fun f : X → X ↦ (univ.filter fun x ↦ f x ≠ x).card ≤ r
  let D : (X → X) → Finset X := fun f ↦ univ.filter fun x ↦ f x ≠ x
  let enc : (X → X) → Fin r → Option (X × X) := fun f i ↦
    if h : i.val < (D f).card then
      some (((D f).equivFin.symm ⟨i.val, h⟩).1, f ((D f).equivFin.symm ⟨i.val, h⟩).1)
    else none
  -- the encoded pairs are exactly the graph of `f` off its fixed points
  have hmem : ∀ f ∈ F, ∀ x y, (∃ i, enc f i = some (x, y)) ↔ (f x ≠ x ∧ f x = y) := by
    intro f hf x y
    have hr : (D f).card ≤ r := (mem_filter.mp hf).2
    constructor
    · rintro ⟨i, hi⟩
      simp only [enc] at hi
      split_ifs at hi with h
      simp only [Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨h1, h2⟩ := hi
      have hx := ((D f).equivFin.symm ⟨i.val, h⟩).2
      rw [h1] at hx
      exact ⟨(mem_filter.mp hx).2, by rw [← h2, h1]⟩
    · rintro ⟨hfx, rfl⟩
      have hx : x ∈ D f := mem_filter.mpr ⟨mem_univ _, hfx⟩
      set j := (D f).equivFin ⟨x, hx⟩
      refine ⟨⟨j.val, lt_of_lt_of_le j.2 hr⟩, ?_⟩
      simp only [enc, j.2, dite_true, Fin.eta, Equiv.symm_apply_apply, j]
  have hinj : Set.InjOn enc F := by
    intro f hf f' hf' h
    funext x
    by_cases hfx : f x = x <;> by_cases hfx' : f' x = x
    · rw [hfx, hfx']
    · have := (hmem f' hf' x (f' x)).mpr ⟨hfx', rfl⟩
      rw [← h] at this
      exact absurd ((hmem f hf x (f' x)).mp this).1 (by rw [hfx]; exact not_not.mpr rfl)
    · have := (hmem f hf x (f x)).mpr ⟨hfx, rfl⟩
      rw [h] at this
      exact absurd ((hmem f' hf' x (f x)).mp this).1 (by rw [hfx']; exact not_not.mpr rfl)
    · have := (hmem f hf x (f x)).mpr ⟨hfx, rfl⟩
      rw [h] at this
      exact ((hmem f' hf' x (f x)).mp this).2.symm
  calc F.card ≤ (univ : Finset (Fin r → Option (X × X))).card :=
        card_le_card_of_injOn enc (fun _ _ ↦ mem_univ _) hinj
    _ = (Fintype.card X ^ 2 + 1) ^ r := by
        rw [card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
          sq]

namespace Couple

variable {C : Couple} {sel : Finset (C.Node × Fin 5)} {par : C.Node → Fin 5 → Fin 5}

open Classical in
/-- Coupling maps with a prescribed representative function `f` number at most
`(2n+1 - c + 1)!`, where `c` is the number of fixed points of `f`. -/
theorem card_repFun_eq_le (hv : C.ValidPat sel par) (f : Option sel → Option sel) :
    Nat.card {σ : C.CouplingMaps // repFun C sel par σ = f} ≤
      (2 * Fintype.card C.Node + 1 - (univ.filter fun x ↦ f x = x).card + 1).factorial := by
  by_cases hne : Nonempty {σ : C.CouplingMaps // repFun C sel par σ = f}
  · obtain ⟨σ₀, hσ₀⟩ := hne
    set c : C.PosLeaf → Option sel := fun p ↦ f (C.atomS sel par p.1)
    set c' : C.NegLeaf → Option sel := fun q ↦ f (C.atomS sel par q.1)
    have hrange : (univ.filter fun x ↦ f x = x).card ≤ Nat.card (Set.range c) := by
      have hsub : ((univ.filter fun x ↦ f x = x) : Set (Option sel)) ⊆ Set.range c := by
        intro y hy
        have hfy : f y = y := (mem_filter.mp hy).2
        obtain ⟨l, hl⟩ := exists_atomS_eq hv y
        rcases C.sign_eq_one_or_neg_one l with hpos | hneg
        · exact ⟨⟨l, hpos⟩, by simp [c, hl, hfy]⟩
        · have hpos : coupleLeafSign (σ₀.1 l) = 1 := (C.withσ σ₀).sign_σ_of_neg hneg
          refine ⟨⟨σ₀.1 l, hpos⟩, ?_⟩
          have := repFun_atomS_σ (sel := sel) (par := par) σ₀ ⟨σ₀.1 l, hpos⟩
          simp only [σ₀.2.1 l] at this
          simp only [c]
          rw [← hσ₀, ← this, hσ₀, hl, hfy]
      calc (univ.filter fun x ↦ f x = x).card
          = Nat.card ((univ.filter fun x ↦ f x = x) : Set (Option sel)) := by
            rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
        _ ≤ Nat.card (Set.range c) := Nat.card_mono (Set.toFinite _) hsub
    let F : {σ : C.CouplingMaps // repFun C sel par σ = f} →
        {e : C.PosLeaf ≃ C.NegLeaf // ∀ p, c' (e p) = c p} :=
      fun σ ↦ ⟨C.toEquivPN σ.1, fun p ↦ by
        simp only [c, c', ← σ.2]
        exact repFun_atomS_σ σ.1 p⟩
    have hF : Function.Injective F := fun σ σ' h ↦
      Subtype.ext (C.toEquivPN_injective (congrArg Subtype.val h))
    calc Nat.card {σ : C.CouplingMaps // repFun C sel par σ = f}
        ≤ Nat.card {e : C.PosLeaf ≃ C.NegLeaf // ∀ p, c' (e p) = c p} :=
          Nat.card_le_card_of_injective F hF
      _ ≤ (Nat.card C.PosLeaf - (univ.filter fun x ↦ f x = x).card + 1).factorial :=
          natCard_classEquiv_le_factorial c c' hrange
      _ = _ := by rw [Nat.card_eq_fintype_card, card_posLeaf]
  · rw [not_nonempty_iff] at hne
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

open Classical in
/-- **Pairing count by mismatch rank**: for a valid pattern with `s` selected pairs, at most
`((s+1)² + 1)^r ((2n+1) - (s+1-r) + 1)!` coupling maps have mismatch rank `r`. -/
theorem card_patRank_eq_le (hv : C.ValidPat sel par) (r : ℕ) :
    Nat.card {σ : C.CouplingMaps // patRank C sel par σ = r} ≤
      ((sel.card + 1) ^ 2 + 1) ^ r *
        (2 * Fintype.card C.Node + 1 - (sel.card + 1 - r) + 1).factorial := by
  set F := univ.filter fun f : Option sel → Option sel ↦
    (univ.filter fun x ↦ f x ≠ x).card ≤ r
  have hfix : ∀ σ : C.CouplingMaps, patRank C sel par σ = r →
      repFun C sel par σ ∈ F ∧ sel.card + 1 - r ≤
        (univ.filter fun x ↦ repFun C sel par σ x = x).card := by
    intro σ hσ
    have h := patRank_add_card_fixed hv σ
    have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Option sel)))
      (fun x ↦ repFun C sel par σ x = x)
    rw [card_univ, Fintype.card_option, Fintype.card_coe] at hsplit
    refine ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, by omega⟩
    simp only [ne_eq]
    omega
  let G : {σ : C.CouplingMaps // patRank C sel par σ = r} →
      Σ f : F, {σ : C.CouplingMaps // repFun C sel par σ = f.1} :=
    fun σ ↦ ⟨⟨repFun C sel par σ.1, (hfix σ.1 σ.2).1⟩, ⟨σ.1, rfl⟩⟩
  have hG : Function.Injective G := by
    intro σ σ' h
    exact Subtype.ext (congrArg (fun z ↦ z.2.1) h)
  calc Nat.card {σ : C.CouplingMaps // patRank C sel par σ = r}
      ≤ Nat.card (Σ f : F, {σ : C.CouplingMaps // repFun C sel par σ = f.1}) :=
        Nat.card_le_card_of_injective G hG
    _ = ∑ f : F, Nat.card {σ : C.CouplingMaps // repFun C sel par σ = f.1} := Nat.card_sigma
    _ ≤ ∑ f : F, (2 * Fintype.card C.Node + 1 - (sel.card + 1 - r) + 1).factorial := by
        refine sum_le_sum fun f _ ↦ ?_
        have hfF := (mem_filter.mp f.2).2
        have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Option sel)))
          (fun x ↦ f.1 x = x)
        rw [card_univ, Fintype.card_option, Fintype.card_coe] at hsplit
        refine (card_repFun_eq_le hv f.1).trans (Nat.factorial_le ?_)
        simp only [ne_eq] at hfF
        omega
    _ = F.card * (2 * Fintype.card C.Node + 1 - (sel.card + 1 - r) + 1).factorial := by
        rw [sum_const, card_univ, Fintype.card_coe, smul_eq_mul]
    _ ≤ ((sel.card + 1) ^ 2 + 1) ^ r *
          (2 * Fintype.card C.Node + 1 - (sel.card + 1 - r) + 1).factorial := by
        refine Nat.mul_le_mul_right _ ?_
        have := card_few_nonfixed_le (X := Option sel) r
        rwa [Fintype.card_option, Fintype.card_coe] at this

end Couple

end WaveTurbulence
