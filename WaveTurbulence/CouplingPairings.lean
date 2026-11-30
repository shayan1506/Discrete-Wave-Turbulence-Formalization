/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.Pairings
public import Mathlib.Algebra.Ring.Int.Units

/-!
# Pairings of opposite-sign elements and coupling maps

Let `J` be a finite set of signed elements, `sgn : J → {±}`. A *signed coupling* is an involution
`σ` of `J` with `σ({sgn = +}) = {sgn = -}`; on the leaves of two trees these are the maps that
Definition 2.9 of the paper calls pairings. Each signed coupling `σ` gives the pairing (perfect
matching) `{ {𝔩, σ(𝔩)} | sgn 𝔩 = + }` (`pairingOf`), and every perfect matching whose pairs all
have opposite signs arises from exactly one `σ`.

Consequently, for pair weights `w` that vanish on equal-sign pairs,
`∑_{𝒫 pairing} ∏_{{a,b} ∈ 𝒫} w(a,b) = ∑_{σ signed coupling} ∏_{sgn 𝔩 = +} w(𝔩, σ 𝔩)`
(`sum_pairings_eq_sum_signedCouplings`). This is the step "only pairings of opposite-sign leaves
contribute" in the proof of Proposition 2.12.
-/

@[expose] public section

namespace WaveTurbulence

open Finset

variable {J : Type*} (sgn : J → ℤˣ)

/-- A signed coupling: an involution `σ` with `σ({sgn = 1}) = {sgn = -1}`. -/
def IsSignedCoupling (σ : J → J) : Prop :=
  Function.Involutive σ ∧ σ '' {l | sgn l = 1} = {l | sgn l = -1}

namespace IsSignedCoupling

variable {sgn} {σ : J → J} (hσ : IsSignedCoupling sgn σ)
include hσ

theorem sign_of_pos {l : J} (hl : sgn l = 1) : sgn (σ l) = -1 := by
  have : σ l ∈ σ '' {l | sgn l = 1} := ⟨l, hl, rfl⟩
  rw [hσ.2] at this
  exact this

theorem sign_of_neg {l : J} (hl : sgn l = -1) : sgn (σ l) = 1 := by
  have hmem : l ∈ σ '' {l | sgn l = 1} := by
    rw [hσ.2]
    exact hl
  obtain ⟨m, hm, rfl⟩ := hmem
  rw [hσ.1 m]
  exact hm

theorem sign_apply (l : J) : sgn (σ l) = -sgn l := by
  rcases Int.units_eq_one_or (sgn l) with h | h
  · rw [hσ.sign_of_pos h, h]
  · rw [hσ.sign_of_neg h, h, neg_neg]

theorem apply_ne (l : J) : σ l ≠ l := by
  intro h
  have := hσ.sign_apply l
  rw [h] at this
  rcases Int.units_eq_one_or (sgn l) with h1 | h1 <;> rw [h1] at this <;>
    exact absurd this (by decide)

end IsSignedCoupling

variable [Fintype J]

/-- The pairing `{ {𝔩, σ(𝔩)} | sgn 𝔩 = 1 }` of a signed coupling. -/
def pairingOf [DecidableEq J] (σ : J → J) : Finset (Sym2 J) :=
  (univ.filter fun l ↦ sgn l = 1).image fun l ↦ s(l, σ l)

open Classical in
/-- The finite set of signed couplings. -/
noncomputable def signedCouplings : Finset (J → J) :=
  univ.filter (IsSignedCoupling sgn)

variable {sgn}

theorem mem_signedCouplings {σ : J → J} : σ ∈ signedCouplings sgn ↔ IsSignedCoupling sgn σ := by
  classical
  simp [signedCouplings]

variable [DecidableEq J]

theorem mem_pairingOf {σ : J → J} {e : Sym2 J} :
    e ∈ pairingOf sgn σ ↔ ∃ l, sgn l = 1 ∧ s(l, σ l) = e := by
  simp [pairingOf]

namespace IsSignedCoupling

variable {σ : J → J} (hσ : IsSignedCoupling sgn σ)
include hσ

omit [Fintype J] [DecidableEq J] in
theorem eq_of_mem_mk_of_pos {l x : J} (hl : sgn l = 1) (hx : sgn x = 1) (hxe : x ∈ s(l, σ l)) :
    x = l := by
  rcases Sym2.mem_iff.mp hxe with h | h
  · exact h
  · rw [h, hσ.sign_of_pos hl] at hx
    exact absurd hx (by decide)

theorem isPairing_pairingOf : IsPairing univ (pairingOf sgn σ) := by
  refine ⟨fun e he ↦ ?_, fun x _ ↦ ?_⟩
  · obtain ⟨l, -, rfl⟩ := mem_pairingOf.mp he
    exact ⟨by rw [Sym2.mk_isDiag_iff]; exact (hσ.apply_ne l).symm, fun x _ ↦ mem_univ x⟩
  rcases Int.units_eq_one_or (sgn x) with hx | hx
  · refine ⟨s(x, σ x), ⟨mem_pairingOf.mpr ⟨x, hx, rfl⟩, Sym2.mem_mk_left _ _⟩, ?_⟩
    rintro e ⟨he, hxe⟩
    obtain ⟨l, hl, rfl⟩ := mem_pairingOf.mp he
    rw [hσ.eq_of_mem_mk_of_pos hl hx hxe]
  · refine ⟨s(σ x, x), ⟨mem_pairingOf.mpr ⟨σ x, hσ.sign_of_neg hx, by rw [hσ.1 x]⟩,
      Sym2.mem_mk_right _ _⟩, ?_⟩
    rintro e ⟨he, hxe⟩
    obtain ⟨l, hl, rfl⟩ := mem_pairingOf.mp he
    rcases Sym2.mem_iff.mp hxe with h | h
    · rw [h, hl] at hx
      exact absurd hx (by decide)
    · rw [h, hσ.1 l]

theorem eq_of_pairingOf_eq {σ' : J → J} (hσ' : IsSignedCoupling sgn σ')
    (h : pairingOf sgn σ = pairingOf sgn σ') : σ = σ' := by
  have hpos : ∀ x, sgn x = 1 → σ x = σ' x := by
    intro x hx
    have hmem : s(x, σ x) ∈ pairingOf sgn σ' := h ▸ mem_pairingOf.mpr ⟨x, hx, rfl⟩
    obtain ⟨l, hl, hle⟩ := mem_pairingOf.mp hmem
    rcases Sym2.eq_iff.mp hle with ⟨rfl, h2⟩ | ⟨h1, -⟩
    · exact h2.symm
    · rw [h1, hσ.sign_of_pos hx] at hl
      exact absurd hl (by decide)
  funext x
  rcases Int.units_eq_one_or (sgn x) with hx | hx
  · exact hpos x hx
  · have hl := hσ.sign_of_neg hx
    have h1 : σ' (σ x) = x := by rw [← hpos _ hl, hσ.1 x]
    have h2 := congrArg σ' h1
    rwa [hσ'.1 (σ x)] at h2

theorem prod_pairingOf {R : Type*} [CommMonoid R] (w : J → J → R) (hw : ∀ a b, w a b = w b a) :
    ∏ e ∈ pairingOf sgn σ, Sym2.lift ⟨w, hw⟩ e = ∏ l ∈ univ.filter (sgn · = 1), w l (σ l) := by
  rw [pairingOf, prod_image]
  · rfl
  · intro l hl l' hl' hll'
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hl hl'
    have h' : s(l, σ l) = s(l', σ l') := hll'
    exact hσ.eq_of_mem_mk_of_pos hl' hl (h' ▸ Sym2.mem_mk_left l (σ l))

end IsSignedCoupling

/-- Every pairing all of whose pairs have opposite signs comes from a signed coupling. -/
theorem exists_isSignedCoupling_pairingOf_eq {pa : Finset (Sym2 J)} (hpa : IsPairing univ pa)
    (hopp : ∀ a b, s(a, b) ∈ pa → sgn b = -sgn a) :
    ∃ σ, IsSignedCoupling sgn σ ∧ pairingOf sgn σ = pa := by
  set σ : J → J := fun x ↦ partner hpa (mem_univ x) with hσdef
  have hmem : ∀ x, s(x, σ x) ∈ pa := fun x ↦ by
    rw [hσdef, ← pairOf_eq hpa (mem_univ x)]
    exact (pairOf_spec hpa (mem_univ x)).1
  have hpair : ∀ x, pairOf hpa (mem_univ x) = s(x, σ x) := fun x ↦ pairOf_eq hpa (mem_univ x)
  have hinv : Function.Involutive σ := by
    intro x
    have h1 : s(x, σ x) = pairOf hpa (mem_univ (σ x)) :=
      eq_pairOf hpa (mem_univ (σ x)) (hmem x) (Sym2.mem_mk_right x (σ x))
    rw [hpair] at h1
    rcases Sym2.eq_iff.mp h1 with ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd h.symm (partner_ne hpa (mem_univ x))
    · exact h.symm
  have hsign : ∀ x, sgn (σ x) = -sgn x := fun x ↦ hopp x (σ x) (hmem x)
  have hσ : IsSignedCoupling sgn σ := by
    refine ⟨hinv, Set.ext fun y ↦ ⟨?_, fun hy ↦ ⟨σ y, ?_, hinv y⟩⟩⟩
    · rintro ⟨l, hl, rfl⟩
      simp only [Set.mem_ofPred_eq] at hl ⊢
      rw [hsign, hl]
    · simp only [Set.mem_ofPred_eq] at hy ⊢
      rw [hsign, hy, neg_neg]
  refine ⟨σ, hσ, Finset.ext fun e ↦ ⟨fun he ↦ ?_, fun he ↦ ?_⟩⟩
  · obtain ⟨l, -, rfl⟩ := mem_pairingOf.mp he
    exact hmem l
  · induction e using Sym2.ind with
    | h a b =>
    have hab : s(a, b) = s(a, σ a) := by
      rw [← hpair]
      exact eq_pairOf hpa (mem_univ a) he (Sym2.mem_mk_left a b)
    rcases Int.units_eq_one_or (sgn a) with ha | ha
    · exact mem_pairingOf.mpr ⟨a, ha, hab.symm⟩
    · have hb : sgn b = 1 := by rw [hopp a b he, ha, neg_neg]
      have hba : s(a, b) = s(b, σ b) := by
        rw [← hpair]
        exact eq_pairOf hpa (mem_univ b) he (Sym2.mem_mk_right a b)
      exact mem_pairingOf.mpr ⟨b, hb, hba.symm⟩

omit [DecidableEq J] in
/-- **Only opposite-sign pairings contribute.** For pair weights vanishing on pairs that do not
have opposite signs, the sum over all pairings equals the sum over signed couplings. -/
theorem sum_pairings_eq_sum_signedCouplings {R : Type*} [CommSemiring R] (w : J → J → R)
    (hw : ∀ a b, w a b = w b a) (hw0 : ∀ a b, sgn b ≠ -sgn a → w a b = 0) :
    ∑ pa ∈ pairings (univ : Finset J), ∏ e ∈ pa, Sym2.lift ⟨w, hw⟩ e =
      ∑ σ ∈ signedCouplings sgn, ∏ l ∈ univ.filter (sgn · = 1), w l (σ l) := by
  classical
  symm
  refine sum_bij_ne_zero (fun σ _ _ ↦ pairingOf sgn σ) (fun σ hσ _ ↦ ?_)
    (fun σ hσ _ σ' hσ' _ h ↦ ?_) (fun pa hpa hne ↦ ?_) (fun σ hσ _ ↦ ?_)
  · exact mem_pairings.mpr (mem_signedCouplings.mp hσ).isPairing_pairingOf
  · exact (mem_signedCouplings.mp hσ).eq_of_pairingOf_eq (mem_signedCouplings.mp hσ') h
  · have hopp : ∀ a b, s(a, b) ∈ pa → sgn b = -sgn a := by
      intro a b hab
      by_contra hc
      exact hne (prod_eq_zero hab (by rw [Sym2.lift_mk]; exact hw0 a b hc))
    obtain ⟨σ, hσ, rfl⟩ := exists_isSignedCoupling_pairingOf_eq (mem_pairings.mp hpa) hopp
    refine ⟨σ, mem_signedCouplings.mpr hσ, ?_, rfl⟩
    rwa [← hσ.prod_pairingOf w hw]
  · exact ((mem_signedCouplings.mp hσ).prod_pairingOf w hw).symm

end WaveTurbulence
