/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import Mathlib.Data.Finset.Sym
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Pairings (perfect matchings) of a finite set

A pairing `𝒫` of a finite set `s` is a set of unordered pairs `{j, j'}` (`Sym2`) of distinct
elements of `s` such that every element of `s` lies in exactly one pair. This is the index set of
the sum in Isserlis' (Wick's) theorem (Lemma A.1).

The main result is the recursion `sum_pairings_eq`: removing a fixed element `a ∈ s` together
with its partner `b`,
`∑_{pa ∈ pairings s} F(pa) = ∑_{b ∈ s, b ≠ a} ∑_{pa' ∈ pairings (s \ {a,b})} F({a,b} ∪ pa')`.
-/

@[expose] public section

namespace WaveTurbulence

open Finset

variable {ι : Type*}

/-- `pa` is a pairing (perfect matching) `𝒫` of `s`. -/
def IsPairing (s : Finset ι) (pa : Finset (Sym2 ι)) : Prop :=
  (∀ e ∈ pa, ¬e.IsDiag ∧ ∀ x ∈ e, x ∈ s) ∧ ∀ x ∈ s, ∃! e, e ∈ pa ∧ x ∈ e

open Classical in
/-- The (finite) set of pairings of `s`. -/
noncomputable def pairings (s : Finset ι) : Finset (Finset (Sym2 ι)) :=
  s.sym2.powerset.filter (IsPairing s)

theorem mem_pairings {s : Finset ι} {pa : Finset (Sym2 ι)} : pa ∈ pairings s ↔ IsPairing s pa := by
  classical
  simp only [pairings, mem_filter, mem_powerset, and_iff_right_iff_imp]
  intro h e he
  rw [mem_sym2_iff]
  exact (h.1 e he).2

theorem pairings_empty : pairings (∅ : Finset ι) = {∅} := by
  ext pa
  rw [mem_pairings, mem_singleton]
  constructor
  · rintro ⟨h, -⟩
    rw [eq_empty_iff_forall_notMem]
    intro e he
    induction e using Sym2.ind with
    | h x y => exact absurd ((h _ he).2 x (Sym2.mem_mk_left x y)) (notMem_empty x)
  · rintro rfl
    exact ⟨fun e he ↦ absurd he (notMem_empty e), fun x hx ↦ absurd hx (notMem_empty x)⟩

section Recursion

variable {s : Finset ι} {a : ι} {pa : Finset (Sym2 ι)}

/-- In a pairing of `s`, the pair containing `a`. -/
noncomputable def pairOf (hpa : IsPairing s pa) (ha : a ∈ s) : Sym2 ι :=
  Classical.choose (hpa.2 a ha)

theorem pairOf_spec (hpa : IsPairing s pa) (ha : a ∈ s) :
    pairOf hpa ha ∈ pa ∧ a ∈ pairOf hpa ha :=
  (Classical.choose_spec (hpa.2 a ha)).1

theorem eq_pairOf (hpa : IsPairing s pa) (ha : a ∈ s) {e : Sym2 ι} (he : e ∈ pa) (hae : a ∈ e) :
    e = pairOf hpa ha :=
  (Classical.choose_spec (hpa.2 a ha)).2 e ⟨he, hae⟩

/-- The partner of `a` in a pairing. -/
noncomputable def partner (hpa : IsPairing s pa) (ha : a ∈ s) : ι :=
  Sym2.Mem.other (pairOf_spec hpa ha).2

theorem pairOf_eq (hpa : IsPairing s pa) (ha : a ∈ s) :
    pairOf hpa ha = s(a, partner hpa ha) :=
  (Sym2.other_spec (pairOf_spec hpa ha).2).symm

theorem partner_ne (hpa : IsPairing s pa) (ha : a ∈ s) : partner hpa ha ≠ a := by
  intro h
  have hdiag := (hpa.1 _ (pairOf_spec hpa ha).1).1
  rw [pairOf_eq hpa ha, h, Sym2.mk_isDiag_iff] at hdiag
  exact hdiag rfl

variable [DecidableEq ι]

theorem partner_mem (hpa : IsPairing s pa) (ha : a ∈ s) : partner hpa ha ∈ s.erase a := by
  refine mem_erase.mpr ⟨partner_ne hpa ha, (hpa.1 _ (pairOf_spec hpa ha).1).2 _ ?_⟩
  rw [pairOf_eq hpa ha]
  exact Sym2.mem_mk_right _ _

theorem isPairing_erase (hpa : IsPairing s pa) (ha : a ∈ s) :
    IsPairing ((s.erase a).erase (partner hpa ha)) (pa.erase s(a, partner hpa ha)) := by
  set b := partner hpa ha with hb
  have hab : s(a, b) ∈ pa := by rw [← pairOf_eq hpa ha]; exact (pairOf_spec hpa ha).1
  have hbs : b ∈ s := mem_of_mem_erase (partner_mem hpa ha)
  refine ⟨fun e he ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨hne, hepa⟩ := mem_erase.mp he
    refine ⟨(hpa.1 e hepa).1, fun x hx ↦ ?_⟩
    refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, (hpa.1 e hepa).2 x hx⟩⟩
    · rintro rfl
      -- `b ∈ e` and `b ∈ s(a,b)` force `e = s(a,b)`
      have h1 := (hpa.2 b hbs).unique ⟨hepa, hx⟩ ⟨hab, Sym2.mem_mk_right a b⟩
      exact hne h1
    · rintro rfl
      have h1 := (hpa.2 x ha).unique ⟨hepa, hx⟩ ⟨hab, Sym2.mem_mk_left x b⟩
      exact hne h1
  · obtain ⟨hxb, hx'⟩ := mem_erase.mp hx
    obtain ⟨hxa, hxs⟩ := mem_erase.mp hx'
    obtain ⟨e, ⟨hepa, hxe⟩, huniq⟩ := hpa.2 x hxs
    have hne : e ≠ s(a, b) := by
      rintro rfl
      rcases Sym2.mem_iff.mp hxe with h | h
      · exact hxa h
      · exact hxb h
    refine ⟨e, ⟨mem_erase.mpr ⟨hne, hepa⟩, hxe⟩, fun e' ⟨he', hxe'⟩ ↦ ?_⟩
    exact huniq e' ⟨(mem_erase.mp he').2, hxe'⟩

theorem isPairing_insert {b : ι} (hb : b ∈ s.erase a) (ha : a ∈ s)
    {pa' : Finset (Sym2 ι)} (hpa' : IsPairing ((s.erase a).erase b) pa') :
    IsPairing s (insert s(a, b) pa') := by
  have hba : b ≠ a := (mem_erase.mp hb).1
  have hbs : b ∈ s := (mem_erase.mp hb).2
  have hnot : ∀ e ∈ pa', a ∉ e ∧ b ∉ e := by
    intro e he
    constructor
    · intro hae
      have := (hpa'.1 e he).2 a hae
      exact (mem_erase.mp (mem_erase.mp this).2).1 rfl
    · intro hbe
      have := (hpa'.1 e he).2 b hbe
      exact (mem_erase.mp this).1 rfl
  refine ⟨fun e he ↦ ?_, fun x hx ↦ ?_⟩
  · rcases mem_insert.mp he with rfl | he'
    · refine ⟨fun h ↦ hba (Sym2.mk_isDiag_iff.mp h).symm, fun x hx ↦ ?_⟩
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact ha
      · exact hbs
    · exact ⟨(hpa'.1 e he').1, fun x hx ↦
        mem_of_mem_erase (mem_of_mem_erase ((hpa'.1 e he').2 x hx))⟩
  · by_cases hxa : x = a
    · subst hxa
      refine ⟨s(x, b), ⟨mem_insert_self _ _, Sym2.mem_mk_left x b⟩, fun e ⟨he, hxe⟩ ↦ ?_⟩
      rcases mem_insert.mp he with h | he'
      · exact h
      · exact absurd hxe (hnot e he').1
    by_cases hxb : x = b
    · subst hxb
      refine ⟨s(a, x), ⟨mem_insert_self _ _, Sym2.mem_mk_right a x⟩, fun e ⟨he, hxe⟩ ↦ ?_⟩
      rcases mem_insert.mp he with h | he'
      · exact h
      · exact absurd hxe (hnot e he').2
    · have hx' : x ∈ (s.erase a).erase b := mem_erase.mpr ⟨hxb, mem_erase.mpr ⟨hxa, hx⟩⟩
      obtain ⟨e, ⟨he, hxe⟩, huniq⟩ := hpa'.2 x hx'
      refine ⟨e, ⟨mem_insert_of_mem he, hxe⟩, fun e' ⟨he', hxe'⟩ ↦ ?_⟩
      rcases mem_insert.mp he' with rfl | he''
      · rcases Sym2.mem_iff.mp hxe' with h | h
        · exact absurd h hxa
        · exact absurd h hxb
      · exact huniq e' ⟨he'', hxe'⟩

theorem not_mem_of_isPairing_erase {b : ι} {pa' : Finset (Sym2 ι)}
    (hpa' : IsPairing ((s.erase a).erase b) pa') : s(a, b) ∉ pa' := by
  intro h
  have := (hpa'.1 _ h).2 a (Sym2.mem_mk_left a b)
  exact (mem_erase.mp (mem_erase.mp this).2).1 rfl

/-- **Recursion for sums over pairings.** -/
theorem sum_pairings_eq {M : Type*} [AddCommMonoid M] (ha : a ∈ s) (F : Finset (Sym2 ι) → M) :
    ∑ pa ∈ pairings s, F pa =
      ∑ b ∈ s.erase a, ∑ pa' ∈ pairings ((s.erase a).erase b), F (insert s(a, b) pa') := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun pa hpa ↦ ⟨partner (mem_pairings.mp hpa) ha,
      pa.erase s(a, partner (mem_pairings.mp hpa) ha)⟩)
    (fun x _ ↦ insert s(a, x.1) x.2) (fun pa hpa ↦ ?_) (fun x hx ↦ ?_) (fun pa hpa ↦ ?_)
    (fun x hx ↦ ?_) (fun pa hpa ↦ ?_)
  · exact mem_sigma.mpr ⟨partner_mem _ ha,
      mem_pairings.mpr (isPairing_erase (mem_pairings.mp hpa) ha)⟩
  · obtain ⟨hb, hpa'⟩ := mem_sigma.mp hx
    exact mem_pairings.mpr (isPairing_insert hb ha (mem_pairings.mp hpa'))
  · have h := mem_pairings.mp hpa
    have hmem : s(a, partner h ha) ∈ pa := by rw [← pairOf_eq h ha]; exact (pairOf_spec h ha).1
    exact insert_erase hmem
  · obtain ⟨hb, hpa'⟩ := mem_sigma.mp hx
    have hins := isPairing_insert hb ha (mem_pairings.mp hpa')
    have hp : partner hins ha = x.1 := by
      have h1 := eq_pairOf hins ha (mem_insert_self _ _) (Sym2.mem_mk_left a x.1)
      rw [pairOf_eq hins ha] at h1
      have h2 := Sym2.congr_right.mp h1
      exact h2.symm
    have hnot := not_mem_of_isPairing_erase (mem_pairings.mp hpa')
    refine Sigma.ext hp ?_
    simp only
    rw [hp, erase_insert hnot]
  · simp only
    have h := mem_pairings.mp hpa
    have hmem : s(a, partner h ha) ∈ pa := by rw [← pairOf_eq h ha]; exact (pairOf_spec h ha).1
    rw [insert_erase hmem]

/-- Multiplicative form of the recursion. -/
theorem sum_prod_pairings_eq {R : Type*} [CommSemiring R] (ha : a ∈ s) (w : Sym2 ι → R) :
    ∑ pa ∈ pairings s, ∏ e ∈ pa, w e =
      ∑ b ∈ s.erase a, w s(a, b) * ∑ pa' ∈ pairings ((s.erase a).erase b), ∏ e ∈ pa', w e := by
  rw [sum_pairings_eq ha]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun pa' hpa' ↦ ?_
  rw [Finset.prod_insert (not_mem_of_isPairing_erase (mem_pairings.mp hpa'))]

end Recursion

end WaveTurbulence
