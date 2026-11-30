/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.CutRankPiece
public import WaveTurbulence.PairingCount

/-!
# Pieces, patterns and the dichotomy

This file contains combinatorial steps of Section 3.2 of the paper: the pieces of the decoration
fibre (eq. (3.17)), the patterns of selected neutral pairs (Definition 3.10), and the dichotomy of
Corollary 3.15 (every nonempty piece of a couple with a nonresonant node has `g + r ≥ 1`, while
fully resonant couples have `g = r = 0`).

* `sum_eq_sum_piece`: the supported fibre is the disjoint union of the pieces `𝒟^λ` over all
  labellings `λ` (the label of a node is whether it is neutral).
* `piece_eq_empty`: if a node labelled neutral is not degenerate, the piece is empty.
* `validPat_selPairs` and `mismatchRank_withσ`: the selected pairs of a labelling with
  degenerate neutral nodes form a valid pattern, and the mismatch rank is its pattern rank.
* `resCount_eq_of_zero`: `g = r = 0` forces every node to be resonant.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree Finset

namespace Couple

variable {C : Couple} {d : ℕ} {e : Fin (Fintype.card C.Node) ≃ C.Node}

/-! ### The partition into pieces -/

/-- The labelling of a decoration: the set of its neutral nodes. -/
def labOf (e : Fin (Fintype.card C.Node) ≃ C.Node) (L ε : ℝ) {k : Fin d → ℤ}
    (κ : C.Decorations d k) : C.Node → Bool :=
  fun w ↦ decide (C.IsNeutral e L ε (C.vtxWave κ.1) w)

theorem piece_eq_filter (L ε R : ℝ) (k : Fin d → ℤ) (lab : C.Node → Bool) :
    C.piece e L ε R k lab = (C.boundedDecos L R k).filter fun κ ↦ labOf e L ε κ = lab := by
  refine filter_congr fun κ _ ↦ ?_
  constructor
  · intro h
    funext w
    simp only [labOf]
    by_cases hw : C.IsNeutral e L ε (C.vtxWave κ.1) w
    · rw [decide_eq_true hw, (h w).mp hw]
    · rw [decide_eq_false hw]
      cases hl : lab w
      · rfl
      · exact absurd ((h w).mpr hl) hw
  · rintro rfl w
    simp [labOf]

/-- **The pieces partition the supported fibre.** -/
theorem sum_eq_sum_piece (L ε R : ℝ) (k : Fin d → ℤ) (f : C.Decorations d k → ℝ) :
    ∑ κ ∈ C.boundedDecos L R k, f κ = ∑ lab : C.Node → Bool, ∑ κ ∈ C.piece e L ε R k lab, f κ := by
  classical
  rw [← sum_fiberwise (C.boundedDecos L R k) (labOf e L ε) f]
  exact sum_congr rfl fun lab _ ↦ by rw [piece_eq_filter]

theorem piece_eq_empty {L ε R : ℝ} {k : Fin d → ℤ} {lab : C.Node → Bool} {w : C.Node}
    (hw : lab w = true) (hdeg : ¬C.IsDeg e w) : C.piece e L ε R k lab = ∅ := by
  refine filter_eq_empty_iff.mpr fun κ _ h ↦ ?_
  exact hdeg ((h w).mpr hw).1

/-! ### Patterns -/

theorem validPat_selPairs (he : e ∈ C.compatibleOrders) {lab : C.Node → Bool}
    (hadm : ∀ w, lab w = true → C.IsDeg e w) :
    C.ValidPat (C.selPairs e lab) (C.partner e) := by
  refine ⟨fun t ht ↦ (partner_spec he (mem_filter.mp ht).2.2).1, ?_⟩
  rintro ⟨w, i⟩ ht ⟨w', i'⟩ ht' hw hne
  simp only at hw
  subst hw
  obtain ⟨hl, hf⟩ := (mem_filter.mp ht).2
  obtain ⟨-, hf'⟩ := (mem_filter.mp ht').2
  simp only at hf hf' hl ⊢
  have hne2 : i ≠ i' := fun h ↦ hne (by rw [h])
  have hp' := (partner_spec he hf').2.1
  have hp := (partner_spec he hf).2.1
  refine ⟨fun h ↦ hp' (h ▸ hf), fun h ↦ hp (h ▸ hf'), (hadm w hl).1 i i' hf hf' hne2⟩

theorem kcoeff_add_kcoeff_eq (C : Couple) {u v : C.Vtx}
    (huv : Disjoint (C.leavesBelow u) (C.leavesBelow v)) (m : C.PosLeaf) :
    C.kcoeff u m + C.kcoeff v m = (if m.1 ∈ C.leavesBelow u ∪ C.leavesBelow v then 1 else 0) -
      (if C.σ m.1 ∈ C.leavesBelow u ∪ C.leavesBelow v then 1 else 0) := by
  simp only [kcoeff]
  rw [← sum_union huv, sum_leafCoeff_finset]

/-- The mismatch rows of a couple are the pattern rows of its coupling map. -/
theorem selRow_eq_patRow (he : e ∈ C.compatibleOrders) {t : C.Node × Fin 5}
    (hf : C.child t.1 t.2 ∈ C.freeSet (C.edgeEnum e)) :
    C.selRow e t = patRow (C.partner e) ⟨C.σ, C.isCouplingMap⟩ t := by
  funext m
  have hdisj := C.disjoint_leavesBelow_child t.1 (partner_spec he hf).1.symm
  rw [selRow, Pi.add_apply, kcoeff_add_kcoeff_eq C hdisj]
  rfl

/-- The mismatch rank of `C_σ` is the pattern rank, computed with the trees of `C` and `σ`. -/
theorem mismatchRank_withσ (C : Couple) (σ : C.CouplingMaps)
    {e : Fin (Fintype.card C.Node) ≃ C.Node} (he : e ∈ (C.withσ σ).compatibleOrders)
    (lab : C.Node → Bool) :
    (C.withσ σ).mismatchRank e lab =
      patRank C ((C.withσ σ).selPairs e lab) ((C.withσ σ).partner e) σ := by
  unfold mismatchRank patRank
  have hrow : ∀ s : (C.withσ σ).selPairs e lab, ∀ p : C.PosLeaf,
      (C.withσ σ).selRow e s.1 p = patRow (C := C) ((C.withσ σ).partner e) σ s.1 p := by
    intro s p
    rw [(C.withσ σ).selRow_eq_patRow he (mem_filter.mp s.2).2.2]
    obtain ⟨⟨v | v, i⟩, hs⟩ := s <;> rfl
  have : (fun s : (C.withσ σ).selPairs e lab ↦ fun p ↦ ((C.withσ σ).selRow e s.1 p : ℚ)) =
      fun s : (C.withσ σ).selPairs e lab ↦ fun p ↦
        (patRow (C := C) ((C.withσ σ).partner e) σ s.1 p : ℚ) := by
    funext s p
    rw [hrow s p]
  rw [this]
  rfl

/-! ### The dichotomy -/

/-- A degenerate node has at most two free children. -/
theorem groupDeg_le_two_of_isDeg (he : e ∈ C.compatibleOrders) {a : Fin (Fintype.card C.Node)}
    (hdeg : C.IsDeg e (e a)) : C.groupDeg e a ≤ 2 := by
  classical
  set Fr := univ.filter fun i : Fin 5 ↦ C.child (e a) i ∈ C.freeSet (C.edgeEnum e)
  have hdisj : Disjoint Fr (Fr.image (C.partner e (e a))) := by
    rw [disjoint_left]
    intro i hi hi'
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi'
    exact (partner_spec he (mem_filter.mp hj).2).2.1 (mem_filter.mp hi).2
  have hinj : Set.InjOn (C.partner e (e a)) Fr := by
    intro i hi j hj h
    by_contra hne
    exact hdeg.1 i j (mem_filter.mp hi).2 (mem_filter.mp hj).2 hne h
  have hcard := card_le_univ (Fr ∪ Fr.image (C.partner e (e a)))
  rw [card_union_of_disjoint hdisj, card_image_of_injOn hinj, Fintype.card_fin] at hcard
  change Fr.card ≤ 2
  omega

/-- Four distinct children can be labelled `0, 1, 2, 3` by a permutation. -/
theorem exists_perm_four {a b c x : Fin 5} (hab : a ≠ b) (hac : a ≠ c) (hax : a ≠ x)
    (hbc : b ≠ c) (hbx : b ≠ x) (hcx : c ≠ x) :
    ∃ π : Equiv.Perm (Fin 5), π 0 = a ∧ π 1 = b ∧ π 2 = c ∧ π 3 = x := by
  classical
  obtain ⟨y, hy⟩ : ∃ y : Fin 5, y ∉ ({a, b, c, x} : Finset (Fin 5)) := by
    by_contra h
    push Not at h
    have : (univ : Finset (Fin 5)) ⊆ {a, b, c, x} := fun z _ ↦ h z
    have h1 := card_le_card this
    have h2 := card_le_four (a := a) (b := b) (c := c) (d := x)
    simp at h1
    omega
  simp only [mem_insert, mem_singleton, not_or] at hy
  obtain ⟨hya, hyb, hyc, hyx⟩ := hy
  let f : Fin 5 → Fin 5 := ![a, b, c, x, y]
  have hf : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [f, Ne.symm]
  refine ⟨Equiv.ofBijective f hf.bijective_of_finite, rfl, rfl, rfl, rfl⟩

/-- **Dichotomy**: if the good degree and the mismatch rank of an admissible labelling vanish,
every node is resonant. -/
theorem resCount_eq_of_zero (he : e ∈ C.compatibleOrders)
    (hd : 0 < d) {lab : C.Node → Bool} (hadm : ∀ w, lab w = true → C.IsDeg e w)
    (hzero : (∑ a, if lab (e a) then 0 else C.groupDeg e a) + C.mismatchRank e lab = 0) :
    resCount d C = Fintype.card C.Node := by
  classical
  have hg : ∀ a, lab (e a) = false → C.groupDeg e a = 0 := by
    intro a ha
    have h := (Finset.sum_eq_zero_iff.mp (Nat.eq_zero_of_add_eq_zero_right hzero)) a (mem_univ _)
    simpa [ha] using h
  have hr : C.mismatchRank e lab = 0 := Nat.eq_zero_of_add_eq_zero_left hzero
  -- every node has degree two and is labelled neutral
  have hle2 : ∀ a, C.groupDeg e a ≤ 2 := by
    intro a
    cases hl : lab (e a)
    · rw [hg a hl]
      omega
    · exact groupDeg_le_two_of_isDeg he (hadm _ hl)
  have hsum := sum_groupDeg (C := C) hd he
  have heq2 : ∀ a, C.groupDeg e a = 2 := by
    intro a
    by_contra hne
    have hlt : C.groupDeg e a < 2 := lt_of_le_of_ne (hle2 a) hne
    have : ∑ b, C.groupDeg e b < ∑ _b : Fin (Fintype.card C.Node), 2 :=
      sum_lt_sum (fun b _ ↦ hle2 b) ⟨a, mem_univ _, hlt⟩
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
    omega
  have hlab : ∀ a, lab (e a) = true := by
    intro a
    cases hl : lab (e a)
    · have := hg a hl
      rw [heq2 a] at this
      omega
    · rfl
  -- all mismatch rows vanish
  have hrow0 : ∀ t ∈ C.selPairs e lab, C.selRow e t = 0 := by
    intro t ht
    have hspan : Submodule.span ℚ (Set.range fun s : C.selPairs e lab ↦
        fun p ↦ (C.selRow e s.1 p : ℚ)) = ⊥ :=
      Submodule.finrank_eq_zero.mp hr
    have hmem : (fun p ↦ (C.selRow e t p : ℚ)) ∈ Submodule.span ℚ (Set.range fun s :
        C.selPairs e lab ↦ fun p ↦ (C.selRow e s.1 p : ℚ)) :=
      Submodule.subset_span ⟨⟨t, ht⟩, rfl⟩
    rw [hspan, Submodule.mem_bot] at hmem
    funext p
    have := congrFun hmem p
    simp only [Pi.zero_apply, Int.cast_eq_zero] at this
    simpa using this
  -- every node is resonant
  have hres : ∀ w, C.IsResonant d w := by
    intro w
    have ha := heq2 (e.symm w)
    have hdeg := hadm w (by simpa using hlab (e.symm w))
    obtain ⟨i₁, i₂, hi₁, hi₂, h12⟩ : ∃ i₁ i₂ : Fin 5,
        C.child w i₁ ∈ C.freeSet (C.edgeEnum e) ∧ C.child w i₂ ∈ C.freeSet (C.edgeEnum e) ∧
          i₁ ≠ i₂ := by
      have : (univ.filter fun i : Fin 5 ↦ C.child w i ∈ C.freeSet (C.edgeEnum e)).card = 2 := by
        simpa [groupDeg] using ha
      obtain ⟨i₁, i₂, h12, hfilt⟩ := card_eq_two.mp this
      have h1 : i₁ ∈ univ.filter fun i : Fin 5 ↦ C.child w i ∈ C.freeSet (C.edgeEnum e) := by
        rw [hfilt]
        exact mem_insert_self _ _
      have h2 : i₂ ∈ univ.filter fun i : Fin 5 ↦ C.child w i ∈ C.freeSet (C.edgeEnum e) := by
        rw [hfilt]
        simp
      exact ⟨i₁, i₂, (mem_filter.mp h1).2, (mem_filter.mp h2).2, h12⟩
    have hp₁ := partner_spec he hi₁
    have hp₂ := partner_spec he hi₂
    have hpp : C.partner e w i₁ ≠ C.partner e w i₂ := hdeg.1 i₁ i₂ hi₁ hi₂ h12
    have h1p2 : i₁ ≠ C.partner e w i₂ := fun h ↦ hp₂.2.1 (by rw [← h]; exact hi₁)
    have h2p1 : i₂ ≠ C.partner e w i₁ := fun h ↦ hp₁.2.1 (by rw [← h]; exact hi₂)
    obtain ⟨π, h0, h1, h2, h3⟩ := exists_perm_four (a := i₁) (b := C.partner e w i₁) (c := i₂)
      (x := C.partner e w i₂) hp₁.1.symm h12 h1p2 (Ne.symm h2p1) hpp hp₂.1.symm
    have hmom : ∀ i, C.child w i ∈ C.freeSet (C.edgeEnum e) →
        C.momentum d (C.child w i) + C.momentum d (C.child w (C.partner e w i)) = 0 := by
      intro i hi
      have hsel : (w, i) ∈ C.selPairs e lab := mem_filter.mpr ⟨mem_univ _, by
        simpa using hlab (e.symm w), hi⟩
      have h0' := hrow0 _ hsel
      rw [momentum_eq_realize, momentum_eq_realize, ← map_add]
      have : C.kcoeff (C.child w i) + C.kcoeff (C.child w (C.partner e w i)) = 0 := h0'
      rw [this, map_zero]
    refine ⟨π, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [h0, h1, hdeg.2 i₁ hi₁]
      ring
    · rw [h0, h1]
      exact hmom i₁ hi₁
    · rw [h2, h3, hdeg.2 i₂ hi₂]
      ring
    · rw [h2, h3]
      exact hmom i₂ hi₂
  have : resSet d C = univ := eq_univ_of_forall fun w ↦ C.mem_resSet.mpr (hres w)
  rw [resCount, this, card_univ]

end Couple

end WaveTurbulence
