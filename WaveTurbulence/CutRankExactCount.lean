/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.CutRankExactNeutral
public import WaveTurbulence.SummedCoupleCount

/-!
# Counting Wick pairings by mismatch rank (Lemma 3.14)

This file proves the pairing count of Lemma 3.14 (pairing count by rank) of the paper, and the
count for a fixed local pattern that the proof of Proposition 3.16 uses.

* `card_few_nonfixed_le'`: functions `X → X` with at most `r` non-fixed points number at most
  `|X|^{2r}` (`X` nonempty). As in the count (3.29), the data is an ordered list of `r` pairs;
  the list is padded with a fixed point.
* `card_patRank_eq_le'` (eq. (3.27)): for a valid pattern with `s` selected pairs, at most
  `(s+1)^{2r} ((2n+1) - (s+1-r) + 1)!` coupling maps have pattern rank `r`.
* `RealizesPattern`: the coupling map `σ` realizes a local pattern of free children `Fr`,
  neutral partners `par` and labels `b`.
* `card_pairings_mismatchRank_le`: at most `(2n+1)^{2r} (g+r+1)!` Wick pairings realize the
  pattern and have mismatch rank `r`. This is the count in the display before eq. (3.36).
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree Finset

/-- Functions `X → X` with at most `r` non-fixed points number at most `|X|^{2r}`, for nonempty
`X`: such a function is determined by the ordered list of the `r` pairs `(x, f x)` at its non-fixed
points, padded by a pair `(x₀, x₀)`. -/
theorem card_few_nonfixed_le' {X : Type*} [Fintype X] [DecidableEq X] (x₀ : X) (r : ℕ) :
    (univ.filter fun f : X → X ↦ (univ.filter fun x ↦ f x ≠ x).card ≤ r).card ≤
      Fintype.card X ^ (2 * r) := by
  classical
  set F := univ.filter fun f : X → X ↦ (univ.filter fun x ↦ f x ≠ x).card ≤ r
  let D : (X → X) → Finset X := fun f ↦ univ.filter fun x ↦ f x ≠ x
  let enc : (X → X) → Fin r → X × X := fun f i ↦
    if h : i.val < (D f).card then
      (((D f).equivFin.symm ⟨i.val, h⟩).1, f ((D f).equivFin.symm ⟨i.val, h⟩).1)
    else (x₀, x₀)
  -- the encoded pairs off the diagonal are exactly the graph of `f` off its fixed points
  have hmem : ∀ f ∈ F, ∀ x y, (∃ i, enc f i = (x, y) ∧ x ≠ y) ↔ (f x ≠ x ∧ f x = y) := by
    intro f hf x y
    have hr : (D f).card ≤ r := (mem_filter.mp hf).2
    constructor
    · rintro ⟨i, hi, hxy⟩
      simp only [enc] at hi
      split_ifs at hi with h
      · simp only [Prod.mk.injEq] at hi
        obtain ⟨h1, h2⟩ := hi
        have hx := ((D f).equivFin.symm ⟨i.val, h⟩).2
        rw [h1] at hx
        exact ⟨(mem_filter.mp hx).2, by rw [← h2, h1]⟩
      · simp only [Prod.mk.injEq] at hi
        exact absurd (hi.1.symm.trans hi.2) hxy
    · rintro ⟨hfx, rfl⟩
      have hx : x ∈ D f := mem_filter.mpr ⟨mem_univ _, hfx⟩
      set j := (D f).equivFin ⟨x, hx⟩
      refine ⟨⟨j.val, lt_of_lt_of_le j.2 hr⟩, ?_, fun h ↦ hfx h.symm⟩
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
  calc F.card ≤ (univ : Finset (Fin r → X × X)).card :=
        card_le_card_of_injOn enc (fun _ _ ↦ mem_univ _) hinj
    _ = Fintype.card X ^ (2 * r) := by
        rw [card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ← sq, ← pow_mul]

namespace Couple

variable {C : Couple} {sel : Finset (C.Node × Fin 5)} {par : C.Node → Fin 5 → Fin 5}

/-- **Lemma 3.14 (pairing count by rank), eq. (3.27)**, with the equivalence relations encoded by
`r` identifications as in eq. (3.29): at most `(s+1)^{2r} ((2n+1) - (s+1-r) + 1)!` coupling maps
have pattern rank `r`. -/
theorem card_patRank_eq_le' (hv : C.ValidPat sel par) (r : ℕ) :
    Nat.card {σ : C.CouplingMaps // patRank C sel par σ = r} ≤
      (sel.card + 1) ^ (2 * r) *
        (2 * Fintype.card C.Node + 1 - (sel.card + 1 - r) + 1).factorial := by
  classical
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
    _ ≤ (sel.card + 1) ^ (2 * r) *
          (2 * Fintype.card C.Node + 1 - (sel.card + 1 - r) + 1).factorial := by
        refine Nat.mul_le_mul_right _ ?_
        have := card_few_nonfixed_le' (X := Option sel) none r
        rwa [Fintype.card_option, Fintype.card_coe] at this

/-- The pattern rank depends on the partners only at the selected pairs. -/
theorem patRank_congr {par' : C.Node → Fin 5 → Fin 5}
    (h : ∀ t ∈ sel, par t.1 t.2 = par' t.1 t.2) (σ : C.CouplingMaps) :
    patRank C sel par σ = patRank C sel par' σ := by
  unfold patRank
  have : (fun t : sel ↦ fun m ↦ (patRow par σ t.1 m : ℚ)) =
      fun t : sel ↦ fun m ↦ (patRow par' σ t.1 m : ℚ) := by
    funext t m
    simp only [patRow, selSet, h t.1 t.2]
    split_ifs <;> simp_all
  rw [this]

theorem validPat_congr {par' : C.Node → Fin 5 → Fin 5}
    (h : ∀ t ∈ sel, par t.1 t.2 = par' t.1 t.2) (hv : C.ValidPat sel par) :
    C.ValidPat sel par' := by
  refine ⟨fun t ht ↦ by rw [← h t ht]; exact hv.1 t ht, fun t ht t' ht' hw hne ↦ ?_⟩
  rw [← h t ht, ← h t' ht']
  exact hv.2 t ht t' ht' hw hne

/-- The pattern rank is at most the number of selected pairs. -/
theorem patRank_le_card (σ : C.CouplingMaps) : patRank C sel par σ ≤ sel.card := by
  unfold patRank
  have := finrank_range_le_card (R := ℚ) (fun t : sel ↦ fun m ↦ (patRow par σ t.1 m : ℚ))
  rw [Fintype.card_coe] at this
  exact this

variable {d : ℕ}

variable (C) in
/-- **A local pattern** realized by the coupling map `σ` at the order `e`: the free children of
`C_σ` are `Fr`, and every node labelled neutral has `H_𝔫 = 0` and the partners `par` at its free
children. -/
def RealizesPattern (e : Fin (Fintype.card C.Node) ≃ C.Node) (Fr : C.Node → Finset (Fin 5))
    (par : C.Node → Fin 5 → Fin 5) (lab : C.Node → Bool) (σ : C.CouplingMaps) : Prop :=
  (∀ w i, (C.withσ σ).child w i ∈ (C.withσ σ).freeSet ((C.withσ σ).edgeEnum e) ↔ i ∈ Fr w) ∧
    ∀ w, lab w = true → (C.withσ σ).phaseH e w = 0 ∧
      ∀ i ∈ Fr w, (C.withσ σ).partner e w i = par w i

/-- **The pairing count for a fixed local pattern** (the display before eq. (3.36) in the proof of
Proposition 3.16): for fixed trees, a fixed node-time order and a fixed local pattern of free
children, neutral partners and good/neutral labels, at most `(2n+1)^{2r}(g+r+1)!` Wick pairings
realize the pattern and have mismatch rank `r`; here `g = ∑_{𝔫 good} j_𝔫 = ∑_{𝔫 good} |Fr(𝔫)|`. -/
theorem card_pairings_mismatchRank_le {e : Fin (Fintype.card C.Node) ≃ C.Node}
    (he : e ∈ C.compatibleOrders) (Fr : C.Node → Finset (Fin 5)) (par : C.Node → Fin 5 → Fin 5)
    (lab : C.Node → Bool) (r : ℕ) :
    Nat.card {σ : C.CouplingMaps // C.RealizesPattern e Fr par lab σ ∧
        (C.withσ σ).mismatchRank e lab = r} ≤
      (2 * Fintype.card C.Node + 1) ^ (2 * r) *
        ((∑ w, if lab w = true then 0 else (Fr w).card) + r + 1).factorial := by
  classical
  have he' : ∀ σ : C.CouplingMaps, e ∈ (C.withσ σ).compatibleOrders := fun σ ↦ by
    rw [compatibleOrders_withσ]
    exact he
  set sel : Finset (C.Node × Fin 5) := univ.filter fun t ↦ lab t.1 = true ∧ t.2 ∈ Fr t.1
  set g := ∑ w, if lab w = true then 0 else (Fr w).card
  by_cases hex : ∃ σ : C.CouplingMaps, C.RealizesPattern e Fr par lab σ ∧
      (C.withσ σ).mismatchRank e lab = r
  swap
  · have : IsEmpty {σ : C.CouplingMaps // C.RealizesPattern e Fr par lab σ ∧
        (C.withσ σ).mismatchRank e lab = r} :=
      ⟨fun σ ↦ hex ⟨σ.1, σ.2⟩⟩
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _
  -- the selected pairs and the partners of a realizing coupling map
  have hsel : ∀ σ, C.RealizesPattern e Fr par lab σ → (C.withσ σ).selPairs e lab = sel := by
    intro σ hσ
    refine Finset.ext fun t ↦ ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
    · obtain ⟨-, hl, hf⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨mem_univ _, hl, (hσ.1 t.1 t.2).mp hf⟩
    · obtain ⟨-, hl, hf⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨mem_univ _, hl, (hσ.1 t.1 t.2).mpr hf⟩
  have hpar : ∀ σ, C.RealizesPattern e Fr par lab σ →
      ∀ t ∈ sel, (C.withσ σ).partner e t.1 t.2 = par t.1 t.2 := by
    intro σ hσ t ht
    obtain ⟨hl, hf⟩ := (mem_filter.mp ht).2
    exact (hσ.2 t.1 hl).2 t.2 hf
  have hadm : ∀ σ, C.RealizesPattern e Fr par lab σ →
      ∀ w, lab w = true → (C.withσ σ).IsDeg e w := fun σ hσ w hw ↦
    (phaseH_eq_zero_iff (C := C.withσ σ) (he' σ) w).mp (hσ.2 w hw).1
  have hrank : ∀ σ, C.RealizesPattern e Fr par lab σ →
      (C.withσ σ).mismatchRank e lab = patRank C sel par σ := by
    intro σ hσ
    rw [C.mismatchRank_withσ σ (he' σ) lab, hsel σ hσ]
    exact patRank_congr (hpar σ hσ) σ
  obtain ⟨σ₀, hσ₀, hr₀⟩ := hex
  -- the pattern is valid
  have hv : C.ValidPat sel par := by
    have h1 := validPat_selPairs (C := C.withσ σ₀) (he' σ₀) (hadm σ₀ hσ₀)
    rw [hsel σ₀ hσ₀] at h1
    exact validPat_congr (hpar σ₀ hσ₀) h1
  -- `s + g = 2n` and `r ≤ s`
  have hsg : sel.card + g = 2 * Fintype.card C.Node := by
    have h := card_selPairs_add_good (C := C.withσ σ₀) (d := 1) Nat.one_pos (he' σ₀) lab
    rw [hsel σ₀ hσ₀] at h
    have h' : sel.card + (∑ a, if lab (e a) = true then 0 else (C.withσ σ₀).groupDeg e a) =
        2 * Fintype.card C.Node := h
    rw [← h']
    congr 1
    have hg : g = ∑ a, if lab (e a) = true then 0 else (Fr (e a)).card :=
      (Equiv.sum_comp e (fun w ↦ if lab w = true then 0 else (Fr w).card)).symm
    rw [hg]
    refine sum_congr rfl fun a _ ↦ ?_
    split_ifs with hl
    · rfl
    · have hset : (univ.filter fun i : Fin 5 ↦ (C.withσ σ₀).child (e a) i ∈
          (C.withσ σ₀).freeSet ((C.withσ σ₀).edgeEnum e)) = Fr (e a) :=
        Finset.ext fun i ↦ ⟨fun h ↦ (hσ₀.1 (e a) i).mp (mem_filter.mp h).2,
          fun h ↦ mem_filter.mpr ⟨mem_univ _, (hσ₀.1 (e a) i).mpr h⟩⟩
      exact (congrArg card hset).symm
  have hrs : r ≤ sel.card := by
    rw [← hr₀, hrank σ₀ hσ₀]
    exact patRank_le_card σ₀
  -- the count
  have hinj : Nat.card {σ : C.CouplingMaps // C.RealizesPattern e Fr par lab σ ∧
      (C.withσ σ).mismatchRank e lab = r} ≤
      Nat.card {σ : C.CouplingMaps // patRank C sel par σ = r} :=
    Nat.card_le_card_of_injective (fun σ ↦ ⟨σ.1, by rw [← hrank σ.1 σ.2.1]; exact σ.2.2⟩)
      fun σ σ' h ↦ Subtype.ext (by
        have := congrArg Subtype.val h
        simpa using this)
  refine hinj.trans ((card_patRank_eq_le' hv r).trans ?_)
  have hfac : 2 * Fintype.card C.Node + 1 - (sel.card + 1 - r) + 1 = g + r + 1 := by omega
  rw [hfac]
  refine Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)

end Couple

end WaveTurbulence
