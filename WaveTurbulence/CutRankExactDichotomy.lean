/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.CutRankExactPiece

/-!
# The objects `A_𝔫`, `𝒮_b`, `g`, `r` of Section 3.2, and the dichotomy of Corollary 3.15

This file defines the node resolvent factor `A_𝔫` of eq. (3.13) and the quantities `𝒮_b`, `g`
and `r` of eq. (3.18) of the paper, and proves the dichotomy of Corollary 3.15 (fully resonant
criterion).

* `resolventFactor`: `A_𝔫(κ,ξ) = |Q_𝔫(κ)| / |nδ⁻¹ - i(ξ + ε⁻¹ω_𝔫(<'))|`, written with
  `nodeWeight` (`Q_𝔫`) and `tailPhase` (`ω_𝔫(<')`); `resolventFactor_eq` identifies it with the
  coordinate version `nodeFactor`.
* `selSets`: `𝒮_b = {Off(u) ⊔ Off(v) : (u, v) a selected neutral pair}`; `setMomentum S` is the
  coefficient vector of the momentum map `∑_{𝔩 ∈ S} K_C(𝔩)`; `cutRank` is the rank of these
  maps. `cutRank_eq_mismatchRank`.
* `goodDeg`: `g = ∑_{𝔫 good} j_𝔫`.
* `one_le_goodDeg_add_cutRank`: a nonempty piece of a couple with a nonresonant node has
  `g + r ≥ 1`.
* `goodDeg_eq_zero_and_cutRank_eq_zero`: for a fully resonant couple, every nonempty piece has
  `g = r = 0`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree Finset Torus MeasureTheory
open scoped NNReal

namespace Couple

variable {C : Couple} {d : ℕ} {e : Fin (Fintype.card C.Node) ≃ C.Node}

/-! ### The node factor -/

variable (C) in
/-- **The node factor** (eq. (3.13)):
`A_𝔫(κ, ξ) = |Q_𝔫(κ)| / |n δ⁻¹ - i(ξ + ε⁻¹ ω_𝔫(<'))|` with `n = n(C)`. -/
def resolventFactor (e : Fin (Fintype.card C.Node) ≃ C.Node) (L ε δ ξ : ℝ)
    (Q : Fin 2 → Multiplier d) (κ : C.Decoration d) (w : C.Node) : ℝ :=
  ‖C.nodeWeight L Q κ w‖ /
    ‖(((Fintype.card C.Node : ℝ) * δ⁻¹ : ℝ) : ℂ) -
      Complex.I * ((ξ + ε⁻¹ * C.tailPhase L κ e w : ℝ) : ℂ)‖

theorem resolventFactor_eq (L ε δ ξ : ℝ) (Q : Fin 2 → Multiplier d) (κ : C.Decoration d)
    (w : C.Node) : C.resolventFactor e L ε δ ξ Q κ w =
      C.nodeFactor e L ε ((Fintype.card C.Node : ℝ) / δ) ξ Q (C.vtxWave κ) w := by
  rw [resolventFactor, nodeFactor, coordWeight_vtxWave, coordTail_vtxWave,
    ← div_eq_mul_inv (Fintype.card C.Node : ℝ) δ]

/-! ### The selected sets and the rank -/

variable (C) in
/-- **The selected sets** `𝒮_b = {Off(u) ⊔ Off(v) : (u, v) a selected neutral pair}`: the pairs of
a free child `u` of a node labelled neutral and its partner `v`. -/
def selSets (e : Fin (Fintype.card C.Node) ≃ C.Node) (lab : C.Node → Bool) :
    Finset (Finset (CoupleLeaf C.T C.T')) :=
  (C.selPairs e lab).image fun t ↦
    C.leavesBelow (C.child t.1 t.2) ∪ C.leavesBelow (C.child t.1 (C.partner e t.1 t.2))

variable (C) in
/-- The coefficient vector on `ℒ(C)_+` of the momentum map `∑_{𝔩 ∈ S} K_C(𝔩)`. -/
def setMomentum (S : Finset (CoupleLeaf C.T C.T')) : C.PosLeaf → ℤ :=
  fun p ↦ ∑ l ∈ S, C.leafCoeff l p

variable (C) in
/-- **The rank** `r = rank {∑_{𝔩 ∈ S} K_C(𝔩) : S ∈ 𝒮_b}` of the linear momentum maps (their
integer coefficient vectors, over `ℚ`). -/
def cutRank (e : Fin (Fintype.card C.Node) ≃ C.Node) (lab : C.Node → Bool) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ
    ((fun S ↦ fun p ↦ (C.setMomentum S p : ℚ)) '' (C.selSets e lab : Set _)))

variable (C) in
/-- **The good degree** `g = ∑_{𝔫 good} j_𝔫`. -/
def goodDeg (e : Fin (Fintype.card C.Node) ≃ C.Node) (lab : C.Node → Bool) : ℕ :=
  ∑ w, if lab w = true then 0 else C.nodeDeg e w

theorem goodDeg_eq_sum (lab : C.Node → Bool) :
    C.goodDeg e lab = ∑ a, if lab (e a) = true then 0 else C.groupDeg e a := by
  rw [goodDeg, ← Equiv.sum_comp e]
  rfl

/-- The momentum of a selected set is the mismatch row. -/
theorem setMomentum_selSet (he : e ∈ C.compatibleOrders) {t : C.Node × Fin 5}
    (hf : C.child t.1 t.2 ∈ C.freeSet (C.edgeEnum e)) :
    C.setMomentum (C.leavesBelow (C.child t.1 t.2) ∪
      C.leavesBelow (C.child t.1 (C.partner e t.1 t.2))) = C.selRow e t := by
  funext p
  have hdisj := C.disjoint_leavesBelow_child t.1 (partner_spec he hf).1.symm
  rw [setMomentum, sum_union hdisj, selRow, Pi.add_apply]
  rfl

theorem cutRank_eq_mismatchRank (he : e ∈ C.compatibleOrders) (lab : C.Node → Bool) :
    C.cutRank e lab = C.mismatchRank e lab := by
  have hset : ((fun S ↦ fun p ↦ (C.setMomentum S p : ℚ)) '' (C.selSets e lab : Set _)) =
      Set.range fun s : C.selPairs e lab ↦ fun p ↦ (C.selRow e s.1 p : ℚ) := by
    ext v
    constructor
    · rintro ⟨S, hS, rfl⟩
      obtain ⟨t, ht, rfl⟩ := mem_image.mp (mem_coe.mp hS)
      exact ⟨⟨t, ht⟩, by simp only [setMomentum_selSet he (mem_filter.mp ht).2.2]⟩
    · rintro ⟨⟨t, ht⟩, rfl⟩
      refine ⟨_, mem_coe.mpr (mem_image_of_mem _ ht), ?_⟩
      simp only [setMomentum_selSet he (mem_filter.mp ht).2.2]
  unfold cutRank mismatchRank
  rw [hset]

/-! ### The dichotomy -/

/-- **Nonresonant couples**: every nonempty piece of a couple with a nonresonant node has
`g + r ≥ 1`. -/
theorem one_le_goodDeg_add_cutRank (hd : 0 < d) (he : e ∈ C.compatibleOrders) {L ε R : ℝ}
    {k : Fin d → ℤ} {lab : C.Node → Bool} (hne : (C.pieceE e L ε R k lab).Nonempty)
    (hnr : ∃ w, ¬C.IsResonant d w) : 1 ≤ C.goodDeg e lab + C.cutRank e lab := by
  obtain ⟨κ, hκ⟩ := hne
  have hadm : ∀ w, lab w = true → C.IsDeg e w := fun w hw ↦
    isDeg_of_isNeutralAt he (((mem_filter.mp hκ).2 w).mpr hw)
  by_contra hlt
  have hzero : (∑ a, if lab (e a) then 0 else C.groupDeg e a) + C.mismatchRank e lab = 0 := by
    rw [← cutRank_eq_mismatchRank he, ← goodDeg_eq_sum]
    omega
  have hres := resCount_eq_of_zero he hd hadm hzero
  obtain ⟨w, hw⟩ := hnr
  have huniv : resSet d C = univ := eq_univ_of_card _ hres
  exact hw (C.mem_resSet.mp (huniv ▸ mem_univ w))

theorem kcoeff_add_eq_zero_of_momentum (hd : 0 < d) {u v : C.Vtx}
    (h : C.momentum d u + C.momentum d v = 0) : C.kcoeff u + C.kcoeff v = 0 := by
  classical
  have hev : ∀ (c : C.PosLeaf → ℤ) (κ : C.PosLeaf → Fin d → ℝ),
      C.realize d c κ = ∑ m, (c m : ℝ) • κ m := by
    intro c κ
    change (∑ m, (c m : ℝ) • LinearMap.proj m) κ = _
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply]
  rw [momentum_eq_realize, momentum_eq_realize, ← map_add] at h
  funext m
  have h2 := LinearMap.congr_fun h (Pi.single m fun _ ↦ (1 : ℝ))
  rw [hev, LinearMap.zero_apply] at h2
  have h3 := congrFun h2 ⟨0, hd⟩
  rw [Finset.sum_apply, sum_eq_single m (fun b _ hb ↦ by simp [hb]) (by simp)] at h3
  simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Pi.zero_apply,
    Int.cast_eq_zero] at h3
  simpa using h3

theorem kcoeff_eq_sum_freeSet' {m : ℕ} (f : Fin m ≃ C.Vtx) (v : C.Vtx) :
    C.kcoeff v = ∑ g ∈ C.freeSet f, C.coord f v g • C.kcoeff g := by
  rw [C.kcoeff_eq_sum_coord f v]
  exact (sum_subset (subset_univ _) fun g _ hg ↦ by
    rw [C.coord_eq_zero_of_notMem f hg, zero_smul]).symm

/-- If `K_C(u) + K_C(v) = 0` and `u` is free, then `c(v, g) = -[g = u]` on the free vertices. -/
theorem coord_eq_neg_of_add_eq_zero {m : ℕ} (f : Fin m ≃ C.Vtx) {u v : C.Vtx}
    (h : C.kcoeff u + C.kcoeff v = 0) {g : C.Vtx}
    (hg : g ∈ C.freeSet f) : C.coord f v g = -C.coord f u g := by
  refine C.coord_unique f (a := fun g ↦ C.coord f v g) (b := fun g ↦ -C.coord f u g) ?_ hg
  simp only [neg_smul, sum_neg_distrib]
  rw [← kcoeff_eq_sum_freeSet', ← kcoeff_eq_sum_freeSet']
  exact eq_neg_of_add_eq_zero_right h

/-- The pairs of a resonant labelling: `p = (1 0)(3 2)` on `0, 1, 2, 3`. -/
def pmate : Fin 5 → Fin 5 := ![1, 0, 3, 2, 4]

/-- **A resonant node** is degenerate, its partner pairs are the cancelling pairs, and the
mismatch rows of its free children vanish. -/
theorem resonant_structure (hd : 0 < d) (he : e ∈ C.compatibleOrders) {w : C.Node}
    (hw : C.IsResonant d w) :
    C.IsDeg e w ∧ ∀ i, C.child w i ∈ C.freeSet (C.edgeEnum e) →
      C.kcoeff (C.child w i) + C.kcoeff (C.child w (C.partner e w i)) = 0 := by
  classical
  obtain ⟨π, ⟨hs01, hm01⟩, ⟨hs23, hm23⟩⟩ := hw
  have hk01 := kcoeff_add_eq_zero_of_momentum hd hm01
  have hk23 := kcoeff_add_eq_zero_of_momentum hd hm23
  have hk : ∀ j : Fin 5, j ≠ 4 →
      C.kcoeff (C.child w (π j)) + C.kcoeff (C.child w (π (pmate j))) = 0 ∧
      (C.vtxSign (C.child w (π j)) : ℤ) + C.vtxSign (C.child w (π (pmate j))) = 0 := by
    intro j hj
    fin_cases j
    · exact ⟨hk01, hs01⟩
    · exact ⟨by rw [add_comm]; exact hk01, by rw [add_comm]; exact hs01⟩
    · exact ⟨hk23, hs23⟩
    · exact ⟨by rw [add_comm]; exact hk23, by rw [add_comm]; exact hs23⟩
    · exact absurd rfl hj
  -- a free child is not the fifth child, and its partner is its mate
  have hkey : ∀ i, C.child w i ∈ C.freeSet (C.edgeEnum e) → ∃ j : Fin 5, j ≠ 4 ∧ π j = i ∧
      C.partner e w i = π (pmate j) := by
    intro i hi
    obtain ⟨j, rfl⟩ := π.surjective i
    by_cases hj : j = 4
    · exfalso
      subst hj
      have hsum : C.kcoeff (C.nodeVtx w) = C.kcoeff (C.child w (π 4)) := by
        rw [kcoeff_nodeVtx, ← Equiv.sum_comp π (fun i ↦ C.kcoeff (C.child w i)),
          Fin.sum_univ_five]
        have h1 : C.kcoeff (C.child w (π 0)) + C.kcoeff (C.child w (π 1)) +
            C.kcoeff (C.child w (π 2)) + C.kcoeff (C.child w (π 3)) +
            C.kcoeff (C.child w (π 4)) = (C.kcoeff (C.child w (π 0)) +
              C.kcoeff (C.child w (π 1))) + (C.kcoeff (C.child w (π 2)) +
              C.kcoeff (C.child w (π 3))) + C.kcoeff (C.child w (π 4)) := by abel
        rw [h1, hk01, hk23, zero_add, zero_add]
      have hc := C.coord_unique (C.edgeEnum e)
        (a := fun g ↦ C.coord (C.edgeEnum e) (C.nodeVtx w) g)
        (b := fun g ↦ C.coord (C.edgeEnum e) (C.child w (π 4)) g)
        (by rw [← kcoeff_eq_sum_freeSet', ← kcoeff_eq_sum_freeSet', hsum]) hi
      have h0 : C.coord (C.edgeEnum e) (C.nodeVtx w) (C.child w (π 4)) = 0 :=
        coord_nodeVtx_child he hi
      have h1 : C.coord (C.edgeEnum e) (C.child w (π 4)) (C.child w (π 4)) = 1 := by
        simp only [C.coord_of_mem _ hi, ↓reduceIte]
      have h01 : (0 : ℤ) = 1 := by
        have := hc
        rw [h0, h1] at this
        exact this
      exact absurd h01 (by decide)
    · refine ⟨j, hj, rfl, ?_⟩
      have hmate := (hk j hj).1
      have hc := coord_eq_neg_of_add_eq_zero (C.edgeEnum e) hmate hi
      have h1 : C.coord (C.edgeEnum e) (C.child w (π (pmate j))) (C.child w (π j)) = -1 := by
        rw [hc]
        simp only [C.coord_of_mem _ hi, ↓reduceIte]
      have hne : π (pmate j) ≠ π j := fun h ↦ by
        have := π.injective h
        fin_cases j <;> simp_all [pmate]
      by_contra hp
      have h2 := coord_child_child he hi (π (pmate j))
      have hp' : π (pmate j) ≠ C.partner e w (π j) := Ne.symm hp
      simp only [hne, hp', ↓reduceIte, h1] at h2
      exact absurd h2 (by decide)
  refine ⟨⟨fun i i' hi hi' hne hpp ↦ ?_, fun i hi ↦ ?_⟩, fun i hi ↦ ?_⟩
  · obtain ⟨j, hj, rfl, hp⟩ := hkey i hi
    obtain ⟨j', hj', rfl, hp'⟩ := hkey i' hi'
    rw [hp, hp'] at hpp
    have h1 := π.injective hpp
    have h2 : j = j' := by
      fin_cases j <;> fin_cases j' <;> simp_all [pmate]
    exact hne (by rw [h2])
  · obtain ⟨j, hj, rfl, hp⟩ := hkey i hi
    rw [hp]
    have := (hk j hj).2
    linarith
  · obtain ⟨j, hj, rfl, hp⟩ := hkey i hi
    rw [hp]
    exact (hk j hj).1

/-- At a resonant node the mismatches vanish identically. -/
theorem mismatch_eq_zero_of_resonant (hd : 0 < d) (he : e ∈ C.compatibleOrders) {w : C.Node}
    (hw : C.IsResonant d w) {i : Fin 5} (hi : C.child w i ∈ C.freeSet (C.edgeEnum e))
    (X : C.Vtx → Fin d → ℤ) : C.mismatch e X w i = 0 := by
  have h0 := (resonant_structure hd he hw).2 i hi
  have hc : ∀ g ∈ C.freeSet (C.edgeEnum e), C.coord (C.edgeEnum e) (C.child w i) g +
      C.coord (C.edgeEnum e) (C.child w (C.partner e w i)) g = 0 := by
    intro g hg
    rw [coord_eq_neg_of_add_eq_zero (C.edgeEnum e) h0 hg]
    ring
  simp only [mismatch, coordWave, ← sum_add_distrib, ← add_smul]
  exact sum_eq_zero fun g hg ↦ by rw [hc g hg, zero_smul]

/-- **Fully resonant couples**: every nonempty piece has `g = r = 0`. -/
theorem goodDeg_eq_zero_and_cutRank_eq_zero (hd : 0 < d) (he : e ∈ C.compatibleOrders)
    {L ε R : ℝ} (hε : 0 < ε) {k : Fin d → ℤ} {lab : C.Node → Bool}
    (hne : (C.pieceE e L ε R k lab).Nonempty) (hres : ∀ w, C.IsResonant d w) :
    C.goodDeg e lab = 0 ∧ C.cutRank e lab = 0 := by
  obtain ⟨κ, hκ⟩ := hne
  have hneu : ∀ w, C.IsNeutralAt e L ε (C.vtxWave κ.1) w := by
    intro w
    rw [isNeutralAt_iff he]
    by_cases h0 : C.nodeDeg e w = 0
    · exact Or.inl h0
    · refine Or.inr ⟨(resonant_structure hd he (hres w)).1, ?_⟩
      have hz : ∀ u : C.FreeChild e w, sqNorm (freq L (C.mismatch e (C.vtxWave κ.1) w u.1)) = 0 :=
        fun u ↦ by
          rw [mismatch_eq_zero_of_resonant hd he (hres w) u.2]
          simp [sqNorm, freq]
      rw [sum_congr rfl fun u _ ↦ hz u, sum_const_zero]
      exact hε
  have hlab : ∀ w, lab w = true := fun w ↦ ((mem_filter.mp hκ).2 w).mp (hneu w)
  refine ⟨sum_eq_zero fun w _ ↦ by simp [hlab w], ?_⟩
  rw [cutRank_eq_mismatchRank he]
  unfold mismatchRank
  have hspan : Submodule.span ℚ (Set.range fun s : C.selPairs e lab ↦
      fun p ↦ (C.selRow e s.1 p : ℚ)) = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨s, rfl⟩
    obtain ⟨-, hl, hf⟩ := mem_filter.mp s.2
    have h0 := (resonant_structure hd he (hres s.1.1)).2 s.1.2 hf
    funext p
    have := congrFun h0 p
    simp only [selRow, Pi.add_apply, Pi.zero_apply] at this ⊢
    exact_mod_cast this
  rw [hspan, finrank_bot]

end Couple

end WaveTurbulence
