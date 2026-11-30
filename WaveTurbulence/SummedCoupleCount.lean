/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.CutRankDichotomy

/-!
# Summing the cut-rank weights over coupling maps

The sum over coupling maps in the proof of Proposition 3.16 (summed couple estimate) of the paper
(the display before eq. (3.36)), for fixed trees and a fixed node-time order.

* `sum_coupleFinset_le`: a nonnegative sum over `𝒞_{n₁,n₂}^{η,η',ι,ι'}` is at most the sum over
  pairs of trees and their coupling maps.
* `compatibleOrders_withσ`: the node-time orders depend only on the trees.
* `sum_couplingMaps_cutWeight_le`: for fixed trees and a fixed node-time order, summing the weights
  `ε^{θ(g+r)}` of the admissible labellings over the coupling maps of the nonresonant couples
  gives at most `2^n |Pat| S_n(ε)`. Here `|Pat| = 2^{5n} 5^{5n}` counts the patterns of
  selected pairs, and `S_n(ε) = ∑_{h=1}^{4n} (2n+2)^{2h} (h+1)! ε^{θh}`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree Finset

open Classical in
/-- A nonnegative sum over couples is at most the sum over trees and coupling maps. -/
theorem sum_coupleFinset_le {n₁ n₂ : ℕ} {η η' : Fin 2} {ι ι' : ℤˣ} (f : Couple → ℝ)
    (hf : ∀ C, 0 ≤ f C) :
    ∑ C ∈ coupleFinset n₁ n₂ η η' ι ι', f C ≤
      ∑ p ∈ treesFinset n₁ ι η ×ˢ treesFinset n₂ ι' η',
        ∑ σ : {σ : CoupleLeaf p.1 p.2 → CoupleLeaf p.1 p.2 // IsCouplingMap σ},
          f ⟨p.1, p.2, σ.1, σ.2⟩ := by
  classical
  set D := coupleFinset n₁ n₂ η η' ι ι'
  set s := treesFinset n₁ ι η ×ˢ treesFinset n₂ ι' η'
  let CM : s → Type := fun p ↦ {σ : CoupleLeaf p.1.1 p.1.2 → CoupleLeaf p.1.1 p.1.2 //
    IsCouplingMap σ}
  let Φ : (Σ p : s, CM p) → Couple := fun x ↦ ⟨x.1.1.1, x.1.1.2, x.2.1, x.2.2⟩
  let g : D → (Σ p : s, CM p) := fun C ↦ ⟨⟨(C.1.T, C.1.T'), by
    obtain ⟨hT, hT'⟩ := mem_coupleFinset.mp C.2
    exact mem_product.mpr ⟨mem_treesFinset.mpr hT, mem_treesFinset.mpr hT'⟩⟩,
    ⟨C.1.σ, C.1.isCouplingMap⟩⟩
  have hΦg : ∀ C : D, Φ (g C) = C.1 := fun C ↦ rfl
  have hg : Function.Injective g := fun C C' h ↦ Subtype.ext (by
    rw [← hΦg C, ← hΦg C', h])
  calc ∑ C ∈ D, f C = ∑ C : D, f (Φ (g C)) := by
        rw [← sum_coe_sort D]
    _ = ∑ x ∈ univ.image g, f (Φ x) := by
        rw [sum_image fun a _ b _ h ↦ hg h]
    _ ≤ ∑ x : Σ p : s, CM p, f (Φ x) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ ↦ hf _
    _ = ∑ p : s, ∑ σ : CM p, f (Φ ⟨p, σ⟩) := Fintype.sum_sigma _
    _ = ∑ p ∈ s, ∑ σ : {σ : CoupleLeaf p.1 p.2 → CoupleLeaf p.1 p.2 // IsCouplingMap σ},
          f ⟨p.1, p.2, σ.1, σ.2⟩ := by
        rw [← sum_coe_sort s]

namespace Couple

theorem compatibleOrders_withσ (C : Couple) (σ : C.CouplingMaps) :
    (C.withσ σ).compatibleOrders = C.compatibleOrders := by
  ext f
  constructor
  · intro hf
    have h1 := (Finset.mem_filter.mp hf).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b hab ↦ h1 a b (by
      rcases a with a | a <;> rcases b with b | b <;> exact hab)⟩
  · intro hf
    have h1 := (Finset.mem_filter.mp hf).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b hab ↦ h1 a b (by
      rcases a with a | a <;> rcases b with b | b <;> exact hab)⟩

theorem card_compatibleOrders_le (C : Couple) :
    C.compatibleOrders.card ≤ (Fintype.card C.Node).factorial := by
  classical
  calc C.compatibleOrders.card ≤ (univ : Finset (Fin (Fintype.card C.Node) ≃ C.Node)).card :=
        card_le_univ _
    _ = (Fintype.card C.Node).factorial := by
        rw [card_univ, Fintype.card_equiv (Fintype.equivFinOfCardEq rfl).symm, Fintype.card_fin]

/-- The cut complexity `h = g + r` of a labelling. -/
def cutComplexity (C : Couple) (e : Fin (Fintype.card C.Node) ≃ C.Node) (lab : C.Node → Bool) :
    ℕ :=
  (∑ a, if lab (e a) then 0 else C.groupDeg e a) + C.mismatchRank e lab

open Classical in
/-- The weight `∑_λ ε^{θ h(λ)}` over the admissible labellings. -/
def cutWeight (C : Couple) (e : Fin (Fintype.card C.Node) ≃ C.Node) (θ ε : ℝ) : ℝ :=
  ∑ lab : C.Node → Bool,
    if ∀ w, lab w = true → C.IsDeg e w then ε ^ (θ * C.cutComplexity e lab) else 0

/-- The complexity series `S_n(ε) = ∑_{h=1}^{4n} (2n+2)^{2h} (h+1)! ε^{θh}`. -/
def complexitySeries (n : ℕ) (θ ε : ℝ) : ℝ :=
  ∑ h ∈ Icc 1 (4 * n), ((2 * n + 2 : ℕ) : ℝ) ^ (2 * h) * (h + 1).factorial * ε ^ (θ * h)

theorem complexitySeries_nonneg (n : ℕ) (θ : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ complexitySeries n θ ε :=
  sum_nonneg fun h _ ↦ by positivity

theorem patRank_le (C : Couple) (sel : Finset (C.Node × Fin 5)) (par : C.Node → Fin 5 → Fin 5)
    (σ : C.CouplingMaps) : patRank C sel par σ ≤ sel.card := by
  unfold patRank
  calc Module.finrank ℚ (Submodule.span ℚ
        (Set.range fun t : sel ↦ fun m ↦ (patRow par σ t.1 m : ℚ)))
      ≤ Fintype.card sel := finrank_range_le_card _
    _ = sel.card := Fintype.card_coe sel

open Classical in
/-- **The rank sum for one pattern**: for a valid pattern with `s ≤ 2n` pairs,
`∑_σ [h_σ ≥ 1] ε^{θ h_σ} ≤ S_n(ε)` with `h_σ = 2n - s + r_σ`. -/
theorem sum_couplingMaps_pattern_le (C : Couple) {sel : Finset (C.Node × Fin 5)}
    {par : C.Node → Fin 5 → Fin 5} (hv : C.ValidPat sel par)
    (hs : sel.card ≤ 2 * Fintype.card C.Node) {θ ε : ℝ} (hε : 0 < ε) :
    ∑ σ : C.CouplingMaps, (if 1 ≤ 2 * Fintype.card C.Node - sel.card + patRank C sel par σ then
      ε ^ (θ * ((2 * Fintype.card C.Node - sel.card + patRank C sel par σ : ℕ) : ℝ)) else 0) ≤
      complexitySeries (Fintype.card C.Node) θ ε := by
  classical
  set n := Fintype.card C.Node
  set s := sel.card
  set F : ℕ → ℝ := fun r ↦ if 1 ≤ 2 * n - s + r then
    ε ^ (θ * ((2 * n - s + r : ℕ) : ℝ)) else 0
  have hF0 : ∀ r, 0 ≤ F r := fun r ↦ by simp only [F]; split_ifs <;> positivity
  -- group the coupling maps by their rank
  have hgroup : ∑ σ : C.CouplingMaps, F (patRank C sel par σ) =
      ∑ r ∈ range (s + 1),
        (univ.filter fun σ : C.CouplingMaps ↦ patRank C sel par σ = r).card * F r := by
    rw [← sum_fiberwise_of_maps_to (g := fun σ ↦ patRank C sel par σ) (t := range (s + 1))
      fun σ _ ↦ mem_range.mpr (Nat.lt_succ_of_le (patRank_le C sel par σ))]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [sum_congr rfl fun σ hσ ↦ by rw [(mem_filter.mp hσ).2], sum_const, nsmul_eq_mul]
  have hcount : ∀ r, ((univ.filter fun σ : C.CouplingMaps ↦ patRank C sel par σ = r).card : ℝ) ≤
      ((s + 1) ^ 2 + 1) ^ r * (2 * n + 1 - (s + 1 - r) + 1).factorial := by
    intro r
    have h := card_patRank_eq_le hv r
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    exact_mod_cast h
  calc ∑ σ : C.CouplingMaps, F (patRank C sel par σ)
      = ∑ r ∈ range (s + 1), (univ.filter fun σ : C.CouplingMaps ↦
          patRank C sel par σ = r).card * F r := hgroup
    _ ≤ ∑ r ∈ range (s + 1), ((((s + 1) ^ 2 + 1) ^ r *
          (2 * n + 1 - (s + 1 - r) + 1).factorial : ℕ) : ℝ) * F r :=
        sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast hcount r) (hF0 r)
    _ ≤ ∑ r ∈ range (s + 1), (if 1 ≤ 2 * n - s + r then
          ((2 * n + 2 : ℕ) : ℝ) ^ (2 * (2 * n - s + r)) * ((2 * n - s + r + 1).factorial : ℝ) *
            ε ^ (θ * ((2 * n - s + r : ℕ) : ℝ)) else 0) := by
        refine sum_le_sum fun r hr ↦ ?_
        have hrs : r ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hr)
        simp only [F]
        split_ifs with h1
        · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hfact : 2 * n + 1 - (s + 1 - r) + 1 = 2 * n - s + r + 1 := by omega
          rw [hfact, Nat.cast_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hbase : (s + 1) ^ 2 + 1 ≤ (2 * n + 2) ^ 2 := by nlinarith
          have h2 : ((s + 1) ^ 2 + 1) ^ r ≤ (2 * n + 2) ^ (2 * (2 * n - s + r)) :=
            calc ((s + 1) ^ 2 + 1) ^ r ≤ ((2 * n + 2) ^ 2) ^ r := Nat.pow_le_pow_left hbase r
              _ = (2 * n + 2) ^ (2 * r) := by rw [← pow_mul]
              _ ≤ (2 * n + 2) ^ (2 * (2 * n - s + r)) :=
                  Nat.pow_le_pow_right (by omega) (by omega)
          exact_mod_cast h2
        · rw [mul_zero]
    _ ≤ complexitySeries n θ ε := by
        unfold complexitySeries
        rw [← sum_filter]
        rw [← sum_image (s := (range (s + 1)).filter fun r ↦ 1 ≤ 2 * n - s + r)
          (g := fun r ↦ 2 * n - s + r)
          (f := fun h : ℕ ↦ ((2 * n + 2 : ℕ) : ℝ) ^ (2 * h) * ((h + 1).factorial : ℝ) *
            ε ^ (θ * (h : ℝ)))
          fun a _ b _ hab ↦ by simpa using hab]
        refine sum_le_sum_of_subset_of_nonneg ?_ fun h _ _ ↦ by positivity
        intro h hh
        obtain ⟨r, hr, rfl⟩ := mem_image.mp hh
        obtain ⟨hr1, hr2⟩ := mem_filter.mp hr
        have := Nat.lt_succ_iff.mp (mem_range.mp hr1)
        exact mem_Icc.mpr ⟨hr2, by omega⟩

open Classical in
/-- **The cut weights summed over coupling maps**, for fixed trees and a fixed node-time order:
`∑_σ [C_σ nonresonant] ∑_λ ε^{θ h(λ)} ≤ 200000^n S_n(ε)` (`200000 = 2 · 2^5 · 5^5` counts the
labels, selected sets and partner functions per node). -/
theorem sum_couplingMaps_cutWeight_le (C : Couple) {d : ℕ} (hd : 0 < d)
    {e : Fin (Fintype.card C.Node) ≃ C.Node} (he : e ∈ C.compatibleOrders) {θ ε : ℝ}
    (hε : 0 < ε) :
    ∑ σ : C.CouplingMaps, (if resCount d (C.withσ σ) ≠ Fintype.card C.Node then
      (C.withσ σ).cutWeight e θ ε else 0) ≤
      (200000 : ℝ) ^ Fintype.card C.Node * complexitySeries (Fintype.card C.Node) θ ε := by
  -- the pattern terms
  set T : (C.Node → Bool) → (Finset (C.Node × Fin 5) × (C.Node → Fin 5 → Fin 5)) →
      C.CouplingMaps → ℝ := fun _ p σ ↦
    if C.ValidPat p.1 p.2 ∧ p.1.card ≤ 2 * Fintype.card C.Node then
      (if 1 ≤ 2 * Fintype.card C.Node - p.1.card + patRank C p.1 p.2 σ then
        ε ^ (θ * ((2 * Fintype.card C.Node - p.1.card + patRank C p.1 p.2 σ : ℕ) : ℝ)) else 0)
    else 0
  have hT0 : ∀ lab p σ, 0 ≤ T lab p σ := fun lab p σ ↦ by
    simp only [T]
    split_ifs <;> positivity
  have hpt : ∀ σ : C.CouplingMaps, (if resCount d (C.withσ σ) ≠ Fintype.card C.Node then
      (C.withσ σ).cutWeight e θ ε else 0) ≤ ∑ lab : C.Node → Bool, ∑ p, T lab p σ := by
    intro σ
    have hcardσ : Fintype.card (C.withσ σ).Node = Fintype.card C.Node := rfl
    have he' : e ∈ (C.withσ σ).compatibleOrders := by
      rw [compatibleOrders_withσ]
      exact he
    split_ifs with hres
    · unfold cutWeight
      refine sum_le_sum fun lab _ ↦ ?_
      split_ifs with hadm
      · have hv : C.ValidPat ((C.withσ σ).selPairs e lab) ((C.withσ σ).partner e) :=
          validPat_selPairs he' hadm
        have hgs : ((C.withσ σ).selPairs e lab).card +
            (∑ a, if lab (e a) then 0 else (C.withσ σ).groupDeg e a) = 2 * Fintype.card C.Node :=
          card_selPairs_add_good (C := C.withσ σ) hd he' lab
        have hsel : ((C.withσ σ).selPairs e lab).card ≤ 2 * Fintype.card C.Node := by omega
        have hr := mismatchRank_withσ C σ he' lab
        have hgood : (∑ a, if lab (e a) then 0 else (C.withσ σ).groupDeg e a) =
            2 * Fintype.card C.Node - ((C.withσ σ).selPairs e lab).card :=
          Nat.eq_sub_of_add_eq' hgs
        have hcc : (C.withσ σ).cutComplexity e lab = 2 * Fintype.card C.Node -
            ((C.withσ σ).selPairs e lab).card +
              patRank C ((C.withσ σ).selPairs e lab) ((C.withσ σ).partner e) σ := by
          unfold cutComplexity
          rw [hr]
          exact congrArg (· + patRank C ((C.withσ σ).selPairs e lab) ((C.withσ σ).partner e) σ)
            hgood
        have hpos : 1 ≤ 2 * Fintype.card C.Node - ((C.withσ σ).selPairs e lab).card +
            patRank C ((C.withσ σ).selPairs e lab) ((C.withσ σ).partner e) σ := by
          by_contra h0
          push Not at h0
          have hz : (C.withσ σ).cutComplexity e lab = 0 := by rw [hcc]; omega
          exact hres ((resCount_eq_of_zero he' hd hadm hz).trans hcardσ)
        refine le_trans ?_ (single_le_sum (f := fun p ↦ T lab p σ) (fun p _ ↦ hT0 lab p σ)
          (mem_univ (((C.withσ σ).selPairs e lab), ((C.withσ σ).partner e))))
        have hcond : C.ValidPat ((C.withσ σ).selPairs e lab) ((C.withσ σ).partner e) ∧
            ((C.withσ σ).selPairs e lab).card ≤ 2 * Fintype.card C.Node := ⟨hv, hsel⟩
        simp only [T]
        split_ifs with h1 h2
        · exact le_of_eq (congrArg (fun x : ℕ ↦ ε ^ (θ * (x : ℝ))) hcc)
        · exact absurd hpos h2
        · exact absurd hcond h1
      · exact sum_nonneg fun p _ ↦ hT0 lab p σ
    · exact sum_nonneg fun lab _ ↦ sum_nonneg fun p _ ↦ hT0 lab p σ
  have hpat : ∀ lab p, ∑ σ : C.CouplingMaps, T lab p σ ≤
      complexitySeries (Fintype.card C.Node) θ ε := by
    intro lab p
    by_cases hp : C.ValidPat p.1 p.2 ∧ p.1.card ≤ 2 * Fintype.card C.Node
    · simp only [T]
      simp_rw [ite_eq_left_of_eq_true _ _ (eq_true hp)]
      exact sum_couplingMaps_pattern_le C hp.1 hp.2 hε
    · simp only [T]
      simp_rw [ite_eq_right_of_eq_false _ _ (eq_false hp)]
      rw [sum_const_zero]
      exact complexitySeries_nonneg (Fintype.card C.Node) θ hε.le
  calc ∑ σ : C.CouplingMaps, (if resCount d (C.withσ σ) ≠ Fintype.card C.Node then
        (C.withσ σ).cutWeight e θ ε else 0)
      ≤ ∑ σ : C.CouplingMaps, ∑ lab : C.Node → Bool, ∑ p, T lab p σ := sum_le_sum fun σ _ ↦ hpt σ
    _ = ∑ lab : C.Node → Bool, ∑ p, ∑ σ : C.CouplingMaps, T lab p σ := by
        rw [sum_comm]
        exact sum_congr rfl fun lab _ ↦ sum_comm
    _ ≤ ∑ _lab : C.Node → Bool, ∑ _p : Finset (C.Node × Fin 5) × (C.Node → Fin 5 → Fin 5),
          complexitySeries (Fintype.card C.Node) θ ε :=
        sum_le_sum fun lab _ ↦ sum_le_sum fun p _ ↦ hpat lab p
    _ = (200000 : ℝ) ^ Fintype.card C.Node * complexitySeries (Fintype.card C.Node) θ ε := by
        rw [sum_const, sum_const, card_univ, card_univ, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc]
        congr 1
        have hc : Fintype.card (C.Node → Bool) *
            Fintype.card (Finset (C.Node × Fin 5) × (C.Node → Fin 5 → Fin 5)) =
            200000 ^ Fintype.card C.Node := by
          rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_prod, Fintype.card_finset,
            Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin]
          rw [mul_comm (Fintype.card C.Node) 5, pow_mul, ← mul_pow, ← mul_pow]
          norm_num
        exact_mod_cast hc

end Couple

end WaveTurbulence
