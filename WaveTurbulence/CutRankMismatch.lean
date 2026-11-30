/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.CutRankFamily
public import WaveTurbulence.SignRule
public import WaveTurbulence.PivotCount
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The mismatch volume

This file proves the volume bound from the rank constraints in the proof of Lemma 3.13 (global
resolvent bound) of the paper.

For a labelling `λ` whose neutral nodes are degenerate, the *selected pairs* are the free
children `(𝔫, i)` of the neutral nodes. Their mismatch rows are
`G_{𝔫,i} = K_C(𝔫ᵢ) + K_C(𝔫_{p(i)})` (`Couple.selRow`), with coefficients in `ℤ^{ℒ(C)_+}`.
* `r = Couple.mismatchRank e λ` is the rank of these rows over `ℚ`.
* `sum_selRow`: each row has entry sum `ι_{𝔫ᵢ} + ι_{𝔫_{p(i)}} = 0`, while the root row has
  entry sum `±1`. Hence `r` independent mismatch rows together with the root row are
  independent.
* `card_piece_le`: on the piece `𝒟^λ` all selected mismatches have coordinates `< ε^{1/2}`
  after scaling by `L⁻¹`. Hence `L^{-2nd} |𝒟^λ| ≤ (2R+3)^{d(2n-r)} (2√ε + 1/L)^{dr}`.
* `piece_le_mismatch`: `F_λ ≤ (B_Q/ν)^n (2R+3)^{d(2n-r)} (2√ε + 1/L)^{dr}`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree Finset Torus MeasureTheory
open scoped NNReal

namespace Couple

variable (C : Couple) {d : ℕ} (e : Fin (Fintype.card C.Node) ≃ C.Node)

/-- The selected pairs: the free children of the nodes labelled neutral. -/
def selPairs (lab : C.Node → Bool) : Finset (C.Node × Fin 5) :=
  univ.filter fun s ↦ lab s.1 = true ∧ C.child s.1 s.2 ∈ C.freeSet (C.edgeEnum e)

/-- The mismatch row `G_{𝔫,i} = K_C(𝔫ᵢ) + K_C(𝔫_{p(i)})`. -/
def selRow (s : C.Node × Fin 5) : C.PosLeaf → ℤ :=
  C.kcoeff (C.child s.1 s.2) + C.kcoeff (C.child s.1 (C.partner e s.1 s.2))

/-- The mismatch rank `r`: the rank over `ℚ` of the selected mismatch rows. -/
def mismatchRank (lab : C.Node → Bool) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ
    (Set.range fun s : C.selPairs e lab ↦ fun p ↦ (C.selRow e s.1 p : ℚ)))

variable {C e}

/-- The sum functional `v ↦ ∑_p v(p)`. -/
def sumFun (ι : Type*) [Fintype ι] : (ι → ℚ) →ₗ[ℚ] ℚ := ∑ p, LinearMap.proj p

theorem sumFun_apply {ι : Type*} [Fintype ι] (v : ι → ℚ) : sumFun ι v = ∑ p, v p := by
  simp [sumFun]

theorem sum_selRow {n₁ n₂ : ℕ} {ι₁ ι₂ : ℤˣ} {η₁ η₂ : Fin 2} (hT : C.T ∈ trees n₁ ι₁ η₁)
    (hT' : C.T' ∈ trees n₂ ι₂ η₂) {lab : C.Node → Bool}
    (hdeg : ∀ w, lab w = true → C.IsDeg e w) {s : C.Node × Fin 5} (hs : s ∈ C.selPairs e lab) :
    ∑ p, C.selRow e s p = 0 := by
  obtain ⟨hl, hf⟩ := (mem_filter.mp hs).2
  simp only [selRow, Pi.add_apply, sum_add_distrib, C.sum_kcoeff hT hT']
  rw [(hdeg s.1 hl).2 s.2 hf]
  ring

/-- The rank is at most `2n`. -/
theorem mismatchRank_le {n₁ n₂ : ℕ} {ι₁ ι₂ : ℤˣ} {η₁ η₂ : Fin 2} (hT : C.T ∈ trees n₁ ι₁ η₁)
    (hT' : C.T' ∈ trees n₂ ι₂ η₂) {lab : C.Node → Bool}
    (hdeg : ∀ w, lab w = true → C.IsDeg e w) :
    C.mismatchRank e lab ≤ 2 * Fintype.card C.Node := by
  classical
  set rows := fun s : C.selPairs e lab ↦ fun p ↦ (C.selRow e s.1 p : ℚ)
  set ρ : C.PosLeaf → ℚ := fun p ↦ (C.kcoeff C.rootL p : ℚ)
  set W := Submodule.span ℚ (Set.range rows)
  have hW : W ≤ LinearMap.ker (sumFun C.PosLeaf) := by
    rw [Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, sumFun_apply, rows]
    exact_mod_cast sum_selRow hT hT' hdeg s.2
  have hρ : ρ ∉ W := by
    intro h
    have h1 := hW h
    simp only [LinearMap.mem_ker, sumFun_apply, ρ] at h1
    have h2 : ∑ p, C.kcoeff C.rootL p = (C.vtxSign C.rootL : ℤ) := C.sum_kcoeff hT hT' _
    have h3 : ((∑ p, C.kcoeff C.rootL p : ℤ) : ℚ) = 0 := by exact_mod_cast h1
    rw [h2] at h3
    rcases Int.units_eq_one_or (C.vtxSign C.rootL) with h | h <;> rw [h] at h3 <;> norm_num at h3
  -- a basis of `W` together with `ρ` is independent
  obtain ⟨κ', a, ha, hspan, hli⟩ := exists_linearIndependent' ℚ rows
  have : Finite κ' := Finite.of_injective a ha
  have := Fintype.ofFinite κ'
  have hcard : Fintype.card κ' = C.mismatchRank e lab := by
    have h1 := finrank_span_eq_card hli
    rw [hspan] at h1
    exact h1.symm
  have hli' : LinearIndependent ℚ (fun o : Option κ' ↦ o.elim ρ (rows ∘ a)) := by
    rw [linearIndependent_option]
    refine ⟨hli, ?_⟩
    change ρ ∉ Submodule.span ℚ (Set.range (rows ∘ a))
    rw [hspan]
    exact hρ
  have := hli'.fintype_card_le_finrank
  rw [Fintype.card_option, hcard, Module.finrank_fintype_fun_eq_card, card_posLeaf] at this
  omega

/-- **Mismatch volume**: `L^{-2nd} |𝒟^λ| ≤ (2R+3)^{d(2n-r)} (2√ε + 1/L)^{dr}`. -/
theorem card_piece_le {n₁ n₂ : ℕ} {ι₁ ι₂ : ℤˣ} {η₁ η₂ : Fin 2} (hT : C.T ∈ trees n₁ ι₁ η₁)
    (hT' : C.T' ∈ trees n₂ ι₂ η₂) {L ε R : ℝ} (hL : 1 ≤ L)
    (hε : 0 < ε) (hR : 0 ≤ R) (k : Fin d → ℤ) {lab : C.Node → Bool}
    (hdeg : ∀ w, lab w = true → C.IsDeg e w) :
    (L ^ (2 * Fintype.card C.Node * d))⁻¹ * (C.piece e L ε R k lab).card ≤
      (2 * R + 3) ^ (d * (2 * Fintype.card C.Node - C.mismatchRank e lab)) *
        (2 * Real.sqrt ε + 1 / L) ^ (d * C.mismatchRank e lab) := by
  classical
  have hL0 : 0 < L := by linarith
  have hr : C.mismatchRank e lab ≤ 2 * Fintype.card C.Node := mismatchRank_le hT hT' hdeg
  obtain ⟨r, hrdef⟩ : ∃ r, r = C.mismatchRank e lab := ⟨_, rfl⟩
  rw [← hrdef] at hr ⊢
  obtain ⟨κ', a, ha, hspan, hli⟩ := exists_linearIndependent' ℚ
    (fun s : C.selPairs e lab ↦ fun p ↦ (C.selRow e s.1 p : ℚ))
  have : Finite κ' := Finite.of_injective a ha
  have := Fintype.ofFinite κ'
  have hcard : Fintype.card κ' = r := by
    have h1 := finrank_span_eq_card hli
    rw [hspan] at h1
    rw [hrdef]
    exact h1.symm
  obtain ⟨eqv⟩ : Nonempty (κ' ≃ Fin r) := ⟨Fintype.equivFinOfCardEq hcard⟩
  -- the integer rows: the root row and `r` independent mismatch rows
  obtain ⟨h, hhdef⟩ : ∃ h : Fin (r + 1) → C.PosLeaf → ℤ,
      h = Fin.cons (C.kcoeff C.rootL) fun i ↦ C.selRow e (a (eqv.symm i)).1 := ⟨_, rfl⟩
  have hli2 : LinearIndependent ℚ (fun i p ↦ (h i p : ℚ)) := by
    have heq : (fun i p ↦ (h i p : ℚ)) = Fin.cons (fun p ↦ (C.kcoeff C.rootL p : ℚ))
        (((fun s : C.selPairs e lab ↦ fun p ↦ (C.selRow e s.1 p : ℚ)) ∘ a) ∘ eqv.symm) := by
      funext i p
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [hhdef]
      · simp [hhdef]
    rw [heq, linearIndependent_finCons]
    refine ⟨hli.comp _ eqv.symm.injective, ?_⟩
    rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, hspan]
    intro hmem
    have hW : Submodule.span ℚ (Set.range fun s : C.selPairs e lab ↦ fun p ↦
        (C.selRow e s.1 p : ℚ)) ≤ LinearMap.ker (sumFun C.PosLeaf) := by
      rw [Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, sumFun_apply]
      exact_mod_cast sum_selRow hT hT' hdeg s.2
    have h1 := hW hmem
    simp only [LinearMap.mem_ker, sumFun_apply] at h1
    have h2 : ∑ p, C.kcoeff C.rootL p = (C.vtxSign C.rootL : ℤ) := C.sum_kcoeff hT hT' _
    have h3 : ((∑ p, C.kcoeff C.rootL p : ℤ) : ℚ) = 0 := by exact_mod_cast h1
    rw [h2] at h3
    rcases Int.units_eq_one_or (C.vtxSign C.rootL) with h | h <;> rw [h] at h3 <;> norm_num at h3
  -- the allowed row values
  obtain ⟨small, hsmalldef⟩ : ∃ small : Finset (Fin d → ℤ),
      small = Fintype.piFinset fun _ ↦ Icc ⌈-(Real.sqrt ε * L)⌉ ⌊Real.sqrt ε * L⌋ := ⟨_, rfl⟩
  obtain ⟨V, hVdef⟩ : ∃ V : Fin (r + 1) → Finset (Fin d → ℤ), V = Fin.cons {k} fun _ ↦ small :=
    ⟨_, rfl⟩
  have hT_mem : ∀ κ ∈ (C.piece e L ε R k lab).map ⟨Subtype.val, Subtype.val_injective⟩,
      (∀ p, κ p ∈ ballFinset L R d) ∧ ∀ i, ∑ p, h i p • κ p ∈ V i := by
    intro κ hκ
    obtain ⟨κ₀, hκ₀, rfl⟩ := mem_map.mp hκ
    obtain ⟨hb, hlab⟩ := mem_filter.mp hκ₀
    refine ⟨fun p ↦ by
      simp only [Couple.boundedDecos, mem_subtype, Fintype.mem_piFinset] at hb
      exact hb p, fun i ↦ ?_⟩
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [hhdef, hVdef, Fin.cons_zero, mem_singleton]
      exact vtxWave_rootL_of_mem C κ₀
    · simp only [hhdef, hVdef, Fin.cons_succ]
      have hsel := (a (eqv.symm j)).2
      obtain ⟨hl, hf⟩ := (mem_filter.mp hsel).2
      have hneu := ((hlab (a (eqv.symm j)).1.1).mpr hl).2 (a (eqv.symm j)).1.2 hf
      have hval : ∑ p, C.selRow e (a (eqv.symm j)).1 p • κ₀.1 p =
          C.mismatch e (C.vtxWave κ₀.1) (a (eqv.symm j)).1.1 (a (eqv.symm j)).1.2 := by
        simp only [selRow, mismatch, coordWave_vtxWave, vtxWave, Pi.add_apply, add_smul,
          sum_add_distrib]
      change ∑ p, C.selRow e (a (eqv.symm j)).1 p • κ₀.1 p ∈ small
      rw [hval, hsmalldef, Fintype.mem_piFinset]
      intro c
      have hc := hneu c
      rw [abs_lt, lt_div_iff₀ hL0, div_lt_iff₀ hL0] at hc
      rw [mem_Icc]
      constructor
      · exact Int.ceil_le.mpr (by linarith [hc.1])
      · exact Int.le_floor.mpr (by linarith [hc.2])
  have hcount := card_le_of_rows h hli2 (ballFinset L R d) V _ hT_mem
  rw [card_map, card_posLeaf] at hcount
  -- the cardinalities
  have hball : ((ballFinset L R d).card : ℝ) ≤ ((2 * R + 3) * L) ^ d := card_ballFinset_le hL hR
  have hsmall : (small.card : ℝ) ≤ (2 * Real.sqrt ε * L + 1) ^ d := by
    rw [hsmalldef, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ d
    have := card_Icc_ceil_floor_le (A := -(Real.sqrt ε * L)) (B := Real.sqrt ε * L)
      (by nlinarith [Real.sqrt_nonneg ε])
    linarith
  have hprodV : ∏ i, ((V i).card : ℝ) = (small.card : ℝ) ^ r := by
    rw [Fin.prod_univ_succ]
    simp [hVdef]
  have hexp : 2 * Fintype.card C.Node + 1 - (r + 1) = 2 * Fintype.card C.Node - r := by omega
  have hcountR : ((C.piece e L ε R k lab).card : ℝ) ≤
      (((2 * R + 3) * L) ^ d) ^ (2 * Fintype.card C.Node - r) *
        ((2 * Real.sqrt ε * L + 1) ^ d) ^ r := by
    have h1 : ((C.piece e L ε R k lab).card : ℝ) ≤
        ((ballFinset L R d).card : ℝ) ^ (2 * Fintype.card C.Node - r) *
          ∏ i, ((V i).card : ℝ) := by
      rw [← hexp]
      exact_mod_cast hcount
    rw [hprodV] at h1
    refine h1.trans ?_
    gcongr
  rw [inv_mul_le_iff₀ (by positivity)]
  refine hcountR.trans (le_of_eq ?_)
  have hLsplit : L ^ (2 * Fintype.card C.Node * d) =
      L ^ (d * (2 * Fintype.card C.Node - r)) * L ^ (d * r) := by
    rw [← pow_add]
    congr 1
    rw [← mul_add, Nat.sub_add_cancel hr, mul_comm]
  have h1 : (2 * Real.sqrt ε * L + 1) = (2 * Real.sqrt ε + 1 / L) * L := by
    field_simp
  rw [← pow_mul, ← pow_mul, mul_pow, h1, mul_pow, hLsplit, mul_comm d (2 * Fintype.card C.Node - r)]
  ring

/-- **The mismatch bound** for a piece: `F_λ ≤ (B_Q/ν)^n (2R+3)^{d(2n-r)} (2√ε + 1/L)^{dr}`. -/
theorem piece_le_mismatch {n₁ n₂ : ℕ} {ι₁ ι₂ : ℤˣ} {η₁ η₂ : Fin 2}
    (hT : C.T ∈ trees n₁ ι₁ η₁) (hT' : C.T' ∈ trees n₂ ι₂ η₂)
    {L ε ν ξ R : ℝ} (hL : 1 ≤ L) (hε : 0 < ε) (hν : 0 < ν) (hR : 0 ≤ R)
    {Q : Fin 2 → Multiplier d} {BQ : ℝ} (hBQ : ∀ η, ‖Q η‖ ≤ BQ) (k : Fin d → ℤ)
    {lab : C.Node → Bool} (hdeg : ∀ w, lab w = true → C.IsDeg e w) :
    (L ^ (2 * Fintype.card C.Node * d))⁻¹ *
      ∑ κ ∈ C.piece e L ε R k lab, ∏ w, C.nodeFactor e L ε ν ξ Q (C.vtxWave κ.1) w ≤
      (BQ / ν) ^ Fintype.card C.Node *
        ((2 * R + 3) ^ (d * (2 * Fintype.card C.Node - C.mismatchRank e lab)) *
          (2 * Real.sqrt ε + 1 / L) ^ (d * C.mismatchRank e lab)) := by
  have hL0 : 0 < L := by linarith
  have hBQ0 : 0 ≤ BQ := (norm_nonneg _).trans (hBQ 0)
  have hpt : ∀ κ ∈ C.piece e L ε R k lab,
      ∏ w, C.nodeFactor e L ε ν ξ Q (C.vtxWave κ.1) w ≤ (BQ / ν) ^ Fintype.card C.Node := by
    intro κ _
    rw [← card_univ, ← prod_const]
    exact prod_le_prod₀ (fun w _ ↦ nodeFactor_nonneg _ _ _ _ _ _ _) fun w _ ↦
      (nodeFactor_le hν Q _ w).trans
        (div_le_div_of_nonneg_right (norm_coordWeight_le L hBQ _ w) hν.le)
  calc (L ^ (2 * Fintype.card C.Node * d))⁻¹ *
        ∑ κ ∈ C.piece e L ε R k lab, ∏ w, C.nodeFactor e L ε ν ξ Q (C.vtxWave κ.1) w
      ≤ (L ^ (2 * Fintype.card C.Node * d))⁻¹ *
          ((C.piece e L ε R k lab).card * (BQ / ν) ^ Fintype.card C.Node) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum hpt
    _ = (BQ / ν) ^ Fintype.card C.Node *
          ((L ^ (2 * Fintype.card C.Node * d))⁻¹ * (C.piece e L ε R k lab).card) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (card_piece_le hT hT' hL hε hR k hdeg)
          (by positivity)

end Couple

end WaveTurbulence
