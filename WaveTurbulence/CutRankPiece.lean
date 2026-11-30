/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.CutRankMismatch
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The weighted estimate for one piece

This file proves a bound for one piece as in the proof of Lemma 3.13 (global resolvent bound) of
the paper, but with the exponent `1/(40P)`: Hölder on the fibre (as for eq. (3.26)), the volume
bound from the rank constraints, and their geometric mean.

* `combine_bounds` is a real-analysis lemma. It takes `F^P ≤ A^{nP} ν^{-Pn} (ε^{1/4})^{g'}` with
  `g ≤ 5g'`, and `F ≤ B^n ν^{-n} ε^{r/2}`. It returns
  `F ≤ max(A,B)^n ν^{-n} ε^{(g+r)/(40P)}`, via the geometric mean.
* `weighted_piece_bound` is the estimate `F_λ ≤ K^n ν^{-n} ε'^{θ(g+r)}` for one piece, with
  `θ = 1/(40P)`, `g = 2n - s`, `s = |Sel|` and `r` the mismatch rank. It assumes that the
  neutral nodes of `λ` are degenerate and that the good constant is at most `ε'^{1/4}`. The
  paper has `θ = min{1,2β}/(32P)`; the value of the exponent only matters inside the proof of
  Proposition 3.16.

The gain base `ε'`: the lattice-discreteness terms are bounded with `ε ≤ ε' ≤ 1` and
`1/L ≤ √ε'` only. For `β ≥ 1/2` one can take `ε' = ε` (then `1/L ≤ √ε`); the choice
`ε' = ε^{min(1,2β)}` satisfies both conditions for every `β > 0`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree Finset Torus MeasureTheory
open scoped NNReal

/-- **Geometric mean of the two piece bounds.** -/
theorem combine_bounds {F A B ν ε : ℝ} {n g g' r P : ℕ} (hF : 0 ≤ F) (hP : 1 ≤ P)
    (hA : 1 ≤ A) (hB : 0 ≤ B) (hν : 0 < ν) (hε : 0 < ε) (hε1 : ε ≤ 1) (hg : g ≤ 5 * g')
    (h1 : F ^ P ≤ A ^ (n * P) * (ν ^ n)⁻¹ ^ P * (ε ^ (1 / 4 : ℝ)) ^ g')
    (h2 : F ≤ B ^ n * (ν ^ n)⁻¹ * ε ^ ((r : ℝ) / 2)) :
    F ≤ max A B ^ n * (ν ^ n)⁻¹ * ε ^ (((g + r : ℕ) : ℝ) / (40 * P)) := by
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  have hνn : 0 < (ν ^ n)⁻¹ := by positivity
  -- the `P`-th root of the first bound
  have hX : F ≤ A ^ n * (ν ^ n)⁻¹ * ε ^ ((g' : ℝ) / (4 * P)) := by
    have hrhs : A ^ (n * P) * (ν ^ n)⁻¹ ^ P * (ε ^ (1 / 4 : ℝ)) ^ g' =
        (A ^ n * (ν ^ n)⁻¹ * ε ^ ((g' : ℝ) / (4 * P))) ^ P := by
      rw [mul_pow, mul_pow, pow_mul, ← Real.rpow_natCast (ε ^ ((g' : ℝ) / (4 * P))),
        ← Real.rpow_mul hε.le, ← Real.rpow_natCast (ε ^ (1 / 4 : ℝ)), ← Real.rpow_mul hε.le]
      congr 2
      field_simp
    rw [hrhs] at h1
    exact (pow_le_pow_iff_left₀ hF (by positivity) (by omega)).mp h1
  have hX' : F ≤ A ^ n * (ν ^ n)⁻¹ * ε ^ ((g : ℝ) / (20 * P)) := by
    refine hX.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine Real.rpow_le_rpow_of_exponent_ge hε hε1 ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (g : ℝ) ≤ 5 * g' := by exact_mod_cast hg
    nlinarith
  -- the geometric mean
  have hsq : F ^ 2 ≤ (A ^ n * (ν ^ n)⁻¹ * ε ^ ((g : ℝ) / (20 * P))) *
      (B ^ n * (ν ^ n)⁻¹ * ε ^ ((r : ℝ) / 2)) := by
    rw [sq]
    exact mul_le_mul hX' h2 hF (by positivity)
  have hM : A ^ n * B ^ n ≤ (max A B ^ n) ^ 2 := by
    rw [← mul_pow, sq, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by linarith) hB)
      (mul_le_mul (le_max_left A B) (le_max_right A B) hB (by linarith [le_max_left A B])) n
  have hexp : ε ^ ((g : ℝ) / (20 * P)) * ε ^ ((r : ℝ) / 2) ≤
      (ε ^ (((g + r : ℕ) : ℝ) / (40 * P))) ^ 2 := by
    rw [← Real.rpow_add hε, ← Real.rpow_natCast (ε ^ (((g + r : ℕ) : ℝ) / (40 * P))),
      ← Real.rpow_mul hε.le]
    refine Real.rpow_le_rpow_of_exponent_ge hε hε1 ?_
    push_cast
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have h40 : (1 : ℝ) / (40 * P) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (1 : ℝ) ≤ P := by exact_mod_cast hP
      linarith
    have : ((g : ℝ) + r) / (40 * P) * 2 = g / (20 * P) + r * (1 / (20 * P)) := by
      field_simp
      ring
    rw [this]
    have h20 : (r : ℝ) * (1 / (20 * (P : ℝ))) ≤ (r : ℝ) / 2 := by
      have : (1 : ℝ) / (20 * P) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (1 : ℝ) ≤ P := by exact_mod_cast hP
        linarith
      nlinarith
    linarith
  have hfinal : F ^ 2 ≤ (max A B ^ n * (ν ^ n)⁻¹ * ε ^ (((g + r : ℕ) : ℝ) / (40 * P))) ^ 2 := by
    refine hsq.trans ?_
    have e1 : (A ^ n * (ν ^ n)⁻¹ * ε ^ ((g : ℝ) / (20 * P))) *
        (B ^ n * (ν ^ n)⁻¹ * ε ^ ((r : ℝ) / 2)) = (A ^ n * B ^ n) * ((ν ^ n)⁻¹) ^ 2 *
          (ε ^ ((g : ℝ) / (20 * P)) * ε ^ ((r : ℝ) / 2)) := by ring
    rw [e1, mul_pow, mul_pow]
    have h0 : 0 ≤ ε ^ ((g : ℝ) / (20 * P)) * ε ^ ((r : ℝ) / 2) := by positivity
    calc A ^ n * B ^ n * ((ν ^ n)⁻¹) ^ 2 * (ε ^ ((g : ℝ) / (20 * P)) * ε ^ ((r : ℝ) / 2))
        ≤ (max A B ^ n) ^ 2 * ((ν ^ n)⁻¹) ^ 2 *
            (ε ^ ((g : ℝ) / (20 * P)) * ε ^ ((r : ℝ) / 2)) := by gcongr
      _ ≤ (max A B ^ n) ^ 2 * ((ν ^ n)⁻¹) ^ 2 *
            (ε ^ (((g + r : ℕ) : ℝ) / (40 * P))) ^ 2 := by gcongr
  exact (pow_le_pow_iff_left₀ hF (by positivity) (by norm_num)).mp hfinal

namespace Couple

variable {C : Couple} {d : ℕ} {e : Fin (Fintype.card C.Node) ≃ C.Node}

theorem card_selPairs (lab : C.Node → Bool) :
    (C.selPairs e lab).card = ∑ a, if lab (e a) then C.groupDeg e a else 0 := by
  classical
  have h : C.selPairs e lab = (univ.filter fun a ↦ lab (e a) = true).biUnion
      fun a ↦ (univ.filter fun i ↦ C.child (e a) i ∈ C.freeSet (C.edgeEnum e)).map
        ⟨fun i ↦ (e a, i), fun i j h ↦ (Prod.mk.inj h).2⟩ := by
    ext ⟨w, i⟩
    simp only [selPairs, mem_filter, mem_univ, true_and, mem_biUnion, mem_map]
    constructor
    · rintro ⟨hl, hf⟩
      exact ⟨e.symm w, by simpa using hl, i, by simpa using hf, by simp⟩
    · rintro ⟨a, ha, j, hj, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨ha, hj⟩
  rw [h, card_biUnion]
  · rw [sum_filter]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [card_map]
    rfl
  · intro a _ b _ hab
    simp only [Function.onFun, disjoint_left, mem_map]
    rintro _ ⟨i, -, rfl⟩ ⟨j, -, h⟩
    exact hab (e.injective (Prod.mk.inj h).1.symm)

/-- `s = |Sel| ≤ 2n` and `g = 2n - s` is the degree of the good nodes. -/
theorem card_selPairs_add_good (hd : 0 < d) (he : e ∈ C.compatibleOrders) (lab : C.Node → Bool) :
    (C.selPairs e lab).card + (∑ a, if lab (e a) then 0 else C.groupDeg e a) =
      2 * Fintype.card C.Node := by
  rw [card_selPairs, ← sum_add_distrib, ← sum_groupDeg hd he]
  refine sum_congr rfl fun a _ ↦ ?_
  split_ifs <;> simp

/-- The good degree is at most five times the number of good nodes. -/
theorem good_le_five_mul (lab : C.Node → Bool) :
    (∑ a, if lab (e a) then 0 else C.groupDeg e a) ≤
      5 * (univ.filter fun a ↦ lab (e a) = false).card := by
  classical
  rw [card_eq_sum_ones, mul_sum, sum_filter]
  refine sum_le_sum fun a _ ↦ ?_
  have hj : C.groupDeg e a ≤ 5 := by
    simpa [groupDeg, card_univ, Fintype.card_fin] using
      card_filter_le (univ : Finset (Fin 5)) (fun i ↦ C.child (e a) i ∈ C.freeSet (C.edgeEnum e))
  cases lab (e a) <;> simp [hj]

/-- **The weighted estimate for one piece** (the bound (3.24) of Lemma 3.13 for one piece, with
`θ = 1/(40P)` in the gain base `ε'`): if the neutral nodes of `λ` are degenerate,
the neutral constants are at most `C_tr` and the good constants at most `ε'^{1/4}`, then
`F_λ ≤ K^n ν^{-n} ε'^{(g+r)/(40P)}`, where `g = ∑_{good} j_𝔫` and `r` is the mismatch rank, for
every gain base `ε'` with `ε ≤ ε' ≤ 1` and `1/L ≤ √ε'`. -/
theorem weighted_piece_bound {n₁ n₂ : ℕ} {ι₁ ι₂ : ℤˣ} {η₁ η₂ : Fin 2}
    (hT : C.T ∈ trees n₁ ι₁ η₁) (hT' : C.T' ∈ trees n₂ ι₂ η₂) (he : e ∈ C.compatibleOrders)
    (hd : 0 < d) {L ε ε' ν ξ R : ℝ} (hL : 1 ≤ L) (hε : 0 < ε) (hεε' : ε ≤ ε') (hε'1 : ε' ≤ 1)
    (hLε' : 1 / L ≤ Real.sqrt ε') (hν : 0 < ν) {P : ℕ} (hP : 5 * d + 1 ≤ P)
    {Q : Fin 2 → Multiplier d} {BQ : ℝ} (hBQ : ∀ η, ‖Q η‖ ≤ BQ) {K : Fin 2 → ℝ≥0}
    (hK : ∀ η, LipschitzWith (K η) fun p ↦ Q η p) (hQint : ∀ η, Integrable fun p ↦ Q η p)
    (hR : 0 ≤ R) {Ctr : ℝ} (hCtr : ∀ w, C.neutralConst d P Q BQ K w ≤ Ctr)
    (hgood : ∀ q ≤ 5 * d,
      goodConst L ε ν P BQ ((2 * Fintype.card C.Node + 1) * ⌈R * L⌉) q ≤ ε' ^ (1 / 4 : ℝ))
    (k : Fin d → ℤ) (lab : C.Node → Bool) (hadm : ∀ w, lab w = true → C.IsDeg e w) :
    (L ^ (2 * Fintype.card C.Node * d))⁻¹ *
      ∑ κ ∈ C.piece e L ε R k lab, ∏ w, C.nodeFactor e L ε ν ξ Q (C.vtxWave κ.1) w ≤
      max ((2 * R + 3) ^ (2 * d) * max Ctr 1) (max BQ 1 * (2 * R + 3) ^ (2 * d) * 9 ^ d) ^
          Fintype.card C.Node * (ν ^ Fintype.card C.Node)⁻¹ *
        ε' ^ ((((∑ a, if lab (e a) then 0 else C.groupDeg e a) + C.mismatchRank e lab : ℕ) : ℝ) /
          (40 * P)) := by
  set F := (L ^ (2 * Fintype.card C.Node * d))⁻¹ *
    ∑ κ ∈ C.piece e L ε R k lab, ∏ w, C.nodeFactor e L ε ν ξ Q (C.vtxWave κ.1) w with hFdef
  have hL0 : 0 < L := by linarith
  have hBQ0 : 0 ≤ BQ := (norm_nonneg _).trans (hBQ 0)
  have hF0 : 0 ≤ F := mul_nonneg (by positivity) (sum_nonneg fun κ _ ↦
    prod_nonneg fun w _ ↦ nodeFactor_nonneg _ _ _ _ _ _ _)
  have hR3 : (1 : ℝ) ≤ 2 * R + 3 := by linarith
  set C₁ := max Ctr 1
  have hC₁ : 1 ≤ C₁ := le_max_right _ _
  set A := (2 * R + 3) ^ (2 * d) * C₁
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR3) hC₁
  set B := max BQ 1 * (2 * R + 3) ^ (2 * d) * 9 ^ d
  have hB : 0 ≤ B := by positivity
  have hε' : 0 < ε' := hε.trans_le hεε'
  set ε4 := ε' ^ (1 / 4 : ℝ)
  have hε40 : 0 ≤ ε4 := by positivity
  -- the first bound
  have hP1 : 1 ≤ P := by omega
  have hH := piece_holder (ξ := ξ) he hd hL hε hν hP hBQ hK hQint hR k lab
  have hM0 : (0 : ℤ) ≤ (2 * Fintype.card C.Node + 1) * ⌈R * L⌉ := by
    have : (0 : ℤ) ≤ ⌈R * L⌉ := Int.ceil_nonneg (mul_nonneg hR hL0.le)
    positivity
  have hconst : ∀ a, C.pieceConst e L ε ν P Q BQ K
      ((2 * Fintype.card C.Node + 1) * ⌈R * L⌉) lab a ≤
      (if lab (e a) then C₁ else ε4) / ν ^ P := by
    intro a
    unfold pieceConst
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    split_ifs with hl
    · exact (hCtr _).trans (le_max_left _ _)
    · refine hgood _ ?_
      have hj : C.groupDeg e a ≤ 5 := by
        simpa [groupDeg, card_univ, Fintype.card_fin] using
          card_filter_le (univ : Finset (Fin 5))
            (fun i ↦ C.child (e a) i ∈ C.freeSet (C.edgeEnum e))
      exact Nat.mul_le_mul_right d hj
  have hite : ∏ a, (if lab (e a) then C₁ else ε4) ≤
      C₁ ^ Fintype.card C.Node * ε4 ^ (univ.filter fun a ↦ lab (e a) = false).card := by
    rw [prod_ite, prod_const, prod_const]
    simp only [Bool.not_eq_true]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC₁
      ((card_le_univ _).trans (by simp))) (by positivity)
  have hprod : ∏ a, C.pieceConst e L ε ν P Q BQ K
      ((2 * Fintype.card C.Node + 1) * ⌈R * L⌉) lab a ≤
      C₁ ^ Fintype.card C.Node * ((ν ^ Fintype.card C.Node)⁻¹) ^ P *
        ε4 ^ (univ.filter fun a ↦ lab (e a) = false).card := by
    calc ∏ a, C.pieceConst e L ε ν P Q BQ K ((2 * Fintype.card C.Node + 1) * ⌈R * L⌉) lab a
        ≤ ∏ a, (if lab (e a) then C₁ else ε4) / ν ^ P :=
          prod_le_prod₀ (fun a _ ↦ pieceConst_nonneg hL0 hν P Q hBQ0 K hM0 lab a)
            fun a _ ↦ hconst a
      _ = (∏ a, (if lab (e a) then C₁ else ε4)) * ((ν ^ Fintype.card C.Node)⁻¹) ^ P := by
          rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, div_eq_mul_inv,
            ← pow_mul, inv_pow, ← pow_mul, mul_comm P]
      _ ≤ C₁ ^ Fintype.card C.Node * ε4 ^ (univ.filter fun a ↦ lab (e a) = false).card *
            ((ν ^ Fintype.card C.Node)⁻¹) ^ P :=
          mul_le_mul_of_nonneg_right hite (by positivity)
      _ = _ := by ring
  have h1 : F ^ P ≤ A ^ (Fintype.card C.Node * P) * (ν ^ Fintype.card C.Node)⁻¹ ^ P *
      ε4 ^ (univ.filter fun a ↦ lab (e a) = false).card := by
    refine hH.trans ?_
    have hpow1 : ((2 * R + 3) ^ (2 * Fintype.card C.Node * d)) ^ (P - 1) ≤
        ((2 * R + 3) ^ (2 * d)) ^ (Fintype.card C.Node * P) := by
      rw [← pow_mul, ← pow_mul]
      exact pow_le_pow_right₀ hR3 (by
        have : P - 1 ≤ P := Nat.sub_le P 1
        calc 2 * Fintype.card C.Node * d * (P - 1) ≤ 2 * Fintype.card C.Node * d * P :=
              Nat.mul_le_mul_left _ this
          _ = 2 * d * (Fintype.card C.Node * P) := by ring)
    have hpow2 : C₁ ^ Fintype.card C.Node ≤ C₁ ^ (Fintype.card C.Node * P) :=
      pow_le_pow_right₀ hC₁ (Nat.le_mul_of_pos_right _ (by omega))
    have hA' : A ^ (Fintype.card C.Node * P) =
        ((2 * R + 3) ^ (2 * d)) ^ (Fintype.card C.Node * P) * C₁ ^ (Fintype.card C.Node * P) :=
      mul_pow _ _ _
    calc ((2 * R + 3) ^ (2 * Fintype.card C.Node * d)) ^ (P - 1) *
          ∏ a, C.pieceConst e L ε ν P Q BQ K ((2 * Fintype.card C.Node + 1) * ⌈R * L⌉) lab a
        ≤ ((2 * R + 3) ^ (2 * Fintype.card C.Node * d)) ^ (P - 1) *
            (C₁ ^ Fintype.card C.Node * ((ν ^ Fintype.card C.Node)⁻¹) ^ P *
              ε4 ^ (univ.filter fun a ↦ lab (e a) = false).card) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = (((2 * R + 3) ^ (2 * Fintype.card C.Node * d)) ^ (P - 1) * C₁ ^ Fintype.card C.Node) *
            (((ν ^ Fintype.card C.Node)⁻¹) ^ P *
              ε4 ^ (univ.filter fun a ↦ lab (e a) = false).card) := by ring
      _ ≤ (((2 * R + 3) ^ (2 * d)) ^ (Fintype.card C.Node * P) *
            C₁ ^ (Fintype.card C.Node * P)) * (((ν ^ Fintype.card C.Node)⁻¹) ^ P *
              ε4 ^ (univ.filter fun a ↦ lab (e a) = false).card) := by
          gcongr
      _ = _ := by rw [hA']; ring
  -- the second bound
  have hr := mismatchRank_le hT hT' hadm
  have hM := piece_le_mismatch (ξ := ξ) hT hT' hL hε hν hR hBQ k hadm
  have h2 : F ≤ B ^ Fintype.card C.Node * (ν ^ Fintype.card C.Node)⁻¹ *
      ε' ^ ((C.mismatchRank e lab : ℝ) / 2) := by
    refine hM.trans ?_
    set r := C.mismatchRank e lab
    have hsq0 : 0 ≤ Real.sqrt ε' := Real.sqrt_nonneg ε'
    have hsqε : Real.sqrt ε ≤ Real.sqrt ε' := Real.sqrt_le_sqrt hεε'
    have hb1 : (BQ / ν) ^ Fintype.card C.Node ≤
        max BQ 1 ^ Fintype.card C.Node * (ν ^ Fintype.card C.Node)⁻¹ := by
      rw [div_pow, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hBQ0 (le_max_left _ _) _) (by positivity)
    have hb2 : (2 * R + 3) ^ (d * (2 * Fintype.card C.Node - r)) ≤
        ((2 * R + 3) ^ (2 * d)) ^ Fintype.card C.Node := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hR3 (by
        calc d * (2 * Fintype.card C.Node - r) ≤ d * (2 * Fintype.card C.Node) :=
              Nat.mul_le_mul_left _ (Nat.sub_le _ _)
          _ = 2 * d * Fintype.card C.Node := by ring)
    have hb3 : (2 * Real.sqrt ε + 1 / L) ^ (d * r) ≤
        (9 ^ d) ^ Fintype.card C.Node * ε' ^ ((r : ℝ) / 2) := by
      have h3 : 2 * Real.sqrt ε + 1 / L ≤ 3 * Real.sqrt ε' := by linarith
      calc (2 * Real.sqrt ε + 1 / L) ^ (d * r) ≤ (3 * Real.sqrt ε') ^ (d * r) :=
            pow_le_pow_left₀ (by positivity) h3 _
        _ = 3 ^ (d * r) * (Real.sqrt ε') ^ (d * r) := mul_pow _ _ _
        _ ≤ (9 ^ d) ^ Fintype.card C.Node * ε' ^ ((r : ℝ) / 2) := by
            gcongr
            · calc (3 : ℝ) ^ (d * r) ≤ 3 ^ (d * (2 * Fintype.card C.Node)) :=
                    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hr)
                _ = (9 ^ d) ^ Fintype.card C.Node := by
                    rw [← pow_mul, show (9 : ℝ) = 3 ^ 2 by norm_num, ← pow_mul]
                    ring_nf
            · rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hε'.le]
              refine Real.rpow_le_rpow_of_exponent_ge hε' hε'1 ?_
              push_cast
              have : (1 : ℝ) ≤ d := by exact_mod_cast hd
              have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
              nlinarith
    calc (BQ / ν) ^ Fintype.card C.Node * ((2 * R + 3) ^ (d * (2 * Fintype.card C.Node - r)) *
          (2 * Real.sqrt ε + 1 / L) ^ (d * r))
        ≤ (max BQ 1 ^ Fintype.card C.Node * (ν ^ Fintype.card C.Node)⁻¹) *
            (((2 * R + 3) ^ (2 * d)) ^ Fintype.card C.Node *
            ((9 ^ d) ^ Fintype.card C.Node * ε' ^ ((r : ℝ) / 2))) := by
          gcongr
      _ = B ^ Fintype.card C.Node * (ν ^ Fintype.card C.Node)⁻¹ * ε' ^ ((r : ℝ) / 2) := by
          simp only [B, mul_pow]
          ring
  exact combine_bounds hF0 hP1 hA hB hν hε' hε'1 (good_le_five_mul lab) h1 h2

end Couple

end WaveTurbulence
