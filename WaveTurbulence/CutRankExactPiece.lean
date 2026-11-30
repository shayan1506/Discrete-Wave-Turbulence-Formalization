/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.CutRankExactNeutral
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The weighted estimate for one piece (Lemma 3.13)

This file proves the bound (3.24) of Lemma 3.13 (global resolvent bound) of the paper for one
piece of the decomposition (3.17), following its proof: Hölder on the fibre (eq. (3.26)), the
volume bound from the rank constraints, and the geometric mean of the two.

The piece `𝒟^b_{k,R}(C)` (`Couple.pieceE`) uses the Euclidean classification `IsNeutralAt`. The
argument is the one of `CutRankFamily.lean`, `CutRankMismatch.lean` and `CutRankPiece.lean`,
repeated for this classification:
* `pieceE_holder`: Hölder on the fibre and the iterated sum over the node groups,
  `F_b^P ≤ ((2R+3)^{2nd})^{P-1} ∏_a c_a`;
* `pieceE_le_mismatch`: `F_b ≤ (B_Q/ν)^n (2R+3)^{d(2n-r)} (2√ε + 1/L)^{dr}`;
* `combine_bounds32`: the geometric mean, using `g ≤ 4 · #good` (`j_𝔫 ≤ 4`), which gives the
  exponent `(32P)⁻¹` in the gain base;
* `weighted_pieceE_bound`: `F_b ≤ K^n ν^{-n} ε'^{(g+r)/(32P)}`, for a gain base `ε'` with
  `ε ≤ ε' ≤ 1` and `1/L ≤ √ε'`. With `ε' = ε^{min(1,2β)}` this is the gain `ε^{θ(g+r)}`,
  `θ = min{1,2β}/(32P)`, of Lemma 3.13.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree Finset Torus MeasureTheory
open scoped NNReal

namespace Couple

variable {C : Couple} {d : ℕ} {e : Fin (Fintype.card C.Node) ≃ C.Node}

variable (C) in
/-- **The piece `𝒟^b_{k,R}(C)`**: the supported decorations of output `k` whose neutral nodes
(Euclidean classification) are exactly those labelled by `b`. -/
def pieceE (e : Fin (Fintype.card C.Node) ≃ C.Node) (L ε R : ℝ) (k : Fin d → ℤ)
    (lab : C.Node → Bool) : Finset (C.Decorations d k) :=
  (C.boundedDecos L R k).filter fun κ ↦ ∀ w,
    (C.IsNeutralAt e L ε (C.vtxWave κ.1) w ↔ lab w = true)

variable (C) in
/-- The factor `Φ_a(x) = 1[label of e(a) at x is b] A_{e(a)}(x)^P` of the iterated sum. -/
def pieceFactorE (e : Fin (Fintype.card C.Node) ≃ C.Node) (L ε ν ξ : ℝ)
    (Q : Fin 2 → Multiplier d) (k : Fin d → ℤ) (lab : C.Node → Bool) (P : ℕ)
    (a : Fin (Fintype.card C.Node)) (x : Fin (Fintype.card C.Node) → Fin 5 → Fin d → ℤ) : ℝ :=
  if (C.IsNeutralAt e L ε (C.assemble e x k) (e a) ↔ lab (e a) = true) then
    C.nodeFactor e L ε ν ξ Q (C.assemble e x k) (e a) ^ P else 0

variable (C) in
/-- The bound `c_a` of the node `e(a)`: the neutral constant, or `√(5d)` times the good constant,
divided by `ν^P`. -/
def pieceConstE (e : Fin (Fintype.card C.Node) ≃ C.Node) (L ε ν : ℝ) (P : ℕ)
    (Q : Fin 2 → Multiplier d) (BQ : ℝ) (K : Fin 2 → ℝ≥0) (M : ℤ) (lab : C.Node → Bool)
    (a : Fin (Fintype.card C.Node)) : ℝ :=
  (if lab (e a) then C.neutralConst d P Q BQ K (e a) else
    Real.sqrt (5 * d) * goodConst L ε ν P BQ M (C.groupDeg e a * d)) / ν ^ P

theorem pieceFactorE_nonneg (L ε ν ξ : ℝ) (Q : Fin 2 → Multiplier d) (k : Fin d → ℤ)
    (lab : C.Node → Bool) (P : ℕ) (a : Fin (Fintype.card C.Node))
    (x : Fin (Fintype.card C.Node) → Fin 5 → Fin d → ℤ) :
    0 ≤ C.pieceFactorE e L ε ν ξ Q k lab P a x := by
  unfold pieceFactorE
  split_ifs
  · exact pow_nonneg (nodeFactor_nonneg _ _ _ _ _ _ _) _
  · exact le_rfl

theorem pieceConstE_nonneg {L ε ν : ℝ} (hL : 0 < L) (hν : 0 < ν) (P : ℕ)
    (Q : Fin 2 → Multiplier d) {BQ : ℝ} (hBQ : 0 ≤ BQ) (K : Fin 2 → ℝ≥0) {M : ℤ} (hM : 0 ≤ M)
    (lab : C.Node → Bool) (a : Fin (Fintype.card C.Node)) :
    0 ≤ C.pieceConstE e L ε ν P Q BQ K M lab a := by
  unfold pieceConstE
  split_ifs
  · exact div_nonneg (C.neutralConst_nonneg Q hBQ K _) (by positivity)
  · exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (goodConst_nonneg hL hν.le hBQ hM _))
      (by positivity)

/-- Enlargement of a piece to the product of the group boxes. -/
theorem pieceE_sum_le_box (he : e ∈ C.compatibleOrders) (L ε ν ξ R : ℝ)
    (Q : Fin 2 → Multiplier d) (k : Fin d → ℤ) (lab : C.Node → Bool) (P : ℕ) :
    ∑ κ ∈ C.pieceE e L ε R k lab, ∏ w, C.nodeFactor e L ε ν ξ Q (C.vtxWave κ.1) w ^ P ≤
      ∑ x ∈ Fintype.piFinset (C.groupSet e ((2 * Fintype.card C.Node + 1) * ⌈R * L⌉)),
        ∏ a, C.pieceFactorE e L ε ν ξ Q k lab P a x := by
  have hval : ∀ κ ∈ C.pieceE e L ε R k lab,
      ∏ w, C.nodeFactor e L ε ν ξ Q (C.vtxWave κ.1) w ^ P =
        ∏ a, C.pieceFactorE e L ε ν ξ Q k lab P a (C.decCoords e κ.1) := by
    intro κ hκ
    have hlab := (mem_filter.mp hκ).2
    have hw : ∀ v, C.coordWave (C.edgeEnum e) (C.assemble e (C.decCoords e κ.1) k) v =
        C.coordWave (C.edgeEnum e) (C.vtxWave κ.1) v := fun v ↦ by
      rw [C.coordWave_assemble_decCoords e (vtxWave_rootL_of_mem C κ), coordWave_vtxWave]
    rw [← Equiv.prod_comp e]
    refine prod_congr rfl fun a _ ↦ ?_
    have hcond : C.IsNeutralAt e L ε (C.assemble e (C.decCoords e κ.1) k) (e a) ↔
        lab (e a) = true := (isNeutralAt_congr_wave he hw (e a)).trans (hlab (e a))
    unfold pieceFactorE
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h, nodeFactor_congr_wave hw]
  have hinj : Set.InjOn (fun κ : C.Decorations d k ↦ C.decCoords e κ.1)
      (C.pieceE e L ε R k lab) := by
    intro κ _ κ' _ h
    exact Subtype.ext (C.decCoords_injective e (vtxWave_rootL_of_mem C κ)
      (vtxWave_rootL_of_mem C κ') h)
  have hsub : (C.pieceE e L ε R k lab).image (fun κ ↦ C.decCoords e κ.1) ⊆
      Fintype.piFinset (C.groupSet e ((2 * Fintype.card C.Node + 1) * ⌈R * L⌉)) := by
    intro x hx
    obtain ⟨κ, hκ, rfl⟩ := mem_image.mp hx
    rw [Fintype.mem_piFinset]
    intro a
    exact C.decCoords_mem_groupSet e
      (fun p j ↦ abs_le_of_mem_boundedDecos (mem_filter.mp hκ).1 p j) a
  rw [sum_congr rfl hval,
    ← sum_image (f := fun x ↦ ∏ a, C.pieceFactorE e L ε ν ξ Q k lab P a x) hinj]
  exact sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦
    prod_nonneg fun a _ ↦ pieceFactorE_nonneg _ _ _ _ _ _ _ _ _ _

/-- The good bound of `good_node_boundE` is at most `L^{jd} √(5d)` times the good constant. -/
theorem good_boundE_le {L ε ν : ℝ} (hL : 0 < L) (hν : 0 ≤ ν) {P : ℕ} {BQ : ℝ}
    (hBQ : 0 ≤ BQ) {M : ℤ} (hM : 0 ≤ M) {q : ℕ} (hq : 1 ≤ q) (hd : 0 < d) :
    BQ ^ P * (2 ^ (P + 1) * (((4 * M + 1 : ℤ) : ℝ) ^ (q - 1) *
        (4 * L * Real.sqrt (ν * ε) + Real.sqrt (5 * d) * ν * L * Real.sqrt ε + 2)) / ν ^ P) ≤
      L ^ q * (Real.sqrt (5 * d) * goodConst L ε ν P BQ M q) / ν ^ P := by
  have hs1 : 1 ≤ Real.sqrt (5 * d) := by
    rw [Real.le_sqrt (by norm_num) (by positivity), one_pow]
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h4M : (0 : ℝ) ≤ ((4 * M + 1 : ℤ) : ℝ) := by
    have : (0 : ℤ) ≤ 4 * M + 1 := by omega
    exact_mod_cast this
  have hLq : L ^ q = L ^ (q - 1) * L := by
    rw [← pow_succ]
    congr 1
    omega
  have hsq0 : 0 ≤ Real.sqrt (ν * ε) := Real.sqrt_nonneg _
  have hse0 : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg _
  have key : 4 * L * Real.sqrt (ν * ε) + Real.sqrt (5 * d) * ν * L * Real.sqrt ε + 2 ≤
      Real.sqrt (5 * d) * (L * (4 * Real.sqrt (ν * ε) + ν * Real.sqrt ε + 2 / L)) := by
    have h1 : L * (4 * Real.sqrt (ν * ε) + ν * Real.sqrt ε + 2 / L) =
        4 * L * Real.sqrt (ν * ε) + ν * L * Real.sqrt ε + 2 := by
      field_simp
    rw [h1]
    have hA : 0 ≤ 4 * L * Real.sqrt (ν * ε) := by positivity
    have hB : 0 ≤ ν * L * Real.sqrt ε := by positivity
    nlinarith
  unfold goodConst
  rw [div_pow, hLq, ← mul_div_assoc]
  have hLne : L ^ (q - 1) ≠ 0 := pow_ne_zero _ hL.ne'
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc BQ ^ P * (2 ^ (P + 1) * (((4 * M + 1 : ℤ) : ℝ) ^ (q - 1) *
        (4 * L * Real.sqrt (ν * ε) + Real.sqrt (5 * d) * ν * L * Real.sqrt ε + 2)))
      ≤ BQ ^ P * (2 ^ (P + 1) * (((4 * M + 1 : ℤ) : ℝ) ^ (q - 1) *
        (Real.sqrt (5 * d) * (L * (4 * Real.sqrt (ν * ε) + ν * Real.sqrt ε + 2 / L))))) := by
        gcongr
    _ = L ^ (q - 1) * L * (Real.sqrt (5 * d) * (BQ ^ P * 2 ^ (P + 1) *
          (((4 * M + 1 : ℤ) : ℝ) ^ (q - 1) / L ^ (q - 1)) *
          (4 * Real.sqrt (ν * ε) + ν * Real.sqrt ε + 2 / L))) := by
        field_simp

/-- The bound for one group of the iterated sum. -/
theorem pieceFactorE_sum_le (he : e ∈ C.compatibleOrders) (hd : 0 < d) {L ε ν ξ : ℝ}
    (hL : 1 ≤ L) (hε : 0 < ε) (hν : 0 < ν) {P : ℕ} (hP : 5 * d + 1 ≤ P)
    {Q : Fin 2 → Multiplier d} {BQ : ℝ} (hBQ : ∀ η, ‖Q η‖ ≤ BQ) {K : Fin 2 → ℝ≥0}
    (hK : ∀ η, LipschitzWith (K η) fun p ↦ Q η p) (hQint : ∀ η, Integrable fun p ↦ Q η p)
    {M : ℤ} (hM : 0 ≤ M) (k : Fin d → ℤ) (lab : C.Node → Bool) (a : Fin (Fintype.card C.Node))
    (x : Fin (Fintype.card C.Node) → Fin 5 → Fin d → ℤ) :
    ∑ z ∈ C.groupSet e M a, C.pieceFactorE e L ε ν ξ Q k lab P a (Function.update x a z) ≤
      L ^ (C.groupDeg e a * d) * C.pieceConstE e L ε ν P Q BQ K M lab a := by
  have hL0 : 0 < L := by linarith
  have hBQ0 : 0 ≤ BQ := (norm_nonneg _).trans (hBQ 0)
  by_cases hlab : lab (e a)
  · calc ∑ z ∈ C.groupSet e M a, C.pieceFactorE e L ε ν ξ Q k lab P a (Function.update x a z)
        ≤ ∑ z ∈ C.groupSet e M a, C.nodeFactor e L ε ν ξ Q
            (C.assemble e (Function.update x a z) k) (e a) ^ P := by
          refine sum_le_sum fun z _ ↦ ?_
          unfold pieceFactorE
          split_ifs
          · exact le_rfl
          · exact pow_nonneg (nodeFactor_nonneg _ _ _ _ _ _ _) _
      _ ≤ L ^ (C.groupDeg e a * d) * C.neutralConst d P Q BQ K (e a) / ν ^ P :=
          neutral_node_bound hL hν hP hBQ hK hQint M x a k
      _ = L ^ (C.groupDeg e a * d) * C.pieceConstE e L ε ν P Q BQ K M lab a := by
          simp only [pieceConstE, hlab, ↓reduceIte]
          ring
  · have hΦ : ∀ z, C.pieceFactorE e L ε ν ξ Q k lab P a (Function.update x a z) =
        if C.IsNeutralAt e L ε (C.assemble e (Function.update x a z) k) (e a) then 0 else
          C.nodeFactor e L ε ν ξ Q (C.assemble e (Function.update x a z) k) (e a) ^ P := by
      intro z
      unfold pieceFactorE
      simp only [hlab, Bool.false_eq_true, iff_false]
      by_cases h : C.IsNeutralAt e L ε (C.assemble e (Function.update x a z) k) (e a) <;>
        simp [h]
    rw [sum_congr rfl fun z _ ↦ hΦ z]
    by_cases hj : C.groupDeg e a = 0
    · rw [sum_eq_zero fun z _ ↦ by
        simp [isNeutralAt_of_nodeDeg_eq_zero (L := L) (ε := ε) (by rwa [← groupDeg_eq_nodeDeg]) _]]
      exact mul_nonneg (by positivity) (pieceConstE_nonneg hL0 hν P Q hBQ0 K hM lab a)
    · have hgood := good_node_boundE (ξ := ξ) (P := P) he hd hL hε hν (by omega) hBQ hM x a k
      refine hgood.trans ?_
      have hq : 1 ≤ C.groupDeg e a * d := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hj (by omega))
      refine (good_boundE_le hL0 hν.le hBQ0 hM hq hd).trans (le_of_eq ?_)
      simp only [pieceConstE, hlab, Bool.false_eq_true, ↓reduceIte]
      ring

/-- **The piece estimate**: `∑_{κ ∈ 𝒟^b} ∏_𝔫 A_𝔫^P ≤ L^{2nd} ∏_a c_a`. -/
theorem pieceE_sum_pow_le (he : e ∈ C.compatibleOrders) (hd : 0 < d) {L ε ν ξ : ℝ}
    (hL : 1 ≤ L) (hε : 0 < ε) (hν : 0 < ν) {P : ℕ} (hP : 5 * d + 1 ≤ P)
    {Q : Fin 2 → Multiplier d} {BQ : ℝ} (hBQ : ∀ η, ‖Q η‖ ≤ BQ) {K : Fin 2 → ℝ≥0}
    (hK : ∀ η, LipschitzWith (K η) fun p ↦ Q η p) (hQint : ∀ η, Integrable fun p ↦ Q η p)
    {R : ℝ} (hR : 0 ≤ R) (k : Fin d → ℤ) (lab : C.Node → Bool) :
    ∑ κ ∈ C.pieceE e L ε R k lab, ∏ w, C.nodeFactor e L ε ν ξ Q (C.vtxWave κ.1) w ^ P ≤
      L ^ (2 * Fintype.card C.Node * d) * ∏ a, C.pieceConstE e L ε ν P Q BQ K
        ((2 * Fintype.card C.Node + 1) * ⌈R * L⌉) lab a := by
  have hL0 : 0 < L := by linarith
  have hBQ0 : 0 ≤ BQ := (norm_nonneg _).trans (hBQ 0)
  obtain ⟨M, hMdef⟩ : ∃ M : ℤ, M = (2 * Fintype.card C.Node + 1) * ⌈R * L⌉ := ⟨_, rfl⟩
  have hM : 0 ≤ M := by
    have : (0 : ℤ) ≤ ⌈R * L⌉ := Int.ceil_nonneg (mul_nonneg hR hL0.le)
    rw [hMdef]
    positivity
  rw [← hMdef]
  have hdep : ∀ a x y, (∀ b, a ≤ b → x b = y b) → C.pieceFactorE e L ε ν ξ Q k lab P a x =
      C.pieceFactorE e L ε ν ξ Q k lab P a y := by
    intro a x y hxy
    have hag : C.AgreeFrom e (e.symm (e a)) (C.assemble e x k) (C.assemble e y k) := by
      rw [Equiv.symm_apply_apply]
      exact C.agreeFrom_assemble e fun b hb ↦ hxy b (Fin.le_def.mpr hb)
    unfold pieceFactorE
    rw [nodeFactor_congr hag]
    simp only [isNeutralAt_congr he hag]
  have hiter := sum_prod_le_of_triangular (Fintype.card C.Node) (C.groupSet e M)
    (C.pieceFactorE e L ε ν ξ Q k lab P)
    (fun a ↦ L ^ (C.groupDeg e a * d) * C.pieceConstE e L ε ν P Q BQ K M lab a)
    (fun a x ↦ pieceFactorE_nonneg _ _ _ _ _ _ _ _ _ _)
    (fun a ↦ mul_nonneg (by positivity) (pieceConstE_nonneg hL0 hν P Q hBQ0 K hM lab a)) hdep
    (fun a x _ ↦ pieceFactorE_sum_le he hd hL hε hν hP hBQ hK hQint hM k lab a x)
  have hle := pieceE_sum_le_box (C := C) he L ε ν ξ R Q k lab P
  rw [← hMdef] at hle
  refine hle.trans (hiter.trans (le_of_eq ?_))
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, ← sum_mul, sum_groupDeg hd he]

/-- **Hölder on the fibre**: with `F_b = L^{-2nd} ∑_{κ ∈ 𝒟^b} ∏_𝔫 A_𝔫(κ)`,
`F_b^P ≤ ((2R+3)^{2nd})^{P-1} ∏_a c_a`. -/
theorem pieceE_holder (he : e ∈ C.compatibleOrders) (hd : 0 < d) {L ε ν ξ : ℝ}
    (hL : 1 ≤ L) (hε : 0 < ε) (hν : 0 < ν) {P : ℕ} (hP : 5 * d + 1 ≤ P)
    {Q : Fin 2 → Multiplier d} {BQ : ℝ} (hBQ : ∀ η, ‖Q η‖ ≤ BQ) {K : Fin 2 → ℝ≥0}
    (hK : ∀ η, LipschitzWith (K η) fun p ↦ Q η p) (hQint : ∀ η, Integrable fun p ↦ Q η p)
    {R : ℝ} (hR : 0 ≤ R) (k : Fin d → ℤ) (lab : C.Node → Bool) :
    ((L ^ (2 * Fintype.card C.Node * d))⁻¹ *
      ∑ κ ∈ C.pieceE e L ε R k lab, ∏ w, C.nodeFactor e L ε ν ξ Q (C.vtxWave κ.1) w) ^ P ≤
      ((2 * R + 3) ^ (2 * Fintype.card C.Node * d)) ^ (P - 1) *
        ∏ a, C.pieceConstE e L ε ν P Q BQ K ((2 * Fintype.card C.Node + 1) * ⌈R * L⌉) lab a := by
  have hL0 : 0 < L := by linarith
  have hP1 : P = (P - 1) + 1 := by omega
  have hjensen := pow_sum_le_card_mul_sum_pow (s := C.pieceE e L ε R k lab)
    (f := fun κ ↦ ∏ w, C.nodeFactor e L ε ν ξ Q (C.vtxWave κ.1) w)
    (fun κ _ ↦ prod_nonneg fun w _ ↦ nodeFactor_nonneg _ _ _ _ _ _ _) (P - 1)
  rw [← hP1] at hjensen
  simp only [← prod_pow] at hjensen
  have hmain := pieceE_sum_pow_le (ξ := ξ) he hd hL hε hν hP hBQ hK hQint hR k lab
  have hcard : ((L ^ (2 * Fintype.card C.Node * d))⁻¹ * (C.pieceE e L ε R k lab).card) ≤
      (2 * R + 3) ^ (2 * Fintype.card C.Node * d) := by
    have h1 : ((C.pieceE e L ε R k lab).card : ℝ) ≤ (C.boundedDecos L R k).card := by
      exact_mod_cast card_filter_le _ _
    have h2 : ((C.boundedDecos L R k).card : ℝ) ≤
        ((ballFinset L R d).card : ℝ) ^ (2 * Fintype.card C.Node) := by
      exact_mod_cast C.card_boundedDecos_le L R k
    have h3 : ((ballFinset L R d).card : ℝ) ≤ ((2 * R + 3) * L) ^ d := card_ballFinset_le hL hR
    have h4 : ((ballFinset L R d).card : ℝ) ^ (2 * Fintype.card C.Node) ≤
        (((2 * R + 3) * L) ^ d) ^ (2 * Fintype.card C.Node) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) h3 _
    rw [inv_mul_le_iff₀ (by positivity)]
    calc ((C.pieceE e L ε R k lab).card : ℝ)
        ≤ (((2 * R + 3) * L) ^ d) ^ (2 * Fintype.card C.Node) := h1.trans (h2.trans h4)
      _ = L ^ (2 * Fintype.card C.Node * d) * (2 * R + 3) ^ (2 * Fintype.card C.Node * d) := by
          rw [← pow_mul, mul_pow, mul_comm d (2 * Fintype.card C.Node)]
          ring
  have hsum0 : 0 ≤ (L ^ (2 * Fintype.card C.Node * d))⁻¹ *
      ∑ κ ∈ C.pieceE e L ε R k lab, ∏ w, C.nodeFactor e L ε ν ξ Q (C.vtxWave κ.1) w ^ P :=
    mul_nonneg (by positivity) (sum_nonneg fun κ _ ↦ prod_nonneg fun w _ ↦
      pow_nonneg (nodeFactor_nonneg _ _ _ _ _ _ _) _)
  calc ((L ^ (2 * Fintype.card C.Node * d))⁻¹ *
        ∑ κ ∈ C.pieceE e L ε R k lab, ∏ w, C.nodeFactor e L ε ν ξ Q (C.vtxWave κ.1) w) ^ P
      = ((L ^ (2 * Fintype.card C.Node * d))⁻¹) ^ P *
          (∑ κ ∈ C.pieceE e L ε R k lab, ∏ w, C.nodeFactor e L ε ν ξ Q (C.vtxWave κ.1) w) ^ P :=
        mul_pow _ _ _
    _ ≤ ((L ^ (2 * Fintype.card C.Node * d))⁻¹) ^ P *
          (((C.pieceE e L ε R k lab).card : ℝ) ^ (P - 1) *
            ∑ κ ∈ C.pieceE e L ε R k lab, ∏ w, C.nodeFactor e L ε ν ξ Q (C.vtxWave κ.1) w ^ P) :=
        mul_le_mul_of_nonneg_left hjensen (by positivity)
    _ = ((L ^ (2 * Fintype.card C.Node * d))⁻¹ * (C.pieceE e L ε R k lab).card) ^ (P - 1) *
          ((L ^ (2 * Fintype.card C.Node * d))⁻¹ *
            ∑ κ ∈ C.pieceE e L ε R k lab, ∏ w, C.nodeFactor e L ε ν ξ Q (C.vtxWave κ.1) w ^ P) := by
        have hx : ((L ^ (2 * Fintype.card C.Node * d))⁻¹) ^ P =
            ((L ^ (2 * Fintype.card C.Node * d))⁻¹) ^ (P - 1) *
              (L ^ (2 * Fintype.card C.Node * d))⁻¹ := by
          rw [← pow_succ, ← hP1]
        rw [hx, mul_pow]
        ring
    _ ≤ ((2 * R + 3) ^ (2 * Fintype.card C.Node * d)) ^ (P - 1) *
          ((L ^ (2 * Fintype.card C.Node * d))⁻¹ * (L ^ (2 * Fintype.card C.Node * d) *
            ∏ a, C.pieceConstE e L ε ν P Q BQ K ((2 * Fintype.card C.Node + 1) * ⌈R * L⌉) lab a)) :=
        mul_le_mul (pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr (pow_nonneg hL0.le _))
            (Nat.cast_nonneg _)) hcard (P - 1))
          (mul_le_mul_of_nonneg_left hmain (inv_nonneg.mpr (pow_nonneg hL0.le _))) hsum0
          (pow_nonneg (pow_nonneg (by linarith) _) _)
    _ = ((2 * R + 3) ^ (2 * Fintype.card C.Node * d)) ^ (P - 1) *
          ∏ a, C.pieceConstE e L ε ν P Q BQ K ((2 * Fintype.card C.Node + 1) * ⌈R * L⌉) lab a := by
        rw [inv_mul_cancel_left₀ (by positivity)]

/-! ### The mismatch volume -/

theorem card_pieceE_le (he : e ∈ C.compatibleOrders) {n₁ n₂ : ℕ} {ι₁ ι₂ : ℤˣ} {η₁ η₂ : Fin 2}
    (hT : C.T ∈ trees n₁ ι₁ η₁) (hT' : C.T' ∈ trees n₂ ι₂ η₂) {L ε R : ℝ} (hL : 1 ≤ L)
    (hR : 0 ≤ R) (k : Fin d → ℤ) {lab : C.Node → Bool}
    (hdeg : ∀ w, lab w = true → C.IsDeg e w) :
    (L ^ (2 * Fintype.card C.Node * d))⁻¹ * (C.pieceE e L ε R k lab).card ≤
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
  obtain ⟨small, hsmalldef⟩ : ∃ small : Finset (Fin d → ℤ),
      small = Fintype.piFinset fun _ ↦ Icc ⌈-(Real.sqrt ε * L)⌉ ⌊Real.sqrt ε * L⌋ := ⟨_, rfl⟩
  obtain ⟨V, hVdef⟩ : ∃ V : Fin (r + 1) → Finset (Fin d → ℤ), V = Fin.cons {k} fun _ ↦ small :=
    ⟨_, rfl⟩
  have hT_mem : ∀ κ ∈ (C.pieceE e L ε R k lab).map ⟨Subtype.val, Subtype.val_injective⟩,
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
      have hneu := (isNeutral_of_isNeutralAt he ((hlab (a (eqv.symm j)).1.1).mpr hl)).2
        (a (eqv.symm j)).1.2 hf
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
  have hcountR : ((C.pieceE e L ε R k lab).card : ℝ) ≤
      (((2 * R + 3) * L) ^ d) ^ (2 * Fintype.card C.Node - r) *
        ((2 * Real.sqrt ε * L + 1) ^ d) ^ r := by
    have h1 : ((C.pieceE e L ε R k lab).card : ℝ) ≤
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

/-- **The mismatch bound** for a piece: `F_b ≤ (B_Q/ν)^n (2R+3)^{d(2n-r)} (2√ε + 1/L)^{dr}`. -/
theorem pieceE_le_mismatch (he : e ∈ C.compatibleOrders) {n₁ n₂ : ℕ} {ι₁ ι₂ : ℤˣ}
    {η₁ η₂ : Fin 2} (hT : C.T ∈ trees n₁ ι₁ η₁) (hT' : C.T' ∈ trees n₂ ι₂ η₂)
    {L ε ν ξ R : ℝ} (hL : 1 ≤ L) (hν : 0 < ν) (hR : 0 ≤ R)
    {Q : Fin 2 → Multiplier d} {BQ : ℝ} (hBQ : ∀ η, ‖Q η‖ ≤ BQ) (k : Fin d → ℤ)
    {lab : C.Node → Bool} (hdeg : ∀ w, lab w = true → C.IsDeg e w) :
    (L ^ (2 * Fintype.card C.Node * d))⁻¹ *
      ∑ κ ∈ C.pieceE e L ε R k lab, ∏ w, C.nodeFactor e L ε ν ξ Q (C.vtxWave κ.1) w ≤
      (BQ / ν) ^ Fintype.card C.Node *
        ((2 * R + 3) ^ (d * (2 * Fintype.card C.Node - C.mismatchRank e lab)) *
          (2 * Real.sqrt ε + 1 / L) ^ (d * C.mismatchRank e lab)) := by
  have hL0 : 0 < L := by linarith
  have hBQ0 : 0 ≤ BQ := (norm_nonneg _).trans (hBQ 0)
  have hpt : ∀ κ ∈ C.pieceE e L ε R k lab,
      ∏ w, C.nodeFactor e L ε ν ξ Q (C.vtxWave κ.1) w ≤ (BQ / ν) ^ Fintype.card C.Node := by
    intro κ _
    rw [← card_univ, ← prod_const]
    exact prod_le_prod₀ (fun w _ ↦ nodeFactor_nonneg _ _ _ _ _ _ _) fun w _ ↦
      (nodeFactor_le hν Q _ w).trans
        (div_le_div_of_nonneg_right (norm_coordWeight_le L hBQ _ w) hν.le)
  calc (L ^ (2 * Fintype.card C.Node * d))⁻¹ *
        ∑ κ ∈ C.pieceE e L ε R k lab, ∏ w, C.nodeFactor e L ε ν ξ Q (C.vtxWave κ.1) w
      ≤ (L ^ (2 * Fintype.card C.Node * d))⁻¹ *
          ((C.pieceE e L ε R k lab).card * (BQ / ν) ^ Fintype.card C.Node) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum hpt
    _ = (BQ / ν) ^ Fintype.card C.Node *
          ((L ^ (2 * Fintype.card C.Node * d))⁻¹ * (C.pieceE e L ε R k lab).card) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (card_pieceE_le he hT hT' hL hR k hdeg)
          (by positivity)

/-! ### The geometric mean, with `θ = (32P)⁻¹` -/

/-- **Geometric mean of the two piece bounds**, using `g ≤ 4 g'`. -/
theorem combine_bounds32 {F A B ν ε : ℝ} {n g g' r P : ℕ} (hF : 0 ≤ F) (hP : 1 ≤ P)
    (hA : 1 ≤ A) (hB : 0 ≤ B) (hν : 0 < ν) (hε : 0 < ε) (hε1 : ε ≤ 1) (hg : g ≤ 4 * g')
    (h1 : F ^ P ≤ A ^ (n * P) * (ν ^ n)⁻¹ ^ P * (ε ^ (1 / 4 : ℝ)) ^ g')
    (h2 : F ≤ B ^ n * (ν ^ n)⁻¹ * ε ^ ((r : ℝ) / 2)) :
    F ≤ max A B ^ n * (ν ^ n)⁻¹ * ε ^ (((g + r : ℕ) : ℝ) / (32 * P)) := by
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  have hνn : 0 < (ν ^ n)⁻¹ := by positivity
  have hX : F ≤ A ^ n * (ν ^ n)⁻¹ * ε ^ ((g' : ℝ) / (4 * P)) := by
    have hrhs : A ^ (n * P) * (ν ^ n)⁻¹ ^ P * (ε ^ (1 / 4 : ℝ)) ^ g' =
        (A ^ n * (ν ^ n)⁻¹ * ε ^ ((g' : ℝ) / (4 * P))) ^ P := by
      rw [mul_pow, mul_pow, pow_mul, ← Real.rpow_natCast (ε ^ ((g' : ℝ) / (4 * P))),
        ← Real.rpow_mul hε.le, ← Real.rpow_natCast (ε ^ (1 / 4 : ℝ)), ← Real.rpow_mul hε.le]
      congr 2
      field_simp
    rw [hrhs] at h1
    exact (pow_le_pow_iff_left₀ hF (by positivity) (by omega)).mp h1
  have hX' : F ≤ A ^ n * (ν ^ n)⁻¹ * ε ^ ((g : ℝ) / (16 * P)) := by
    refine hX.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine Real.rpow_le_rpow_of_exponent_ge hε hε1 ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (g : ℝ) ≤ 4 * g' := by exact_mod_cast hg
    nlinarith
  have hsq : F ^ 2 ≤ (A ^ n * (ν ^ n)⁻¹ * ε ^ ((g : ℝ) / (16 * P))) *
      (B ^ n * (ν ^ n)⁻¹ * ε ^ ((r : ℝ) / 2)) := by
    rw [sq]
    exact mul_le_mul hX' h2 hF (by positivity)
  have hM : A ^ n * B ^ n ≤ (max A B ^ n) ^ 2 := by
    rw [← mul_pow, sq, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by linarith) hB)
      (mul_le_mul (le_max_left A B) (le_max_right A B) hB (by linarith [le_max_left A B])) n
  have hexp : ε ^ ((g : ℝ) / (16 * P)) * ε ^ ((r : ℝ) / 2) ≤
      (ε ^ (((g + r : ℕ) : ℝ) / (32 * P))) ^ 2 := by
    rw [← Real.rpow_add hε, ← Real.rpow_natCast (ε ^ (((g + r : ℕ) : ℝ) / (32 * P))),
      ← Real.rpow_mul hε.le]
    refine Real.rpow_le_rpow_of_exponent_ge hε hε1 ?_
    push_cast
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have : ((g : ℝ) + r) / (32 * P) * 2 = g / (16 * P) + r * (1 / (16 * P)) := by
      field_simp
      ring
    rw [this]
    have h16 : (r : ℝ) * (1 / (16 * (P : ℝ))) ≤ (r : ℝ) / 2 := by
      have : (1 : ℝ) / (16 * P) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (1 : ℝ) ≤ P := by exact_mod_cast hP
        linarith
      nlinarith
    linarith
  have hfinal : F ^ 2 ≤ (max A B ^ n * (ν ^ n)⁻¹ * ε ^ (((g + r : ℕ) : ℝ) / (32 * P))) ^ 2 := by
    refine hsq.trans ?_
    have e1 : (A ^ n * (ν ^ n)⁻¹ * ε ^ ((g : ℝ) / (16 * P))) *
        (B ^ n * (ν ^ n)⁻¹ * ε ^ ((r : ℝ) / 2)) = (A ^ n * B ^ n) * ((ν ^ n)⁻¹) ^ 2 *
          (ε ^ ((g : ℝ) / (16 * P)) * ε ^ ((r : ℝ) / 2)) := by ring
    rw [e1, mul_pow, mul_pow]
    have h0 : 0 ≤ ε ^ ((g : ℝ) / (16 * P)) * ε ^ ((r : ℝ) / 2) := by positivity
    calc A ^ n * B ^ n * ((ν ^ n)⁻¹) ^ 2 * (ε ^ ((g : ℝ) / (16 * P)) * ε ^ ((r : ℝ) / 2))
        ≤ (max A B ^ n) ^ 2 * ((ν ^ n)⁻¹) ^ 2 *
            (ε ^ ((g : ℝ) / (16 * P)) * ε ^ ((r : ℝ) / 2)) := by gcongr
      _ ≤ (max A B ^ n) ^ 2 * ((ν ^ n)⁻¹) ^ 2 *
            (ε ^ (((g + r : ℕ) : ℝ) / (32 * P))) ^ 2 := by gcongr
  exact (pow_le_pow_iff_left₀ hF (by positivity) (by norm_num)).mp hfinal

/-- The good degree is at most four times the number of good nodes (`j_𝔫 ≤ 4`). -/
theorem good_le_four_mul (he : e ∈ C.compatibleOrders) (lab : C.Node → Bool) :
    (∑ a, if lab (e a) then 0 else C.groupDeg e a) ≤
      4 * (univ.filter fun a ↦ lab (e a) = false).card := by
  classical
  rw [card_eq_sum_ones, mul_sum, sum_filter]
  refine sum_le_sum fun a _ ↦ ?_
  have hj : C.groupDeg e a ≤ 4 := groupDeg_le_four he a
  cases lab (e a) <;> simp [hj]

/-- **The weighted estimate for one piece** (eq. (3.24) for one piece, with the exponent
`(32P)⁻¹` in the gain base `ε'`): if the nodes labelled neutral are degenerate, the neutral
constants are at most `C_tr` and the good constants at most `ε'^{1/4}`, then
`F_b ≤ K^n ν^{-n} ε'^{(g+r)/(32P)}`, where `g = ∑_{good} j_𝔫` and `r` is the mismatch rank, for
every gain base `ε'` with `ε ≤ ε' ≤ 1` and `1/L ≤ √ε'`. Lemma 3.13 takes
`ε' = ε^{min(1,2β)}`. -/
theorem weighted_pieceE_bound {n₁ n₂ : ℕ} {ι₁ ι₂ : ℤˣ} {η₁ η₂ : Fin 2}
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
      ∑ κ ∈ C.pieceE e L ε R k lab, ∏ w, C.nodeFactor e L ε ν ξ Q (C.vtxWave κ.1) w ≤
      max ((2 * R + 3) ^ (2 * d) * (max Ctr 1 * Real.sqrt (5 * d)))
          (max BQ 1 * (2 * R + 3) ^ (2 * d) * 9 ^ d) ^
          Fintype.card C.Node * (ν ^ Fintype.card C.Node)⁻¹ *
        ε' ^ ((((∑ a, if lab (e a) then 0 else C.groupDeg e a) + C.mismatchRank e lab : ℕ) : ℝ) /
          (32 * P)) := by
  set F := (L ^ (2 * Fintype.card C.Node * d))⁻¹ *
    ∑ κ ∈ C.pieceE e L ε R k lab, ∏ w, C.nodeFactor e L ε ν ξ Q (C.vtxWave κ.1) w with hFdef
  have hL0 : 0 < L := by linarith
  have hBQ0 : 0 ≤ BQ := (norm_nonneg _).trans (hBQ 0)
  have hF0 : 0 ≤ F := mul_nonneg (by positivity) (sum_nonneg fun κ _ ↦
    prod_nonneg fun w _ ↦ nodeFactor_nonneg _ _ _ _ _ _ _)
  have hR3 : (1 : ℝ) ≤ 2 * R + 3 := by linarith
  have hs1 : 1 ≤ Real.sqrt (5 * d) := by
    rw [Real.le_sqrt (by norm_num) (by positivity), one_pow]
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set C₁ := max Ctr 1 * Real.sqrt (5 * d)
  have hC₁ : 1 ≤ C₁ := one_le_mul_of_one_le_of_one_le (le_max_right _ _) hs1
  set A := (2 * R + 3) ^ (2 * d) * C₁
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR3) hC₁
  set B := max BQ 1 * (2 * R + 3) ^ (2 * d) * 9 ^ d
  have hB : 0 ≤ B := by positivity
  have hε' : 0 < ε' := hε.trans_le hεε'
  set ε4 := ε' ^ (1 / 4 : ℝ)
  have hε40 : 0 ≤ ε4 := by positivity
  have hP1 : 1 ≤ P := by omega
  have hH := pieceE_holder (ξ := ξ) he hd hL hε hν hP hBQ hK hQint hR k lab
  have hM0 : (0 : ℤ) ≤ (2 * Fintype.card C.Node + 1) * ⌈R * L⌉ := by
    have : (0 : ℤ) ≤ ⌈R * L⌉ := Int.ceil_nonneg (mul_nonneg hR hL0.le)
    positivity
  have hconst : ∀ a, C.pieceConstE e L ε ν P Q BQ K
      ((2 * Fintype.card C.Node + 1) * ⌈R * L⌉) lab a ≤
      (if lab (e a) then C₁ else C₁ * ε4) / ν ^ P := by
    intro a
    unfold pieceConstE
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    split_ifs with hl
    · calc C.neutralConst d P Q BQ K (e a) ≤ max Ctr 1 := (hCtr _).trans (le_max_left _ _)
        _ ≤ C₁ := le_mul_of_one_le_right (zero_le_one.trans (le_max_right _ _)) hs1
    · have hj : C.groupDeg e a ≤ 5 := groupDeg_le_five a
      have hg := hgood _ (Nat.mul_le_mul_right d hj)
      calc Real.sqrt (5 * d) * goodConst L ε ν P BQ ((2 * Fintype.card C.Node + 1) * ⌈R * L⌉)
            (C.groupDeg e a * d) ≤ Real.sqrt (5 * d) * ε4 :=
            mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg _)
        _ ≤ C₁ * ε4 := mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_left (Real.sqrt_nonneg _) (le_max_right _ _)) hε40
  have hite : ∏ a, (if lab (e a) then C₁ else C₁ * ε4) =
      C₁ ^ Fintype.card C.Node * ε4 ^ (univ.filter fun a ↦ lab (e a) = false).card := by
    rw [prod_ite, prod_const, prod_const, mul_pow C₁ ε4, ← mul_assoc, ← pow_add]
    congr 2
    rw [card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  have hprod : ∏ a, C.pieceConstE e L ε ν P Q BQ K
      ((2 * Fintype.card C.Node + 1) * ⌈R * L⌉) lab a ≤
      C₁ ^ Fintype.card C.Node * ((ν ^ Fintype.card C.Node)⁻¹) ^ P *
        ε4 ^ (univ.filter fun a ↦ lab (e a) = false).card := by
    calc ∏ a, C.pieceConstE e L ε ν P Q BQ K ((2 * Fintype.card C.Node + 1) * ⌈R * L⌉) lab a
        ≤ ∏ a, (if lab (e a) then C₁ else C₁ * ε4) / ν ^ P :=
          prod_le_prod₀ (fun a _ ↦ pieceConstE_nonneg hL0 hν P Q hBQ0 K hM0 lab a)
            fun a _ ↦ hconst a
      _ = (∏ a, (if lab (e a) then C₁ else C₁ * ε4)) * ((ν ^ Fintype.card C.Node)⁻¹) ^ P := by
          rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, div_eq_mul_inv,
            ← pow_mul, inv_pow, ← pow_mul, mul_comm P]
      _ = _ := by rw [hite]; ring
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
          ∏ a, C.pieceConstE e L ε ν P Q BQ K ((2 * Fintype.card C.Node + 1) * ⌈R * L⌉) lab a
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
  have hr := mismatchRank_le hT hT' hadm
  have hM := pieceE_le_mismatch (ξ := ξ) he hT hT' hL hν hR hBQ k (ε := ε) hadm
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
  exact combine_bounds32 hF0 hP1 hA hB hν hε' hε'1 (good_le_four_mul he lab) h1 h2

end Couple

end WaveTurbulence
