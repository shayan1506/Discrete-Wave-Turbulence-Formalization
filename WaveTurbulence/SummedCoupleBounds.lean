/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.SummedCoupleTrees
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The summed ordered couple terms for fixed parameters

Steps of the proof of Proposition 3.16 (summed couple estimate) of the paper: the sum over the
couples in the region `|ξ| ≤ ε^{-2}` of the contour integral (the display before eq. (3.36)), the
region `|ξ| > ε^{-2}` (eq. (3.37)), and the fully resonant couples (eq. (3.38)).

For fixed `δ ∈ (0, 1]`, `L ≥ 1`, `ε > 0`, a gain base `ε'` with `ε ≤ ε' ≤ 1` and `1/L ≤ √ε'`
(for instance `ε' = ε` when `1/L ≤ √ε`), and `n ≥ 1`:

* `norm_orderedCoupleTerm_le_cutA`: one ordered couple term is at most
  `A_n ∑_λ ε'^{θh(λ)} + H_n` (split at `X = ε^{-2}`), with the coefficients `cutA` and `cutH`;
* `sum_nonres_total_le`: the nonresonant terms of total order `n` sum to at most
  `16 (n+1) (40e)^{n+2} (A_n n! 200000^n S_n(ε') + (2n+1)! n! H_n)`;
* `sum_res_total_le`: the fully resonant terms of total order `n` sum to at most
  `Λ_r^{n+1} (e^n/2π) B_M^{2n+1} (2R+3)^{2nd} B_Q^n π δ^n`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree Finset Torus MeasureTheory
open scoped NNReal

namespace Couple

theorem card_node_of_mem_coupleFinset {n₁ n₂ : ℕ} {η₁ η₂ : Fin 2} {ι₁ ι₂ : ℤˣ} {C : Couple}
    (hC : C ∈ coupleFinset n₁ n₂ η₁ η₂ ι₁ ι₂) : Fintype.card C.Node = n₁ + n₂ := by
  obtain ⟨hT, hT'⟩ := mem_coupleFinset.mp hC
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, card_nodeSet, card_nodeSet,
    IsTree.numNodes_eq hT, IsTree.numNodes_eq hT']

/-- The constant `K = max((2R+3)^{2d} max(C_tr, 1), max(B_Q, 1)(2R+3)^{2d} 9^d)` of the weighted
piece estimate. -/
def pieceKc (d : ℕ) (R Ctr BQ : ℝ) : ℝ :=
  max ((2 * R + 3) ^ (2 * d) * max Ctr 1) (max BQ 1 * (2 * R + 3) ^ (2 * d) * 9 ^ d)

theorem pieceKc_nonneg (d : ℕ) {R : ℝ} (hR : 0 ≤ R) (Ctr BQ : ℝ) : 0 ≤ pieceKc d R Ctr BQ :=
  le_max_of_le_right (by positivity)

/-- The coefficient `A_n = (e^n/2π) B_M^{2n+1} 4 K^n (n/δ)^{-n} log(1 + ε^{-2})`. -/
def cutA (n : ℕ) (δ ε BM Kc : ℝ) : ℝ :=
  Real.exp n / (2 * Real.pi) * BM ^ (2 * n + 1) *
    (4 * Kc ^ n * (((n : ℝ) / δ) ^ n)⁻¹ * Real.log (1 + ε⁻¹ ^ 2))

/-- The coefficient `H_n = (e^n/2π) B_M^{2n+1} (2R+3)^{2nd} (2B_Q)^n 2 (ε^{-2})^{-n}/n`. -/
def cutH (n d : ℕ) (ε BM BQ R : ℝ) : ℝ :=
  Real.exp n / (2 * Real.pi) * BM ^ (2 * n + 1) *
    ((2 * R + 3) ^ (2 * n * d) * (2 * BQ) ^ n * (2 * ((ε⁻¹ ^ 2) ^ (-(n : ℝ)) / n)))

theorem cutA_nonneg (n : ℕ) {δ BM Kc : ℝ} (ε : ℝ) (hδ : 0 < δ) (hBM : 0 ≤ BM)
    (hKc : 0 ≤ Kc) : 0 ≤ cutA n δ ε BM Kc := by
  have hlog : 0 ≤ Real.log (1 + ε⁻¹ ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg ε⁻¹])
  unfold cutA
  positivity

theorem cutH_nonneg (n d : ℕ) {ε BM BQ R : ℝ} (hε : 0 < ε) (hBM : 0 ≤ BM) (hBQ : 0 ≤ BQ)
    (hR : 0 ≤ R) : 0 ≤ cutH n d ε BM BQ R := by
  unfold cutH
  positivity

variable {d : ℕ}

/-- **One ordered couple term**, split at `X = ε^{-2}` and with the weighted estimate on the
central part: `|J_C^{<'}| ≤ A_n ∑_λ ε'^{θh(λ)} + H_n`, `θ = 1/(40P)`. -/
theorem norm_orderedCoupleTerm_le_cutA {n₁ n₂ n : ℕ} {η₁ η₂ : Fin 2} {ι₁ ι₂ : ℤˣ} {C : Couple}
    (hC : C ∈ coupleFinset n₁ n₂ η₁ η₂ ι₁ ι₂) (hn12 : n₁ + n₂ = n)
    {e : Fin (Fintype.card C.Node) ≃ C.Node} (he : e ∈ C.compatibleOrders) (hd : 0 < d)
    (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {t : ℝ} (ht : t ≤ δ) {L ε ε' R : ℝ}
    (hL : 1 ≤ L) (hε : 0 < ε) (hεε' : ε ≤ ε') (hε'1 : ε' ≤ 1) (hLε' : 1 / L ≤ Real.sqrt ε')
    (hR : 0 ≤ R) {P : ℕ}
    (hP : 5 * d + 1 ≤ P) {Q : Fin 2 → Multiplier d} {BQ : ℝ} (hBQ : ∀ η, ‖Q η‖ ≤ BQ)
    {K : Fin 2 → ℝ≥0} (hK : ∀ η, LipschitzWith (K η) fun p ↦ Q η p)
    (hQint : ∀ η, Integrable fun p ↦ Q η p) {Ctr : ℝ}
    (hCtr : ∀ (C : Couple) w, C.neutralConst d P Q BQ K w ≤ Ctr) {BM : ℝ}
    {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ} (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (hgood : ∀ q ≤ 5 * d,
      goodConst L ε ((n : ℝ) / δ) P BQ ((2 * (n : ℤ) + 1) * ⌈R * L⌉) q ≤ ε' ^ (1 / 4 : ℝ))
    (htail : 12 * d * n * ((2 * n + 1) * (R + 1)) ^ 2 * ε ≤ 1) (k : Fin d → ℤ) :
    ‖C.orderedCoupleTerm ε L δ Q M t k e‖ ≤
      cutA n δ ε BM (pieceKc d R Ctr BQ) * C.cutWeight e (1 / (40 * P)) ε' +
        cutH n d ε BM BQ R := by
  obtain ⟨hT, hT'⟩ := mem_coupleFinset.mp hC
  have hcard : Fintype.card C.Node = n := (card_node_of_mem_coupleFinset hC).trans hn12
  have hn' : 1 ≤ Fintype.card C.Node := hcard ▸ hn
  have hn1 : (1 : ℝ) ≤ Fintype.card C.Node := by exact_mod_cast hn'
  have hδn : δ ≤ Fintype.card C.Node := hδ1.trans hn1
  have hν : (0 : ℝ) < Fintype.card C.Node / δ := div_pos (by linarith) hδ
  have hX0 : (0 : ℝ) < ε⁻¹ ^ 2 := by positivity
  have hBQ0 : 0 ≤ BQ := (norm_nonneg _).trans (hBQ 0)
  have hKc0 := pieceKc_nonneg d hR Ctr BQ
  have hgood' : ∀ q ≤ 5 * d, goodConst L ε (Fintype.card C.Node / δ) P BQ
      ((2 * Fintype.card C.Node + 1) * ⌈R * L⌉) q ≤ ε' ^ (1 / 4 : ℝ) := by
    rw [hcard]
    exact hgood
  have hε' : 0 < ε' := hε.trans_le hεε'
  have hFc := fun ξ ↦ sum_nodeFactor_le_cutWeight (ξ := ξ) hT hT' he hd hL hε hεε' hε'1 hLε' hν
    hP hBQ hK hQint hR (hCtr C) hgood' k
  have hcw0 : 0 ≤ C.cutWeight e (1 / (40 * P)) ε' :=
    sum_nonneg fun lab _ ↦ by split_ifs <;> positivity
  have hFc0 : 0 ≤ pieceKc d R Ctr BQ ^ Fintype.card C.Node *
      (((Fintype.card C.Node : ℝ) / δ) ^ Fintype.card C.Node)⁻¹ *
        C.cutWeight e (1 / (40 * P)) ε' := by positivity
  have htail' : ∀ κ ∈ C.boundedDecos L R k, ∀ w,
      |ε⁻¹ * C.tailPhase L κ.1 e w| ≤ ε⁻¹ ^ 2 / 2 := by
    intro κ hκ w
    have h1 := abs_tailPhase_le (e := e) hL hR hκ w
    have h2 : (6 * d * Fintype.card C.Node * ((2 * Fintype.card C.Node + 1) * (R + 1)) ^ 2 : ℝ) =
        6 * d * n * ((2 * n + 1) * (R + 1)) ^ 2 := by rw [hcard]
    rw [h2] at h1
    rw [abs_mul, abs_of_pos (inv_pos.mpr hε)]
    calc ε⁻¹ * |C.tailPhase L κ.1 e w|
        ≤ ε⁻¹ * (6 * d * n * ((2 * n + 1) * (R + 1)) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ε⁻¹ ^ 2 * (12 * d * n * ((2 * n + 1) * (R + 1)) ^ 2 * ε) / 2 := by
          field_simp
          ring
      _ ≤ ε⁻¹ ^ 2 * 1 / 2 := by gcongr
      _ = ε⁻¹ ^ 2 / 2 := by ring
  have h := C.norm_orderedCoupleTerm_le_split e hδ hδn ht hL hR hMb hM ε hBQ k hn' hX0 hFc0
    (fun ξ ↦ hFc ξ) htail'
  have hA : cutA (Fintype.card C.Node) δ ε BM (pieceKc d R Ctr BQ) =
      cutA n δ ε BM (pieceKc d R Ctr BQ) := by rw [hcard]
  have hH : cutH (Fintype.card C.Node) d ε BM BQ R = cutH n d ε BM BQ R := by rw [hcard]
  rw [← hA, ← hH]
  refine h.trans (le_of_eq ?_)
  unfold cutA cutH pieceKc
  ring

end Couple

/-- Each tree class has at most `(40e)^{m+1}` elements. -/
theorem card_treesFinset_le_pow (m : ℕ) (ι : ℤˣ) (η : Fin 2) :
    ((treesFinset m ι η).card : ℝ) ≤ (40 * Real.exp 1) ^ (m + 1) := by
  have h := card_trees_le m
  have h1 : (treesFinset m ι η).card ≤ ∑ ι : ℤˣ, ∑ η : Fin 2, (treesFinset m ι η).card :=
    (single_le_sum (f := fun η ↦ (treesFinset m ι η).card) (fun _ _ ↦ Nat.zero_le _)
      (mem_univ η)).trans
      (single_le_sum (f := fun ι ↦ ∑ η : Fin 2, (treesFinset m ι η).card)
        (fun _ _ ↦ Nat.zero_le _) (mem_univ ι))
  calc ((treesFinset m ι η).card : ℝ) ≤ ((4 * (5 * m + 1).choose m : ℕ) : ℝ) := by
        exact_mod_cast h1.trans h.1
    _ ≤ _ := by
        push_cast
        exact h.2

theorem sum_const_classes (n : ℕ) (c : ℝ) :
    ∑ _n₁ ∈ range (n + 1), ∑ _η : Fin 2, ∑ _η' : Fin 2, ∑ _ι : ℤˣ, ∑ _ι' : ℤˣ, c =
      (n + 1) * (16 * c) := by
  simp only [sum_const, card_range, card_univ, Fintype.card_fin, Fintype.card_units_int,
    nsmul_eq_mul]
  push_cast
  ring

variable {d : ℕ}

/-- **The nonresonant terms of total order `n`.** -/
theorem sum_nonres_total_le (hd : 0 < d) {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) {L ε ε' R : ℝ} (hL : 1 ≤ L) (hε : 0 < ε) (hεε' : ε ≤ ε') (hε'1 : ε' ≤ 1)
    (hLε' : 1 / L ≤ Real.sqrt ε') (hR : 0 ≤ R) {P : ℕ} (hP : 5 * d + 1 ≤ P)
    {Q : Fin 2 → Multiplier d} {BQ : ℝ} (hBQ : ∀ η, ‖Q η‖ ≤ BQ) {K : Fin 2 → ℝ≥0}
    (hK : ∀ η, LipschitzWith (K η) fun p ↦ Q η p) (hQint : ∀ η, Integrable fun p ↦ Q η p)
    {Ctr : ℝ} (hCtr : ∀ (C : Couple) w, C.neutralConst d P Q BQ K w ≤ Ctr) {BM : ℝ}
    {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ} (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (hgood : ∀ q ≤ 5 * d,
      Couple.goodConst L ε ((n : ℝ) / δ) P BQ ((2 * (n : ℤ) + 1) * ⌈R * L⌉) q ≤
        ε' ^ (1 / 4 : ℝ))
    (htail : 12 * d * n * ((2 * n + 1) * (R + 1)) ^ 2 * ε ≤ 1)
    (tt : ∀ C : Couple, (Fin (Fintype.card C.Node) ≃ C.Node) → ℝ)
    (kk : ∀ C : Couple, (Fin (Fintype.card C.Node) ≃ C.Node) → Fin d → ℤ)
    (htt : ∀ C e, tt C e ≤ δ) :
    ∑ n₁ ∈ range (n + 1), ∑ η : Fin 2, ∑ η' : Fin 2, ∑ ι : ℤˣ, ∑ ι' : ℤˣ,
      ∑ C ∈ (coupleFinset n₁ (n - n₁) η η' ι ι').filter (fun C ↦ C.resCount d ≠ n),
        ∑ e ∈ C.compatibleOrders, ‖C.orderedCoupleTerm ε L δ Q M (tt C e) (kk C e) e‖ ≤
      (n + 1) * (16 * ((40 * Real.exp 1) ^ (n + 2) *
        (Couple.cutA n δ ε BM (Couple.pieceKc d R Ctr BQ) * n.factorial * (200000 : ℝ) ^ n *
            Couple.complexitySeries n (1 / (40 * P)) ε' +
          (2 * n + 1).factorial * n.factorial * Couple.cutH n d ε BM BQ R))) := by
  have hBM : 0 ≤ BM := (norm_nonneg _).trans (hMb 0 0 0)
  have hBQ0 : 0 ≤ BQ := (norm_nonneg _).trans (hBQ 0)
  have hε' : 0 < ε' := hε.trans_le hεε'
  have hA0 := Couple.cutA_nonneg n ε hδ hBM (Couple.pieceKc_nonneg d hR Ctr BQ)
  have hH0 := Couple.cutH_nonneg n d hε hBM hBQ0 hR
  have hS0 := Couple.complexitySeries_nonneg n (1 / (40 * P)) hε'.le
  set W := Couple.cutA n δ ε BM (Couple.pieceKc d R Ctr BQ) * n.factorial * (200000 : ℝ) ^ n *
      Couple.complexitySeries n (1 / (40 * P)) ε' +
    (2 * n + 1).factorial * n.factorial * Couple.cutH n d ε BM BQ R with hW
  have hW0 : 0 ≤ W := by positivity
  rw [← sum_const_classes]
  refine sum_le_sum fun n₁ hn₁ ↦ sum_le_sum fun η _ ↦ sum_le_sum fun η' _ ↦
    sum_le_sum fun ι _ ↦ sum_le_sum fun ι' _ ↦ ?_
  have h12 : n₁ + (n - n₁) = n := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (mem_range.mp hn₁))
  have hcls := sum_class_nonres_le (n₁ := n₁) (n₂ := n - n₁) (η := η) (η' := η') (ι := ι)
    (ι' := ι') (θ := 1 / (40 * P)) hd hε' hA0 hH0
    (fun C e ↦ ‖C.orderedCoupleTerm ε L δ Q M (tt C e) (kk C e) e‖)
    (fun C hC e he ↦ Couple.norm_orderedCoupleTerm_le_cutA hC h12 he hd hn hδ hδ1 (htt C e) hL
      hε hεε' hε'1 hLε' hR hP hBQ hK hQint hCtr hMb hM hgood htail (kk C e))
  rw [h12] at hcls
  refine hcls.trans ?_
  have h1 := card_treesFinset_le_pow n₁ ι η
  have h2 := card_treesFinset_le_pow (n - n₁) ι' η'
  calc ((treesFinset n₁ ι η).card : ℝ) * (treesFinset (n - n₁) ι' η').card * W
      ≤ (40 * Real.exp 1) ^ (n₁ + 1) * (40 * Real.exp 1) ^ (n - n₁ + 1) * W := by gcongr
    _ = (40 * Real.exp 1) ^ (n + 2) * W := by
        rw [← pow_add, show n₁ + 1 + (n - n₁ + 1) = n + 2 by omega]

/-- `n! (n/δ)^{-n} ≤ δ^n`. -/
theorem factorial_mul_inv_pow_le {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    (n.factorial : ℝ) * (((n : ℝ) / δ) ^ n)⁻¹ ≤ δ ^ n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  rw [div_pow, inv_div, mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_left hf (by positivity)

/-- `n! (n/δ)^{1-(n+1)} ≤ δ^n` (real exponent). -/
theorem factorial_mul_rpow_le {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    (n.factorial : ℝ) * ((n : ℝ) / δ) ^ (1 - ((n : ℝ) + 1)) ≤ δ ^ n := by
  rw [show (1 : ℝ) - ((n : ℝ) + 1) = -(n : ℝ) by ring, Real.rpow_neg (by positivity),
    Real.rpow_natCast]
  exact factorial_mul_inv_pow_le hn hδ

/-- **The fully resonant terms of total order `n`.** -/
theorem sum_res_total_le {Λr : ℝ}
    (hΛr : ∀ n q : ℕ, q ≤ n →
      ((∑ n₁ ∈ range (n + 1), ∑ η : Fin 2, ∑ η' : Fin 2, ∑ ι : ℤˣ, ∑ ι' : ℤˣ,
        ((coupleFinset n₁ (n - n₁) η η' ι ι').filter fun C ↦ Couple.resCount d C = q).card :
          ℕ) : ℝ) ≤ Λr ^ (n + 1) * (2 * (n - q) + 1).factorial)
    {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) {L : ℝ} (hL : 1 ≤ L) {R : ℝ} (hR : 0 ≤ R)
    {BM : ℝ} {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ} (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) (ε : ℝ) {Q : Fin 2 → Multiplier d}
    {BQ : ℝ} (hBQ : ∀ η, ‖Q η‖ ≤ BQ)
    (tt : ∀ C : Couple, (Fin (Fintype.card C.Node) ≃ C.Node) → ℝ)
    (kk : ∀ C : Couple, (Fin (Fintype.card C.Node) ≃ C.Node) → Fin d → ℤ)
    (htt : ∀ C e, tt C e ≤ δ) :
    ∑ n₁ ∈ range (n + 1), ∑ η : Fin 2, ∑ η' : Fin 2, ∑ ι : ℤˣ, ∑ ι' : ℤˣ,
      ∑ C ∈ (coupleFinset n₁ (n - n₁) η η' ι ι').filter (fun C ↦ C.resCount d = n),
        ∑ e ∈ C.compatibleOrders, ‖C.orderedCoupleTerm ε L δ Q M (tt C e) (kk C e) e‖ ≤
      Λr ^ (n + 1) * (Real.exp n / (2 * Real.pi) * BM ^ (2 * n + 1) *
        ((2 * R + 3) ^ (2 * n * d) * BQ ^ n * (Real.pi * δ ^ n))) := by
  have hBM : 0 ≤ BM := (norm_nonneg _).trans (hMb 0 0 0)
  have hBQ0 : 0 ≤ BQ := (norm_nonneg _).trans (hBQ 0)
  set Rb : ℝ := Real.exp n / (2 * Real.pi) * BM ^ (2 * n + 1) *
    ((2 * R + 3) ^ (2 * n * d) * BQ ^ n * (Real.pi * δ ^ n)) with hRb
  have hRb0 : 0 ≤ Rb := by positivity
  -- one fully resonant couple
  have hC' : ∀ n₁ η η' ι ι', ∀ C ∈ (coupleFinset n₁ (n - n₁) η η' ι ι').filter
      (fun C ↦ C.resCount d = n), n₁ ≤ n →
      ∑ e ∈ C.compatibleOrders, ‖C.orderedCoupleTerm ε L δ Q M (tt C e) (kk C e) e‖ ≤ Rb := by
    intro n₁ η η' ι ι' C hC hn₁
    obtain ⟨hC, hres⟩ := mem_filter.mp hC
    obtain ⟨hT, hT'⟩ := mem_coupleFinset.mp hC
    have hcard : Fintype.card C.Node = n :=
      (Couple.card_node_of_mem_coupleFinset hC).trans (Nat.add_sub_cancel' hn₁)
    have hn' : 1 ≤ Fintype.card C.Node := hcard ▸ hn
    have hallres : ∀ v, C.IsResonant d v := by
      intro v
      have h1 : (Couple.resSet d C).card = Fintype.card C.Node := by
        rw [hcard]
        exact hres
      exact (Couple.mem_resSet C).mp ((eq_univ_of_card _ h1).symm ▸ mem_univ v)
    set Rc : ℝ := Real.exp (Fintype.card C.Node) / (2 * Real.pi) *
      BM ^ (2 * Fintype.card C.Node + 1) * ((2 * R + 3) ^ (2 * Fintype.card C.Node * d) *
        BQ ^ Fintype.card C.Node * (Real.pi * (Fintype.card C.Node / δ) ^
          (1 - ((Fintype.card C.Node : ℝ) + 1)))) with hRc
    have hRcn : Rc = Real.exp n / (2 * Real.pi) * BM ^ (2 * n + 1) *
        ((2 * R + 3) ^ (2 * n * d) * BQ ^ n * (Real.pi * ((n : ℝ) / δ) ^
          (1 - ((n : ℝ) + 1)))) := by rw [hRc, hcard]
    calc ∑ e ∈ C.compatibleOrders, ‖C.orderedCoupleTerm ε L δ Q M (tt C e) (kk C e) e‖
        ≤ ∑ _e ∈ C.compatibleOrders, Rc := sum_le_sum fun e _ ↦
          C.norm_orderedCoupleTerm_le_resonant hT hT' hallres e hδ (htt C e) hL hR hMb hM ε hBQ
            (kk C e) hn'
      _ = C.compatibleOrders.card * Rc := by rw [sum_const, nsmul_eq_mul]
      _ ≤ n.factorial * Rc := by
          have hc : (C.compatibleOrders.card : ℝ) ≤ n.factorial := by
            have h1 := C.card_compatibleOrders_le
            have h2 : (Fintype.card C.Node).factorial = n.factorial := by rw [hcard]
            exact_mod_cast h1.trans h2.le
          have hRc0 : 0 ≤ Rc := by rw [hRcn]; positivity
          exact mul_le_mul_of_nonneg_right hc hRc0
      _ ≤ Rb := by
          rw [hRcn, hRb]
          have hf := factorial_mul_rpow_le hn hδ
          have h0 : 0 ≤ Real.exp n / (2 * Real.pi) * BM ^ (2 * n + 1) *
              ((2 * R + 3) ^ (2 * n * d) * BQ ^ n * Real.pi) := by positivity
          calc (n.factorial : ℝ) * (Real.exp n / (2 * Real.pi) * BM ^ (2 * n + 1) *
                ((2 * R + 3) ^ (2 * n * d) * BQ ^ n * (Real.pi * ((n : ℝ) / δ) ^
                  (1 - ((n : ℝ) + 1)))))
              = Real.exp n / (2 * Real.pi) * BM ^ (2 * n + 1) *
                  ((2 * R + 3) ^ (2 * n * d) * BQ ^ n * Real.pi) *
                (n.factorial * ((n : ℝ) / δ) ^ (1 - ((n : ℝ) + 1))) := by ring
            _ ≤ Real.exp n / (2 * Real.pi) * BM ^ (2 * n + 1) *
                  ((2 * R + 3) ^ (2 * n * d) * BQ ^ n * Real.pi) * δ ^ n :=
                mul_le_mul_of_nonneg_left hf h0
            _ = _ := by ring
  calc ∑ n₁ ∈ range (n + 1), ∑ η : Fin 2, ∑ η' : Fin 2, ∑ ι : ℤˣ, ∑ ι' : ℤˣ,
      ∑ C ∈ (coupleFinset n₁ (n - n₁) η η' ι ι').filter (fun C ↦ C.resCount d = n),
        ∑ e ∈ C.compatibleOrders, ‖C.orderedCoupleTerm ε L δ Q M (tt C e) (kk C e) e‖
      ≤ ∑ n₁ ∈ range (n + 1), ∑ η : Fin 2, ∑ η' : Fin 2, ∑ ι : ℤˣ, ∑ ι' : ℤˣ,
          (((coupleFinset n₁ (n - n₁) η η' ι ι').filter fun C ↦ C.resCount d = n).card : ℝ) *
            Rb := by
        refine sum_le_sum fun n₁ hn₁ ↦ sum_le_sum fun η _ ↦ sum_le_sum fun η' _ ↦
          sum_le_sum fun ι _ ↦ sum_le_sum fun ι' _ ↦ ?_
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun C hC ↦ hC' n₁ η η' ι ι' C hC
          (Nat.lt_succ_iff.mp (mem_range.mp hn₁))
    _ = ((∑ n₁ ∈ range (n + 1), ∑ η : Fin 2, ∑ η' : Fin 2, ∑ ι : ℤˣ, ∑ ι' : ℤˣ,
          ((coupleFinset n₁ (n - n₁) η η' ι ι').filter fun C ↦ Couple.resCount d C = n).card :
            ℕ) : ℝ) * Rb := by
        push_cast
        simp only [sum_mul]
    _ ≤ Λr ^ (n + 1) * (2 * (n - n) + 1).factorial * Rb :=
        mul_le_mul_of_nonneg_right (hΛr n n le_rfl) hRb0
    _ = Λr ^ (n + 1) * Rb := by simp

end WaveTurbulence
