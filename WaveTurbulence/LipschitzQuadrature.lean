/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.SumsIntoIntegrals

/-!
# Lattice quadrature for Lipschitz integrands

The cell comparison behind Lemma A.4 (eq. (A.5)), in the library's convention: the lattice points
are `k/L`, `k ∈ (ℤ^d)^i`, and the integral carries no factor `(2π)^{-id}`. The integrands of the
large-box limit (the quadrature error eq. (5.15)) are Lipschitz and compactly supported, so the
comparison is made cell by cell for a Lipschitz `f` supported in a cube. Lemma A.4 itself is
deduced in `WaveTurbulence.Paper.Appendix`.

`norm_tsum_sub_integral_le_of_lipschitz_of_le`: if `f` is `K`-Lipschitz (sup norm on `(ℝ^d)^i`)
and vanishes outside `Q_{0,R}^i`, then for `L ≥ L₀ > 0`
`‖L^{-id} ∑_{x ∈ (ℤ_L^d)^i} f(x) - ∫ f‖ ≤ (2R + 5/L₀)^{id} K / (2L)`; the case `L₀ = 1` is
`norm_tsum_sub_integral_le_of_lipschitz`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Finset

namespace WaveTurbulence

open Torus

variable {i d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The labels of the lattice points whose cells can meet `Q_{0,R}^i`. -/
def nearLabels (L R : ℝ) : Finset (Fin i → Fin d → ℤ) :=
  Fintype.piFinset fun _ ↦ Fintype.piFinset fun _ ↦ Finset.Icc (-(⌈R * L⌉ + 1)) (⌈R * L⌉ + 1)

/-- Cells with labels outside `nearLabels` do not meet `Q_{0,R}^i`. -/
theorem not_mem_cubeSet_of_mem_cell {L R : ℝ} (hL : 0 < L) (hR : 0 ≤ R)
    {k : Fin i → Fin d → ℤ} (hk : k ∉ nearLabels L R) {Y : Fin i → Fin d → ℝ}
    (hY : Y ∈ cell L k) : Y ∉ cubeSet R := by
  simp only [nearLabels, Fintype.mem_piFinset, Finset.mem_Icc, not_forall] at hk
  obtain ⟨a, j, hkaj⟩ := hk
  intro hYR
  have hYaj := hYR a j
  have hcell := hY a j
  simp only [latticePt, freq] at hcell
  have hc : (⌈R * L⌉ : ℝ) ≥ R * L := Int.le_ceil _
  have hRL : 0 ≤ R * L := mul_nonneg hR hL.le
  have hbig : (⌈R * L⌉ : ℝ) + 2 ≤ |(k a j : ℝ)| := by
    rw [not_and_or, not_le, not_le] at hkaj
    rcases hkaj with h | h
    · have : (k a j : ℝ) ≤ -(⌈R * L⌉ + 1) - 1 := by exact_mod_cast Int.le_sub_one_of_lt h
      rw [abs_of_neg (by linarith)]
      linarith
    · have : (⌈R * L⌉ + 1 : ℝ) + 1 ≤ (k a j : ℝ) := by exact_mod_cast Int.add_one_le_of_lt h
      rw [abs_of_pos (by linarith)]
      linarith
  have h1 : |(k a j : ℝ) / L| ≤ R + (2 * L)⁻¹ := by
    calc |(k a j : ℝ) / L| = |Y a j - (Y a j - (k a j : ℝ) / L)| := by ring_nf
      _ ≤ |Y a j| + |Y a j - (k a j : ℝ) / L| := abs_sub _ _
      _ ≤ R + (2 * L)⁻¹ := add_le_add hYaj hcell
  rw [abs_div, abs_of_pos hL, div_le_iff₀ hL] at h1
  have h2 : (2 * L)⁻¹ * L = 1 / 2 := by field_simp
  nlinarith

/-- `#nearLabels ≤ ((2R + 5/L₀) L)^{id}` for `L ≥ L₀ > 0`. -/
theorem card_nearLabels_le {L₀ L R : ℝ} (hL₀ : 0 < L₀) (hL : L₀ ≤ L) (hR : 0 ≤ R) :
    ((nearLabels (i := i) (d := d) L R).card : ℝ) ≤ ((2 * R + 5 / L₀) * L) ^ (i * d) := by
  have hL0 : 0 < L := hL₀.trans_le hL
  have hc0 : 0 ≤ ⌈R * L⌉ := Int.ceil_nonneg (mul_nonneg hR hL0.le)
  have hcard : ((Finset.Icc (-(⌈R * L⌉ + 1)) (⌈R * L⌉ + 1)).card : ℝ) ≤ (2 * R + 5 / L₀) * L := by
    rw [Int.card_Icc, show ⌈R * L⌉ + 1 + 1 - -(⌈R * L⌉ + 1) = 2 * ⌈R * L⌉ + 3 by ring,
      show (((2 * ⌈R * L⌉ + 3).toNat : ℕ) : ℝ) = ((2 * ⌈R * L⌉ + 3 : ℤ) : ℝ) by
        exact_mod_cast Int.toNat_of_nonneg (by omega)]
    push_cast
    have h1 := (Int.ceil_lt_add_one (R * L)).le
    have h5 : 5 ≤ 5 / L₀ * L := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hL₀]
      linarith
    have h2 : (2 * R + 5 / L₀) * L = 2 * (R * L) + 5 / L₀ * L := by ring
    rw [h2]
    linarith
  rw [nearLabels, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
  push_cast
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, mul_comm i d, pow_mul]
  push_cast
  exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hcard d) i

/-- One cell: `‖L^{-id} f(x_k) - ∫_{Q_{x_k}} f‖ ≤ K/(2L) · L^{-id}` for `K`-Lipschitz `f`. -/
theorem norm_cell_sub_le_of_lipschitz {L : ℝ} (hL : 0 < L) {f : (Fin i → Fin d → ℝ) → E}
    {K : NNReal} (hf : LipschitzWith K f) (k : Fin i → Fin d → ℤ) :
    ‖(L ^ (i * d))⁻¹ • f (latticePt L k) - ∫ y in cell L k, f y‖ ≤
      K * (2 * L)⁻¹ * (L ^ (i * d))⁻¹ := by
  have hvol : volume (cell L k) < ⊤ := (isCompact_cell L k).measure_lt_top
  have hint : IntegrableOn f (cell L k) := hf.continuous.continuousOn.integrableOn_compact
    (isCompact_cell L k)
  have hconst : (L ^ (i * d))⁻¹ • f (latticePt L k) = ∫ _y in cell L k, f (latticePt L k) := by
    rw [setIntegral_const, volume_real_cell hL]
  rw [hconst, ← integral_sub (integrableOn_const hvol.ne) hint, ← volume_real_cell hL k]
  refine norm_setIntegral_le_of_norm_le_const hvol fun y hy ↦ ?_
  rw [← dist_eq_norm, dist_comm]
  calc dist (f y) (f (latticePt L k)) ≤ K * dist y (latticePt L k) := hf.dist_le_mul _ _
    _ ≤ K * (2 * L)⁻¹ := by
        rw [dist_eq_norm]
        exact mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_cell hL hy) K.2

/-- **Lattice quadrature for a Lipschitz integrand supported in a cube**, for box sizes
`L ≥ L₀ > 0`. -/
theorem norm_tsum_sub_integral_le_of_lipschitz_of_le {L₀ L : ℝ} (hL₀ : 0 < L₀) (hL₀L : L₀ ≤ L)
    {f : (Fin i → Fin d → ℝ) → E} {K : NNReal} (hf : LipschitzWith K f) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ X, X ∉ cubeSet R → f X = 0) :
    Summable (fun k ↦ f (latticePt L k)) ∧
      ‖(L ^ (i * d))⁻¹ • (∑' k, f (latticePt L k)) - ∫ X, f X‖ ≤
        (2 * R + 5 / L₀) ^ (i * d) * K / (2 * L) := by
  have hL : 0 < L := hL₀.trans_le hL₀L
  set S := nearLabels (i := i) (d := d) L R with hS
  have hzero : ∀ k ∉ S, f (latticePt L k) = 0 := fun k hk ↦
    hsupp _ (not_mem_cubeSet_of_mem_cell hL hR hk (latticePt_mem_cell hL k))
  have hcellzero : ∀ k ∉ S, ∫ y in cell L k, f y = 0 := by
    intro k hk
    exact setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦
      hsupp _ (not_mem_cubeSet_of_mem_cell hL hR hk hy)
  have hcomp : HasCompactSupport f := by
    refine HasCompactSupport.intro (isCompact_cubeSet R) fun X hX ↦ hsupp X hX
  have hint : Integrable f := hf.continuous.integrable_of_hasCompactSupport hcomp
  have h1 : HasSum (fun k ↦ ∫ y in cell L k, f y) (∫ X, f X) := by
    have := hasSum_integral_iUnion (measurableSet_cellIco L) (pairwise_disjoint_cellIco hL)
      hint.integrableOn
    rw [iUnion_cellIco hL, setIntegral_univ] at this
    convert this using 2 with k
    exact setIntegral_congr_set (cell_ae_eq_cellIco L k)
  have hsum : Summable (fun k ↦ f (latticePt L k)) :=
    (hasSum_sum_of_ne_finset_zero hzero).summable
  refine ⟨hsum, ?_⟩
  have h2 : HasSum (fun k ↦ (L ^ (i * d))⁻¹ • f (latticePt L k))
      ((L ^ (i * d))⁻¹ • ∑' k, f (latticePt L k)) := hsum.hasSum.const_smul _
  have h3 := h2.sub h1
  rw [← h3.tsum_eq, tsum_eq_sum (s := S) fun k hk ↦ by rw [hzero k hk, hcellzero k hk]; simp]
  calc ‖∑ k ∈ S, ((L ^ (i * d))⁻¹ • f (latticePt L k) - ∫ y in cell L k, f y)‖
      ≤ ∑ k ∈ S, ‖(L ^ (i * d))⁻¹ • f (latticePt L k) - ∫ y in cell L k, f y‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k ∈ S, (K : ℝ) * (2 * L)⁻¹ * (L ^ (i * d))⁻¹ :=
        sum_le_sum fun k _ ↦ norm_cell_sub_le_of_lipschitz hL hf k
    _ = (S.card : ℝ) * ((K : ℝ) * (2 * L)⁻¹ * (L ^ (i * d))⁻¹) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ((2 * R + 5 / L₀) * L) ^ (i * d) * ((K : ℝ) * (2 * L)⁻¹ * (L ^ (i * d))⁻¹) :=
        mul_le_mul_of_nonneg_right (card_nearLabels_le hL₀ hL₀L hR) (by positivity)
    _ = (2 * R + 5 / L₀) ^ (i * d) * K / (2 * L) := by
        rw [mul_pow]
        have : L ^ (i * d) ≠ 0 := pow_ne_zero _ hL.ne'
        field_simp

/-- **Lattice quadrature for a Lipschitz integrand supported in a cube**, for `L ≥ 1`. -/
theorem norm_tsum_sub_integral_le_of_lipschitz {L : ℝ} (hL1 : 1 ≤ L)
    {f : (Fin i → Fin d → ℝ) → E} {K : NNReal} (hf : LipschitzWith K f) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ X, X ∉ cubeSet R → f X = 0) :
    Summable (fun k ↦ f (latticePt L k)) ∧
      ‖(L ^ (i * d))⁻¹ • (∑' k, f (latticePt L k)) - ∫ X, f X‖ ≤
        (2 * R + 5) ^ (i * d) * K / (2 * L) := by
  simpa only [div_one] using
    norm_tsum_sub_integral_le_of_lipschitz_of_le one_pos hL1 hf hR hsupp

end WaveTurbulence
