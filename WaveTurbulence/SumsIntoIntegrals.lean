/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.Fourier
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Lattice cells

The cells of the lattice used to compare lattice sums with integrals (the cell estimate behind
Lemma A.4, carried out in `WaveTurbulence.LipschitzQuadrature`).

Points of `(ℝ^d)^i` are `X = (x_1, …, x_i)`, as `Fin i → Fin d → ℝ`. Lattice points of
`(L^{-1}ℤ^d)^i` (the library's lattice) are written `latticePt L k`, with labels
`k : Fin i → Fin d → ℤ`. With `Q_{x,r} = ∏_j [x_j - r, x_j + r]`:
* `Q_{0,r}^i` (`cubeSet`), a compact cube;
* `Q_x = ∏_j Q_{x_j, 1/(2L)}` (`cell`), a cube of volume `L^{-id}` around the lattice point `x`;
* the half-open cells (`cellIco`) tile `(ℝ^d)^i` and agree with the cells up to null sets.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open MeasureTheory Finset Set Torus

variable {d i : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The point `(x_1, …, x_i) ∈ (L^{-1}ℤ^d)^i` with labels `k`: `x_a = L^{-1} k_a`. -/
def latticePt (L : ℝ) (k : Fin i → Fin d → ℤ) : Fin i → Fin d → ℝ := fun a ↦ freq L (k a)

/-- The cube `Q_{0,r}^i = {X ∈ (ℝ^d)^i | |X_{a,j}| ≤ r}`. -/
def cubeSet (r : ℝ) : Set (Fin i → Fin d → ℝ) := {X | ∀ a j, |X a j| ≤ r}

/-- The cell `Q_x = ∏_a Q_{x_a, 1/(2L)}` around the lattice point with labels `k`. -/
def cell (L : ℝ) (k : Fin i → Fin d → ℤ) : Set (Fin i → Fin d → ℝ) :=
  {Y | ∀ a j, |Y a j - latticePt L k a j| ≤ (2 * L)⁻¹}

/-! ### Geometry of the cells -/

theorem cell_eq_pi (L : ℝ) (k : Fin i → Fin d → ℤ) :
    cell L k = Set.pi univ fun a ↦ Set.pi univ fun j ↦
      Icc (latticePt L k a j - (2 * L)⁻¹) (latticePt L k a j + (2 * L)⁻¹) := by
  ext Y
  simp only [cell, mem_ofPred_eq, mem_pi, mem_univ, true_implies, Set.mem_Icc, abs_sub_le_iff]
  constructor
  · intro h a j
    constructor <;> linarith [h a j]
  · intro h a j
    constructor <;> linarith [h a j]

theorem latticePt_mem_cell {L : ℝ} (hL : 0 < L) (k : Fin i → Fin d → ℤ) :
    latticePt L k ∈ cell L k := by
  intro a j
  simp only [sub_self, abs_zero]
  positivity

theorem isCompact_cell (L : ℝ) (k : Fin i → Fin d → ℤ) : IsCompact (cell L k) := by
  rw [cell_eq_pi]
  exact isCompact_univ_pi fun a ↦ isCompact_univ_pi fun j ↦ isCompact_Icc

/-- `|Q_x| = L^{-id}`. -/
theorem volume_real_cell {L : ℝ} (hL : 0 < L) (k : Fin i → Fin d → ℤ) :
    volume.real (cell L k) = (L ^ (i * d))⁻¹ := by
  rw [measureReal_def, cell_eq_pi, volume_pi_pi]
  simp_rw [volume_pi_pi, Real.volume_Icc]
  have h : ∀ x : ℝ, x + (2 * L)⁻¹ - (x - (2 * L)⁻¹) = L⁻¹ := fun x ↦ by field_simp; ring
  simp only [h, prod_const, card_univ, Fintype.card_fin, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hL.le)]
  rw [← pow_mul, inv_pow, mul_comm]

theorem norm_sub_le_of_mem_cell {L : ℝ} (hL : 0 < L) {k : Fin i → Fin d → ℤ}
    {Y : Fin i → Fin d → ℝ} (hY : Y ∈ cell L k) : ‖Y - latticePt L k‖ ≤ (2 * L)⁻¹ := by
  have h0 : (0 : ℝ) ≤ (2 * L)⁻¹ := by positivity
  refine (pi_norm_le_iff_of_nonneg h0).mpr fun a ↦ (pi_norm_le_iff_of_nonneg h0).mpr fun j ↦ ?_
  simpa [Real.norm_eq_abs] using hY a j

/-! ### The cells tile `(ℝ^d)^i` -/

/-- The half-open cell `∏_{a,j} [x_{a,j} - 1/(2L), x_{a,j} + 1/(2L))`. -/
def cellIco (L : ℝ) (k : Fin i → Fin d → ℤ) : Set (Fin i → Fin d → ℝ) :=
  Set.pi univ fun a ↦ Set.pi univ fun j ↦
    Ico (latticePt L k a j - (2 * L)⁻¹) (latticePt L k a j + (2 * L)⁻¹)

theorem mem_Ico_iff_floor {L : ℝ} (hL : 0 < L) (z : ℤ) (y : ℝ) :
    y ∈ Ico ((z : ℝ) / L - (2 * L)⁻¹) ((z : ℝ) / L + (2 * L)⁻¹) ↔ ⌊y * L + 1 / 2⌋ = z := by
  have e1 : (z : ℝ) / L - (2 * L)⁻¹ = (z - 1 / 2) / L := by field_simp
  have e2 : (z : ℝ) / L + (2 * L)⁻¹ = (z + 1 / 2) / L := by field_simp
  rw [e1, e2, Set.mem_Ico, div_le_iff₀ hL, lt_div_iff₀ hL, Int.floor_eq_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem mem_cellIco_iff {L : ℝ} (hL : 0 < L) {k : Fin i → Fin d → ℤ} {Y : Fin i → Fin d → ℝ} :
    Y ∈ cellIco L k ↔ k = fun a j ↦ ⌊Y a j * L + 1 / 2⌋ := by
  simp only [cellIco, Set.mem_pi, mem_univ, true_implies, latticePt, freq, mem_Ico_iff_floor hL,
    funext_iff]
  exact ⟨fun h a j ↦ (h a j).symm, fun h a j ↦ (h a j).symm⟩

theorem pairwise_disjoint_cellIco {L : ℝ} (hL : 0 < L) :
    Pairwise (Function.onFun Disjoint fun k : Fin i → Fin d → ℤ ↦ cellIco L k) := by
  intro k k' hkk'
  refine Set.disjoint_left.mpr fun _ hY hY' ↦ hkk' ?_
  rw [mem_cellIco_iff hL] at hY hY'
  rw [hY, hY']

theorem iUnion_cellIco {L : ℝ} (hL : 0 < L) :
    ⋃ k : Fin i → Fin d → ℤ, cellIco L k = univ :=
  Set.eq_univ_of_forall fun Y ↦
    Set.mem_iUnion.mpr ⟨fun a j ↦ ⌊Y a j * L + 1 / 2⌋, (mem_cellIco_iff hL).mpr rfl⟩

theorem measurableSet_cellIco (L : ℝ) (k : Fin i → Fin d → ℤ) : MeasurableSet (cellIco L k) :=
  MeasurableSet.univ_pi fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

theorem cell_ae_eq_cellIco (L : ℝ) (k : Fin i → Fin d → ℤ) :
    cell L k =ᵐ[volume] cellIco L k := by
  rw [cell_eq_pi, cellIco]
  exact Measure.ae_eq_set_pi fun _ _ ↦ Measure.ae_eq_set_pi fun _ _ ↦ Ico_ae_eq_Icc.symm

/-! ### The cube `Q_{0,r}^i` -/

theorem cubeSet_eq_pi (r : ℝ) :
    (cubeSet r : Set (Fin i → Fin d → ℝ)) = Set.pi univ fun _ ↦ Set.pi univ fun _ ↦ Icc (-r) r := by
  ext X
  simp only [cubeSet, mem_ofPred_eq, Set.mem_pi, mem_univ, true_implies, Set.mem_Icc, abs_le]

theorem isCompact_cubeSet (r : ℝ) : IsCompact (cubeSet r : Set (Fin i → Fin d → ℝ)) := by
  rw [cubeSet_eq_pi]
  exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc

end WaveTurbulence
