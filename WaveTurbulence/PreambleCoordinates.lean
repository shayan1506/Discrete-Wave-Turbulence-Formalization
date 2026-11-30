/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.CutRankExactCoords
public import Mathlib.Algebra.Order.Star.Real

/-!
# The coordinate map `I` of Section 3.2

The coordinate transformation `I` fixed at the start of Section 3.2 of the paper, with the left
root as the last coordinate, and the image (3.14) of the restricted decorations.

The basis `𝒩_{<_f}(C)` is `C.freeSet f` for an enumeration `f` of the vertices compatible with
parentality (Proposition 3.5, unimodular momentum coordinates). Everything below holds for every
compatible enumeration `f`, in particular for the order `<_f` of Section 3.2.

* `basisL f`: the basis with the selected root `r` replaced by the left root `r_1`.
* `coordMapI f`: the map `I`, `κ ↦ (K_C(g)(κ))_{g ∈ basisL f}`.
* `vtxWave_mem_ballFinset`: each coordinate is a signed combination of at most `2n+1`
  positive-leaf momenta, hence lies in `B_{(2n+1)R}(0)` when `κ(ℒ(C)_+) ⊆ B_R(0)`.
* `coordMapI_mem_fixed_output`: eq. (3.14).
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree Finset Torus

namespace Couple

variable {C : Couple} {d : ℕ}

section Preamble

variable (f : Fin (5 * Fintype.card C.Node + 2) ≃ C.Vtx)

variable (C) in
/-- The basis `𝒩_{<_f}(C)` with its root `r` replaced by the left root `r_1`. -/
def basisL : Finset C.Vtx := insert C.rootL ((C.freeSet f).filter fun g ↦ g ∉ C.roots)

variable (C) in
/-- **The map `I`** of Section 3.2: `κ ↦ (K_C(g)(κ))_{g ∈ 𝒩_{<_f}(C)}`, with the left root as the
last coordinate. -/
def coordMapI : (C.PosLeaf → Fin d → ℝ) →ₗ[ℝ] (C.basisL f → Fin d → ℝ) :=
  LinearMap.pi fun g ↦ C.momentum d g.1

theorem coordMapI_apply (κ : C.PosLeaf → Fin d → ℝ) (g : C.basisL f) :
    C.coordMapI f κ g = C.momentum d g.1 κ := rfl

variable {f}

/-! ### The support of the coordinates -/

/-- **Support of the coordinates**: every coordinate `K_C(v)(κ)` of a decoration with
`κ(ℒ(C)_+) ⊆ B_R(0)` lies in `B_{(2n+1)R}(0)`. -/
theorem vtxWave_mem_ballFinset {L R : ℝ} (hL : 0 < L) (hR : 0 ≤ R) {κ : C.Decoration d}
    (hκ : ∀ p, κ p ∈ ballFinset L R d) (v : C.Vtx) :
    C.vtxWave κ v ∈ ballFinset L ((2 * Fintype.card C.Node + 1) * R) d := by
  classical
  rw [mem_ballFinset hL (by positivity)]
  have hκ' : ∀ p, sqNorm (freq L (κ p)) ≤ R ^ 2 := fun p ↦ (mem_ballFinset hL hR).mp (hκ p)
  set N : ℕ := Fintype.card C.PosLeaf
  have hN : (N : ℝ) = 2 * Fintype.card C.Node + 1 := by
    simp only [N, card_posLeaf]
    push_cast
    ring
  have hfreq : ∀ j, freq L (C.vtxWave κ v) j = ∑ p, (C.kcoeff v p : ℝ) * freq L (κ p) j := by
    intro j
    simp only [freq, vtxWave, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum,
      Int.cast_mul, sum_div, mul_div_assoc]
  have hc : ∀ p, (C.kcoeff v p : ℝ) ^ 2 ≤ 1 := fun p ↦ by
    have := C.abs_kcoeff_le v p
    have h1 : |(C.kcoeff v p : ℝ)| ≤ 1 := by exact_mod_cast this
    nlinarith [abs_nonneg (C.kcoeff v p : ℝ), sq_abs (C.kcoeff v p : ℝ)]
  calc sqNorm (freq L (C.vtxWave κ v))
      = ∑ j, (∑ p, (C.kcoeff v p : ℝ) * freq L (κ p) j) ^ 2 := by
        simp only [sqNorm, hfreq]
    _ ≤ ∑ j, (N : ℝ) * ∑ p, ((C.kcoeff v p : ℝ) * freq L (κ p) j) ^ 2 :=
        sum_le_sum fun j _ ↦ by
          have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset C.PosLeaf))
            (f := fun p ↦ (C.kcoeff v p : ℝ) * freq L (κ p) j)
          simpa [N, card_univ] using this
    _ ≤ ∑ j, (N : ℝ) * ∑ p, freq L (κ p) j ^ 2 := by
        refine sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (sum_le_sum fun p _ ↦ ?_)
          (Nat.cast_nonneg _)
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (hc p)
    _ = (N : ℝ) * ∑ p, sqNorm (freq L (κ p)) := by
        rw [← mul_sum, sum_comm]
        rfl
    _ ≤ (N : ℝ) * ∑ _p : C.PosLeaf, R ^ 2 := by
        gcongr with p _
        exact hκ' p
    _ = ((2 * Fintype.card C.Node + 1) * R) ^ 2 := by
        rw [sum_const, card_univ, nsmul_eq_mul, ← hN]
        ring

/-- On lattice decorations, `I` is `κ ↦ (K_C(g)(κ))_g` in `ℤ_L^d`. -/
theorem coordMapI_freq (L : ℝ) (κ : C.Decoration d) (g : C.basisL f) :
    C.coordMapI f (fun p ↦ freq L (κ p)) g = freq L (C.vtxWave κ g.1) := by
  rw [coordMapI_apply, momentum_eq_realize]
  funext j
  change (∑ m, (C.kcoeff g.1 m : ℝ) • LinearMap.proj m) (fun p ↦ freq L (κ p)) j = _
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    Pi.smul_apply, smul_eq_mul, freq, vtxWave, Int.cast_sum, Int.cast_mul, sum_div,
    mul_div_assoc]

/-- **Support of the coordinates**: `I(B_R^{ℒ(C)_+}) ⊆ (B_{(2n+1)R})^{2n+1}`. -/
theorem coordMapI_mem_support {L R : ℝ} (hL : 0 < L) (hR : 0 ≤ R) {κ : C.Decoration d}
    (hκ : ∀ p, κ p ∈ ballFinset L R d) (g : C.basisL f) :
    ∃ x ∈ ballFinset L ((2 * Fintype.card C.Node + 1) * R) d,
      C.coordMapI f (fun p ↦ freq L (κ p)) g = freq L x :=
  ⟨C.vtxWave κ g.1, vtxWave_mem_ballFinset hL hR hκ g.1, coordMapI_freq L κ g⟩

/-- **Eq. (3.14)**: on `𝒟_{k,R}(C)` the last coordinate is `k` and the other `2n` coordinates
lie in `B_{(2n+1)R}`. -/
theorem coordMapI_mem_fixed_output {L R : ℝ} (hL : 0 < L) (hR : 0 ≤ R) {k : Fin d → ℤ}
    {κ : C.Decorations d k} (hκ : ∀ p, κ.1 p ∈ ballFinset L R d) :
    C.coordMapI f (fun p ↦ freq L (κ.1 p)) ⟨C.rootL, mem_insert_self _ _⟩ = freq L k ∧
      ∀ g : C.basisL f, g.1 ≠ C.rootL → ∃ x ∈ ballFinset L ((2 * Fintype.card C.Node + 1) * R) d,
        C.coordMapI f (fun p ↦ freq L (κ.1 p)) g = freq L x := by
  refine ⟨?_, fun g _ ↦ coordMapI_mem_support hL hR hκ g⟩
  rw [coordMapI_freq]
  exact congrArg (freq L) (vtxWave_rootL_of_mem C κ)

end Preamble

end Couple

end WaveTurbulence
