/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.Torus
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The Fourier transform in the library's convention

The paper's Fourier convention, eq. (1.1), is
`f̂(k) = L^{-d/2} ∫_{𝕋_L^d} f(x) e^{i k·x} dx` and `f(x) = L^{-d/2} ∑_{k ∈ ℤ_L^d} f̂(k) e^{-i k·x}`.

## The library's convention

The library works on `𝕋_L^d = (ℝ/2πLℤ)^d` with `ℤ_L^d = L^{-1}ℤ^d`, and `dx` is Lebesgue measure
on a fundamental domain `[0,2πL)^d` multiplied by `(2π)^{-d}`, so that `∫_{𝕋_L^d} dx = L^d`
(`torusMeasure`). The paper works on `(ℝ/Lℤ)^d` with the lattice `(2π/L)ℤ^d` and Lebesgue
measure; its box of size `L` is the library's box of size `L/(2π)`. In the library's convention
the following identities read exactly as in the paper's: the Fourier pair above, Parseval
`∫|f|² dx = ∑|f̂(k)|²`, the product formula (1.2) `\widehat{f₁⋯fₙ} = L^{-d(n-1)/2} ∑ ∏ f̂ᵢ`, and
`Δ e^{-ik·x} = -|k|² e^{-ik·x}`. Lattice sums approximate integrals without a factor `2π`:
`L^{-d} ∑_{k ∈ ℤ_L^d} F(k) → ∫_{ℝ^d} F` (cells of side `1/L`), whereas in the paper's convention
the limit carries the factor `(2π)^{-d}` (Lemma A.4). Frequencies are labelled by `n ∈ ℤ^d`
through `freq L n = n / L`.

## Main definitions and results

* `freq L n`: the frequency `k = n / L ∈ ℤ_L^d` labelled by `n ∈ ℤ^d`.
* `torusMeasure d L`: the spatial measure `dx` (total mass `L^d`).
* `fourierHat f n`: `f̂(k)` at `k = freq L n`.
* `fourierHat_eq_mFourierCoeff`: `f̂(freq L n) = L^{d/2} · mFourierCoeff f (-n)`.
* `fourierHat_conj`: `\hat{\bar f}(k) = \overline{f̂(-k)}`.
* `eq_of_fourierHat_eq`: a continuous function is determined by its Fourier transform.
* `hasSum_fourier_inversion`: the inversion formula, for continuous functions with summable
  Fourier transform.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate Real
open MeasureTheory

namespace WaveTurbulence

namespace Torus

variable {d : ℕ} {L : ℝ}

/-- The frequency `k ∈ ℤ_L^d = L^{-1}ℤ^d ⊂ ℝ^d` labelled by `n ∈ ℤ^d`, namely `k = n / L`. -/
def freq (L : ℝ) (n : Fin d → ℤ) : Fin d → ℝ := fun j ↦ (n j : ℝ) / L

@[simp]
theorem freq_neg (n : Fin d → ℤ) : freq L (-n) = -freq L n := by
  ext j
  simp [freq, neg_div]

theorem freq_add (m n : Fin d → ℤ) : freq L (m + n) = freq L m + freq L n := by
  ext j
  simp [freq, add_div]

theorem freq_sum {ι : Type*} (s : Finset ι) (n : ι → Fin d → ℤ) :
    freq L (∑ i ∈ s, n i) = ∑ i ∈ s, freq L (n i) := by
  ext j
  simp [freq, Finset.sum_div]

variable [hL : Fact (0 < L)]

/-- The spatial measure `dx` on `𝕋_L^d = (ℝ/2πLℤ)^d`: Lebesgue measure normalised by `(2π)^{-d}`,
i.e. `L^d` times the normalised Haar measure; its total mass is `L^d`. -/
def torusMeasure (d : ℕ) (L : ℝ) [Fact (0 < L)] : Measure (Torus d L) :=
  ENNReal.ofReal (L ^ d) • haarTorus d L

/-- `dx = (2π)^{-d} · (Lebesgue measure)`. -/
theorem torusMeasure_eq_smul_volume :
    torusMeasure d L = ENNReal.ofReal ((2 * π) ^ d)⁻¹ • (volume : Measure (Torus d L)) := by
  rw [torusMeasure, volume_eq_smul_haarTorus, smul_smul, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [mul_pow, mul_pow]
  field_simp
  ring

theorem integral_torusMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Torus d L → E) : ∫ x, f x ∂torusMeasure d L = L ^ d • ∫ x, f x ∂haarTorus d L := by
  rw [torusMeasure, integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg hL.out.le d)]

/-- The Fourier transform `f̂(k) = L^{-d/2} ∫_{𝕋_L^d} f(x) e^{i k·x} dx` of eq. (1.1) of a
continuous function `f`, evaluated at the frequency `k = freq L n`. Here `dx` is `torusMeasure`
and `e^{i k·x} = mFourier n x`. (Continuity makes the integrand integrable, so the Bochner
integral is a genuine integral.) -/
def fourierHat {F : Type*} [FunLike F (Torus d L) ℂ] [ContinuousMapClass F (Torus d L) ℂ] (f : F)
    (n : Fin d → ℤ) : ℂ :=
  ((L : ℂ) ^ ((d : ℂ) / 2))⁻¹ * ∫ x, f x * mFourier n x ∂torusMeasure d L

/-- `(L : ℂ)^{d/2}` is the positive real number `L^{d/2}`. -/
theorem cpow_half_eq : (L : ℂ) ^ ((d : ℂ) / 2) = ((L ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
  rw [Complex.ofReal_cpow hL.out.le]
  push_cast
  ring_nf

theorem cpow_half_ne_zero : (L : ℂ) ^ ((d : ℂ) / 2) ≠ 0 := by
  rw [cpow_half_eq, Complex.ofReal_ne_zero]
  exact (Real.rpow_pos_of_pos hL.out _).ne'

theorem cpow_half_mul_self : (L : ℂ) ^ ((d : ℂ) / 2) * (L : ℂ) ^ ((d : ℂ) / 2) = (L : ℂ) ^ d := by
  rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hL.out.ne'), add_halves,
    Complex.cpow_natCast]

section ContinuousMapClass

variable {F : Type*} [FunLike F (Torus d L) ℂ] [ContinuousMapClass F (Torus d L) ℂ]

/-- The transform `f̂` in terms of the normalised Fourier coefficients:
`f̂(freq L n) = L^{d/2} · mFourierCoeff f (-n)`. -/
theorem fourierHat_eq_mFourierCoeff (f : F) (n : Fin d → ℤ) :
    fourierHat f n = (L : ℂ) ^ ((d : ℂ) / 2) * mFourierCoeff f (-n) := by
  have h := cpow_half_ne_zero (d := d) (L := L)
  rw [fourierHat, mFourierCoeff, integral_torusMeasure, neg_neg]
  simp only [smul_eq_mul, mul_comm (f _)]
  rw [Complex.real_smul]
  push_cast
  rw [← cpow_half_mul_self]
  field_simp

/-- Conversely, `mFourierCoeff f n = L^{-d/2} · f̂(freq L (-n))`. -/
theorem mFourierCoeff_eq_fourierHat (f : F) (n : Fin d → ℤ) :
    mFourierCoeff f n = ((L : ℂ) ^ ((d : ℂ) / 2))⁻¹ * fourierHat f (-n) := by
  rw [fourierHat_eq_mFourierCoeff, neg_neg, inv_mul_cancel_left₀ cpow_half_ne_zero]

/-- Fourier transform of a complex conjugate: `\hat{\bar f}(k) = \overline{f̂(-k)}`. -/
theorem fourierHat_conj (f : C(Torus d L, ℂ)) (n : Fin d → ℤ) :
    fourierHat (star f) n = conj (fourierHat f (-n)) := by
  simp only [fourierHat, ContinuousMap.star_apply, RCLike.star_def, map_mul, map_inv₀,
    ← integral_conj, mFourier_neg, Complex.conj_conj, cpow_half_eq, Complex.conj_ofReal]

/-- A continuous function on `𝕋_L^d` is determined by its Fourier transform. -/
theorem eq_of_fourierHat_eq {f g : C(Torus d L, ℂ)} (h : fourierHat f = fourierHat g) : f = g := by
  refine eq_of_mFourierCoeff_eq (funext fun n ↦ ?_)
  rw [mFourierCoeff_eq_fourierHat, mFourierCoeff_eq_fourierHat, h]

theorem summable_fourierHat_iff (f : F) :
    Summable (fourierHat f) ↔ Summable (mFourierCoeff f) := by
  have h : fourierHat f = fun n ↦ (L : ℂ) ^ ((d : ℂ) / 2) * mFourierCoeff f (-n) :=
    funext (fourierHat_eq_mFourierCoeff f)
  rw [h]
  exact (summable_mul_left_iff (f := fun n : Fin d → ℤ ↦ mFourierCoeff f (-n))
    (cpow_half_ne_zero (d := d) (L := L))).trans
    ((Equiv.neg (Fin d → ℤ)).summable_iff (f := mFourierCoeff f))

end ContinuousMapClass

/-- **Inversion formula** (the second half of eq. (1.1)): if `f` is continuous and `f̂` is
summable, then `f(x) = L^{-d/2} ∑_{k ∈ ℤ_L^d} f̂(k) e^{-i k·x}`, with uniform convergence. -/
theorem hasSum_fourier_inversion {f : C(Torus d L, ℂ)} (hf : Summable (fourierHat f)) :
    HasSum (fun n ↦ (((L : ℂ) ^ ((d : ℂ) / 2))⁻¹ * fourierHat f n) • mFourier (-n)) f := by
  have h := hasSum_mFourier_series_of_summable ((summable_fourierHat_iff f).mp hf)
  rw [← (Equiv.neg (Fin d → ℤ)).hasSum_iff] at h
  convert h using 2 with n
  simp [mFourierCoeff_eq_fourierHat]

end Torus

end WaveTurbulence
