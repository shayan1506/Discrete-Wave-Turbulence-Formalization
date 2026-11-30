/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.MainCharacterizations

/-!
# The rescaled interaction equation

Eq. (1.14) of Section 1.2.4:
`Ĝ^η(t,k) = μ_k^η - (i/L^{2d}) ∫_0^t ∑_{∑k_i=k} Q^η(k_1,…,k_5) e^{iε⁻¹τΩ} Ĝ^η(τ,k_1)
\widehat{\bar G^η}(τ,k_2) \widehat{\bar G^η}(τ,k_3) Ĝ^{η̄}(τ,k_4) Ĝ^{η̄}(τ,k_5) dτ`,
the time rescaling `τ ↦ ε⁻¹τ` of eq. (1.4), with `Ĝ^η(t,k) := F̂^η(ε⁻¹t,k)` (Section 1.2.4),
`F^η = e^{-itΔ} f^η` and `μ_k^η = \widehat{f_ini^η}(k)` (Section 1.2.1), and `Ω` of eq. (1.5)
(`resonanceFactor`).

In the library's notation (`k = freq L n`, `k_i = freq L (p i)`, `η̄ = 1 - η`):
* `G^η(t) = F^η(ε⁻¹t) = Sobolev.expILaplacian (-(ε⁻¹ * t)) (f η (ε⁻¹ * t)) ∈ H^s(𝕋_L^d)`;
* `Ĝ^η(t,k) = fourierHat (G^η(t)) n` and
  `\widehat{\bar G^η}(t,k) = fourierHat (conjugate (G^η(t))) n`;
* `∑_{∑ k_i = k}` is the sum over `{p : Fin 5 → ℤ^d // ∑ i, p i = n}`, as in `signedOperatorCoeff`
  and `quinticCoeff`.

* `rescaled_interaction_equation`: for a solution of (qNLS) on `[0,T]` (`IsQNLSSolution`) and
  `ε > 0`, eq. (1.14) holds for `t ∈ [0, εT]`.

The normalization agrees with the library's mode equation: the Fourier modes of the Duhamel
equation of `IsQNLSSolution` (eq. (1.4), `charAux_mild_iff_modes`) are computed with
`fourierHat_signedOperatorHs` at sign `ι = +` (`signedOperatorCoeff`, factor `-iε/L^{2d}`,
phase `e^{iτΩ}`, `Q^η_+ = Q^η`); the substitution `τ' = ε⁻¹τ` turns `-iε/L^{2d} dτ'` into
`-i/L^{2d} dτ`. No factor differs.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Set

namespace WaveTurbulence

open Torus

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {s : ℝ} {hs : (d : ℝ) / 2 < s}

/-- **Eq. (1.14)**, the rescaled interaction equation. Let `f` solve (qNLS) on `[0,T]` in the mild
sense of `IsQNLSSolution` (the Duhamel form of eq. (1.4)), with coupling `ε > 0`, and set
`G^η(t) = F^η(ε⁻¹t)`, `F^η(t) = e^{-itΔ} f^η(t)`. Then for `t ∈ [0, εT]` and `k = freq L n`,
`Ĝ^η(t,k) = μ_k^η - (i/L^{2d}) ∫_0^t ∑_{∑k_i=k} Q^η(k_1,…,k_5) e^{iε⁻¹τΩ} Ĝ^η(τ,k_1)
\widehat{\bar G^η}(τ,k_2) \widehat{\bar G^η}(τ,k_3) Ĝ^{η̄}(τ,k_4) Ĝ^{η̄}(τ,k_5) dτ`. -/
theorem rescaled_interaction_equation {ε : ℝ} (hε : 0 < ε) (Q : Fin 2 → Multiplier d) {T : ℝ}
    (fIni : Fin 2 → WienerAlgebra d L) {f : Fin 2 → ℝ → Sobolev d L s hs}
    (hf : IsQNLSSolution ε Q T fIni f) (η : Fin 2) (n : Fin d → ℤ) {t : ℝ}
    (ht : t ∈ Icc 0 (ε * T)) :
    fourierHat (Sobolev.expILaplacian (-(ε⁻¹ * t)) (f η (ε⁻¹ * t))) n =
      fourierHat (fIni η) n - Complex.I / (L : ℂ) ^ (2 * d) *
        ∫ τ in (0 : ℝ)..t, ∑' p : {p : Fin 5 → Fin d → ℤ // ∑ i, p i = n},
          Q η (fun i ↦ freq L (p.1 i)) *
            Complex.exp (Complex.I * ((ε⁻¹ * τ : ℝ) : ℂ) *
              (resonanceFactor (freq L n) (fun i ↦ freq L (p.1 i)) : ℂ)) *
            fourierHat (Sobolev.expILaplacian (-(ε⁻¹ * τ)) (f η (ε⁻¹ * τ))) (p.1 0) *
            fourierHat (Sobolev.conjugate
              (Sobolev.expILaplacian (-(ε⁻¹ * τ)) (f η (ε⁻¹ * τ)))) (p.1 1) *
            fourierHat (Sobolev.conjugate
              (Sobolev.expILaplacian (-(ε⁻¹ * τ)) (f η (ε⁻¹ * τ)))) (p.1 2) *
            fourierHat (Sobolev.expILaplacian (-(ε⁻¹ * τ)) (f (1 - η) (ε⁻¹ * τ))) (p.1 3) *
            fourierHat (Sobolev.expILaplacian (-(ε⁻¹ * τ)) (f (1 - η) (ε⁻¹ * τ))) (p.1 4) := by
  -- the microscopic time `ε⁻¹ t` lies in `[0, T]`
  have hε' : ε⁻¹ * t ∈ Icc 0 T := by
    refine ⟨mul_nonneg (inv_nonneg.mpr hε.le) ht.1, ?_⟩
    rw [inv_mul_le_iff₀ hε]
    exact ht.2
  -- eq. (1.4) for the mode `n` at time `ε⁻¹ t`
  have hmode := (charAux_mild_iff_modes ε Q η fIni hf.1).1 (hf.2 η) n (ε⁻¹ * t) hε'
  rw [hmode, sub_eq_add_neg]
  congr 1
  -- the integrand of (1.4), as a function of the microscopic time
  set c : ℝ → ℂ := fun τ ↦ ∑' p : {p : Fin 5 → Fin d → ℤ // ∑ i, p i = n},
    Q η (fun i ↦ freq L (p.1 i)) *
      Complex.exp (Complex.I * (τ : ℂ) *
        (resonanceFactor (freq L n) (fun i ↦ freq L (p.1 i)) : ℂ)) *
      fourierHat (Sobolev.expILaplacian (-τ) (f η τ)) (p.1 0) *
      fourierHat (Sobolev.conjugate (Sobolev.expILaplacian (-τ) (f η τ))) (p.1 1) *
      fourierHat (Sobolev.conjugate (Sobolev.expILaplacian (-τ) (f η τ))) (p.1 2) *
      fourierHat (Sobolev.expILaplacian (-τ) (f (1 - η) τ)) (p.1 3) *
      fourierHat (Sobolev.expILaplacian (-τ) (f (1 - η) τ)) (p.1 4)
  have hint : ∀ τ, fourierHat (Sobolev.signedOperatorHs ε Q η 1 τ
      (quinticArgs (fun η' τ' ↦ Sobolev.expILaplacian (-τ') (f η' τ')) η τ)) n =
      -(Complex.I * ε) / (L : ℂ) ^ (2 * d) * c τ := by
    intro τ
    rw [Sobolev.fourierHat_signedOperatorHs, signedOperatorCoeff]
    simp only [Units.val_one, Int.cast_one, mul_one]
    congr 1
    refine tsum_congr fun p ↦ ?_
    simp only [signedOperatorSummand, signedMultiplier, ↓reduceIte, Fin.prod_univ_five,
      quinticArgs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
      Sobolev.fourierHat_toWiener, Units.val_one, Int.cast_one, mul_one]
    ring
  simp only [hint]
  rw [intervalIntegral.integral_const_mul]
  -- the substitution `τ' = ε⁻¹ τ`
  have hsub : ∫ τ in (0 : ℝ)..ε⁻¹ * t, c τ = ε⁻¹ • ∫ τ in (0 : ℝ)..t, c (ε⁻¹ * τ) := by
    rw [intervalIntegral.smul_integral_comp_mul_left, mul_zero]
  rw [hsub, Complex.real_smul]
  have hcτ : ∀ τ : ℝ, c (ε⁻¹ * τ) = ∑' p : {p : Fin 5 → Fin d → ℤ // ∑ i, p i = n},
      Q η (fun i ↦ freq L (p.1 i)) *
        Complex.exp (Complex.I * ((ε⁻¹ * τ : ℝ) : ℂ) *
          (resonanceFactor (freq L n) (fun i ↦ freq L (p.1 i)) : ℂ)) *
        fourierHat (Sobolev.expILaplacian (-(ε⁻¹ * τ)) (f η (ε⁻¹ * τ))) (p.1 0) *
        fourierHat (Sobolev.conjugate
          (Sobolev.expILaplacian (-(ε⁻¹ * τ)) (f η (ε⁻¹ * τ)))) (p.1 1) *
        fourierHat (Sobolev.conjugate
          (Sobolev.expILaplacian (-(ε⁻¹ * τ)) (f η (ε⁻¹ * τ)))) (p.1 2) *
        fourierHat (Sobolev.expILaplacian (-(ε⁻¹ * τ)) (f (1 - η) (ε⁻¹ * τ))) (p.1 3) *
        fourierHat (Sobolev.expILaplacian (-(ε⁻¹ * τ)) (f (1 - η) (ε⁻¹ * τ))) (p.1 4) :=
    fun τ ↦ rfl
  simp only [hcτ]
  have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  push_cast
  field_simp

end WaveTurbulence
