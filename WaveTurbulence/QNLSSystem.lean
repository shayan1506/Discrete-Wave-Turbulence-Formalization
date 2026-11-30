/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.HsSpace
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The microscopic system (qNLS)

`e^{itΔ}` on `H^s` (`Sobolev.expILaplacian`, Fourier multiplier `e^{-it|k|²}`), the quintic slots,
and the notion of solution of (qNLS) in `C([0,T], H^s(𝕋_L^d))²` (`IsQNLSSolution`): the
interaction-picture field `F^η = e^{-itΔ} f^η` satisfies the Duhamel equation
`F^η(t) = f_ini^η + ∫_0^t C_η^+(τ, F^η, \bar F^η, \bar F^η, F^{\bar η}, F^{\bar η}) dτ`, whose
Fourier modes are eq. (1.4). The statements are in the library's convention (torus
`(ℝ/2πLℤ)^d`, frequencies `n/L`, spatial measure `(2π)^{-d}` times Lebesgue measure).
-/

@[expose] public section

noncomputable section

open scoped ENNReal ComplexConjugate
open MeasureTheory Filter Topology Set

set_option autoImplicit false

namespace WaveTurbulence

open Torus

section QNLS

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {s : ℝ} {hs : (d : ℝ) / 2 < s}

namespace Sobolev

/-- The free Schrödinger group `e^{itΔ}` on `H^s(𝕋_L^d)`: the Fourier multiplier `e^{-it|k|²}`
(since `Δ e^{-ik·x} = -|k|² e^{-ik·x}`). -/
def expILaplacian (t : ℝ) (u : Sobolev d L s hs) : Sobolev d L s hs :=
  ofCoeff (fun n ↦ Complex.exp (((-(t * sqNorm (freq L n)) : ℝ) : ℂ) * Complex.I) * fourierHat u n)
    (u.summable_weighted_sq.congr fun n ↦ by
      simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      rfl)

theorem fourierHat_expILaplacian (t : ℝ) (u : Sobolev d L s hs) (n : Fin d → ℤ) :
    fourierHat (expILaplacian t u) n =
      Complex.exp (((-(t * sqNorm (freq L n)) : ℝ) : ℂ) * Complex.I) * fourierHat u n := by
  rw [expILaplacian, fourierHat_ofCoeff]

end Sobolev

/-- The five arguments `(F^η, \bar F^η, \bar F^η, F^{\bar η}, F^{\bar η})` of `Q^η` / `C^{η,+}`,
as in (qNLS) and eq. (1.4). -/
def quinticArgs (F : Fin 2 → ℝ → Sobolev d L s hs) (η : Fin 2) (τ : ℝ) :
    Fin 5 → Sobolev d L s hs :=
  ![F η τ, Sobolev.conjugate (F η τ), Sobolev.conjugate (F η τ), F (1 - η) τ, F (1 - η) τ]

/-- **Solution of (qNLS) in `C([0,T], H^s(𝕋_L^d))²`** (mild form). `f^η` is continuous on `[0,T]`
with values in `H^s`, and the interaction-picture field `F^η(t) = e^{-itΔ} f^η(t)` satisfies the
Duhamel equation
`F^η(t) = f_ini^η + ∫_0^t C^{η,+}(τ, F^η, \bar F^η, \bar F^η, F^{\bar η}, F^{\bar η}) dτ`,
for `t ∈ [0,T]` (Bochner integral in `H^s`; the identity is read in `A(𝕋_L^d) ⊇ H^s`).
At `t = 0` it gives `f^η(0) = f_ini^η`. -/
def IsQNLSSolution (ε : ℝ) (Q : Fin 2 → Multiplier d) (T : ℝ) (fIni : Fin 2 → WienerAlgebra d L)
    (f : Fin 2 → ℝ → Sobolev d L s hs) : Prop :=
  (∀ η, ContinuousOn (f η) (Icc 0 T)) ∧
  ∀ η, ∀ t ∈ Icc 0 T,
    (Sobolev.expILaplacian (-t) (f η t)).toWiener =
      fIni η + (∫ τ in (0 : ℝ)..t, Sobolev.signedOperatorHs ε Q η 1 τ
        (quinticArgs (fun η' τ' ↦ Sobolev.expILaplacian (-τ') (f η' τ')) η τ)).toWiener

/-- The quintic multiplier `Q^η(g₁,…,g₅)` through its Fourier transform (eq. (1.3)):
`L^{-2d} ∑_{k₁+⋯+k₅=k} Q^η(k₁,…,k₅) ∏ ĝ_i(k_i)`. -/
def quinticCoeff (Q : Fin 2 → Multiplier d) (η : Fin 2) (g : Fin 5 → WienerAlgebra d L)
    (n : Fin d → ℤ) : ℂ :=
  1 / (L : ℂ) ^ (2 * d) * ∑' p : {p : Fin 5 → Fin d → ℤ // ∑ i, p i = n},
    Q η (fun i ↦ freq L (p.1 i)) * ∏ i, fourierHat (g i) (p.1 i)

end QNLS

end WaveTurbulence
