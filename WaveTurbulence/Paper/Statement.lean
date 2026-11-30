/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.QNLSSystem
public import WaveTurbulence.MacroSystem
public import WaveTurbulence.SignedIsserlis

/-!
# The paper's convention and the macroscopic system (MS)

The paper works on `𝕋_L^d = (ℝ/Lℤ)^d` with Lebesgue measure and the frequency lattice
`ℤ_L^d = (2π/L)ℤ^d` (Section 1.2.1, eq. (1.1)). The library's torus `Torus d L'` is
`(ℝ/2πL'ℤ)^d`, with frequencies `freq L' n = n / L'` and spatial measure `(2π)^{-d}` times
Lebesgue measure. So the paper's box of side `L` is `Torus d (L / (2 * π))`: each factor is the
circle of circumference `2π · (L / (2π)) = L`, its frequencies `freq (L / (2 * π)) n = (2π / L) n`
are exactly `ℤ_L^d`, and its `volume` is the Lebesgue measure of `[0, L]^d`.

This file defines the paper's Fourier transform `fourierHatL` (eq. (1.1)), the carrier `EffTriple`
of `X_eff`, the cubic map `𝓑 = (effB, effBx)` of eq. (1.9) and the notion of solution
`IsMSSolution` of (MS). It uses the library's definitions `MemW1InfW11` and
`IsContinuousW1InfW11Path` (the space `W^{1,∞} ∩ W^{1,1}` and continuous paths in it),
`IsQNLSSolution` (solutions of (qNLS)), `msSlice` and `crossOrient`, `IsGaussianInitialData` (the
random data of eq. (1.6)), `WienerAlgebra`, `Sobolev`, `Torus`, `freq`, `mFourier`, `Multiplier`
and `sqNorm`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal ComplexConjugate Real
open MeasureTheory Filter Topology Set

namespace WaveTurbulence

open Torus


variable {d : ℕ}

/-- `L / (2π) > 0` when `L > 0`: the library parameter of the paper's box `(ℝ/Lℤ)^d`. -/
instance fact_div_two_pi_pos {L : ℝ} [h : Fact (0 < L)] : Fact (0 < L / (2 * π)) :=
  ⟨div_pos h.out (by positivity)⟩

/-- The paper's Fourier transform on `𝕋_L^d = (ℝ/Lℤ)^d` (eq. (1.1)):
`f̂(k) = L^{-d/2} ∫_{𝕋_L^d} f(x) e^{i k·x} dx`, with `dx` the Lebesgue measure (`volume`) and
`k = (2π/L) n`; `e^{i k·x} = mFourier n x`. -/
def fourierHatL (L : ℝ) [Fact (0 < L)] {F : Type*} [FunLike F (Torus d (L / (2 * π))) ℂ]
    [ContinuousMapClass F (Torus d (L / (2 * π))) ℂ] (f : F) (n : Fin d → ℤ) : ℂ :=
  ((L : ℂ) ^ ((d : ℂ) / 2))⁻¹ * ∫ x, f x * mFourier n x

/-- A triple `u = (u⁰, u¹, u^×)` of functions on `ℝ^d`, with `u⁰, u¹` real-valued and `u^×`
complex-valued: the carrier of `X_eff = (W^{1,∞} ∩ W^{1,1})(ℝ^d; ℝ² × ℂ)` (Section 1.2.2). -/
structure EffTriple (d : ℕ) where
  /-- The real components `(u⁰, u¹)`. -/
  diag : Fin 2 → (Fin d → ℝ) → ℝ
  /-- The complex component `u^×`. -/
  cross : (Fin d → ℝ) → ℂ

/-- The diagonal component `𝓑^η(u,v,w)(ξ)` of the real-trilinear map of eq. (1.9),
with `u^{×,0} = u^×`, `u^{×,1} = \overline{u^×}` (`crossOrient`),
`ζ_{l,+}^η(ξ₁,ξ₂,ξ) = Q^η(slice_l)` (`msSlice (l - 1)`, eq. (1.8)), and `∫ dξ₁ dξ₂` the Lebesgue
integral on `ℝ^d × ℝ^d`. -/
def effB (Q : Fin 2 → Multiplier d) (η : Fin 2) (u v w : EffTriple d) (ξ : Fin d → ℝ) : ℝ :=
  2 / (2 * π) ^ (2 * d) * ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
    (w.diag η ξ * (crossOrient (1 - η) u.cross (-p.1) * crossOrient (1 - η) v.cross (-p.2) *
        ∑ l ∈ ({0, 1} : Finset (Fin 6)), Q η (msSlice l p.1 p.2 ξ)).im +
      u.diag η p.1 * (crossOrient (1 - η) w.cross ξ * crossOrient (1 - η) v.cross (-p.2) *
        ∑ l ∈ ({2, 3, 4, 5} : Finset (Fin 6)), Q η (msSlice l p.1 p.2 ξ)).im)

/-- The cross component `𝓑^×(u,v,w)(ξ)` of the real-trilinear map of eq. (1.9). -/
def effBx (Q : Fin 2 → Multiplier d) (u v w : EffTriple d) (ξ : Fin d → ℝ) : ℂ :=
  -Complex.I / (((2 * π) ^ (2 * d) : ℝ) : ℂ) * ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
    conj (v.cross (-p.2)) *
      (w.cross ξ * conj (u.cross (-p.1)) *
          ∑ l ∈ ({0, 1} : Finset (Fin 6)),
            (Q 0 (msSlice l p.1 p.2 ξ) - conj (Q 1 (msSlice l p.1 p.2 ξ))) +
        (w.diag 1 ξ : ℂ) * (u.diag 0 p.1 : ℂ) *
          ∑ l ∈ ({2, 3, 4, 5} : Finset (Fin 6)), Q 0 (msSlice l p.1 p.2 ξ) -
        (w.diag 0 ξ : ℂ) * (u.diag 1 p.1 : ℂ) *
          ∑ l ∈ ({2, 3, 4, 5} : Finset (Fin 6)), conj (Q 1 (msSlice l p.1 p.2 ξ)))

/-- **Solution of (MS) in `C([0,δ], X_eff)`**, `X_eff = (W^{1,∞} ∩ W^{1,1})(ℝ^d; ℝ² × ℂ)`: each
component of `ρ(t) = (ρ⁰, ρ¹, ρ^×)` is a continuous path in `W^{1,∞} ∩ W^{1,1}` on `[0,δ]`;
`ρ(0) = M = (M^{0,0}, M^{1,1}, M^{0,1})`; and `∂_t ρ = 𝓑(ρ, ρ, ρ)` holds at every `ξ ∈ ℝ^d` for
`t ∈ [0,δ]` (one-sided at the endpoints). -/
structure IsMSSolution (Q : Fin 2 → Multiplier d) (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ)
    (δ : ℝ) (ρ : ℝ → EffTriple d) : Prop where
  continuous_diag : ∀ η, IsContinuousW1InfW11Path δ (fun t ξ ↦ ((ρ t).diag η ξ : ℂ))
  continuous_cross : IsContinuousW1InfW11Path δ (fun t ↦ (ρ t).cross)
  initial_diag : ∀ η ξ, ((ρ 0).diag η ξ : ℂ) = M η η ξ
  initial_cross : (ρ 0).cross = M 0 1
  hasDerivWithinAt_diag : ∀ η ξ, ∀ t ∈ Icc 0 δ,
    HasDerivWithinAt (fun τ ↦ (ρ τ).diag η ξ) (effB Q η (ρ t) (ρ t) (ρ t) ξ) (Icc 0 δ) t
  hasDerivWithinAt_cross : ∀ ξ, ∀ t ∈ Icc 0 δ,
    HasDerivWithinAt (fun τ ↦ (ρ τ).cross ξ) (effBx Q (ρ t) (ρ t) (ρ t) ξ) (Icc 0 δ) t


end WaveTurbulence
