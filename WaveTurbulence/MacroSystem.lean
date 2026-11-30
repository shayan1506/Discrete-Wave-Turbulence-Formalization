/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.SobolevW11
public import WaveTurbulence.SignedOperator
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The macroscopic system (MS) in the library's convention

The resonant slices of eq. (1.8), the right-hand sides of (MS), and the notion of solution in
`C([0,δ], B)³`, `B = W^{1,∞} ∩ W^{1,1}(ℝ^d; ℂ)`, pointwise in `ξ` with a classical one-sided time
derivative (`IsMSSolutionLib`).

This is the library's form of (MS). Two differences from the cubic map `𝓑` of eq. (1.9):
* the fields carry no factor `(2π)^{-2d}`: in the library's convention (torus `(ℝ/2πLℤ)^d`,
  frequencies `n/L`) the lattice sums `L^{-2d} ∑` converge to integrals without this factor;
* in the second sum of the diagonal field, `ρ^η(ξ₁)` stands inside the imaginary part; this agrees
  with eq. (1.9) when `ρ^η` is real.

The paper's (MS) is `IsMSSolution`; the two notions of solution correspond under a rescaling of
time, amplitude and `Q` (`isMSSolution_of_isMSSolutionLib`, `isMSSolutionLib_of_isMSSolution`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal ComplexConjugate
open MeasureTheory Filter Topology Set

set_option autoImplicit false

namespace WaveTurbulence

open Torus

section MS

variable {d : ℕ}

/-- The six ordered resonant slices `(ξ₁, ξ₂, ξ) ↦ (k₁,…,k₅)` of eq. (1.8), `l = 0,…,5` (the
paper's `l = 1,…,6`). -/
def msSlice (l : Fin 6) (ξ₁ ξ₂ ξ : Fin d → ℝ) : Fin 5 → Fin d → ℝ :=
  ![![ξ, ξ₁, ξ₂, -ξ₁, -ξ₂], ![ξ, ξ₁, ξ₂, -ξ₂, -ξ₁], ![ξ₁, -ξ₁, ξ₂, ξ, -ξ₂],
    ![ξ₁, ξ₂, -ξ₁, ξ, -ξ₂], ![ξ₁, -ξ₁, ξ₂, -ξ₂, ξ], ![ξ₁, ξ₂, -ξ₁, -ξ₂, ξ]] l

/-- `ρ^{×,0} = ρ^×`, `ρ^{×,1} = \overline{ρ^×}` (as for the paper's `u^{×,0}`, `u^{×,1}` in
Section 1.2.2). -/
def crossOrient (η : Fin 2) (ρx : (Fin d → ℝ) → ℂ) : (Fin d → ℝ) → ℂ :=
  if η = 0 then ρx else fun ξ ↦ conj (ρx ξ)

/-- Right-hand side of the equation for `∂_t ρ^η(t,ξ)` in (MS) (the library's form of `𝓑^η` in
eq. (1.9)), with `ρη = ρ^η(t)` and `ρxη = ρ^{×,η}(t)`; `∫∫ dξ₁dξ₂` is the Lebesgue integral on
`ℝ^d × ℝ^d`. -/
def msDiagField (Q : Fin 2 → Multiplier d) (η : Fin 2) (ρη ρxη : (Fin d → ℝ) → ℂ)
    (ξ : Fin d → ℝ) : ℂ :=
  2 * (∑ l ∈ ({0, 1} : Finset (Fin 6)),
        ρη ξ * ((∫ p : (Fin d → ℝ) × (Fin d → ℝ),
          (Q η (msSlice l p.1 p.2 ξ) * conj (ρxη (-p.1)) * conj (ρxη (-p.2))).im : ℝ) : ℂ) +
      ∑ l ∈ ({2, 3, 4, 5} : Finset (Fin 6)),
        ((∫ p : (Fin d → ℝ) × (Fin d → ℝ),
          (conj (ρxη ξ) * Q η (msSlice l p.1 p.2 ξ) * ρη p.1 * conj (ρxη (-p.2))).im : ℝ) : ℂ))

/-- Right-hand side of the equation for `∂_t ρ^×(t,ξ)` in (MS) (the library's form of `𝓑^×` in
eq. (1.9)). -/
def msCrossField (Q : Fin 2 → Multiplier d) (ρ0 ρ1 ρx : (Fin d → ℝ) → ℂ) (ξ : Fin d → ℝ) : ℂ :=
  -Complex.I * ((∑ l ∈ ({0, 1} : Finset (Fin 6)),
        ρx ξ * ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
          (Q 0 (msSlice l p.1 p.2 ξ) - conj (Q 1 (msSlice l p.1 p.2 ξ))) *
            conj (ρx (-p.1)) * conj (ρx (-p.2))) +
      ∑ l ∈ ({2, 3, 4, 5} : Finset (Fin 6)),
        ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
          (ρ1 ξ * Q 0 (msSlice l p.1 p.2 ξ) * ρ0 p.1 -
            ρ0 ξ * conj (Q 1 (msSlice l p.1 p.2 ξ)) * ρ1 p.1) * conj (ρx (-p.2)))

/-- **Solution of (MS) in `C([0,δ], (W^{1,∞} ∩ W^{1,1})(ℝ^d))³`**: the three components are
continuous paths in `B` on `[0,δ]`, take the initial values `(M^{0,0}, M^{1,1}, M^{0,1})`, and for
every `ξ ∈ ℝ^d` the equations of (MS) hold for `t ∈ [0,δ]` (one-sided at the endpoints). -/
structure IsMSSolutionLib (Q : Fin 2 → Multiplier d) (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ)
    (δ : ℝ) (ρ : Fin 2 → ℝ → (Fin d → ℝ) → ℂ) (ρx : ℝ → (Fin d → ℝ) → ℂ) : Prop where
  continuous_diag : ∀ η, IsContinuousW1InfW11Path δ (ρ η)
  continuous_cross : IsContinuousW1InfW11Path δ ρx
  initial_diag : ∀ η, ρ η 0 = M η η
  initial_cross : ρx 0 = M 0 1
  hasDerivWithinAt_diag : ∀ η ξ, ∀ t ∈ Icc 0 δ,
    HasDerivWithinAt (fun τ ↦ ρ η τ ξ) (msDiagField Q η (ρ η t) (crossOrient η (ρx t)) ξ)
      (Icc 0 δ) t
  hasDerivWithinAt_cross : ∀ ξ, ∀ t ∈ Icc 0 δ,
    HasDerivWithinAt (fun τ ↦ ρx τ ξ) (msCrossField Q (ρ 0 t) (ρ 1 t) (ρx t) ξ) (Icc 0 δ) t


end MS

end WaveTurbulence
