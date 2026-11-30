/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.MainAssembly
public import WaveTurbulence.LBDiscreteContinuum
public import WaveTurbulence.ResonantDiscreteB

/-!
# The truncated resonant sums converge to the solution of the effective system

`lb_discrete_continuum`: `lb_discrete_continuum_of_recursion` applied to the discrete cubic
recursion `resonant_discrete_cubic_recursion_core` (the library's form of Proposition 5.4). For a
solution `ρ` of (MS) on `[0,δ]` that is bounded by `2M_*`, `2M_*`-Lipschitz and supported in
`B_R`, and for `M` Hermitian at the lattice points, the truncated sums of the fully resonant
coefficients satisfy `|∑_{n ≤ N} ρ_{L,n}(t,k) - ρ(t,k)| ≤ C₃((1/2)^N + 1/L)` at the lattice
points, uniformly in `L ≥ 1`, `N`, `t ∈ [0,δ]` and `k`. This is the large-box comparison used in
the proof of Theorem 1.1 in the library's convention (`mainTheoremLib`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal ComplexConjugate
open MeasureTheory Filter Topology Set

set_option autoImplicit false

namespace WaveTurbulence

open LabelledTree Torus

theorem lb_discrete_continuum {d : ℕ} (hd : 0 < d) (Q : Fin 2 → Multiplier d)
    (hQlip : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p) (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ)
    {R : ℝ} (hR : 0 < R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) {Ms : ℝ} (hMs : 1 ≤ Ms)
    (hMd : ∀ η ξ, ‖M η η ξ‖ ≤ Ms) (hMx : ∀ ξ, ‖M 0 1 ξ‖ ≤ Ms) :
    ∃ δ₁ > (0 : ℝ), ∀ δ, 0 < δ → δ ≤ δ₁ →
      ∀ (ρ : Fin 2 → ℝ → (Fin d → ℝ) → ℂ) (ρx : ℝ → (Fin d → ℝ) → ℂ),
      IsMSSolutionLib Q M δ ρ ρx →
      (∀ t ∈ Icc 0 δ,
        (∀ η, (∀ ξ, ‖ρ η t ξ‖ ≤ 2 * Ms) ∧ LipschitzWith (2 * Ms).toNNReal (ρ η t) ∧
          ∀ ξ, R ^ 2 < sqNorm ξ → ρ η t ξ = 0) ∧
        (∀ ξ, ‖ρx t ξ‖ ≤ 2 * Ms) ∧ LipschitzWith (2 * Ms).toNNReal (ρx t) ∧
          ∀ ξ, R ^ 2 < sqNorm ξ → ρx t ξ = 0) →
      ∃ C₃ > (0 : ℝ), ∀ L, 1 ≤ L → ∀ ε : ℝ,
        (∀ (η η' : Fin 2) (k : Fin d → ℤ), M η' η (freq L k) = conj (M η η' (freq L k))) →
        ∀ (N : ℕ), ∀ t ∈ Icc 0 δ, ∀ k : Fin d → ℤ,
          (∀ η, ‖∑ n ∈ Finset.range (N + 1), resonantCoeff d ε L Q M n 1 η η t k -
              ρ η t (freq L k)‖ ≤ C₃ * ((1 / 2) ^ N + 1 / L)) ∧
          ‖∑ n ∈ Finset.range (N + 1), resonantCoeff d ε L Q M n 1 0 1 t k -
              ρx t (freq L k)‖ ≤ C₃ * ((1 / 2) ^ N + 1 / L) :=
  lb_discrete_continuum_of_recursion hd Q hQlip M hR hM hMs hMd hMx
    (resonant_discrete_cubic_recursion_core hd Q hR)

end WaveTurbulence
