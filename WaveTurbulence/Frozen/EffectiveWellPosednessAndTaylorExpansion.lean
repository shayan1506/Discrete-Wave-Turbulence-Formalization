/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.Paper.Section4

/-!
# Proposition 4.1

Proposition 4.1 of S. Zahedi, *Discrete wave turbulence for a coupled system of quintic Schrödinger
equations*, eqs. (4.5)–(4.6): well-posedness of the macroscopic system (MS) and its Taylor
expansion. The author approved this statement. Its proof is
`WaveTurbulence.effective_well_posedness_and_taylor_expansion`. It is stated in the library's
convention, explained in `docs/ERRATA-AND-DEVIATIONS.md`: the cubic map `effTri` omits the factor
`(2π)^{-2d}` of eq. (1.9).
-/

public section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Set

namespace WaveTurbulence.Frozen

open WaveTurbulence

variable {d : ℕ}

theorem effective_well_posedness_and_taylor_expansion (Q : Fin 2 → Multiplier d)
    (hQ : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) (hMd : ∀ η, MemW1InfW11 (M η η))
    (hMx : MemW1InfW11 (M 0 1)) (hMr : ∀ η ξ, (M η η ξ).im = 0) {R : ℝ}
    (hMR : ∀ ξ, R ^ 2 < sqNorm ξ → (∀ η, M η η ξ = 0) ∧ M 0 1 ξ = 0) :
    ∃ Λ : ℝ, ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀,
      (∀ n, ContinuousOn (effCoeff Q hQ (effInit M hMd hMx) n) (Icc 0 δ) ∧
        ∀ t ∈ Icc 0 δ, ∀ η ξ, ((effCoeff Q hQ (effInit M hMd hMx) n t).1 η ξ).im = 0) ∧
      (∀ n, ∀ t ∈ Icc 0 δ,
        (∀ ξ, R ^ 2 < sqNorm ξ →
          (∀ η, (effCoeff Q hQ (effInit M hMd hMx) n t).1 η ξ = 0) ∧
            (effCoeff Q hQ (effInit M hMd hMx) n t).2 ξ = 0) ∧
        ‖effCoeff Q hQ (effInit M hMd hMx) n t‖ ≤ Λ * (Λ * δ) ^ n * ternCatalan n) ∧
      Summable (fun n ↦ ⨆ t : Icc 0 δ, ‖effCoeff Q hQ (effInit M hMd hMx) n t‖) ∧
      TendstoUniformlyOn
        (fun N t ↦ ∑ n ∈ Finset.range N, effCoeff Q hQ (effInit M hMd hMx) n t)
        (fun t ↦ ∑' n, effCoeff Q hQ (effInit M hMd hMx) n t) atTop (Icc 0 δ) ∧
      (ContinuousOn (fun t ↦ ∑' n, effCoeff Q hQ (effInit M hMd hMx) n t) (Icc 0 δ) ∧
        (∀ t ∈ Icc 0 δ, ∀ η ξ, ((∑' n, effCoeff Q hQ (effInit M hMd hMx) n t).1 η ξ).im = 0) ∧
        ∀ t ∈ Icc 0 δ, ∑' n, effCoeff Q hQ (effInit M hMd hMx) n t =
          effInit M hMd hMx + ∫ s in (0 : ℝ)..t,
            effTri Q hQ (∑' n, effCoeff Q hQ (effInit M hMd hMx) n s)
              (∑' n, effCoeff Q hQ (effInit M hMd hMx) n s)
              (∑' n, effCoeff Q hQ (effInit M hMd hMx) n s)) ∧
      (∀ ρ' : ℝ → EffSpace d, ContinuousOn ρ' (Icc 0 δ) →
        (∀ t ∈ Icc 0 δ, ρ' t = effInit M hMd hMx + ∫ s in (0 : ℝ)..t,
          effTri Q hQ (ρ' s) (ρ' s) (ρ' s)) →
        ∀ t ∈ Icc 0 δ, ρ' t = ∑' n, effCoeff Q hQ (effInit M hMd hMx) n t) ∧
      ∀ N : ℕ, ∀ t ∈ Icc 0 δ,
        ‖(∑' n, effCoeff Q hQ (effInit M hMd hMx) n t) -
            ∑ n ∈ Finset.range (N + 1), effCoeff Q hQ (effInit M hMd hMx) n t‖ ≤
          Λ * (Λ * δ) ^ (N + 1) := by
  exact WaveTurbulence.effective_well_posedness_and_taylor_expansion Q hQ M hMd hMx hMr hMR

end WaveTurbulence.Frozen
