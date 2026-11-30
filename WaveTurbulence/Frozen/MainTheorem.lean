/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.Paper.MainTheorem

/-!
# The main theorem

Theorem 1.1 of S. Zahedi, *Discrete wave turbulence for a coupled system of quintic Schrödinger
equations*. The author approved this statement and the definitions it uses.
Its proof is `WaveTurbulence.mainTheorem`. How the statement reads the paper's conventions is
explained in `docs/ERRATA-AND-DEVIATIONS.md`.
-/

public section

namespace WaveTurbulence.Frozen

open WaveTurbulence
open scoped ENNReal ComplexConjugate Real
open MeasureTheory Filter Topology Set
open Torus

theorem main_theorem {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β) :
    ∃ ν : ℝ → ℝ, (∀ A : ℝ, 2 * (d : ℝ) < A → 0 < ν A) ∧
    ∀ (s : ℝ) (hs : (d : ℝ) / 2 < s) (Q : Fin 2 → Multiplier d),
      (∀ η, Integrable fun p ↦ Q η p) → (∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p) →
    ∀ M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ, (∀ η η', MemW1InfW11 (M η η')) →
      (∀ η ξ, (M η η ξ).im = 0) →
    ∀ R : ℝ, 0 < R → (∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) →
    ∃ δ > (0 : ℝ), ∃ Λ : ℝ,
    ∃ ρ : ℝ → EffTriple d,
      -- (ii)
      (IsMSSolution Q M δ ρ ∧ ∀ ρ', IsMSSolution Q M δ ρ' → ∀ t ∈ Icc 0 δ, ρ' t = ρ t) ∧
      ∀ A : ℝ, 2 * (d : ℝ) < A → ∃ L₀ ≥ (1 : ℝ), ∀ L ≥ L₀,
      ∀ [Fact (0 < L)] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        (fIni : Ω → Fin 2 → WienerAlgebra d (L / (2 * π))),
        IsGaussianInitialData P (L / (2 * π)) (fun k η ω ↦ fourierHatL L (fIni ω η) k) M →
        ∃ (E : Set Ω) (f : Ω → Fin 2 → ℝ → Sobolev d (L / (2 * π)) s hs),
          -- (i)
          MeasurableSet E ∧ ENNReal.ofReal (1 - L ^ (-A)) ≤ P E ∧
          (∀ ω ∈ E, IsQNLSSolution (L ^ (-1 / β)) Q (δ * L ^ (1 / β)) (fIni ω) (f ω) ∧
            ∀ g, IsQNLSSolution (L ^ (-1 / β)) Q (δ * L ^ (1 / β)) (fIni ω) g →
              ∀ η, EqOn (g η) (f ω η) (Icc 0 (δ * L ^ (1 / β)))) ∧
          -- (iii), eqs. (1.10) and (1.11)
          ∀ t ∈ Icc 0 δ, ∀ n : Fin d → ℤ,
            (∀ η,
              Integrable
                (E.indicator fun ω ↦ ‖fourierHatL L (f ω η (L ^ (1 / β) * t)) n‖ ^ 2) P ∧
              (1 + sqNorm (freq (L / (2 * π)) n)) ^ s *
                |(∫ ω, E.indicator
                    (fun ω ↦ ‖fourierHatL L (f ω η (L ^ (1 / β) * t)) n‖ ^ 2) ω ∂P)
                  - (ρ t).diag η (freq (L / (2 * π)) n)| ≤ Λ * L ^ (-ν A)) ∧
            Integrable (E.indicator fun ω ↦ fourierHatL L (f ω 0 (L ^ (1 / β) * t)) n *
              conj (fourierHatL L (f ω 1 (L ^ (1 / β) * t)) n)) P ∧
            (1 + sqNorm (freq (L / (2 * π)) n)) ^ s *
              ‖(∫ ω, E.indicator (fun ω ↦ fourierHatL L (f ω 0 (L ^ (1 / β) * t)) n *
                  conj (fourierHatL L (f ω 1 (L ^ (1 / β) * t)) n)) ω ∂P)
                - (ρ t).cross (freq (L / (2 * π)) n)‖ ≤ Λ * L ^ (-ν A) := by
  exact WaveTurbulence.mainTheorem hd hβ

end WaveTurbulence.Frozen
