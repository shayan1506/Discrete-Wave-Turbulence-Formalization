/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.Paper.Section3Operator

/-!
# Proposition 3.26

Proposition 3.26 of S. Zahedi, *Discrete wave turbulence for a coupled system of quintic
Schrödinger equations*, eq. (3.76): microscopic well-posedness. On an event of probability at least
`1 - L^{-A}`, the remainder map is a strict contraction, and its fixed point gives the unique
solution of (qNLS). The author approved this statement. Its proof is
`WaveTurbulence.microscopic_contraction_proposition`. It is stated in the library's convention,
explained in `docs/ERRATA-AND-DEVIATIONS.md`.
-/

public section

open scoped ENNReal NNReal ComplexConjugate
open MeasureTheory Set

namespace WaveTurbulence.Frozen

open WaveTurbulence
open Torus Sobolev

theorem microscopic_contraction_proposition {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    {β : ℝ} (hβ : 0 < β)
    (Q : Fin 2 → Multiplier d) (hQint : ∀ η, Integrable fun p ↦ Q η p)
    (hQlip : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {R BM : ℝ} (hR : 0 < R)
    (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) :
    ∃ δ₀ > (0 : ℝ), ∀ A : ℝ, 0 < A → ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ L₀ > (0 : ℝ), ∀ L, L₀ ≤ L →
      ∀ [Fact (0 < L)] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        (fIni : Ω → Fin 2 → WienerAlgebra d L),
        IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M →
        ∃ E : Set Ω, MeasurableSet E ∧ ENNReal.ofReal (1 - L ^ (-A)) ≤ P E ∧
          ∀ ω ∈ E, ∃ hz : (∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
              initialMode (fIni ω) η ι k = 0),
            let ε : ℝ := L ^ (-1 / β)
            let T : ℝ := δ * ε⁻¹
            let N : ℕ := ⌊12 * (2 * d + A + 3) * Real.log L⌋₊
            let α : ℝ := 8 * d + 4 * A + 14
            let F : PathPair d L s hs T := dysonPartialSumX hs ε Q (fIni ω) hz N T
            let F₀ : PathPair d L s hs T := dysonX hs ε Q (fIni ω) hz 0 T
            let Z : Set (PathPair d L s hs T) := {v | ‖v‖ ≤ L ^ (-α)}
            -- `Id - 𝓛` is invertible on `𝒳²`
            ∃ hU : IsUnit (1 - flowerLinearX ε Q F),
              -- `Ψ` maps `𝒵` into itself and is a strict contraction there
              MapsTo (microPsi ε Q F F₀ hU) Z Z ∧
              (∃ K : ℝ≥0, K < 1 ∧ LipschitzOnWith K (microPsi ε Q F F₀ hU) Z) ∧
              -- its fixed point `v` is the unique fixed point and the unique remainder in `𝒵`
              ∃ v ∈ Z, microPsi ε Q F F₀ hU v = v ∧
                (∀ w ∈ Z, microPsi ε Q F F₀ hU w = w → w = v) ∧
                (∀ w ∈ Z, IsIPSolutionX ε Q (fIni ω) (F + w) ↔ w = v) ∧
                -- `F_{≤N} + v` is the unique solution in `𝒳²` of the interaction-picture equation
                (∀ G : PathPair d L s hs T, IsIPSolutionX ε Q (fIni ω) G ↔ G = F + v) ∧
                -- it yields the unique solution of (qNLS)
                ∃ f : Fin 2 → ℝ → Sobolev d L s hs,
                  (∀ (η : Fin 2) (t : Icc (0 : ℝ) T),
                    f η t = Sobolev.expILaplacian t ((F + v) η t)) ∧
                  IsQNLSSolution ε Q T (fIni ω) f ∧
                  ∀ g, IsQNLSSolution ε Q T (fIni ω) g → ∀ η, EqOn (g η) (f η) (Icc 0 T) := by
  exact WaveTurbulence.microscopic_contraction_proposition hd hs hβ Q hQint hQlip M hR hMb hM

end WaveTurbulence.Frozen
