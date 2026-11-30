/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.Paper.Section5Convergence

/-!
# Proposition 5.5

Proposition 5.5 of S. Zahedi, *Discrete wave turbulence for a coupled system of quintic Schrödinger
equations*, eqs. (5.12)–(5.13): order by order, the fully resonant coefficients converge to the
Taylor coefficients of the solution of (MS), and the summed Dyson correlations converge to them at
the rate `ε^ν`, where `ν > 0` depends only on `d` and `β`. The author approved this statement. Its
proof is `WaveTurbulence.order_by_order_convergence`. It is stated in the library's convention,
explained in `docs/ERRATA-AND-DEVIATIONS.md`.
-/

public section

open scoped ENNReal NNReal ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Topology Set

namespace WaveTurbulence.Frozen

open WaveTurbulence
open LabelledTree Torus WienerAlgebra

variable {d : ℕ}

theorem order_by_order_convergence (hd : 0 < d) {β : ℝ} (hβ : 0 < β) :
    ∃ ν > (0 : ℝ), ∀ (s : ℝ) (Q : Fin 2 → Multiplier d)
      (hQint : ∀ η, Integrable fun p ↦ Q η p) (hQlip : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p)
      (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) (hMd : ∀ η, MemW1InfW11 (M η η))
      (hMx : MemW1InfW11 (M 0 1)) (R BM : ℝ), 0 < R → (∀ η η' ξ, ‖M η η' ξ‖ ≤ BM) →
      (∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) →
      ∃ Λ : ℝ, ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L →
        ((∀ (η η' : Fin 2) (k : Fin d → ℤ), M η' η (freq L k) = conj (M η η' (freq L k))) →
          ∀ (n : ℕ), ∀ t ∈ Icc 0 δ, ∀ k : Fin d → ℤ,
            (∀ η, ‖(resTriple d (L ^ (-1 / β)) L Q M n t).1 η k -
                (effCoeff Q hQlip (effInit M hMd hMx) n t).1 η (freq L k)‖ ≤
              Λ / L * (Λ * t) ^ n * ternCatalan n) ∧
            ‖(resTriple d (L ^ (-1 / β)) L Q M n t).2 k -
                (effCoeff Q hQlip (effInit M hMd hMx) n t).2 (freq L k)‖ ≤
              Λ / L * (Λ * t) ^ n * ternCatalan n) ∧
        ∀ [Fact (0 < L)] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
          (fIni : Ω → Fin 2 → WienerAlgebra d L),
          IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M →
          ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ |Real.log (L ^ (-1 / β))| ^ 3 →
          ∀ t ∈ Icc 0 δ, ∀ k : Fin d → ℤ,
            (∀ η : Fin 2, (1 + sqNorm (freq L k)) ^ s *
              ‖(∑ n₁ ∈ Finset.range (n + 1), ∫ ω,
                  fourierHat (dysonCoeff (L ^ (-1 / β)) Q (fIni ω) n₁ η
                    ((L ^ (-1 / β))⁻¹ * t)) k *
                  conj (fourierHat (dysonCoeff (L ^ (-1 / β)) Q (fIni ω) (n - n₁) η
                    ((L ^ (-1 / β))⁻¹ * t)) k) ∂P) -
                (effCoeff Q hQlip (effInit M hMd hMx) n t).1 η (freq L k)‖ ≤
              Λ * (Λ * δ) ^ n * (L ^ (-1 / β)) ^ ν) ∧
            (1 + sqNorm (freq L k)) ^ s *
              ‖(∑ n₁ ∈ Finset.range (n + 1), ∫ ω,
                  fourierHat (dysonCoeff (L ^ (-1 / β)) Q (fIni ω) n₁ 0
                    ((L ^ (-1 / β))⁻¹ * t)) k *
                  conj (fourierHat (dysonCoeff (L ^ (-1 / β)) Q (fIni ω) (n - n₁) 1
                    ((L ^ (-1 / β))⁻¹ * t)) k) ∂P) -
                (effCoeff Q hQlip (effInit M hMd hMx) n t).2 (freq L k)‖ ≤
              Λ * (Λ * δ) ^ n * (L ^ (-1 / β)) ^ ν := by
  exact WaveTurbulence.order_by_order_convergence hd hβ

end WaveTurbulence.Frozen
