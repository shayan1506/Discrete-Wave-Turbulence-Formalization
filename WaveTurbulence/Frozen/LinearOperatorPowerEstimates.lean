/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.Paper.Section3Operator

/-!
# Proposition 3.25

Proposition 3.25 of S. Zahedi, *Discrete wave turbulence for a coupled system of quintic
Schrödinger equations*, eq. (3.69): the bounds on the powers of the linear operator, outside an
event of probability at most `L^{-A}`. The author approved this statement. Its proof is
`WaveTurbulence.linear_operator_power_estimates`. It is stated in the library's convention,
explained in `docs/ERRATA-AND-DEVIATIONS.md`.
-/

public section

open scoped ENNReal NNReal ComplexConjugate
open MeasureTheory Set

namespace WaveTurbulence.Frozen

open WaveTurbulence
open Torus Sobolev

theorem linear_operator_power_estimates {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    {β : ℝ} (hβ : 0 < β)
    (Q : Fin 2 → Multiplier d) (hQint : ∀ η, Integrable fun p ↦ Q η p)
    (hQlip : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {R BM : ℝ} (hR : 0 < R)
    (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) :
    ∃ Λ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ A : ℝ, 0 < A → ∀ δ, 0 < δ → δ ≤ δ₀ →
      ∃ L₀ > (0 : ℝ), ∀ L, L₀ ≤ L → ∀ N : ℕ, 1 ≤ N →
      ((2 * N * (4 * N + 1) : ℕ) : ℝ) ≤ |Real.log (L ^ (-1 / β))| ^ 3 →
      ∀ [Fact (0 < L)] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        (fIni : Ω → Fin 2 → WienerAlgebra d L),
        IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M →
        P {ω | ¬ ∃ hz : (∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
            initialMode (fIni ω) η ι k = 0),
          ∀ m : ℕ, 1 ≤ m → m ≤ N →
            ‖flowerLinearX (L ^ (-1 / β)) Q (dysonPartialSumX hs (L ^ (-1 / β)) Q (fIni ω) hz N
                (δ * (L ^ (-1 / β))⁻¹)) ^ m‖ ≤
              Λ * (Λ * δ) ^ m * L ^ (2 * (d : ℝ) + A)} ≤
          ENNReal.ofReal (L ^ (-A)) := by
  exact WaveTurbulence.linear_operator_power_estimates hd hs hβ Q hQint hQlip M hR hMb hM

end WaveTurbulence.Frozen
