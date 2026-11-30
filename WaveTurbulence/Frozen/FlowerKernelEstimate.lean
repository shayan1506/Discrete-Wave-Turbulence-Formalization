/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.Paper.Section3Operator

/-!
# Proposition 3.24

Proposition 3.24 of S. Zahedi, *Discrete wave turbulence for a coupled system of quintic
Schrödinger equations*, eq. (3.63): the flower-kernel estimate. The author approved this statement.
Its proof is `WaveTurbulence.flower_kernel_estimate`. It is stated in the library's convention,
explained in `docs/ERRATA-AND-DEVIATIONS.md`.
-/

public section

open scoped ENNReal NNReal ComplexConjugate
open MeasureTheory Set

namespace WaveTurbulence.Frozen

open WaveTurbulence
open Torus Sobolev

theorem flower_kernel_estimate {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    (Q : Fin 2 → Multiplier d) (hQint : ∀ η, Integrable fun p ↦ Q η p)
    (hQlip : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {R BM : ℝ} (hR : 0 < R)
    (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) :
    ∃ Λ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ L₀ > (0 : ℝ), ∀ L, L₀ ≤ L →
      ∀ [Fact (0 < L)] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        (fIni : Ω → Fin 2 → WienerAlgebra d L),
        IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M →
      ∀ (N m : ℕ) (hm : 1 ≤ m) (n : ℕ), 4 ∣ n → 4 * m ≤ n → n ≤ 4 * m * (4 * N + 1) →
        (n : ℝ) / 2 ≤ |Real.log (L ^ (-1 / β))| ^ 3 →
      ∀ (η η𝔣 : Fin 2) (ι ι𝔣 : ℤˣ) (t t𝔣 : ℝ), 0 ≤ t𝔣 → t𝔣 ≤ t → t ≤ δ →
        ∫⁻ ω, ⨆ (k : Fin d → ℤ) (k𝔣 : Fin d → ℤ),
            ‖flowerKernelSum (L ^ (-1 / β)) Q (fIni ω) N m n hm η ι η𝔣 ι𝔣
              ((L ^ (-1 / β))⁻¹ * t) ((L ^ (-1 / β))⁻¹ * t𝔣) k k𝔣‖ₑ ^ 2 ∂P ≤
          ENNReal.ofReal (Λ * (L ^ (-1 / β)) ^ 2 * L ^ (3 * d) * (Λ * δ) ^ (n / 2 - 2)) := by
  exact WaveTurbulence.flower_kernel_estimate hd hβ Q hQint hQlip M hR hMb hM

end WaveTurbulence.Frozen
