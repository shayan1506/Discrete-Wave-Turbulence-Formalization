/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.Paper.Section3Dyson

/-!
# Corollary 3.17

Corollary 3.17 of S. Zahedi, *Discrete wave turbulence for a coupled system of quintic Schrödinger
equations*, eq. (3.43): the Sobolev bounds on the Dyson iterates, outside an event of probability
at most `L^{-A}`. The author approved this statement. Its proof is
`WaveTurbulence.dyson_sobolev_bounds`. It is stated in the library's convention, explained in
`docs/ERRATA-AND-DEVIATIONS.md`.
-/

public section

namespace WaveTurbulence.Frozen

open WaveTurbulence
open MeasureTheory Finset Torus
open scoped NNReal

theorem dyson_sobolev_bounds {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    (Q : Fin 2 → Multiplier d) (hQint : ∀ η, Integrable fun p ↦ Q η p)
    (hQlip : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {R BM : ℝ} (hR : 0 < R)
    (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) :
    ∃ δ₀ > (0 : ℝ), ∀ s : ℝ, ∃ Λ > (0 : ℝ), ∀ A : ℝ, 0 < A →
      ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ L₀ > (0 : ℝ), ∀ L, L₀ ≤ L →
      ∀ [Fact (0 < L)] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        (fIni : Ω → Fin 2 → WienerAlgebra d L),
        IsGaussianInitialData P L (fun k η ω ↦ Torus.fourierHat (fIni ω η) k) M →
        P {ω | ∃ η : Fin 2, ∃ n : ℕ, (2 * n : ℝ) ≤ |Real.log (L ^ (-1 / β))| ^ 3 ∧
            ∃ τ ∈ Set.Icc 0 (δ * (L ^ (-1 / β))⁻¹),
              ENNReal.ofReal (Λ * (Λ * δ) ^ (2 * n) * L ^ (3 * d + 2 * A)) <
                hsNormSq s (dysonCoeff (L ^ (-1 / β)) Q (fIni ω) n η τ)} ≤
          ENNReal.ofReal (L ^ (-A)) := by
  exact WaveTurbulence.dyson_sobolev_bounds hd hβ Q hQint hQlip M hR hMb hM

end WaveTurbulence.Frozen
