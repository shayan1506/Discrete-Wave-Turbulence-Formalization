/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.Paper.Section3Dyson

/-!
# Proposition 3.16

Proposition 3.16 of S. Zahedi, *Discrete wave turbulence for a coupled system of quintic
Schrödinger equations*, eqs. (3.31)–(3.33): the summed couple estimate. Couples with a nonresonant
node gain `ε^ν`, where `ν > 0` depends only on `d` and `β`. The author approved this statement.
Its proof is `WaveTurbulence.summed_ordinary_couple_estimate`. It is stated in the library's
convention, explained in `docs/ERRATA-AND-DEVIATIONS.md`.
-/

public section

namespace WaveTurbulence.Frozen

open WaveTurbulence
open MeasureTheory Finset Torus
open scoped NNReal

open Classical in
theorem summed_ordinary_couple_estimate {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β) :
    ∃ ν > (0 : ℝ), ∀ (Q : Fin 2 → Multiplier d), (∀ η, Integrable fun p ↦ Q η p) →
      (∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p) →
      ∀ (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) (R BM : ℝ), 0 < R →
        (∀ η η' ξ, ‖M η η' ξ‖ ≤ BM) → (∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) →
      ∃ Λ > 0, ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ L₀ > 0, ∀ L, L₀ ≤ L →
        (∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ |Real.log (L ^ (-1 / β))| ^ 3 →
          ∀ (tt : ∀ C : Couple, (Fin (Fintype.card C.Node) ≃ C.Node) → ℝ)
            (kk : ∀ C : Couple, (Fin (Fintype.card C.Node) ≃ C.Node) → Fin d → ℤ),
            (∀ C e, tt C e ∈ Set.Icc 0 δ) →
            (∑ n₁ ∈ range (n + 1), ∑ η : Fin 2, ∑ η' : Fin 2, ∑ ι : ℤˣ, ∑ ι' : ℤˣ,
              ∑ C ∈ (coupleFinset n₁ (n - n₁) η η' ι ι').filter
                  (fun C ↦ ¬∀ w, IsResonantNode C d w),
                ∑ e ∈ C.compatibleOrders,
                  ‖C.orderedCoupleTerm (L ^ (-1 / β)) L δ Q M (tt C e) (kk C e) e‖) ≤
              Λ * (Λ * δ) ^ n * (L ^ (-1 / β)) ^ ν ∧
            (∑ n₁ ∈ range (n + 1), ∑ η : Fin 2, ∑ η' : Fin 2, ∑ ι : ℤˣ, ∑ ι' : ℤˣ,
              ∑ C ∈ coupleFinset n₁ (n - n₁) η η' ι ι',
                ∑ e ∈ C.compatibleOrders,
                  ‖C.orderedCoupleTerm (L ^ (-1 / β)) L δ Q M (tt C e) (kk C e) e‖) ≤
              Λ * (Λ * δ) ^ n) ∧
        (∀ [Fact (0 < L)] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
          (fIni : Ω → Fin 2 → WienerAlgebra d L),
          IsGaussianInitialData P L (fun k η ω ↦ Torus.fourierHat (fIni ω η) k) M →
          ∀ j : ℕ, 1 ≤ j → (2 * j : ℝ) ≤ |Real.log (L ^ (-1 / β))| ^ 3 →
          ∀ (η : Fin 2) (t : ℝ), t ∈ Set.Icc 0 δ → ∀ k : Fin d → ℤ,
            Integrable (fun ω ↦ ‖Torus.fourierHat (dysonCoeff (L ^ (-1 / β)) Q (fIni ω) j η
              ((L ^ (-1 / β))⁻¹ * t)) k‖ ^ 2) P ∧
            ∫ ω, ‖Torus.fourierHat (dysonCoeff (L ^ (-1 / β)) Q (fIni ω) j η
              ((L ^ (-1 / β))⁻¹ * t)) k‖ ^ 2 ∂P ≤ Λ * (Λ * δ) ^ (2 * j)) := by
  exact WaveTurbulence.summed_ordinary_couple_estimate hd hβ

end WaveTurbulence.Frozen
