/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.FlowerNormEstimates

/-!
# Operator power bounds on the flower-kernel event

`normEstimatesOnOperator` bounds the powers of the linear operator `𝓛` of the remainder equation
around the truncated Dyson series `F_{≤N}`. It is stated in the library's convention (the torus
`(ℝ/2πLℤ)^d`, frequencies `n/L`, spatial measure `(2π)^{-d}` times Lebesgue measure), for `d ≥ 1`
and every `β > 0`: when `2N(4N+1) ≤ |log ε|³`, `ε = L^{-1/β}`, then off an event of probability at
most `L^{-A}`, `‖𝓛^m‖ ≤ Λ(Λδ)^m L^{d + (2d+A+2)/(5d+2)}` for `1 ≤ m ≤ N`. The event is that of the
flower-kernel bound `FlowerKernelNormBound` of `normEstimateOnY`, whose probability bound is a
union bound over at most `4 |log ε|⁶ = 4 (log L)⁶/β⁶ ≤ L²` indices once `L ≥ 4 · 6⁶/β⁶`. The
flower complexity weights of the underlying kernel bound `flowerKernel_pinned_bound` are taken in
the gain base `ε' = ε^{min(1,2β)}` (`gainBase_spec`), which makes these estimates hold for every
`β > 0`.

The theorem is `norm_estimates_on_operator_of_normEstimate` applied to `normEstimateOnY`. Since
`d + (2d+A+2)/(5d+2) ≤ 2d + A`, it gives Proposition 3.25 (`linear_operator_power_estimates`), and
it is the operator bound used in the proof of Proposition 3.26
(`microscopic_contraction_proposition`); both are in `WaveTurbulence.Paper.Section3Operator`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

section Operator

open scoped ENNReal NNReal ComplexConjugate
open MeasureTheory Set
open Torus Sobolev

/-- **Operator power bounds** for `d ≥ 1` and every `β > 0`, in the library's convention. The
flower-kernel event of `normEstimateOnY` (with its constant `Λ₁`) fails with probability at most
`L^{-A}`; on it, `‖𝓛^m‖ ≤ Λ(Λδ)^m L^{d + (2d+A+2)/(5d+2)}` for `1 ≤ m ≤ N`; in particular these
bounds hold with probability at least `1 - L^{-A}`. -/
theorem normEstimatesOnOperator {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    {β : ℝ} (hβ : 0 < β)
    (Q : Fin 2 → Multiplier d) (hQint : ∀ η, Integrable fun p ↦ Q η p)
    (hQlip : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {R BM : ℝ} (hR : 0 < R)
    (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) :
    ∃ Λ₁ > (0 : ℝ), ∃ Λ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ A : ℝ, 0 < A → ∀ δ, 0 < δ → δ ≤ δ₀ →
      ∃ L₀ > (0 : ℝ), ∀ L, L₀ ≤ L → ∀ N : ℕ, 1 ≤ N →
      ((2 * N * (4 * N + 1) : ℕ) : ℝ) ≤ |Real.log (L ^ (-1 / β))| ^ 3 →
      ∀ [Fact (0 < L)] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        (fIni : Ω → Fin 2 → WienerAlgebra d L),
        IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M →
        -- the common event of `normEstimateOnY` (its constant `Λ₁`)
        P {ω | ¬ FlowerKernelNormBound (L ^ (-1 / β)) Q (fIni ω) N Λ₁ δ A} ≤
            ENNReal.ofReal (L ^ (-A)) ∧
        -- on that event (where `F_{≤N} ∈ 𝒳²`), simultaneously for `1 ≤ m ≤ N`
        (∀ ω, FlowerKernelNormBound (L ^ (-1 / β)) Q (fIni ω) N Λ₁ δ A →
          ∀ hz : (∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
            initialMode (fIni ω) η ι k = 0),
          ∀ m : ℕ, 1 ≤ m → m ≤ N →
            ‖flowerLinearX (L ^ (-1 / β)) Q (dysonPartialSumX hs (L ^ (-1 / β)) Q (fIni ω) hz N
                (δ * (L ^ (-1 / β))⁻¹)) ^ m‖ ≤
              Λ * (Λ * δ) ^ m * L ^ ((d : ℝ) + (2 * d + A + 2) / (5 * d + 2))) ∧
        -- in particular, with probability at least `1 - L^{-A}`
        P {ω | ¬ ∃ hz : (∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
            initialMode (fIni ω) η ι k = 0),
          ∀ m : ℕ, 1 ≤ m → m ≤ N →
            ‖flowerLinearX (L ^ (-1 / β)) Q (dysonPartialSumX hs (L ^ (-1 / β)) Q (fIni ω) hz N
                (δ * (L ^ (-1 / β))⁻¹)) ^ m‖ ≤
              Λ * (Λ * δ) ^ m * L ^ ((d : ℝ) + (2 * d + A + 2) / (5 * d + 2))} ≤
          ENNReal.ofReal (L ^ (-A)) :=
  norm_estimates_on_operator_of_normEstimate hd hs hβ Q hQint hQlip M hR hMb hM
    (normEstimateOnY hd hβ Q hQint hQlip M hR hMb hM)

end Operator

end WaveTurbulence
