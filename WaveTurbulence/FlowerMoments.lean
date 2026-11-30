/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.FlowerConj
public import WaveTurbulence.FlowerKernelEstimates
public import WaveTurbulence.FlowerCoupleRepresentation
public import WaveTurbulence.FlowerDerivZero
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Second moments of `Y` and `∂ₜY`

With `Y(t,τ,k,z) = 𝒴^{η,ι,η_𝔣,ι_𝔣}_{m,4b}(ε^{-1}t, ε^{-1}τ, k, z)`, for `0 ≤ τ ≤ t ≤ δ`,
`E|Y|² ≤ Λ ε² L^{2d} (Λδ)^{2b-2} 𝔮(z)²` (the second-moment bound in the proof of
Proposition 3.24, with `n = 4b`), `E|∂ₜY|² ≤ Λ ε² L^{2d} (Λδ)^{2b-4} 𝔮(z)²` (`b ≥ 2`), and `∂ₜY`
has second moment `0` for `b = 1`. The bound for `∂ₜY` is used in the library's proof of
Proposition 3.25.

Inputs: the conjugation identity (`conj_flowerKernelSum`), Proposition 3.23 and its analogue
for the time derivatives, with integrability (`flowerCoupleDecomposition`,
`flowerCoupleDerivativeDecomposition`), the ratio-form kernel bound (`flowerKernel_envelope_bound`)
and the vanishing of the differentiated kernels for `n < 4` (`FlowerDerivZero`). The derivative
bound is stated for `τ < t` (where the couple representation of the derivatives holds); `∂ₜY`
extends continuously to `t = τ`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Finset

set_option autoImplicit false

namespace WaveTurbulence

open Torus

/-- `E|X|² ≤ B` from `E[X X'] = ∑ G` with `X' = \bar X` and `∑ |G| ≤ B`. -/
theorem momAux_sq_moment_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : Type*}
    (X X' : Ω → ℂ) (hX' : ∀ ω, X' ω = conj (X ω)) (hint : Integrable (fun ω ↦ X ω * X' ω) P)
    (S : Finset α) (G : α → ℂ) (heq : ∫ ω, X ω * X' ω ∂P = ∑ a ∈ S, G a) {B : ℝ}
    (hB : ∑ a ∈ S, ‖G a‖ ≤ B) :
    Integrable (fun ω ↦ ‖X ω‖ ^ 2) P ∧ ∫ ω, ‖X ω‖ ^ 2 ∂P ≤ B := by
  have hprod : ∀ ω, X ω * X' ω = ((‖X ω‖ ^ 2 : ℝ) : ℂ) := fun ω ↦ by
    rw [hX', Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hint' : Integrable (fun ω ↦ ((‖X ω‖ ^ 2 : ℝ) : ℂ)) P :=
    hint.congr (ae_of_all _ hprod)
  refine ⟨hint'.re.congr (ae_of_all _ fun ω ↦ by simp only [RCLike.re_to_complex,
    Complex.ofReal_re]), ?_⟩
  have h1 : ((∫ ω, ‖X ω‖ ^ 2 ∂P : ℝ) : ℂ) = ∑ a ∈ S, G a := by
    rw [← heq, ← integral_complex_ofReal]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ (hprod ω).symm)
  have h2 : ∫ ω, ‖X ω‖ ^ 2 ∂P = (∑ a ∈ S, G a).re := by rw [← h1, Complex.ofReal_re]
  rw [h2]
  exact (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans hB)

/-- **Second moments of `Y` and `∂ₜY`** (for `Y`, the second-moment bound in the proof of
Proposition 3.24). -/
theorem flowerKernelSum_second_moments {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    (Q : Fin 2 → Multiplier d) (hQint : ∀ η, Integrable fun p ↦ Q η p)
    (hQlip : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {R BM : ℝ} (hR : 0 < R)
    (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) :
    ∃ Λ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ L₀ > (0 : ℝ), ∀ L, L₀ ≤ L →
      ∀ [Fact (0 < L)] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        (fIni : Ω → Fin 2 → WienerAlgebra d L),
        IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M →
      ∀ (N : ℕ) {m : ℕ} (hm : 1 ≤ m) (b : ℕ) (η η𝔣 : Fin 2) (ι ι𝔣 : ℤˣ), 1 ≤ b →
        ((2 * b : ℕ) : ℝ) ≤ |Real.log (L ^ (-1 / β))| ^ 3 → ∀ k z : Fin d → ℤ,
        (∀ t τ : ℝ, 0 ≤ τ → τ ≤ t → t ≤ δ →
          Integrable (fun ω ↦ ‖flowerKernelSum (L ^ (-1 / β)) Q (fIni ω) N m (4 * b) hm η ι η𝔣
            ι𝔣 ((L ^ (-1 / β))⁻¹ * t) ((L ^ (-1 / β))⁻¹ * τ) k z‖ ^ 2) P ∧
          ∫ ω, ‖flowerKernelSum (L ^ (-1 / β)) Q (fIni ω) N m (4 * b) hm η ι η𝔣 ι𝔣
            ((L ^ (-1 / β))⁻¹ * t) ((L ^ (-1 / β))⁻¹ * τ) k z‖ ^ 2 ∂P ≤
            Λ * (L ^ (-1 / β)) ^ 2 * L ^ (2 * d) * (Λ * δ) ^ (2 * b - 2) *
              flowerEnv Q (freq L z) ^ 2) ∧
        (∀ t τ : ℝ, 0 ≤ τ → τ < t → t ≤ δ →
          Integrable (fun ω ↦ ‖deriv (fun t' ↦ flowerKernelSum (L ^ (-1 / β)) Q (fIni ω) N m
            (4 * b) hm η ι η𝔣 ι𝔣 ((L ^ (-1 / β))⁻¹ * t') ((L ^ (-1 / β))⁻¹ * τ) k z) t‖ ^ 2) P ∧
          ∫ ω, ‖deriv (fun t' ↦ flowerKernelSum (L ^ (-1 / β)) Q (fIni ω) N m (4 * b) hm η ι η𝔣
            ι𝔣 ((L ^ (-1 / β))⁻¹ * t') ((L ^ (-1 / β))⁻¹ * τ) k z) t‖ ^ 2 ∂P ≤
            Λ * (L ^ (-1 / β)) ^ 2 * L ^ (2 * d) * (Λ * δ) ^ (2 * b - 4) *
              flowerEnv Q (freq L z) ^ 2 ∧
          (b = 1 → ∫ ω, ‖deriv (fun t' ↦ flowerKernelSum (L ^ (-1 / β)) Q (fIni ω) N m (4 * b) hm
            η ι η𝔣 ι𝔣 ((L ^ (-1 / β))⁻¹ * t') ((L ^ (-1 / β))⁻¹ * τ) k z) t‖ ^ 2 ∂P = 0)) := by
  obtain ⟨Λ, hΛ, δ₀, hδ₀, H⟩ := flowerKernel_envelope_bound hd hβ Q hQint hQlip M hR hMb hM
  refine ⟨Λ, hΛ, δ₀, hδ₀, fun δ hδ hδδ₀ ↦ ?_⟩
  obtain ⟨L₀, hL₀, H⟩ := H δ hδ hδδ₀
  refine ⟨max L₀ 1, lt_of_lt_of_le one_pos (le_max_right _ _),
    fun L hL _ Ω _ P fIni hdata N m hm b η η𝔣 ι ι𝔣 hb hlog k z ↦ ?_⟩
  have hL0 : 0 < L := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hL)
  set ε : ℝ := L ^ (-1 / β) with hεdef
  have hε : 0 < ε := Real.rpow_pos_of_pos hL0 _
  have hlog' : ((b + b : ℕ) : ℝ) ≤ |Real.log ε| ^ 3 := by rw [← two_mul]; exact hlog
  obtain ⟨c, c', -, hpt, hsum, hsum'⟩ :=
    H L ((le_max_left _ _).trans hL) N hm hm b b η η η𝔣 η𝔣 ι ι𝔣 (by omega) hlog'
  have hconj : ∀ ω (t' τ' : ℝ), flowerKernelSum ε Q (fIni ω) N m (4 * b) hm η (-ι) η𝔣 (-ι𝔣)
      t' τ' (-k) (-z) = conj (flowerKernelSum ε Q (fIni ω) N m (4 * b) hm η ι η𝔣 ι𝔣 t' τ' k z) :=
    fun ω t' τ' ↦ (conj_flowerKernelSum ε Q (fIni ω) N m (4 * b) hm η ι η𝔣 ι𝔣 t' τ' k z).symm
  have hq : 0 ≤ flowerEnv Q (freq L z) ^ 2 := sq_nonneg _
  refine ⟨fun t τ hτ hτt ht ↦ ?_, fun t τ hτ hτt ht ↦ ?_⟩
  · -- `E|Y|²`
    obtain ⟨hint, heq⟩ := flowerCoupleDecomposition hε Q M hR hM fIni hdata N hm hm b b η η η𝔣
      η𝔣 ι ι𝔣 hτ hτt k z
    refine momAux_sq_moment_le _ _ (fun ω ↦ hconj ω _ _) hint _ _ heq ?_
    calc ∑ C ∈ (flowerCoupleFinset N m b m b hm hm η η ι ι𝔣 η𝔣 η𝔣).attach,
          ‖C.1.kernel ε L Q M hm hm (FlowerCouple.σ_flowerLeaf_of_mem C.2) t τ k z‖
        ≤ ∑ C ∈ (flowerCoupleFinset N m b m b hm hm η η ι ι𝔣 η𝔣 η𝔣).attach,
            c C.1 * flowerEnv Q (freq L z) ^ 2 :=
          sum_le_sum fun C _ ↦ (hpt C.1 C.2 t τ k z hτ hτt ht).1
      _ = (∑ C ∈ flowerCoupleFinset N m b m b hm hm η η ι ι𝔣 η𝔣 η𝔣, c C) *
            flowerEnv Q (freq L z) ^ 2 := by
          rw [← sum_mul, sum_attach _ (fun C ↦ c C)]
      _ ≤ _ := by
          rw [← two_mul] at hsum
          exact mul_le_mul_of_nonneg_right hsum hq
  · -- `E|∂ₜY|²`
    obtain ⟨hED, -⟩ := flowerCoupleDerivativeDecomposition hε Q M hR hM fIni hdata N hm hm b b
      η η η𝔣 η𝔣 ι ι𝔣 k z
    obtain ⟨hint, heq⟩ := hED hτ hτt
    have hD : ∀ ω, deriv (fun t' ↦ flowerKernelSum ε Q (fIni ω) N m (4 * b) hm η (-ι) η𝔣 (-ι𝔣)
        (ε⁻¹ * t') (ε⁻¹ * τ) (-k) (-z)) t = conj (deriv (fun t' ↦ flowerKernelSum ε Q (fIni ω) N
          m (4 * b) hm η ι η𝔣 ι𝔣 (ε⁻¹ * t') (ε⁻¹ * τ) k z) t) := fun ω ↦ by
      simp only [hconj, starRingEnd_apply]
      exact deriv.star
    have hzero : b = 1 → ∑ C ∈ (flowerCoupleFinset N m b m b hm hm η η ι ι𝔣 η𝔣 η𝔣).attach,
        ‖C.1.derivKernel ε L Q M hm hm (FlowerCouple.σ_flowerLeaf_of_mem C.2) t τ k z‖ = 0 := by
      intro hb1
      subst hb1
      exact derivKernel_sum_eq_zero_of_lt_four β L δ Q M N hm hm 1 1 η η η𝔣 η𝔣 ι ι𝔣
        (by norm_num) (fun _ ↦ t) (fun _ ↦ τ) (fun _ ↦ k) (fun _ ↦ z) fun _ ↦ ⟨hτ, hτt.le, ht⟩
    have hsumD : ∑ C ∈ (flowerCoupleFinset N m b m b hm hm η η ι ι𝔣 η𝔣 η𝔣).attach,
        ‖C.1.derivKernel ε L Q M hm hm (FlowerCouple.σ_flowerLeaf_of_mem C.2) t τ k z‖ ≤
        Λ * ε ^ 2 * L ^ (2 * d) * (Λ * δ) ^ (2 * b - 4) * flowerEnv Q (freq L z) ^ 2 := by
      rcases eq_or_ne b 1 with hb1 | hb1
      · rw [hzero hb1]; positivity
      calc ∑ C ∈ (flowerCoupleFinset N m b m b hm hm η η ι ι𝔣 η𝔣 η𝔣).attach,
            ‖C.1.derivKernel ε L Q M hm hm (FlowerCouple.σ_flowerLeaf_of_mem C.2) t τ k z‖
          ≤ ∑ C ∈ (flowerCoupleFinset N m b m b hm hm η η ι ι𝔣 η𝔣 η𝔣).attach,
              c' C.1 * flowerEnv Q (freq L z) ^ 2 :=
            sum_le_sum fun C _ ↦ (hpt C.1 C.2 t τ k z hτ hτt.le ht).2
        _ = (∑ C ∈ flowerCoupleFinset N m b m b hm hm η η ι ι𝔣 η𝔣 η𝔣, c' C) *
              flowerEnv Q (freq L z) ^ 2 := by
            rw [← sum_mul, sum_attach _ (fun C ↦ c' C)]
        _ ≤ _ := by
            have := hsum' (by omega)
            rw [← two_mul] at this
            exact mul_le_mul_of_nonneg_right this hq
    obtain ⟨h1, h2⟩ := momAux_sq_moment_le _ _ hD hint _ _ heq hsumD
    refine ⟨h1, h2, fun hb1 ↦ ?_⟩
    have h3 := momAux_sq_moment_le _ _ hD hint _ _ heq (le_of_eq (hzero hb1))
    exact le_antisymm h3.2 (integral_nonneg fun ω ↦ sq_nonneg _)

end WaveTurbulence

