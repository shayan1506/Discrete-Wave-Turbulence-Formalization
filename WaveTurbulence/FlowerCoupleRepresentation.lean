/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.FlowerCoupleDerivative
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Couple representation of the flower kernel sums, with integrability

* `flowerCoupleDecomposition`: Proposition 3.23 (flower couple representation), together with
  the integrability of the product of the two flower kernel sums;
* `flowerCoupleDerivativeDecomposition`: the same for the time derivatives of the flower kernel
  sums (`FlowerCoupleDerivative.lean`), with the integrability of the product of the derivatives
  and the continuity of the right-hand side.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree Finset MeasureTheory Torus WienerAlgebra

theorem flowerCoupleDecomposition
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ} {L : ℝ}
    [Fact (0 < L)] {ε : ℝ} (hε : 0 < ε) (Q : Fin 2 → Multiplier d)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {R : ℝ} (hR : 0 < R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M)
    (N : ℕ) {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (b₁ b₂ : ℕ)
    (η η' η𝔣 η𝔣' : Fin 2) (ι ι𝔣 : ℤˣ) {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (k k𝔣 : Fin d → ℤ) :
    Integrable (fun ω ↦
      flowerKernelSum ε Q (fIni ω) N m₁ (4 * b₁) hm₁ η ι η𝔣 ι𝔣 (ε⁻¹ * t) (ε⁻¹ * s) k k𝔣 *
        flowerKernelSum ε Q (fIni ω) N m₂ (4 * b₂) hm₂ η' (-ι) η𝔣' (-ι𝔣)
          (ε⁻¹ * t) (ε⁻¹ * s) (-k) (-k𝔣)) P ∧
    ∫ ω, flowerKernelSum ε Q (fIni ω) N m₁ (4 * b₁) hm₁ η ι η𝔣 ι𝔣 (ε⁻¹ * t) (ε⁻¹ * s) k k𝔣 *
        flowerKernelSum ε Q (fIni ω) N m₂ (4 * b₂) hm₂ η' (-ι) η𝔣' (-ι𝔣)
          (ε⁻¹ * t) (ε⁻¹ * s) (-k) (-k𝔣) ∂P =
      ∑ C ∈ (flowerCoupleFinset N m₁ b₁ m₂ b₂ hm₁ hm₂ η η' ι ι𝔣 η𝔣 η𝔣').attach,
        C.1.kernel ε L Q M hm₁ hm₂ (FlowerCouple.σ_flowerLeaf_of_mem C.2) t s k k𝔣 :=
  ⟨integrable_flowerKernelSum_mul hε Q M hR hM fIni hdata N hm₁ hm₂ b₁ b₂ η η' η𝔣 η𝔣' ι ι𝔣
      hs hst k k𝔣,
    flower_couple_decomposition hε Q M hR hM fIni hdata N hm₁ hm₂ b₁ b₂ η η' η𝔣 η𝔣' ι ι𝔣
      hs hst k k𝔣⟩

theorem flowerCoupleDerivativeDecomposition
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ} {L : ℝ}
    [Fact (0 < L)] {ε : ℝ} (hε : 0 < ε) (Q : Fin 2 → Multiplier d)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {R : ℝ} (hR : 0 < R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M)
    (N : ℕ) {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (b₁ b₂ : ℕ)
    (η η' η𝔣 η𝔣' : Fin 2) (ι ι𝔣 : ℤˣ) (k k𝔣 : Fin d → ℤ) :
    (∀ ⦃t s : ℝ⦄, 0 ≤ s → s < t →
      Integrable (fun ω ↦
        deriv (fun t' ↦ flowerKernelSum ε Q (fIni ω) N m₁ (4 * b₁) hm₁ η ι η𝔣 ι𝔣
            (ε⁻¹ * t') (ε⁻¹ * s) k k𝔣) t *
          deriv (fun t' ↦ flowerKernelSum ε Q (fIni ω) N m₂ (4 * b₂) hm₂ η' (-ι) η𝔣' (-ι𝔣)
            (ε⁻¹ * t') (ε⁻¹ * s) (-k) (-k𝔣)) t) P ∧
      ∫ ω, deriv (fun t' ↦ flowerKernelSum ε Q (fIni ω) N m₁ (4 * b₁) hm₁ η ι η𝔣 ι𝔣
            (ε⁻¹ * t') (ε⁻¹ * s) k k𝔣) t *
          deriv (fun t' ↦ flowerKernelSum ε Q (fIni ω) N m₂ (4 * b₂) hm₂ η' (-ι) η𝔣' (-ι𝔣)
            (ε⁻¹ * t') (ε⁻¹ * s) (-k) (-k𝔣)) t ∂P =
        ∑ C ∈ (flowerCoupleFinset N m₁ b₁ m₂ b₂ hm₁ hm₂ η η' ι ι𝔣 η𝔣 η𝔣').attach,
          C.1.derivKernel ε L Q M hm₁ hm₂ (FlowerCouple.σ_flowerLeaf_of_mem C.2) t s k k𝔣) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦
        ∑ C ∈ (flowerCoupleFinset N m₁ b₁ m₂ b₂ hm₁ hm₂ η η' ι ι𝔣 η𝔣 η𝔣').attach,
          C.1.derivKernel ε L Q M hm₁ hm₂ (FlowerCouple.σ_flowerLeaf_of_mem C.2) p.1 p.2 k k𝔣)
      {p | 0 ≤ p.2 ∧ p.2 ≤ p.1} := by
  obtain ⟨h1, h2⟩ := flower_couple_derivative_decomposition hε Q M hR hM fIni hdata N hm₁ hm₂
    b₁ b₂ η η' η𝔣 η𝔣' ι ι𝔣 k k𝔣
  exact ⟨fun t s hs hst ↦ ⟨integrable_deriv_flowerKernelSum_mul hε Q M hR hM fIni hdata N hm₁ hm₂
    b₁ b₂ η η' η𝔣 η𝔣' ι ι𝔣 hs hst k k𝔣, h1 hs hst⟩, h2⟩

end WaveTurbulence
