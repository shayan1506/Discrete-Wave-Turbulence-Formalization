/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.QNLSSystem

/-!
# The correlations of the heuristic derivation

Section 1.2.4, eqs. (1.12) and (1.13). With `F^η := e^{-itΔ} f^η` (Section 1.2.1) and
`Ĝ^η(t,k) := F̂^η(ε⁻¹t,k)`, the paper defines the finite-`L` correlations
`Γ_L^η(t,k) := E(|Ĝ^η(t,k)|²) = E(|f̂^η(ε⁻¹t,k)|²)` (eq. (1.12)) and
`Γ_L^{×,η}(t,k) := E(Ĝ^η(t,k) \overline{Ĝ^{η̄}(t,k)}) = E(f̂^η(ε⁻¹t,k) \overline{f̂^{η̄}(ε⁻¹t,k)})`
(eq. (1.13)), and notes `Γ_L^{×,η̄} = \overline{Γ_L^{×,η}}`. Here `η̄ = 1 - η`.

The objects, in the library's notation (`k = freq L n`, `ω ∈ Ω` the randomness, `P` its law):
* `f ω η t ∈ H^s(𝕋_L^d)`: the field `f^η(t)`; no equation is needed for these identities.
* `F^η(t) = e^{-itΔ} f^η(t) = Sobolev.expILaplacian (-t) (f ω η t)` (the same field as in
  `IsQNLSSolution`); its Fourier multiplier is `e^{it|k|²}` for the convention
  `f̂(k) = L^{-d/2} ∫ f e^{ik·x}` of eq. (1.1), since `Δ e^{-ik·x} = -|k|² e^{-ik·x}`.
* `Ĝ^η(t,k) = F̂^η(ε⁻¹t,k) = fourierHat (Sobolev.expILaplacian (-(ε⁻¹ * t)) (f ω η (ε⁻¹ * t))) n`.
* `E` is `∫ · ∂P`, and `|z|² = ‖z‖ ^ 2`.

* `heuristic_correlations`: the two equalities of eqs. (1.12) and (1.13), pointwise in `ω` and
  for the expectations, and `Γ_L^{×,η̄} = \overline{Γ_L^{×,η}}`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory

namespace WaveTurbulence

open Torus

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {s : ℝ} {hs : (d : ℝ) / 2 < s}

/-- `\hat{F}(t,k) = e^{it|k|²} f̂(t,k)` has the modulus of `f̂(t,k)`. -/
theorem norm_fourierHat_expILaplacian (t : ℝ) (u : Sobolev d L s hs) (n : Fin d → ℤ) :
    ‖fourierHat (Sobolev.expILaplacian t u) n‖ = ‖fourierHat u n‖ := by
  rw [Sobolev.fourierHat_expILaplacian, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The phases of `F̂^η(t,k)` and `F̂^{η̄}(t,k)` cancel in `F̂^η(t,k) \overline{F̂^{η̄}(t,k)}`. -/
theorem fourierHat_expILaplacian_mul_conj (t : ℝ) (u v : Sobolev d L s hs) (n : Fin d → ℤ) :
    fourierHat (Sobolev.expILaplacian t u) n * conj (fourierHat (Sobolev.expILaplacian t v) n) =
      fourierHat u n * conj (fourierHat v n) := by
  rw [Sobolev.fourierHat_expILaplacian, Sobolev.fourierHat_expILaplacian, map_mul,
    ← Complex.exp_conj]
  set r : ℝ := -(t * sqNorm (freq L n))
  have hphase : Complex.exp ((r : ℂ) * Complex.I) * Complex.exp (conj ((r : ℂ) * Complex.I)) =
      1 := by
    rw [← Complex.exp_add, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, add_neg_cancel,
      Complex.exp_zero]
  calc Complex.exp ((r : ℂ) * Complex.I) * fourierHat u n *
        (Complex.exp (conj ((r : ℂ) * Complex.I)) * conj (fourierHat v n))
      = (Complex.exp ((r : ℂ) * Complex.I) * Complex.exp (conj ((r : ℂ) * Complex.I))) *
          (fourierHat u n * conj (fourierHat v n)) := by ring
    _ = fourierHat u n * conj (fourierHat v n) := by rw [hphase, one_mul]

/-- **The correlations of the heuristic derivation** (Section 1.2.4, eqs. (1.12)–(1.13)). For
every random field `f : Ω → Fin 2 → ℝ → H^s(𝕋_L^d)`, every law `P`, `ε, t ∈ ℝ`, `η ∈ {0,1}` and
`k = freq L n`, with `Ĝ^η(t,k) = F̂^η(ε⁻¹t,k)` and `F^η(t) = e^{-itΔ} f^η(t)`:
1. `|Ĝ^η(t,k)|² = |f̂^η(ε⁻¹t,k)|²` for every `ω`, hence (eq. (1.12))
   `Γ_L^η(t,k) = E|Ĝ^η(t,k)|² = E|f̂^η(ε⁻¹t,k)|²`;
2. `Ĝ^η(t,k) \overline{Ĝ^{η̄}(t,k)} = f̂^η(ε⁻¹t,k) \overline{f̂^{η̄}(ε⁻¹t,k)}` for every `ω`, hence
   (eq. (1.13)) `Γ_L^{×,η}(t,k) = E(f̂^η(ε⁻¹t,k) \overline{f̂^{η̄}(ε⁻¹t,k)})`;
3. `Γ_L^{×,η̄}(t,k) = \overline{Γ_L^{×,η}(t,k)}`, with `\bar{\bar η} = 1 - (1 - η)`.

The identities hold for every field (no equation is used) and every measure, whether or not the
integrands are integrable (Bochner integrals of equal functions are equal; `integral_conj` holds
unconditionally). -/
theorem heuristic_correlations {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : Ω → Fin 2 → ℝ → Sobolev d L s hs) (ε t : ℝ) (η : Fin 2) (n : Fin d → ℤ) :
    (∀ ω, ‖fourierHat (Sobolev.expILaplacian (-(ε⁻¹ * t)) (f ω η (ε⁻¹ * t))) n‖ ^ 2 =
        ‖fourierHat (f ω η (ε⁻¹ * t)) n‖ ^ 2) ∧
      ∫ ω, ‖fourierHat (Sobolev.expILaplacian (-(ε⁻¹ * t)) (f ω η (ε⁻¹ * t))) n‖ ^ 2 ∂P =
        ∫ ω, ‖fourierHat (f ω η (ε⁻¹ * t)) n‖ ^ 2 ∂P ∧
      (∀ ω, fourierHat (Sobolev.expILaplacian (-(ε⁻¹ * t)) (f ω η (ε⁻¹ * t))) n *
          conj (fourierHat (Sobolev.expILaplacian (-(ε⁻¹ * t)) (f ω (1 - η) (ε⁻¹ * t))) n) =
        fourierHat (f ω η (ε⁻¹ * t)) n * conj (fourierHat (f ω (1 - η) (ε⁻¹ * t)) n)) ∧
      ∫ ω, fourierHat (Sobolev.expILaplacian (-(ε⁻¹ * t)) (f ω η (ε⁻¹ * t))) n *
          conj (fourierHat (Sobolev.expILaplacian (-(ε⁻¹ * t)) (f ω (1 - η) (ε⁻¹ * t))) n) ∂P =
        ∫ ω, fourierHat (f ω η (ε⁻¹ * t)) n * conj (fourierHat (f ω (1 - η) (ε⁻¹ * t)) n) ∂P ∧
      ∫ ω, fourierHat (Sobolev.expILaplacian (-(ε⁻¹ * t)) (f ω (1 - η) (ε⁻¹ * t))) n *
          conj (fourierHat (Sobolev.expILaplacian (-(ε⁻¹ * t))
            (f ω (1 - (1 - η)) (ε⁻¹ * t))) n) ∂P =
        conj (∫ ω, fourierHat (Sobolev.expILaplacian (-(ε⁻¹ * t)) (f ω η (ε⁻¹ * t))) n *
          conj (fourierHat (Sobolev.expILaplacian (-(ε⁻¹ * t)) (f ω (1 - η) (ε⁻¹ * t))) n) ∂P) := by
  have h1 : ∀ ω, ‖fourierHat (Sobolev.expILaplacian (-(ε⁻¹ * t)) (f ω η (ε⁻¹ * t))) n‖ ^ 2 =
      ‖fourierHat (f ω η (ε⁻¹ * t)) n‖ ^ 2 := fun ω ↦ by
    rw [norm_fourierHat_expILaplacian]
  have h2 : ∀ ω, fourierHat (Sobolev.expILaplacian (-(ε⁻¹ * t)) (f ω η (ε⁻¹ * t))) n *
      conj (fourierHat (Sobolev.expILaplacian (-(ε⁻¹ * t)) (f ω (1 - η) (ε⁻¹ * t))) n) =
      fourierHat (f ω η (ε⁻¹ * t)) n * conj (fourierHat (f ω (1 - η) (ε⁻¹ * t)) n) :=
    fun ω ↦ fourierHat_expILaplacian_mul_conj _ _ _ n
  refine ⟨h1, integral_congr_ae (Filter.Eventually.of_forall h1), h2,
    integral_congr_ae (Filter.Eventually.of_forall h2), ?_⟩
  rw [← integral_conj, sub_sub_cancel]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [map_mul, Complex.conj_conj]
  ring

end WaveTurbulence
