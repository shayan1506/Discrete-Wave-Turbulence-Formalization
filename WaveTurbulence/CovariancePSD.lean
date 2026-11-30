/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.LBAnalysis
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The covariance matrix `(M^{η,η'}(k))_{η,η'}` is positive semidefinite

The consequence of eq. (1.6) stated in Section 1.2.1. From the Gaussian covariance
`E(μ_k^{η,ι} μ_{k'}^{η',ι'}) = δ_{ι+ι',0} δ_{k+k',0} (M^{η,η'}(ιk))^ι`
of eq. (1.6): "In particular, `\overline{M^{η,η'}(k)} = M^{η',η}(k)` and the
matrix `(M^{η,η'}(k))_{η,η'∈{0,1}}` is positive semidefinite."

The covariance only involves lattice frequencies `k ∈ ℤ_L^d` (`k = freq L n`), so this is where
the claim is proved. With `E(μ_k^η \overline{μ_k^{η'}}) = M^{η,η'}(k)`,
`∑_{η,η'} \overline{x_η} M^{η,η'}(k) x_{η'} = E|∑_η \overline{x_η} μ_k^η|² ≥ 0`.
The Hermitian part is `hermitian_of_isGaussianInitialData` (in `LBAnalysis`).
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder ComplexConjugate
open MeasureTheory ProbabilityTheory Matrix

namespace WaveTurbulence

open Torus

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℝ}
  {μ : (Fin d → ℤ) → Fin 2 → Ω → ℂ} {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ}

/-- `E(μ_k^η \overline{μ_k^{η'}}) = M^{η,η'}(k)` (eq. (1.6) with `ι = +`, `ι' = -`, `k' = -k`). -/
theorem integral_mode_mul_conj_mode (h : IsGaussianInitialData P L μ M) (η η' : Fin 2)
    (k : Fin d → ℤ) : ∫ ω, μ k η ω * conj (μ k η' ω) ∂P = M η η' (freq L k) := by
  have := h.integral_signedMode_mul k (-k) η η' 1 (-1)
  simpa [signedMode, signConj, neg_one_ne_one_units] using this

/-- The modes are in `L²(P)` (Gaussian). -/
theorem memLp_two_mode (h : IsGaussianInitialData P L μ M) (k : Fin d → ℤ) (η : Fin 2) :
    MemLp (μ k η) 2 P :=
  ((h.hasGaussianLaw k).eval η).memLp_two

theorem integrable_mode_mul_conj_mode (h : IsGaussianInitialData P L μ M) (k : Fin d → ℤ)
    (η η' : Fin 2) : Integrable (fun ω ↦ μ k η ω * conj (μ k η' ω)) P :=
  (memLp_two_mode h k η).integrable_mul (memLp_two_mode h k η').star

/-- **The covariance matrix is positive semidefinite** (Section 1.2.1, after eq. (1.6)). For
Gaussian initial data with covariance `M`, the matrix `(M^{η,η'}(k))_{η,η'∈{0,1}}` is positive
semidefinite at every lattice frequency `k ∈ ℤ_L^d`
(Mathlib's `Matrix.PosSemidef`: Hermitian, and `x^* M x ≥ 0` for all `x ∈ ℂ²`). -/
theorem posSemidef_of_isGaussianInitialData (h : IsGaussianInitialData P L μ M)
    (k : Fin d → ℤ) : (Matrix.of fun η η' : Fin 2 ↦ M η η' (freq L k)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext η η'
    rw [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.of_apply,
      hermitian_of_isGaussianInitialData h η' η k, RCLike.star_def]
  · set Z : Ω → ℂ := fun ω ↦ conj (x 0) * μ k 0 ω + conj (x 1) * μ k 1 ω with hZ
    have hpt : ∀ ω, ((‖Z ω‖ ^ 2 : ℝ) : ℂ) =
        conj (x 0) * x 0 * (μ k 0 ω * conj (μ k 0 ω)) +
          conj (x 0) * x 1 * (μ k 0 ω * conj (μ k 1 ω)) +
          (conj (x 1) * x 0 * (μ k 1 ω * conj (μ k 0 ω)) +
            conj (x 1) * x 1 * (μ k 1 ω * conj (μ k 1 ω))) := by
      intro ω
      rw [Complex.ofReal_pow, ← Complex.mul_conj', hZ]
      simp only [map_add, map_mul, Complex.conj_conj]
      ring
    have hI := integrable_mode_mul_conj_mode h k
    have key : star x ⬝ᵥ (Matrix.of (fun η η' : Fin 2 ↦ M η η' (freq L k)) *ᵥ x) =
        ∫ ω, ((‖Z ω‖ ^ 2 : ℝ) : ℂ) ∂P := by
      rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add, integral_add,
        integral_add, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_const_mul, integral_mode_mul_conj_mode h, integral_mode_mul_conj_mode h,
        integral_mode_mul_conj_mode h, integral_mode_mul_conj_mode h]
      · simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_two, Pi.star_apply,
          RCLike.star_def]
        ring
      all_goals first
        | exact (hI _ _).const_mul _
        | exact ((hI _ _).const_mul _).add ((hI _ _).const_mul _)
    rw [key, integral_complex_ofReal]
    exact Complex.zero_le_real.mpr (integral_nonneg fun ω ↦ sq_nonneg _)

end WaveTurbulence

