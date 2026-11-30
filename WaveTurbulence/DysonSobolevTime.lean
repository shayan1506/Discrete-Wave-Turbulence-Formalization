/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.DysonDerivative
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# The Sobolev norm and the temporal Sobolev inequality

The squared `H^s` norm, which Corollary 3.17 and Theorem 1.1 of the paper use (the paper does not
write it out), and the temporal Sobolev inequality of the library's proof of the estimate (3.43).

* `hsNormSq s f = ∑_{k ∈ ℤ_L^d} ⟨k⟩^{2s} |f̂(k)|² ∈ [0, ∞]`, in the library's convention (the
  torus `(ℝ/2πLℤ)^d`, frequencies `n/L` with `n ∈ ℤ^d`, spatial measure `(2π)^{-d}` times
  Lebesgue measure);
* `sq_norm_le_of_hasDerivAt`: for a `C¹` function `g : ℝ → ℂ`, `δ > 0`, `λ > 0` and
  `t ∈ [0, δ]`, `|g(t)|² ≤ (δ⁻¹ + λ) (∫_0^δ |g|²) + λ⁻¹ ∫_0^δ |g'|²` (from
  `∂_t|g|² = 2 Re ⟨g, g'⟩` and averaging over the starting point).
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open MeasureTheory Finset
open scoped ENNReal RealInnerProductSpace

/-- The squared Sobolev norm `‖f‖²_{H^s} = ∑_{k ∈ ℤ_L^d} ⟨k⟩^{2s} |f̂(k)|²`, with
`⟨k⟩² = 1 + |k|²` for the frequency `k = freq L k ∈ L⁻¹ℤ^d`, valued in `[0, ∞]`. -/
def hsNormSq {d : ℕ} {L : ℝ} [Fact (0 < L)] (s : ℝ) (f : WienerAlgebra d L) : ℝ≥0∞ :=
  ∑' k : Fin d → ℤ, ENNReal.ofReal ((1 + sqNorm (Torus.freq L k)) ^ s * ‖Torus.fourierHat f k‖ ^ 2)

/-- **The temporal Sobolev inequality** for one Fourier mode. -/
theorem sq_norm_le_of_hasDerivAt {g g' : ℝ → ℂ} {δ lam : ℝ} (hδ : 0 < δ) (hlam : 0 < lam)
    (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : Continuous g') {t : ℝ} (ht : t ∈ Set.Icc 0 δ) :
    ‖g t‖ ^ 2 ≤ (δ⁻¹ + lam) * (∫ u in (0 : ℝ)..δ, ‖g u‖ ^ 2) +
      lam⁻¹ * ∫ u in (0 : ℝ)..δ, ‖g' u‖ ^ 2 := by
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun u ↦ (hg u).continuousAt
  set h' : ℝ → ℝ := fun u ↦ 2 * ⟪g u, g' u⟫ with hh'
  have hder : ∀ u, HasDerivAt (fun u ↦ ‖g u‖ ^ 2) (h' u) u := fun u ↦ (hg u).norm_sq
  have hh'c : Continuous h' := continuous_const.mul (hgc.inner hg')
  set E : ℝ := ∫ u in (0 : ℝ)..δ, (lam * ‖g u‖ ^ 2 + lam⁻¹ * ‖g' u‖ ^ 2) with hE
  have hpt : ∀ u, |h' u| ≤ lam * ‖g u‖ ^ 2 + lam⁻¹ * ‖g' u‖ ^ 2 := by
    intro u
    have h1 : |⟪g u, g' u⟫| ≤ ‖g u‖ * ‖g' u‖ := abs_real_inner_le_norm _ _
    have h2 : 2 * (‖g u‖ * ‖g' u‖) ≤ lam * ‖g u‖ ^ 2 + lam⁻¹ * ‖g' u‖ ^ 2 := by
      have h3 : 0 ≤ (lam * ‖g u‖ - ‖g' u‖) ^ 2 := sq_nonneg _
      have h4 : lam * (lam * ‖g u‖ ^ 2 + lam⁻¹ * ‖g' u‖ ^ 2) - lam * (2 * (‖g u‖ * ‖g' u‖)) =
          (lam * ‖g u‖ - ‖g' u‖) ^ 2 := by
        field_simp
        ring
      nlinarith
    rw [hh', abs_mul, abs_two]
    linarith
  have hcont_rhs : Continuous fun u ↦ lam * ‖g u‖ ^ 2 + lam⁻¹ * ‖g' u‖ ^ 2 := by fun_prop
  -- `|g(t)|² ≤ |g(t₀)|² + E` for every `t₀ ∈ [0, δ]`
  have hstep : ∀ t₀ ∈ Set.Icc 0 δ, ‖g t‖ ^ 2 ≤ ‖g t₀‖ ^ 2 + E := by
    intro t₀ ht₀
    have hftc : ‖g t‖ ^ 2 - ‖g t₀‖ ^ 2 = ∫ u in t₀..t, h' u :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hder u)
        (hh'c.intervalIntegrable _ _)).symm
    have hbound : ∫ u in t₀..t, h' u ≤ E := by
      have hsub : Set.uIoc t₀ t ⊆ Set.Ioc 0 δ := by
        intro u hu
        rw [Set.mem_uIoc] at hu
        rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨lt_of_le_of_lt ht₀.1 h1, h2.trans ht.2⟩
        · exact ⟨lt_of_le_of_lt ht.1 h1, h2.trans ht₀.2⟩
      calc ∫ u in t₀..t, h' u ≤ ‖∫ u in t₀..t, h' u‖ := Real.le_norm_self _
        _ ≤ ∫ u in Set.uIoc t₀ t, ‖h' u‖ := intervalIntegral.norm_integral_le_integral_norm_uIoc
        _ ≤ ∫ u in Set.uIoc t₀ t, (lam * ‖g u‖ ^ 2 + lam⁻¹ * ‖g' u‖ ^ 2) :=
            setIntegral_mono_on (hh'c.norm.integrableOn_uIoc (μ := volume))
              (hcont_rhs.integrableOn_uIoc (μ := volume)) measurableSet_uIoc fun u _ ↦ by
                rw [Real.norm_eq_abs]; exact hpt u
        _ ≤ ∫ u in Set.Ioc 0 δ, (lam * ‖g u‖ ^ 2 + lam⁻¹ * ‖g' u‖ ^ 2) :=
            setIntegral_mono_set (hcont_rhs.integrableOn_Ioc (μ := volume))
              (Filter.Eventually.of_forall fun u ↦ by positivity) hsub.eventuallyLE
        _ = E := by rw [hE, intervalIntegral.integral_of_le hδ.le]
    linarith
  -- average over `t₀ ∈ [0, δ]`
  have hgsq : Continuous fun u ↦ ‖g u‖ ^ 2 := by fun_prop
  have havg : δ * ‖g t‖ ^ 2 ≤ (∫ u in (0 : ℝ)..δ, ‖g u‖ ^ 2) + δ * E := by
    have h1 : ∫ _u in (0 : ℝ)..δ, ‖g t‖ ^ 2 ≤ ∫ u in (0 : ℝ)..δ, (‖g u‖ ^ 2 + E) :=
      intervalIntegral.integral_mono_on hδ.le (intervalIntegrable_const (μ := volume))
        (Continuous.intervalIntegrable (by fun_prop : Continuous fun u ↦ ‖g u‖ ^ 2 + E) 0 δ)
        fun t₀ ht₀ ↦ hstep t₀ ht₀
    rw [intervalIntegral.integral_add (hgsq.intervalIntegrable _ _)
      (intervalIntegrable_const (μ := volume))] at h1
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
    exact h1
  have hEsplit : E = lam * (∫ u in (0 : ℝ)..δ, ‖g u‖ ^ 2) +
      lam⁻¹ * ∫ u in (0 : ℝ)..δ, ‖g' u‖ ^ 2 := by
    rw [hE, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop : Continuous fun u ↦ lam * ‖g u‖ ^ 2) _ _)
      (Continuous.intervalIntegrable (by fun_prop : Continuous fun u ↦ lam⁻¹ * ‖g' u‖ ^ 2) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  set I : ℝ := ∫ u in (0 : ℝ)..δ, ‖g u‖ ^ 2
  have hfin : ‖g t‖ ^ 2 ≤ δ⁻¹ * I + E := by
    have h1 : ‖g t‖ ^ 2 = δ⁻¹ * (δ * ‖g t‖ ^ 2) := by field_simp
    have h2 : δ⁻¹ * (δ * ‖g t‖ ^ 2) ≤ δ⁻¹ * (I + δ * E) :=
      mul_le_mul_of_nonneg_left havg (by positivity)
    have h3 : δ⁻¹ * (I + δ * E) = δ⁻¹ * I + E := by field_simp
    linarith
  rw [hEsplit] at hfin
  linarith

end WaveTurbulence
