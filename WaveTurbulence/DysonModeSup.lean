/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.DysonModeMeasurable

/-!
# The expected supremum in time of one Fourier mode

A temporal Sobolev inequality for one Fourier mode at a time. This is the step of the library's
proof of Corollary 3.17 (Dyson Sobolev bounds) that replaces the uniform-in-time moment bound
(3.45), which the paper derives pathwise from the fundamental theorem of calculus.

`exists_sup_mode_bound`: if `E|\widehat{F_{n+1}^η}(ε^{-1}t,k)|² ≤ B₀` and
`E|∂_t \widehat{F_{n+1}^η}(ε^{-1}t,k)|² ≤ B₁` for `t ∈ [0, δ]`, then there is an
a.e.-measurable `Ψ ≥ sup_{t ∈ [0,δ]} |\widehat{F_{n+1}^η}(ε^{-1}t,k)|²` with
`E Ψ ≤ (δ⁻¹ + λ) δ B₀ + λ⁻¹ δ B₁`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open MeasureTheory ProbabilityTheory Finset Torus LabelledTree WienerAlgebra Hyper
open scoped ENNReal

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ}

theorem ofReal_intervalIntegral_eq {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ u, 0 ≤ f u) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    ENNReal.ofReal (∫ u in (0 : ℝ)..δ, f u) = ∫⁻ u in Set.Ioc 0 δ, ENNReal.ofReal (f u) := by
  rw [intervalIntegral.integral_of_le hδ]
  exact ofReal_integral_eq_lintegral_ofReal (hf.integrableOn_Ioc (μ := volume))
    (Filter.Eventually.of_forall hf0)

theorem exists_sup_mode_bound (ε : ℝ) (hε : 0 < ε) (Q : Fin 2 → Multiplier d) {R : ℝ}
    (hR : 0 < R) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M) (n : ℕ)
    (η : Fin 2) (k : Fin d → ℤ) {δ lam B₀ B₁ : ℝ} (hδ : 0 < δ) (hlam : 0 < lam)
    (hB₀ : ∀ t ∈ Set.Icc 0 δ, Integrable (fun ω ↦ ‖modeT ε Q fIni (n + 1) η k ω t‖ ^ 2) P ∧
      ∫ ω, ‖modeT ε Q fIni (n + 1) η k ω t‖ ^ 2 ∂P ≤ B₀)
    (hB₁ : ∀ t ∈ Set.Icc 0 δ, Integrable (fun ω ↦ ‖modeD ε Q fIni n η k ω t‖ ^ 2) P ∧
      ∫ ω, ‖modeD ε Q fIni n η k ω t‖ ^ 2 ∂P ≤ B₁) :
    ∃ Ψ : Ω → ℝ≥0∞, AEMeasurable Ψ P ∧
      (∀ ω, ∀ t ∈ Set.Icc 0 δ,
        ENNReal.ofReal (‖modeT ε Q fIni (n + 1) η k ω t‖ ^ 2) ≤ Ψ ω) ∧
      ∫⁻ ω, Ψ ω ∂P ≤ ENNReal.ofReal ((δ⁻¹ + lam) * δ * B₀ + lam⁻¹ * δ * B₁) := by
  have := (hdata.hasGaussianLaw_modeFamily R).isProbabilityMeasure
  set ν : Measure ℝ := volume.restrict (Set.Ioc 0 δ) with hν
  have hmemδ : δ ∈ Set.Icc 0 δ := ⟨hδ.le, le_rfl⟩
  have hB₀0 : 0 ≤ B₀ := (integral_nonneg fun ω ↦ by positivity).trans (hB₀ δ hmemδ).2
  have hB₁0 : 0 ≤ B₁ := (integral_nonneg fun ω ↦ by positivity).trans (hB₁ δ hmemδ).2
  set f : Ω → ℝ → ℝ≥0∞ := fun ω t ↦ ENNReal.ofReal (‖modeT ε Q fIni (n + 1) η k ω t‖ ^ 2)
    with hf
  set g : Ω → ℝ → ℝ≥0∞ := fun ω t ↦ ENNReal.ofReal (‖modeD ε Q fIni n η k ω t‖ ^ 2) with hg
  have hfm : AEMeasurable (Function.uncurry f) (P.prod ν) :=
    aemeasurable_modeT_sq ε hε Q hR hM fIni hdata (n + 1) η k δ
  have hgm : AEMeasurable (Function.uncurry g) (P.prod ν) :=
    aemeasurable_modeD_sq ε hε Q hR hM fIni hdata n η k δ
  refine ⟨fun ω ↦ ENNReal.ofReal (δ⁻¹ + lam) * ∫⁻ t, f ω t ∂ν +
    ENNReal.ofReal lam⁻¹ * ∫⁻ t, g ω t ∂ν, ?_, ?_, ?_⟩
  · exact (hfm.lintegral_prod_right'.const_mul _).add (hgm.lintegral_prod_right'.const_mul _)
  · intro ω t ht
    have hder : ∀ u, HasDerivAt (modeT ε Q fIni (n + 1) η k ω) (modeD ε Q fIni n η k ω u) u :=
      fun u ↦ (hasDerivAt_comp_mul (inv_pos.mpr hε)
        (hasDerivAt_fourierHat_dysonCoeff_succ ε Q (fIni ω) n η (ε⁻¹ * u) k)).1
    have hcontD : Continuous (modeD ε Q fIni n η k ω) :=
      ((fourierHatCLM (L := L) k).continuous.comp ((continuous_dysonIntegrand ε Q (fIni ω) n η).comp
        (continuous_const.mul continuous_id))).const_smul ε⁻¹
    have hcontT : Continuous (modeT ε Q fIni (n + 1) η k ω) :=
      continuous_iff_continuousAt.mpr fun u ↦ (hder u).continuousAt
    have h := sq_norm_le_of_hasDerivAt hδ hlam hder hcontD ht
    have h1 := ofReal_intervalIntegral_eq (f := fun u ↦ ‖modeT ε Q fIni (n + 1) η k ω u‖ ^ 2)
      (by fun_prop) (fun u ↦ by positivity) hδ.le
    have h2 := ofReal_intervalIntegral_eq (f := fun u ↦ ‖modeD ε Q fIni n η k ω u‖ ^ 2)
      (by fun_prop) (fun u ↦ by positivity) hδ.le
    calc ENNReal.ofReal (‖modeT ε Q fIni (n + 1) η k ω t‖ ^ 2)
        ≤ ENNReal.ofReal ((δ⁻¹ + lam) * (∫ u in (0 : ℝ)..δ, ‖modeT ε Q fIni (n + 1) η k ω u‖ ^ 2) +
            lam⁻¹ * ∫ u in (0 : ℝ)..δ, ‖modeD ε Q fIni n η k ω u‖ ^ 2) :=
          ENNReal.ofReal_le_ofReal h
      _ = ENNReal.ofReal (δ⁻¹ + lam) * ∫⁻ t, f ω t ∂ν + ENNReal.ofReal lam⁻¹ * ∫⁻ t, g ω t ∂ν := by
          have hI1 : 0 ≤ ∫ u in (0 : ℝ)..δ, ‖modeT ε Q fIni (n + 1) η k ω u‖ ^ 2 :=
            intervalIntegral.integral_nonneg hδ.le fun u _ ↦ by positivity
          have hI2 : 0 ≤ ∫ u in (0 : ℝ)..δ, ‖modeD ε Q fIni n η k ω u‖ ^ 2 :=
            intervalIntegral.integral_nonneg hδ.le fun u _ ↦ by positivity
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), h1, h2]
  · have hswapf := lintegral_lintegral_swap hfm
    have hswapg := lintegral_lintegral_swap hgm
    have hinner : ∀ (F : Ω → ℝ → ℝ) (B : ℝ), (∀ t ∈ Set.Icc 0 δ, Integrable (fun ω ↦ F ω t) P ∧
        ∫ ω, F ω t ∂P ≤ B) → (∀ ω t, 0 ≤ F ω t) →
        ∫⁻ t, ∫⁻ ω, ENNReal.ofReal (F ω t) ∂P ∂ν ≤ ENNReal.ofReal B * ENNReal.ofReal δ := by
      intro F B hB hF0
      calc ∫⁻ t, ∫⁻ ω, ENNReal.ofReal (F ω t) ∂P ∂ν ≤ ∫⁻ _t, ENNReal.ofReal B ∂ν := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            have hBt := hB t ⟨ht.1.le, ht.2⟩
            rw [← ofReal_integral_eq_lintegral_ofReal hBt.1
              (Filter.Eventually.of_forall fun ω ↦ hF0 ω t)]
            exact ENNReal.ofReal_le_ofReal hBt.2
        _ = ENNReal.ofReal B * ENNReal.ofReal δ := by
            rw [lintegral_const, hν, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
    have hA := hinner (fun ω t ↦ ‖modeT ε Q fIni (n + 1) η k ω t‖ ^ 2) B₀ hB₀
      (fun ω t ↦ by positivity)
    have hB := hinner (fun ω t ↦ ‖modeD ε Q fIni n η k ω t‖ ^ 2) B₁ hB₁
      (fun ω t ↦ by positivity)
    have hfm' : AEMeasurable (fun ω ↦ ∫⁻ t, f ω t ∂ν) P := hfm.lintegral_prod_right'
    beta_reduce
    rw [lintegral_add_left' (hfm'.const_mul _),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hswapf, hswapg]
    calc ENNReal.ofReal (δ⁻¹ + lam) * ∫⁻ t, ∫⁻ ω, f ω t ∂P ∂ν +
          ENNReal.ofReal lam⁻¹ * ∫⁻ t, ∫⁻ ω, g ω t ∂P ∂ν
        ≤ ENNReal.ofReal (δ⁻¹ + lam) * (ENNReal.ofReal B₀ * ENNReal.ofReal δ) +
          ENNReal.ofReal lam⁻¹ * (ENNReal.ofReal B₁ * ENNReal.ofReal δ) := by
          gcongr
      _ = ENNReal.ofReal ((δ⁻¹ + lam) * δ * B₀ + lam⁻¹ * δ * B₁) := by
          have hd0 : 0 ≤ δ⁻¹ + lam := by positivity
          have hl0 : 0 ≤ lam⁻¹ := by positivity
          rw [ENNReal.ofReal_add (p := (δ⁻¹ + lam) * δ * B₀) (q := lam⁻¹ * δ * B₁)
              (by positivity) (by positivity),
            ENNReal.ofReal_mul (p := (δ⁻¹ + lam) * δ) (q := B₀) (mul_nonneg hd0 hδ.le),
            ENNReal.ofReal_mul (p := δ⁻¹ + lam) (q := δ) hd0,
            ENNReal.ofReal_mul (p := lam⁻¹ * δ) (q := B₁) (mul_nonneg hl0 hδ.le),
            ENNReal.ofReal_mul (p := lam⁻¹) (q := δ) hl0,
            ENNReal.ofReal_add (by positivity) hlam.le]
          ring

end WaveTurbulence
