/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.SobolevW11
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Proof of `memW1InfW11_iff`

* (⇐) the classical partials `x ↦ fderiv ℝ u x (Pi.single j 1)` are weak partial derivatives of a
  Lipschitz `u` (Rademacher + Mathlib's Lipschitz integration by parts, applied to `re`/`im`).
* (⇒) boundedness from continuity + `L^∞`; Lipschitz by mollification `φ.normed ⋆ u` (derivative
  in direction `e_j` is `φ.normed ⋆ g_j`, bounded by `‖g_j‖_∞`), then pointwise limit; integrable
  `fderiv` since its partials agree a.e. with `g_j` (uniqueness of weak derivatives).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Convolution
open MeasureTheory Filter Topology Set

set_option autoImplicit false

namespace WaveTurbulence

/-- Integration by parts for a Lipschitz complex function against a `C¹` compactly supported real
function. -/
theorem w11Aux_integral_fderiv_smul_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {u : E → ℂ} {K : ℝ≥0} (hu : LipschitzWith K u) {φ : E → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (v : E) :
    ∫ x, fderiv ℝ φ x v • u x ∂μ = -∫ x, φ x • fderiv ℝ u x v ∂μ := by
  obtain ⟨Cφ, hφL⟩ := hφ.lipschitzWith_of_hasCompactSupport hφc one_ne_zero
  have key : ∀ ℓ : ℂ →L[ℝ] ℝ,
      ∫ x, fderiv ℝ φ x v * ℓ (u x) ∂μ = -∫ x, φ x * ℓ (fderiv ℝ u x v) ∂μ := by
    intro ℓ
    have h1 :=
      LipschitzWith.integral_lineDeriv_mul_eq (μ := μ) (ℓ.lipschitzWith.comp hu) hφL hφc v
    have h2 : ∀ x, lineDeriv ℝ φ x (-v) = -fderiv ℝ φ x v := fun x ↦ by
      rw [(hφ.differentiable one_ne_zero x).lineDeriv_eq_fderiv, map_neg]
    have h3 : ∀ᵐ x ∂μ, lineDeriv ℝ (ℓ ∘ u) x v * φ x = φ x * ℓ (fderiv ℝ u x v) := by
      filter_upwards [hu.ae_differentiableAt] with x hx
      rw [((ℓ.hasFDerivAt.comp x hx.hasFDerivAt).hasLineDerivAt v).lineDeriv, mul_comm]
      rfl
    rw [integral_congr_ae h3] at h1
    simp_rw [h2, Function.comp_apply, neg_mul, integral_neg] at h1
    rw [h1, neg_neg]
  have hint1 : Integrable (fun x ↦ fderiv ℝ φ x v • u x) μ := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).smul hu.continuous
    · exact (hφc.fderiv_apply (𝕜 := ℝ) v).smul_right
  have hint2 : Integrable (fun x ↦ φ x • fderiv ℝ u x v) μ := by
    apply Integrable.smul_of_top_left (hφ.continuous.integrable_of_hasCompactSupport hφc)
    refine memLp_top_of_bound (measurable_fderiv_apply_const ℝ u v).aestronglyMeasurable
      (K * ‖v‖) (.of_forall fun x ↦ ?_)
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hu) (norm_nonneg _))
  have hℓ : ∀ ℓ : ℂ →L[ℝ] ℝ,
      ℓ (∫ x, fderiv ℝ φ x v • u x ∂μ) = ℓ (-∫ x, φ x • fderiv ℝ u x v ∂μ) := by
    intro ℓ
    rw [map_neg, ← ℓ.integral_comp_comm hint1, ← ℓ.integral_comp_comm hint2]
    simp_rw [map_smul, smul_eq_mul]
    exact key ℓ
  exact Complex.ext (hℓ Complex.reCLM) (hℓ Complex.imCLM)

variable {d : ℕ}

/-- A Lipschitz function has the classical partial derivatives as weak partial derivatives. -/
theorem w11Aux_isWeakPartialDeriv_of_lipschitz {u : (Fin d → ℝ) → ℂ} {K : ℝ≥0}
    (hu : LipschitzWith K u) (j : Fin d) :
    IsWeakPartialDeriv u (fun x ↦ fderiv ℝ u x (Pi.single j 1)) j := by
  intro φ hφ hφc
  exact w11Aux_integral_fderiv_smul_eq hu (hφ.of_le (by exact_mod_cast le_top)) hφc _

theorem w11Aux_memLp_top_fderiv_apply {u : (Fin d → ℝ) → ℂ} {K : ℝ≥0} (hu : LipschitzWith K u)
    (v : Fin d → ℝ) : MemLp (fun x ↦ fderiv ℝ u x v) ⊤ volume :=
  memLp_top_of_bound (measurable_fderiv_apply_const ℝ u v).aestronglyMeasurable
    (K * ‖v‖) (.of_forall fun _ ↦ (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hu) (norm_nonneg _)))

theorem w11Aux_mpr {u : (Fin d → ℝ) → ℂ}
    (h : (∃ C, ∀ x, ‖u x‖ ≤ C) ∧ (∃ K, LipschitzWith K u) ∧ Integrable u volume ∧
      Integrable (fun x ↦ fderiv ℝ u x) volume) : MemW1InfW11 u := by
  obtain ⟨⟨C, hC⟩, ⟨K, hK⟩, hu1, hdu⟩ := h
  exact ⟨fun j x ↦ fderiv ℝ u x (Pi.single j 1),
    { continuous := hK.continuous
      memLp_top := memLp_top_of_bound hK.continuous.aestronglyMeasurable C (.of_forall hC)
      memLp_one := memLp_one_iff_integrable.2 hu1
      grad_memLp_top := fun j ↦ w11Aux_memLp_top_fderiv_apply hK _
      grad_memLp_one := fun j ↦ memLp_one_iff_integrable.2 (hdu.apply_continuousLinearMap _)
      isWeakPartialDeriv := fun j ↦ w11Aux_isWeakPartialDeriv_of_lipschitz hK j }⟩

/-- The essential-sup bound, pointwise a.e. -/
theorem w11Aux_ae_norm_le {f : (Fin d → ℝ) → ℂ} (h : MemLp f ⊤ volume) :
    ∀ᵐ y ∂volume, ‖f y‖ ≤ (eLpNorm f ⊤ volume).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (μ := volume) (f := f)] with y hy
  rw [← eLpNorm_exponent_top h.aestronglyMeasurable] at hy
  rw [← toReal_enorm]
  exact ENNReal.toReal_mono h.eLpNorm_ne_top hy

/-- A continuous `L^∞` function is bounded everywhere. -/
theorem w11Aux_bounded {u : (Fin d → ℝ) → ℂ} (hc : Continuous u) (h : MemLp u ⊤ volume) :
    ∃ C, ∀ x, ‖u x‖ ≤ C := by
  refine ⟨(eLpNorm u ⊤ volume).toReal, fun x ↦ ?_⟩
  by_contra hx
  push Not at hx
  have hS : IsOpen {y | (eLpNorm u ⊤ volume).toReal < ‖u y‖} := isOpen_lt continuous_const hc.norm
  have h0 : volume {y | (eLpNorm u ⊤ volume).toReal < ‖u y‖} = 0 := by
    have := w11Aux_ae_norm_le h
    rw [ae_iff] at this
    simpa using this
  rw [hS.measure_eq_zero_iff volume] at h0
  have hxS : x ∈ {y | (eLpNorm u ⊤ volume).toReal < ‖u y‖} := hx
  rw [h0] at hxS
  exact hxS

/-- Operator norm bound from bounds on the coordinate directions (sup norm on `ℝ^d`). -/
theorem w11Aux_norm_clm_le {A : (Fin d → ℝ) →L[ℝ] ℂ} {B : Fin d → ℝ}
    (h : ∀ j, ‖A (Pi.single j 1)‖ ≤ B j) : ‖A‖ ≤ ∑ j, B j := by
  have hB : 0 ≤ ∑ j, B j := Finset.sum_nonneg fun j _ ↦ (norm_nonneg _).trans (h j)
  refine A.opNorm_le_bound hB fun w ↦ ?_
  have hw : ∑ j, w j • (Pi.single j (1 : ℝ) : Fin d → ℝ) = w := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  calc ‖A w‖ = ‖A (∑ j, w j • (Pi.single j (1 : ℝ) : Fin d → ℝ))‖ := by rw [hw]
    _ = ‖∑ j, w j • A (Pi.single j 1)‖ := by simp_rw [map_sum, map_smul]
    _ ≤ ∑ j, ‖w j • A (Pi.single j 1)‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖w‖ * B j := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [norm_smul]
      exact mul_le_mul (norm_le_pi_norm w j) (h j) (norm_nonneg _) (norm_nonneg _)
    _ = (∑ j, B j) * ‖w‖ := by rw [← Finset.mul_sum, mul_comm]

/-- The weak derivative identity tested against a translated reflected test function. -/
theorem w11Aux_integral_fderiv_reflect {u g : (Fin d → ℝ) → ℂ} {j : Fin d}
    (hg : IsWeakPartialDeriv u g j) {ψ : (Fin d → ℝ) → ℝ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψc : HasCompactSupport ψ) (x : Fin d → ℝ) :
    ∫ y, fderiv ℝ ψ (x - y) (Pi.single j 1) • u y = ∫ y, ψ (x - y) • g y := by
  have hχd : ∀ y, fderiv ℝ (fun y ↦ ψ (x - y)) y (Pi.single j 1) =
      -fderiv ℝ ψ (x - y) (Pi.single j 1) := by
    intro y
    have := ((hψ.differentiable (by simp)) (x - y)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).const_sub x)
    rw [HasFDerivAt.fderiv (f := fun y ↦ ψ (x - y)) this]
    simp
  have hχs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y ↦ ψ (x - y)) :=
    hψ.comp (contDiff_const.sub contDiff_id)
  have hχc : HasCompactSupport (fun y ↦ ψ (x - y)) := hψc.comp_homeomorph (Homeomorph.subLeft x)
  have := hg _ hχs hχc
  simp_rw [hχd, neg_smul, integral_neg] at this
  exact neg_injective this

theorem w11Aux_norm_integral_bump_smul_le {f : (Fin d → ℝ) → ℂ} {B : ℝ}
    (hf : ∀ᵐ y ∂volume, ‖f y‖ ≤ B) (φ : ContDiffBump (0 : Fin d → ℝ)) (x : Fin d → ℝ) :
    ‖∫ y, φ.normed volume (x - y) • f y‖ ≤ B := by
  have hint : Integrable (fun y ↦ φ.normed volume (x - y)) volume :=
    φ.integrable_normed.comp_sub_left x
  calc ‖∫ y, φ.normed volume (x - y) • f y‖ ≤ ∫ y, φ.normed volume (x - y) * B :=
        norm_integral_le_of_norm_le (hint.mul_const B) (hf.mono fun y hy ↦ by
          rw [norm_smul, Real.norm_of_nonneg (φ.nonneg_normed _)]
          exact mul_le_mul_of_nonneg_left hy (φ.nonneg_normed _))
    _ = B := by
      rw [integral_mul_const, integral_sub_left_eq_self (fun y ↦ φ.normed volume y) volume x,
        φ.integral_normed, one_mul]

/-- Derivative of the mollification. -/
theorem w11Aux_mollify_hasFDerivAt {u : (Fin d → ℝ) → ℂ} (hu : Continuous u)
    (φ : ContDiffBump (0 : Fin d → ℝ)) (x : Fin d → ℝ) :
    ∃ A : (Fin d → ℝ) →L[ℝ] ℂ,
      HasFDerivAt (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) A x ∧
      ∀ w, A w = ∫ y, fderiv ℝ (φ.normed volume) (x - y) w • u y := by
  rw [← convolution_flip]
  refine ⟨_, φ.hasCompactSupport_normed.hasFDerivAt_convolution_right _ hu.locallyIntegrable
    φ.contDiff_normed x, fun w ↦ ?_⟩
  rw [convolution_precompR_apply _ hu.locallyIntegrable (φ.hasCompactSupport_normed.fderiv ℝ)
    (φ.contDiff_normed.continuous_fderiv one_ne_zero)]
  simp [convolution_def]

/-- The mollification of a continuous function whose weak partial derivatives are bounded a.e.
by `B j` is `∑ j, B j`-Lipschitz. -/
theorem w11Aux_lipschitz_mollify {u : (Fin d → ℝ) → ℂ} {g : Fin d → (Fin d → ℝ) → ℂ}
    (hu : Continuous u) (hg : ∀ j, IsWeakPartialDeriv u (g j) j) {B : Fin d → ℝ≥0}
    (hB : ∀ j, ∀ᵐ y ∂volume, ‖g j y‖ ≤ B j) (φ : ContDiffBump (0 : Fin d → ℝ)) :
    LipschitzWith (∑ j, B j) (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) := by
  choose A hA hAw using fun x ↦ w11Aux_mollify_hasFDerivAt hu φ x
  refine lipschitzWith_of_nnnorm_fderiv_le (fun x ↦ (hA x).differentiableAt) fun x ↦ ?_
  rw [(hA x).fderiv, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_sum]
  refine w11Aux_norm_clm_le fun j ↦ ?_
  rw [hAw, w11Aux_integral_fderiv_reflect (hg j) φ.contDiff_normed φ.hasCompactSupport_normed]
  exact w11Aux_norm_integral_bump_smul_le (hB j) φ x

/-- A continuous function with weak gradient in `L^∞` is Lipschitz (mollification). -/
theorem w11Aux_lipschitz {u : (Fin d → ℝ) → ℂ} {g : Fin d → (Fin d → ℝ) → ℂ}
    (h : IsW1InfW11Grad u g) : ∃ K, LipschitzWith K u := by
  have hB : ∀ j, ∀ᵐ y ∂volume, ‖g j y‖ ≤ ((eLpNorm (g j) ⊤ volume).toNNReal : ℝ) := fun j ↦ by
    simpa only [ENNReal.coe_toNNReal_eq_toReal] using w11Aux_ae_norm_le (h.grad_memLp_top j)
  refine ⟨∑ j, (eLpNorm (g j) ⊤ volume).toNNReal, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  let φn : ℕ → ContDiffBump (0 : Fin d → ℝ) := fun n ↦
    ⟨1 / ((n : ℝ) + 2), 1 / ((n : ℝ) + 1), by positivity,
      one_div_lt_one_div_of_lt (by positivity) (by linarith)⟩
  have hr : Tendsto (fun n ↦ (φn n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hx := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) hr h.continuous x
  have hy := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) hr h.continuous y
  exact le_of_tendsto' (hx.dist hy) fun n ↦
    (w11Aux_lipschitz_mollify h.continuous h.isWeakPartialDeriv
      (B := fun j ↦ (eLpNorm (g j) ⊤ volume).toNNReal) hB (φn n)).dist_le_mul x y

/-- The a.e. derivative of `u` is integrable: its partials agree a.e. with the weak ones. -/
theorem w11Aux_integrable_fderiv {u : (Fin d → ℝ) → ℂ} {g : Fin d → (Fin d → ℝ) → ℂ}
    (h : IsW1InfW11Grad u g) {K : ℝ≥0} (hK : LipschitzWith K u) :
    Integrable (fun x ↦ fderiv ℝ u x) volume := by
  have hj : ∀ j, Integrable (fun x ↦ fderiv ℝ u x (Pi.single j 1)) volume := by
    intro j
    have hgj := memLp_one_iff_integrable.1 (h.grad_memLp_one j)
    have hae := IsWeakPartialDeriv.ae_eq
      ((w11Aux_memLp_top_fderiv_apply hK _).locallyIntegrable le_top) hgj.locallyIntegrable
      (w11Aux_isWeakPartialDeriv_of_lipschitz hK j) (h.isWeakPartialDeriv j)
    exact hgj.congr hae.symm
  have hsum : Integrable (fun x ↦ ∑ j, ‖fderiv ℝ u x (Pi.single j 1)‖) volume :=
    integrable_finsetSum _ fun j _ ↦ (hj j).norm
  refine hsum.mono' (measurable_fderiv ℝ u).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  simpa using w11Aux_norm_clm_le (A := fderiv ℝ u x)
    (B := fun j ↦ ‖fderiv ℝ u x (Pi.single j 1)‖) fun j ↦ le_rfl

/-- **Characterization of `B`** (by Rademacher's theorem and integration by parts, and by
mollification). `B` is the space of bounded Lipschitz integrable functions with integrable a.e.
gradient. -/
theorem memW1InfW11_iff (u : (Fin d → ℝ) → ℂ) :
    MemW1InfW11 u ↔ (∃ C, ∀ x, ‖u x‖ ≤ C) ∧ (∃ K, LipschitzWith K u) ∧ Integrable u volume ∧
      Integrable (fun x ↦ fderiv ℝ u x) volume := by
  refine ⟨fun ⟨g, h⟩ ↦ ?_, w11Aux_mpr⟩
  obtain ⟨K, hK⟩ := w11Aux_lipschitz h
  exact ⟨w11Aux_bounded h.continuous h.memLp_top, ⟨K, hK⟩,
    memLp_one_iff_integrable.1 h.memLp_one, w11Aux_integrable_fderiv h hK⟩

end WaveTurbulence
