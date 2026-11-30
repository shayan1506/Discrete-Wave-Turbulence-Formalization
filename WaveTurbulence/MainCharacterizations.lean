/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.MacroSystem
public import WaveTurbulence.QNLSSystem
public import WaveTurbulence.FlowerXSolution

/-!
# Characterizations of the solutions of (qNLS) and (MS)

* `isQNLSSolution_iff_modewise`: the mild (interaction-picture) solutions of (qNLS) are the
  `C([0,T],H^s)²` paths with `f(0) = f_ini` whose Fourier modes solve (qNLS) classically;
* `isMSSolutionLib_iff_integral`: the pointwise differential form of the library's (MS) is
  equivalent to the integral form `ρ(t) = M + ∫_0^t 𝓑(ρ,ρ,ρ) ds` (the form (4.2) of Section 4).

Helpers carry the prefix `charAux_`:
* `charAux_ftc_iff`: FTC on `[0,T]` (integral form ↔ initial value + one-sided derivative);
* (MS) continuity of the fields `t ↦ msDiagField …`, `t ↦ msCrossField …` on `[0,δ]`, from the
  sum-norm continuity of the paths (`‖·‖_1` controls the `ξ₁,ξ₂`-integrals, `‖·‖_∞` the point
  values of the continuous representatives): `charAux_continuousOn_msDiagField`,
  `charAux_continuousOn_msCrossField`;
* (qNLS) the phase identity `charAux_fourierHat_signedOperatorHs_interaction`
  (`\widehat{C^{η,+}(τ, F)}(k) = -iε e^{iτ|k|²} \widehat{Q^η(f)}(k)`), continuity of the mild
  integrand, and the product rule with the phase `e^{iτ|k|²}`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal ComplexConjugate
open MeasureTheory Filter Topology Set

set_option autoImplicit false

namespace WaveTurbulence

open Torus

/-! ## FTC on `[0,T]` -/

/-- The integral form `G(t) = c + ∫_0^t D` on `[0,T]` is equivalent to `G(0) = c` together with
the one-sided derivative `D(t)` within `[0,T]`, for `D` continuous on `[0,T]`. -/
theorem charAux_ftc_iff {T : ℝ} (hT : 0 ≤ T) {G D : ℝ → ℂ} {c : ℂ}
    (hD : ContinuousOn D (Icc 0 T)) :
    (∀ t ∈ Icc 0 T, G t = c + ∫ τ in (0 : ℝ)..t, D τ) ↔
      G 0 = c ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt G (D t) (Icc 0 T) t := by
  have hint : ∀ t ∈ Icc 0 T, IntervalIntegrable D volume 0 t := fun t ht ↦
    (hD.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
  constructor
  · intro h
    refine ⟨by simpa using h 0 ⟨le_rfl, hT⟩, fun t ht ↦ ?_⟩
    have : Fact (t ∈ Icc (0 : ℝ) T) := ⟨ht⟩
    have h1 : HasDerivWithinAt (fun u ↦ ∫ τ in (0 : ℝ)..u, D τ) (D t) (Icc 0 T) t :=
      intervalIntegral.integral_hasDerivWithinAt_right (hint t ht)
        (hD.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hD t ht)
    exact (h1.const_add c).congr_of_mem h ht
  · rintro ⟨h0, hd⟩ t ht
    have hderiv : ∀ x ∈ Ioo 0 t, HasDerivWithinAt G (D x) (Ioi x) x := fun x hx ↦
      ((hd x ⟨hx.1.le, hx.2.le.trans ht.2⟩).hasDerivAt
        (Icc_mem_nhds hx.1 (hx.2.trans_le ht.2))).hasDerivWithinAt
    have hcont : ContinuousOn G (Icc 0 t) := fun x hx ↦
      ((hd x ⟨hx.1, hx.2.trans ht.2⟩).continuousWithinAt).mono (Icc_subset_Icc_right ht.2)
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hcont hderiv (hint t ht),
      h0]
    ring

/-! ## Continuity of the (MS) fields along `C([0,δ], B)` paths -/

section CharAuxMS

variable {d : ℕ}

/-- For a continuous `f`, `|f(x)| ≤ ‖f‖_∞` at every point (Lebesgue measure is positive on
nonempty open sets). -/
theorem charAux_enorm_le_eLpNorm_top {f : (Fin d → ℝ) → ℂ} (hf : Continuous f)
    (x : Fin d → ℝ) : ‖f x‖ₑ ≤ eLpNorm f ⊤ volume := by
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
  by_contra hlt
  push Not at hlt
  have hU : IsOpen {y | eLpNormEssSup f volume < ‖f y‖ₑ} :=
    isOpen_lt continuous_const hf.enorm
  have hne : volume {y | eLpNormEssSup f volume < ‖f y‖ₑ} ≠ 0 :=
    hU.measure_ne_zero volume ⟨x, hlt⟩
  apply hne
  have h := ae_le_eLpNormEssSup (f := f) (μ := volume)
  rw [ae_iff] at h
  simpa only [not_le] using h

/-- An `L¹`-continuous path (at `t₀`, within `S`) with continuous point evaluations. -/
structure charAux_L1Path (S : Set ℝ) (t₀ : ℝ) (w : ℝ → (Fin d → ℝ) → ℂ) : Prop where
  integrable : ∀ t ∈ S, Integrable (w t) volume
  tendsto : Tendsto (fun t ↦ eLpNorm (w t - w t₀) 1 volume) (𝓝[S] t₀) (𝓝 0)
  cont : ∀ ξ, ContinuousWithinAt (fun t ↦ w t ξ) S t₀

/-- A continuous path in `B = W^{1,∞} ∩ W^{1,1}` is `L¹`-continuous with continuous point
evaluations (the sum norm controls `‖·‖_1` and `‖·‖_∞`). -/
theorem charAux_l1Path_of_path {δ : ℝ} {ρ : ℝ → (Fin d → ℝ) → ℂ}
    (hρ : IsContinuousW1InfW11Path δ ρ) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 δ) :
    charAux_L1Path (Icc 0 δ) t₀ ρ := by
  obtain ⟨g, hg, hlim⟩ := hρ
  have hl := hlim t₀ ht₀
  refine ⟨fun t ht ↦ memLp_one_iff_integrable.1 (hg t ht).memLp_one, ?_, fun ξ ↦ ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun _ ↦ zero_le) fun t ↦ ?_
    unfold w1InfW11Norm
    exact le_add_self.trans le_self_add
  · rw [ContinuousWithinAt, tendsto_iff_edist_tendsto_0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [edist_eq_enorm_sub]
    calc ‖ρ t ξ - ρ t₀ ξ‖ₑ = ‖(ρ t - ρ t₀) ξ‖ₑ := rfl
      _ ≤ eLpNorm (ρ t - ρ t₀) ⊤ volume :=
        charAux_enorm_le_eLpNorm_top ((hg t ht).continuous.sub (hg t₀ ht₀).continuous) ξ
      _ ≤ w1InfW11Norm (ρ t - ρ t₀) (g t - g t₀) := by
        unfold w1InfW11Norm
        exact le_self_add.trans le_self_add

theorem charAux_L1Path.conj_comp {S : Set ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ S)
    {w : ℝ → (Fin d → ℝ) → ℂ} (hw : charAux_L1Path S t₀ w) :
    charAux_L1Path S t₀ (fun t x ↦ conj (w t x)) := by
  have hi : ∀ t ∈ S, Integrable (fun x ↦ conj (w t x)) volume := fun t ht ↦
    (hw.integrable t ht).mono
      (Complex.continuous_conj.comp_aestronglyMeasurable (hw.integrable t ht).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by simp)
  refine ⟨hi, ?_, fun ξ ↦ ?_⟩
  · refine hw.tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine eLpNorm_congr_enorm_ae
      ((hw.integrable t ht).sub (hw.integrable t₀ ht₀)).aestronglyMeasurable
      ((hi t ht).sub (hi t₀ ht₀)).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.sub_apply]
    rw [← map_sub, RCLike.enorm_conj]
  · exact Complex.continuous_conj.continuousAt.comp_continuousWithinAt (hw.cont ξ)

theorem charAux_L1Path.neg_comp {S : Set ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ S)
    {w : ℝ → (Fin d → ℝ) → ℂ} (hw : charAux_L1Path S t₀ w) :
    charAux_L1Path S t₀ (fun t x ↦ w t (-x)) := by
  refine ⟨fun t ht ↦ (hw.integrable t ht).comp_neg, ?_, fun ξ ↦ hw.cont (-ξ)⟩
  refine hw.tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (eLpNorm_comp_measurePreserving
    ((hw.integrable t ht).sub (hw.integrable t₀ ht₀)).aestronglyMeasurable
    (Measure.measurePreserving_neg volume)).symm

theorem charAux_L1Path.cross {S : Set ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ S)
    {w : ℝ → (Fin d → ℝ) → ℂ} (hw : charAux_L1Path S t₀ w) (η : Fin 2) :
    charAux_L1Path S t₀ (fun t ↦ crossOrient η (w t)) := by
  by_cases h : η = 0
  · simpa [crossOrient, h] using hw
  · simpa [crossOrient, h] using hw.conj_comp ht₀

/-- Integrability of `K(p) u(p₁) v(p₂)` on `ℝ^d × ℝ^d` for bounded continuous `K`. -/
theorem charAux_integrable_bilin {K : (Fin d → ℝ) × (Fin d → ℝ) → ℂ} (hK : Continuous K)
    {C : ℝ} (hKC : ∀ p, ‖K p‖ ≤ C) {u v : (Fin d → ℝ) → ℂ}
    (hu : Integrable u volume) (hv : Integrable v volume) :
    Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ K p * u p.1 * v p.2) volume := by
  have h : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ K p * (u p.1 * v p.2))
      (volume.prod volume) :=
    Integrable.bdd_mul (hu.mul_prod hv) hK.aestronglyMeasurable (Eventually.of_forall hKC)
  exact h.congr (Eventually.of_forall fun p ↦ (mul_assoc _ _ _).symm)

/-- **Core continuity estimate**: `t ↦ ∫∫ K(p) u_t(p₁) v_t(p₂) dp` is continuous within `S` at
`t₀` for bounded continuous `K` and `L¹`-continuous `u, v`. -/
theorem charAux_continuousWithinAt_bilin {S : Set ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ S)
    {K : (Fin d → ℝ) × (Fin d → ℝ) → ℂ} (hK : Continuous K) {C : ℝ} (hKC : ∀ p, ‖K p‖ ≤ C)
    {u v : ℝ → (Fin d → ℝ) → ℂ} (hu : charAux_L1Path S t₀ u) (hv : charAux_L1Path S t₀ v) :
    ContinuousWithinAt
      (fun t ↦ ∫ p : (Fin d → ℝ) × (Fin d → ℝ), K p * u t p.1 * v t p.2) S t₀ := by
  have hint : ∀ t ∈ S, Integrable
      (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ K p * u t p.1 * v t p.2) volume :=
    fun t ht ↦ charAux_integrable_bilin hK hKC (hu.integrable t ht) (hv.integrable t ht)
  refine tendsto_integral_of_L1 _ (hint t₀ ht₀).aestronglyMeasurable
    (eventually_nhdsWithin_of_forall hint) ?_
  set Eu : ℝ → ℝ≥0∞ := fun t ↦ eLpNorm (u t - u t₀) 1 volume with hEu
  set Ev : ℝ → ℝ≥0∞ := fun t ↦ eLpNorm (v t - v t₀) 1 volume with hEv
  set U : ℝ≥0∞ := eLpNorm (u t₀) 1 volume with hU
  set V : ℝ≥0∞ := eLpNorm (v t₀) 1 volume with hV
  have hUt : U ≠ ∞ := (memLp_one_iff_integrable.2 (hu.integrable t₀ ht₀)).eLpNorm_lt_top.ne
  have hVt : V ≠ ∞ := (memLp_one_iff_integrable.2 (hv.integrable t₀ ht₀)).eLpNorm_lt_top.ne
  have key : ∀ t ∈ S, ∫⁻ p : (Fin d → ℝ) × (Fin d → ℝ),
      ‖K p * u t p.1 * v t p.2 - K p * u t₀ p.1 * v t₀ p.2‖ₑ ≤
        ENNReal.ofReal C * (Eu t * Ev t + Eu t * V + U * Ev t) := by
    intro t ht
    have hmu := ((hu.integrable t ht).sub (hu.integrable t₀ ht₀)).aestronglyMeasurable
    have hmv := ((hv.integrable t ht).sub (hv.integrable t₀ ht₀)).aestronglyMeasurable
    have hmu0 := (hu.integrable t₀ ht₀).aestronglyMeasurable
    have hmv0 := (hv.integrable t₀ ht₀).aestronglyMeasurable
    have hpt : ∀ p : (Fin d → ℝ) × (Fin d → ℝ),
        ‖K p * u t p.1 * v t p.2 - K p * u t₀ p.1 * v t₀ p.2‖ₑ ≤
          ENNReal.ofReal C * (‖(u t - u t₀) p.1‖ₑ * ‖(v t - v t₀) p.2‖ₑ +
            ‖(u t - u t₀) p.1‖ₑ * ‖v t₀ p.2‖ₑ + ‖u t₀ p.1‖ₑ * ‖(v t - v t₀) p.2‖ₑ) := by
      intro p
      have hk : ‖K p‖ₑ ≤ ENNReal.ofReal C := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hKC p)
      simp only [Pi.sub_apply]
      calc ‖K p * u t p.1 * v t p.2 - K p * u t₀ p.1 * v t₀ p.2‖ₑ
          = ‖K p‖ₑ * ‖(u t p.1 - u t₀ p.1) * (v t p.2 - v t₀ p.2) +
              (u t p.1 - u t₀ p.1) * v t₀ p.2 + u t₀ p.1 * (v t p.2 - v t₀ p.2)‖ₑ := by
            rw [← enorm_mul]
            congr 1
            ring
        _ ≤ ENNReal.ofReal C * (‖u t p.1 - u t₀ p.1‖ₑ * ‖v t p.2 - v t₀ p.2‖ₑ +
              ‖u t p.1 - u t₀ p.1‖ₑ * ‖v t₀ p.2‖ₑ + ‖u t₀ p.1‖ₑ * ‖v t p.2 - v t₀ p.2‖ₑ) := by
            gcongr
            refine (enorm_add_le _ _).trans ?_
            refine (add_le_add_left (enorm_add_le _ _) _).trans ?_
            rw [enorm_mul, enorm_mul, enorm_mul]
    refine (lintegral_mono hpt).trans (le_of_eq ?_)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Measure.volume_eq_prod]
    have a1 : AEMeasurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
        ‖(u t - u t₀) p.1‖ₑ * ‖(v t - v t₀) p.2‖ₑ) (volume.prod volume) :=
      hmu.enorm.comp_fst.mul hmv.enorm.comp_snd
    have a2 : AEMeasurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
        ‖(u t - u t₀) p.1‖ₑ * ‖v t₀ p.2‖ₑ) (volume.prod volume) :=
      hmu.enorm.comp_fst.mul hmv0.enorm.comp_snd
    have a12 : AEMeasurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
        ‖(u t - u t₀) p.1‖ₑ * ‖(v t - v t₀) p.2‖ₑ + ‖(u t - u t₀) p.1‖ₑ * ‖v t₀ p.2‖ₑ)
        (volume.prod volume) := a1.add a2
    rw [lintegral_add_left' a12, lintegral_add_left' a1,
      lintegral_prod_mul hmu.enorm hmv.enorm, lintegral_prod_mul hmu.enorm hmv0.enorm,
      lintegral_prod_mul hmu0.enorm hmv.enorm, ← eLpNorm_one_eq_lintegral_enorm hmu,
      ← eLpNorm_one_eq_lintegral_enorm hmv, ← eLpNorm_one_eq_lintegral_enorm hmu0,
      ← eLpNorm_one_eq_lintegral_enorm hmv0]
  have hlim : Tendsto (fun t ↦ ENNReal.ofReal C * (Eu t * Ev t + Eu t * V + U * Ev t))
      (𝓝[S] t₀) (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ Eu t * Ev t) (𝓝[S] t₀) (𝓝 (0 * 0)) :=
      ENNReal.Tendsto.mul hu.tendsto (Or.inr ENNReal.zero_ne_top) hv.tendsto
        (Or.inr ENNReal.zero_ne_top)
    have h2 : Tendsto (fun t ↦ Eu t * V) (𝓝[S] t₀) (𝓝 (0 * V)) :=
      ENNReal.Tendsto.mul_const hu.tendsto (Or.inr hVt)
    have h3 : Tendsto (fun t ↦ U * Ev t) (𝓝[S] t₀) (𝓝 (U * 0)) :=
      ENNReal.Tendsto.const_mul hv.tendsto (Or.inr hUt)
    have h4 := ENNReal.Tendsto.const_mul ((h1.add h2).add h3)
      (Or.inr (ENNReal.ofReal_ne_top (r := C)))
    simpa using h4
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ zero_le) (eventually_nhdsWithin_of_forall key)

/-- `∫ c K u v = c ∫ K u v`. -/
theorem charAux_integral_const_mul_bilin (c : ℂ) (K : (Fin d → ℝ) × (Fin d → ℝ) → ℂ)
    (u v : (Fin d → ℝ) → ℂ) :
    ∫ p : (Fin d → ℝ) × (Fin d → ℝ), c * K p * u p.1 * v p.2 =
      c * ∫ p : (Fin d → ℝ) × (Fin d → ℝ), K p * u p.1 * v p.2 := by
  rw [← integral_const_mul]
  congr 1
  funext p
  ring

/-- The `Im`-integrals of (MS): `t ↦ ∫∫ Im(K u_t v_t)` is continuous within `S` at `t₀`. -/
theorem charAux_continuousWithinAt_im {S : Set ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ S)
    {K : (Fin d → ℝ) × (Fin d → ℝ) → ℂ} (hK : Continuous K) {C : ℝ} (hKC : ∀ p, ‖K p‖ ≤ C)
    {u v : ℝ → (Fin d → ℝ) → ℂ} (hu : charAux_L1Path S t₀ u) (hv : charAux_L1Path S t₀ v) :
    ContinuousWithinAt (fun t ↦ ((∫ p : (Fin d → ℝ) × (Fin d → ℝ),
      (K p * u t p.1 * v t p.2).im : ℝ) : ℂ)) S t₀ := by
  have h := charAux_continuousWithinAt_bilin ht₀ hK hKC hu hv
  have h2 : ContinuousWithinAt (fun t ↦ (((∫ p : (Fin d → ℝ) × (Fin d → ℝ),
      K p * u t p.1 * v t p.2).im : ℝ) : ℂ)) S t₀ :=
    (Complex.continuous_ofReal.comp Complex.continuous_im).continuousAt.comp_continuousWithinAt h
  have heq : ∀ t ∈ S, ∫ p : (Fin d → ℝ) × (Fin d → ℝ), (K p * u t p.1 * v t p.2).im =
      (∫ p : (Fin d → ℝ) × (Fin d → ℝ), K p * u t p.1 * v t p.2).im := fun t ht ↦ by
    have := Complex.imCLM.integral_comp_comm
      (charAux_integrable_bilin hK hKC (hu.integrable t ht) (hv.integrable t ht))
    simpa only [Complex.imCLM_apply] using this
  exact h2.congr (fun t ht ↦ by rw [heq t ht]) (by rw [heq t₀ ht₀])

/-- The `Im`-integrals of (MS) with a time-dependent scalar factor. -/
theorem charAux_continuousWithinAt_im_const {S : Set ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ S)
    {c : ℝ → ℂ} (hc : ContinuousWithinAt c S t₀)
    {K : (Fin d → ℝ) × (Fin d → ℝ) → ℂ} (hK : Continuous K) {C : ℝ} (hKC : ∀ p, ‖K p‖ ≤ C)
    {u v : ℝ → (Fin d → ℝ) → ℂ} (hu : charAux_L1Path S t₀ u) (hv : charAux_L1Path S t₀ v) :
    ContinuousWithinAt (fun t ↦ ((∫ p : (Fin d → ℝ) × (Fin d → ℝ),
      (c t * K p * u t p.1 * v t p.2).im : ℝ) : ℂ)) S t₀ := by
  have h := hc.mul (charAux_continuousWithinAt_bilin ht₀ hK hKC hu hv)
  have h2 : ContinuousWithinAt (fun t ↦ (((c t * ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
      K p * u t p.1 * v t p.2).im : ℝ) : ℂ)) S t₀ :=
    (Complex.continuous_ofReal.comp Complex.continuous_im).continuousAt.comp_continuousWithinAt h
  have heq : ∀ t ∈ S, ∫ p : (Fin d → ℝ) × (Fin d → ℝ), (c t * K p * u t p.1 * v t p.2).im =
      (c t * ∫ p : (Fin d → ℝ) × (Fin d → ℝ), K p * u t p.1 * v t p.2).im := fun t ht ↦ by
    have hi : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ c t * K p * u t p.1 * v t p.2)
        volume :=
      ((charAux_integrable_bilin hK hKC (hu.integrable t ht) (hv.integrable t ht)).const_mul
        (c t)).congr (Eventually.of_forall fun p ↦ by simp only; ring)
    have := Complex.imCLM.integral_comp_comm hi
    simp only [Complex.imCLM_apply] at this
    rw [this, charAux_integral_const_mul_bilin]
  exact h2.congr (fun t ht ↦ by rw [heq t ht]) (by rw [heq t₀ ht₀])

/-- The second sum of the cross field:
`t ↦ ∫∫ (A_t K₀ a_t(p₁) - B_t K₁ b_t(p₁)) w_t(p₂)` is continuous within `S` at `t₀`. -/
theorem charAux_continuousWithinAt_sub_form {S : Set ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ S)
    {A B : ℝ → ℂ} (hA : ContinuousWithinAt A S t₀) (hB : ContinuousWithinAt B S t₀)
    {K₀ K₁ : (Fin d → ℝ) × (Fin d → ℝ) → ℂ} (hK₀ : Continuous K₀) (hK₁ : Continuous K₁)
    {C₀ C₁ : ℝ} (hK₀C : ∀ p, ‖K₀ p‖ ≤ C₀) (hK₁C : ∀ p, ‖K₁ p‖ ≤ C₁)
    {a b w : ℝ → (Fin d → ℝ) → ℂ} (ha : charAux_L1Path S t₀ a) (hb : charAux_L1Path S t₀ b)
    (hw : charAux_L1Path S t₀ w) :
    ContinuousWithinAt (fun t ↦ ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
      (A t * K₀ p * a t p.1 - B t * K₁ p * b t p.1) * w t p.2) S t₀ := by
  have h := (hA.mul (charAux_continuousWithinAt_bilin ht₀ hK₀ hK₀C ha hw)).sub
    (hB.mul (charAux_continuousWithinAt_bilin ht₀ hK₁ hK₁C hb hw))
  have heq : ∀ t ∈ S, ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
      (A t * K₀ p * a t p.1 - B t * K₁ p * b t p.1) * w t p.2 =
      A t * (∫ p : (Fin d → ℝ) × (Fin d → ℝ), K₀ p * a t p.1 * w t p.2) -
        B t * ∫ p : (Fin d → ℝ) × (Fin d → ℝ), K₁ p * b t p.1 * w t p.2 := fun t ht ↦ by
    have h0 := (charAux_integrable_bilin hK₀ hK₀C (ha.integrable t ht)
      (hw.integrable t ht)).const_mul (A t)
    have h1 := (charAux_integrable_bilin hK₁ hK₁C (hb.integrable t ht)
      (hw.integrable t ht)).const_mul (B t)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub h0 h1]
    congr 1
    funext p
    ring
  exact h.congr (fun t ht ↦ heq t ht) (heq t₀ ht₀)

theorem charAux_continuous_msSlice (l : Fin 6) (ξ : Fin d → ℝ) :
    Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ msSlice l p.1 p.2 ξ := by
  refine continuous_pi fun i ↦ ?_
  fin_cases l <;> fin_cases i <;> simp only [msSlice] <;> fun_prop

theorem charAux_continuousOn_msDiagField (Q : Fin 2 → Multiplier d) (η : Fin 2) {δ : ℝ}
    {ρη ρx : ℝ → (Fin d → ℝ) → ℂ} (hρ : IsContinuousW1InfW11Path δ ρη)
    (hρx : IsContinuousW1InfW11Path δ ρx) (ξ : Fin d → ℝ) :
    ContinuousOn (fun τ ↦ msDiagField Q η (ρη τ) (crossOrient η (ρx τ)) ξ) (Icc 0 δ) := by
  intro t₀ ht₀
  have hA := charAux_l1Path_of_path hρ ht₀
  have hB := (charAux_l1Path_of_path hρx ht₀).cross ht₀ η
  have hu := (hB.neg_comp ht₀).conj_comp ht₀
  have hK : ∀ l, Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ Q η (msSlice l p.1 p.2 ξ) :=
    fun l ↦ (Q η).continuous.comp (charAux_continuous_msSlice l ξ)
  have hKC : ∀ l (p : (Fin d → ℝ) × (Fin d → ℝ)), ‖Q η (msSlice l p.1 p.2 ξ)‖ ≤ ‖Q η‖ :=
    fun l p ↦ (Q η).norm_coe_le_norm _
  have h1 : ∀ l, ContinuousWithinAt (fun τ ↦ ρη τ ξ *
      ((∫ p : (Fin d → ℝ) × (Fin d → ℝ), (Q η (msSlice l p.1 p.2 ξ) *
        conj (crossOrient η (ρx τ) (-p.1)) * conj (crossOrient η (ρx τ) (-p.2))).im : ℝ) : ℂ))
      (Icc 0 δ) t₀ := fun l ↦ by
    have h := charAux_continuousWithinAt_im ht₀ (hK l) (hKC l) hu hu
    exact (hA.cont ξ).mul h
  have h2 : ∀ l, ContinuousWithinAt (fun τ ↦
      ((∫ p : (Fin d → ℝ) × (Fin d → ℝ), (conj (crossOrient η (ρx τ) ξ) *
        Q η (msSlice l p.1 p.2 ξ) * ρη τ p.1 * conj (crossOrient η (ρx τ) (-p.2))).im : ℝ) : ℂ))
      (Icc 0 δ) t₀ := fun l ↦ by
    have h := charAux_continuousWithinAt_im_const ht₀ ((hB.conj_comp ht₀).cont ξ) (hK l) (hKC l)
      hA hu
    exact h
  unfold msDiagField
  exact continuousWithinAt_const.mul ((tendsto_finsetSum _ fun l _ ↦ h1 l).add
    (tendsto_finsetSum _ fun l _ ↦ h2 l))

theorem charAux_continuousOn_msCrossField (Q : Fin 2 → Multiplier d) {δ : ℝ}
    {ρ0 ρ1 ρx : ℝ → (Fin d → ℝ) → ℂ} (hρ0 : IsContinuousW1InfW11Path δ ρ0)
    (hρ1 : IsContinuousW1InfW11Path δ ρ1) (hρx : IsContinuousW1InfW11Path δ ρx)
    (ξ : Fin d → ℝ) :
    ContinuousOn (fun τ ↦ msCrossField Q (ρ0 τ) (ρ1 τ) (ρx τ) ξ) (Icc 0 δ) := by
  intro t₀ ht₀
  have h0 := charAux_l1Path_of_path hρ0 ht₀
  have h1 := charAux_l1Path_of_path hρ1 ht₀
  have hX := charAux_l1Path_of_path hρx ht₀
  have hu := (hX.neg_comp ht₀).conj_comp ht₀
  have hK : ∀ (η : Fin 2) l,
      Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ Q η (msSlice l p.1 p.2 ξ) :=
    fun η l ↦ (Q η).continuous.comp (charAux_continuous_msSlice l ξ)
  have hKC : ∀ (η : Fin 2) l (p : (Fin d → ℝ) × (Fin d → ℝ)),
      ‖Q η (msSlice l p.1 p.2 ξ)‖ ≤ ‖Q η‖ :=
    fun η l p ↦ (Q η).norm_coe_le_norm _
  have hKc : ∀ l, Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
      conj (Q 1 (msSlice l p.1 p.2 ξ)) :=
    fun l ↦ Complex.continuous_conj.comp (hK 1 l)
  have hKcC : ∀ l (p : (Fin d → ℝ) × (Fin d → ℝ)), ‖conj (Q 1 (msSlice l p.1 p.2 ξ))‖ ≤ ‖Q 1‖ :=
    fun l p ↦ by rw [RCLike.norm_conj]; exact hKC 1 l p
  have hKd : ∀ l, Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
      Q 0 (msSlice l p.1 p.2 ξ) - conj (Q 1 (msSlice l p.1 p.2 ξ)) :=
    fun l ↦ (hK 0 l).sub (hKc l)
  have hKdC : ∀ l (p : (Fin d → ℝ) × (Fin d → ℝ)),
      ‖Q 0 (msSlice l p.1 p.2 ξ) - conj (Q 1 (msSlice l p.1 p.2 ξ))‖ ≤ ‖Q 0‖ + ‖Q 1‖ :=
    fun l p ↦ (norm_sub_le _ _).trans (add_le_add (hKC 0 l p) (hKcC l p))
  have g1 : ∀ l, ContinuousWithinAt (fun τ ↦ ρx τ ξ *
      ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
        (Q 0 (msSlice l p.1 p.2 ξ) - conj (Q 1 (msSlice l p.1 p.2 ξ))) *
          conj (ρx τ (-p.1)) * conj (ρx τ (-p.2))) (Icc 0 δ) t₀ := fun l ↦ by
    have h := charAux_continuousWithinAt_bilin ht₀ (hKd l) (hKdC l) hu hu
    exact (hX.cont ξ).mul h
  have g2 : ∀ l, ContinuousWithinAt (fun τ ↦
      ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
        (ρ1 τ ξ * Q 0 (msSlice l p.1 p.2 ξ) * ρ0 τ p.1 -
          ρ0 τ ξ * conj (Q 1 (msSlice l p.1 p.2 ξ)) * ρ1 τ p.1) * conj (ρx τ (-p.2)))
      (Icc 0 δ) t₀ := fun l ↦ by
    have h := charAux_continuousWithinAt_sub_form ht₀ (h1.cont ξ) (h0.cont ξ) (hK 0 l) (hKc l)
      (hKC 0 l) (hKcC l) h0 h1 hu
    exact h
  unfold msCrossField
  exact continuousWithinAt_const.mul ((tendsto_finsetSum _ fun l _ ↦ g1 l).add
    (tendsto_finsetSum _ fun l _ ↦ g2 l))

end CharAuxMS

section MS

variable {d : ℕ}

/-- **Characterization (FTC).** The pointwise differential form of the library's (MS) is
equivalent, on `C([0,δ], B)³`, to the integral form `ρ(t) = M + ∫_0^t 𝓑(ρ,ρ,ρ) ds` of
eq. (4.2), read pointwise in `ξ`. -/
theorem isMSSolutionLib_iff_integral (Q : Fin 2 → Multiplier d)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (ρ : Fin 2 → ℝ → (Fin d → ℝ) → ℂ) (ρx : ℝ → (Fin d → ℝ) → ℂ) :
    IsMSSolutionLib Q M δ ρ ρx ↔
      (∀ η, IsContinuousW1InfW11Path δ (ρ η)) ∧ IsContinuousW1InfW11Path δ ρx ∧
      (∀ η ξ, ∀ t ∈ Icc 0 δ, ρ η t ξ =
        M η η ξ + ∫ τ in (0 : ℝ)..t, msDiagField Q η (ρ η τ) (crossOrient η (ρx τ)) ξ) ∧
      (∀ ξ, ∀ t ∈ Icc 0 δ, ρx t ξ =
        M 0 1 ξ + ∫ τ in (0 : ℝ)..t, msCrossField Q (ρ 0 τ) (ρ 1 τ) (ρx τ) ξ) := by
  constructor
  · intro h
    refine ⟨h.continuous_diag, h.continuous_cross, fun η ξ ↦ ?_, fun ξ ↦ ?_⟩
    · refine (charAux_ftc_iff (G := fun τ ↦ ρ η τ ξ) hδ
        (charAux_continuousOn_msDiagField Q η (h.continuous_diag η) h.continuous_cross ξ)).2
        ⟨?_, h.hasDerivWithinAt_diag η ξ⟩
      simp only [h.initial_diag η]
    · refine (charAux_ftc_iff (G := fun τ ↦ ρx τ ξ) hδ
        (charAux_continuousOn_msCrossField Q (h.continuous_diag 0) (h.continuous_diag 1)
          h.continuous_cross ξ)).2 ⟨?_, h.hasDerivWithinAt_cross ξ⟩
      simp only [h.initial_cross]
  · rintro ⟨hd, hc, hid, hic⟩
    have hD := fun η ξ ↦ (charAux_ftc_iff (G := fun τ ↦ ρ η τ ξ) hδ
      (charAux_continuousOn_msDiagField Q η (hd η) hc ξ)).1 (hid η ξ)
    have hC := fun ξ ↦ (charAux_ftc_iff (G := fun τ ↦ ρx τ ξ) hδ
      (charAux_continuousOn_msCrossField Q (hd 0) (hd 1) hc ξ)).1 (hic ξ)
    exact
      { continuous_diag := hd
        continuous_cross := hc
        initial_diag := fun η ↦ funext fun ξ ↦ (hD η ξ).1
        initial_cross := funext fun ξ ↦ (hC ξ).1
        hasDerivWithinAt_diag := fun η ξ ↦ (hD η ξ).2
        hasDerivWithinAt_cross := fun ξ ↦ (hC ξ).2 }

end MS

/-! ## The interaction picture, mode by mode -/

/-- The phase `e^{ix}`. -/
def charAux_phase (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

theorem charAux_phase_add (x y : ℝ) :
    charAux_phase (x + y) = charAux_phase x * charAux_phase y := by
  simp only [charAux_phase, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem charAux_phase_zero : charAux_phase 0 = 1 := by
  simp [charAux_phase]

theorem charAux_conj_phase (x : ℝ) : conj (charAux_phase x) = charAux_phase (-x) := by
  simp only [charAux_phase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_neg]
  congr 1
  ring

/-- `d/dτ e^{iτω} = iω e^{iτω}`. -/
theorem charAux_hasDerivAt_phase (ω t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ charAux_phase (τ * ω)) (ω * Complex.I * charAux_phase (t * ω)) t := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ ((τ * ω : ℝ) : ℂ)) (ω : ℂ) t := by
    simpa using ((hasDerivAt_id t).mul_const ω).ofReal_comp
  have h2 := (h1.mul_const Complex.I).cexp
  simp only [charAux_phase]
  convert h2 using 1
  ring

/-- Multiplying by the phase `e^{iτω}`: `(e^{iτω} a)' = e^{iτω}(a' + iω a)`, and conversely. -/
theorem charAux_hasDerivWithinAt_phase_iff {a : ℝ → ℂ} {a' b : ℂ} {S : Set ℝ} {t ω : ℝ}
    (hb : b = charAux_phase (t * ω) * (a' + ω * Complex.I * a t)) :
    HasDerivWithinAt (fun τ ↦ charAux_phase (τ * ω) * a τ) b S t ↔
      HasDerivWithinAt a a' S t := by
  constructor
  · intro h
    have h2 := ((charAux_hasDerivAt_phase (-ω) t).hasDerivWithinAt (s := S)).fun_mul h
    have hfun : (fun τ ↦ charAux_phase (τ * -ω) * (charAux_phase (τ * ω) * a τ)) = a := by
      funext τ
      rw [← mul_assoc, ← charAux_phase_add, show τ * -ω + τ * ω = 0 by ring, charAux_phase_zero,
        one_mul]
    rw [hfun] at h2
    convert h2 using 1
    rw [hb]
    have hp : charAux_phase (t * -ω) * charAux_phase (t * ω) = 1 := by
      rw [← charAux_phase_add, show t * -ω + t * ω = 0 by ring, charAux_phase_zero]
    push_cast
    linear_combination (-(a' + ω * Complex.I * a t) + ω * Complex.I * a t) * hp
  · intro h
    have h2 := ((charAux_hasDerivAt_phase ω t).hasDerivWithinAt (s := S)).fun_mul h
    convert h2 using 1
    rw [hb]
    ring

section CharAuxQNLS

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {s : ℝ} {hs : (d : ℝ) / 2 < s}

/-- `\widehat{e^{-itΔ}u}(k) = e^{it|k|²} û(k)`. -/
theorem charAux_fourierHat_interaction (t : ℝ) (u : Sobolev d L s hs) (n : Fin d → ℤ) :
    fourierHat (Sobolev.expILaplacian (-t) u) n =
      charAux_phase (t * sqNorm (freq L n)) * fourierHat u n := by
  rw [Sobolev.fourierHat_expILaplacian, charAux_phase, neg_mul, neg_neg]

theorem charAux_quinticArgs_zero (F : Fin 2 → ℝ → Sobolev d L s hs) (η : Fin 2) (τ : ℝ) :
    quinticArgs F η τ 0 = F η τ := rfl

theorem charAux_quinticArgs_one (F : Fin 2 → ℝ → Sobolev d L s hs) (η : Fin 2) (τ : ℝ) :
    quinticArgs F η τ 1 = Sobolev.conjugate (F η τ) := rfl

theorem charAux_quinticArgs_two (F : Fin 2 → ℝ → Sobolev d L s hs) (η : Fin 2) (τ : ℝ) :
    quinticArgs F η τ 2 = Sobolev.conjugate (F η τ) := rfl

theorem charAux_quinticArgs_three (F : Fin 2 → ℝ → Sobolev d L s hs) (η : Fin 2) (τ : ℝ) :
    quinticArgs F η τ 3 = F (1 - η) τ := rfl

theorem charAux_quinticArgs_four (F : Fin 2 → ℝ → Sobolev d L s hs) (η : Fin 2) (τ : ℝ) :
    quinticArgs F η τ 4 = F (1 - η) τ := rfl

/-- **The phase identity**: in the interaction picture the phases of the operator of
Definition 2.1 cancel against the free evolution of the five slots, leaving `e^{iτ|k|²}`:
`\widehat{C^{η,+}(τ, F^η, \bar F^η, \bar F^η, F^{\bar η}, F^{\bar η})}(k) =
  -iε e^{iτ|k|²} \widehat{Q^η(f^η, \bar f^η, \bar f^η, f^{\bar η}, f^{\bar η})}(k)`. -/
theorem charAux_fourierHat_signedOperatorHs_interaction (ε : ℝ) (Q : Fin 2 → Multiplier d)
    (η : Fin 2) (f : Fin 2 → ℝ → Sobolev d L s hs) (τ : ℝ) (n : Fin d → ℤ) :
    fourierHat (Sobolev.signedOperatorHs ε Q η 1 τ
      (quinticArgs (fun η' τ' ↦ Sobolev.expILaplacian (-τ') (f η' τ')) η τ)) n =
      -(Complex.I * ε) * charAux_phase (τ * sqNorm (freq L n)) *
        quinticCoeff Q η (fun i ↦ (quinticArgs f η τ i).toWiener) n := by
  rw [Sobolev.fourierHat_signedOperatorHs, signedOperatorCoeff, quinticCoeff]
  have hterm : ∀ p : {p : Fin 5 → Fin d → ℤ // ∑ i, p i = n},
      signedOperatorSummand Q η 1 τ (fun i ↦ (quinticArgs
        (fun η' τ' ↦ Sobolev.expILaplacian (-τ') (f η' τ')) η τ i).toWiener) n p.1 =
      charAux_phase (τ * sqNorm (freq L n)) * (Q η (fun i ↦ freq L (p.1 i)) *
        ∏ i, fourierHat (quinticArgs f η τ i).toWiener (p.1 i)) := by
    intro p
    have hexp : Complex.exp (Complex.I * (((1 : ℤˣ) : ℤ) : ℂ) * (τ : ℂ) *
        (resonanceFactor (freq L n) (fun i ↦ freq L (p.1 i)) : ℂ)) =
        charAux_phase (τ * resonanceFactor (freq L n) (fun i ↦ freq L (p.1 i))) := by
      simp only [charAux_phase, Units.val_one, Int.cast_one, mul_one, Complex.ofReal_mul]
      congr 1
      ring
    rw [signedOperatorSummand, hexp, Fin.prod_univ_five, Fin.prod_univ_five]
    simp only [signedMultiplier, ite_true, charAux_quinticArgs_zero, charAux_quinticArgs_one,
      charAux_quinticArgs_two, charAux_quinticArgs_three, charAux_quinticArgs_four,
      Sobolev.fourierHat_toWiener, Sobolev.fourierHat_conjugate, charAux_fourierHat_interaction,
      map_mul, charAux_conj_phase, freq_neg, sqNorm_neg]
    rw [show τ * sqNorm (freq L n) =
        τ * resonanceFactor (freq L n) (fun i ↦ freq L (p.1 i)) + τ * sqNorm (freq L (p.1 0)) +
          -(τ * sqNorm (freq L (p.1 1))) + -(τ * sqNorm (freq L (p.1 2))) +
          τ * sqNorm (freq L (p.1 3)) + τ * sqNorm (freq L (p.1 4)) by
        simp only [resonanceFactor]
        ring]
    simp only [charAux_phase_add]
    ring
  rw [tsum_congr hterm, tsum_mul_left]
  simp only [Units.val_one, Int.cast_one, mul_one]
  ring

/-- Continuity on `[0,T]` of the integrand `τ ↦ C^{η,+}(τ, quinticArgs F^η τ)` of the mild form. -/
theorem charAux_continuousOn_integrand (ε : ℝ) (Q : Fin 2 → Multiplier d) (η : Fin 2) {T : ℝ}
    {f : Fin 2 → ℝ → Sobolev d L s hs} (hf : ∀ η, ContinuousOn (f η) (Icc 0 T)) :
    ContinuousOn (fun τ ↦ Sobolev.signedOperatorHs ε Q η 1 τ
      (quinticArgs (fun η' τ' ↦ Sobolev.expILaplacian (-τ') (f η' τ')) η τ)) (Icc 0 T) := by
  have hF : ∀ η', ContinuousOn (fun τ ↦ Sobolev.expILaplacian (-τ) (f η' τ)) (Icc 0 T) := by
    intro η'
    have hp : ContinuousOn (fun τ ↦ ((-τ, f η' τ) : ℝ × Sobolev d L s hs)) (Icc 0 T) :=
      continuous_neg.continuousOn.prodMk (hf η')
    have h := qnlsAux_continuous_expILaplacian.comp_continuousOn hp
    simpa only [Function.comp_def] using h
  have hconj : Continuous fun u : Sobolev d L s hs ↦ Sobolev.conjugate u :=
    Sobolev.conjₗᵢ.continuous
  have hargs : ContinuousOn (fun τ ↦
      quinticArgs (fun η' τ' ↦ Sobolev.expILaplacian (-τ') (f η' τ')) η τ) (Icc 0 T) := by
    refine continuousOn_pi.2 fun i ↦ ?_
    fin_cases i
    · exact hF η
    · exact hconj.comp_continuousOn (hF η)
    · exact hconj.comp_continuousOn (hF η)
    · exact hF (1 - η)
    · exact hF (1 - η)
  have hp : ContinuousOn (fun τ ↦ ((τ, quinticArgs
      (fun η' τ' ↦ Sobolev.expILaplacian (-τ') (f η' τ')) η τ) :
        ℝ × (Fin 5 → Sobolev d L s hs))) (Icc 0 T) :=
    continuousOn_id.prodMk hargs
  have h := (Sobolev.continuous_signedOperatorHs (hs := hs) ε Q η 1).comp_continuousOn hp
  simpa only [Function.comp_def] using h

/-- Continuity on `[0,T]` of each Fourier mode of the integrand. -/
theorem charAux_continuousOn_mode (ε : ℝ) (Q : Fin 2 → Multiplier d) (η : Fin 2)
    (n : Fin d → ℤ) {T : ℝ} {f : Fin 2 → ℝ → Sobolev d L s hs}
    (hf : ∀ η, ContinuousOn (f η) (Icc 0 T)) :
    ContinuousOn (fun τ ↦ fourierHat (Sobolev.signedOperatorHs ε Q η 1 τ
      (quinticArgs (fun η' τ' ↦ Sobolev.expILaplacian (-τ') (f η' τ')) η τ)) n) (Icc 0 T) := by
  have h := (Sobolev.fourierHatCLM (hs := hs) n).continuous.comp_continuousOn
    (charAux_continuousOn_integrand ε Q η hf)
  simpa only [Function.comp_def, Sobolev.fourierHatCLM_apply] using h

/-- The mild equation (read in `A`) holds iff it holds for every Fourier mode. -/
theorem charAux_mild_iff_modes (ε : ℝ) (Q : Fin 2 → Multiplier d) (η : Fin 2) {T : ℝ}
    (fIni : Fin 2 → WienerAlgebra d L) {f : Fin 2 → ℝ → Sobolev d L s hs}
    (hf : ∀ η, ContinuousOn (f η) (Icc 0 T)) :
    (∀ t ∈ Icc 0 T, (Sobolev.expILaplacian (-t) (f η t)).toWiener =
      fIni η + (∫ τ in (0 : ℝ)..t, Sobolev.signedOperatorHs ε Q η 1 τ
        (quinticArgs (fun η' τ' ↦ Sobolev.expILaplacian (-τ') (f η' τ')) η τ)).toWiener) ↔
    ∀ n, ∀ t ∈ Icc 0 T, fourierHat (Sobolev.expILaplacian (-t) (f η t)) n =
      fourierHat (fIni η) n + ∫ τ in (0 : ℝ)..t, fourierHat (Sobolev.signedOperatorHs ε Q η 1 τ
        (quinticArgs (fun η' τ' ↦ Sobolev.expILaplacian (-τ') (f η' τ')) η τ)) n := by
  have hcont := charAux_continuousOn_integrand ε Q η hf
  have key : ∀ t ∈ Icc 0 T, ∀ n,
      fourierHat (fIni η + (∫ τ in (0 : ℝ)..t, Sobolev.signedOperatorHs ε Q η 1 τ
        (quinticArgs (fun η' τ' ↦ Sobolev.expILaplacian (-τ') (f η' τ')) η τ)).toWiener) n =
      fourierHat (fIni η) n + ∫ τ in (0 : ℝ)..t, fourierHat (Sobolev.signedOperatorHs ε Q η 1 τ
        (quinticArgs (fun η' τ' ↦ Sobolev.expILaplacian (-τ') (f η' τ')) η τ)) n := by
    intro t ht n
    have hii : IntervalIntegrable (fun τ ↦ Sobolev.signedOperatorHs ε Q η 1 τ
        (quinticArgs (fun η' τ' ↦ Sobolev.expILaplacian (-τ') (f η' τ')) η τ)) volume 0 t :=
      (hcont.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
    rw [WienerAlgebra.fourierHat_add, Pi.add_apply, Sobolev.fourierHat_toWiener,
      Sobolev.fourierHat_intervalIntegral hii]
  constructor
  · intro h n t ht
    rw [← key t ht n, ← h t ht]
    rfl
  · intro h t ht
    refine WienerAlgebra.ext_fourierHat (funext fun n ↦ ?_)
    rw [key t ht n]
    exact h n t ht

end CharAuxQNLS

section QNLS

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {s : ℝ} {hs : (d : ℝ) / 2 < s}

/-- **Characterization.** The mild solutions are exactly the
`C([0,T],H^s)²` paths with `f(0) = f_ini` whose Fourier modes solve (qNLS) classically:
`i ∂_t f̂^η(t,k) - |k|² f̂^η(t,k) =
ε \widehat{Q^η(f^η, \bar f^η, \bar f^η, f^{\bar η}, f^{\bar η})}(k)`. -/
theorem isQNLSSolution_iff_modewise (ε : ℝ) (Q : Fin 2 → Multiplier d) {T : ℝ} (hT : 0 ≤ T)
    (fIni : Fin 2 → WienerAlgebra d L) (f : Fin 2 → ℝ → Sobolev d L s hs) :
    IsQNLSSolution ε Q T fIni f ↔
      (∀ η, ContinuousOn (f η) (Icc 0 T)) ∧ (∀ η, (f η 0).toWiener = fIni η) ∧
      ∀ η n, ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun τ ↦ fourierHat (f η τ) n)
        (-Complex.I * ((sqNorm (freq L n) : ℂ) * fourierHat (f η t) n +
          ε * quinticCoeff Q η (fun i ↦ (quinticArgs f η t i).toWiener) n)) (Icc 0 T) t := by
  have hFh : ∀ η n τ, fourierHat (Sobolev.expILaplacian (-τ) (f η τ)) n =
      charAux_phase (τ * sqNorm (freq L n)) * fourierHat (f η τ) n :=
    fun η n τ ↦ charAux_fourierHat_interaction τ (f η τ) n
  constructor
  · rintro ⟨hc, hm⟩
    have hftc := fun η n ↦ (charAux_ftc_iff hT (charAux_continuousOn_mode ε Q η n hc)).1
      ((charAux_mild_iff_modes ε Q η fIni hc).1 (hm η) n)
    refine ⟨hc, fun η ↦ WienerAlgebra.ext_fourierHat (funext fun n ↦ ?_), fun η n t ht ↦ ?_⟩
    · have h0 := (hftc η n).1
      rw [hFh, zero_mul, charAux_phase_zero, one_mul] at h0
      exact h0
    · have hd := (hftc η n).2 t ht
      simp only [hFh] at hd
      rw [charAux_fourierHat_signedOperatorHs_interaction] at hd
      exact (charAux_hasDerivWithinAt_phase_iff (by ring)).1 hd
  · rintro ⟨hc, hinit, hderiv⟩
    refine ⟨hc, fun η ↦ (charAux_mild_iff_modes ε Q η fIni hc).2 fun n ↦
      (charAux_ftc_iff hT (charAux_continuousOn_mode ε Q η n hc)).2 ⟨?_, fun t ht ↦ ?_⟩⟩
    · rw [hFh, zero_mul, charAux_phase_zero, one_mul, ← hinit η]
      rfl
    · rw [charAux_fourierHat_signedOperatorHs_interaction]
      simp only [hFh]
      exact (charAux_hasDerivWithinAt_phase_iff (by ring)).2 (hderiv η n t ht)

end QNLS

end WaveTurbulence
