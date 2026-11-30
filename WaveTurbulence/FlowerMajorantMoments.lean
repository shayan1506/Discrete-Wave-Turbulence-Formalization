/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.FlowerHigherMoments
public import WaveTurbulence.FlowerOperatorSchur

/-!
# The higher moments of `𝒴` and of the triangular majorant

The higher moments of the flower kernel sums `𝒴` by hypercontractivity, as at the end of the proof
of Proposition 3.24 (flower-kernel estimate), and the same for the time derivative `∂ₜ𝒴` and the
majorant of the triangular FTC, which the library's proof of Proposition 3.25 uses.

* `majAux_flowerEnv_le`, `majAux_flowerEnv_nonneg`: `0 ≤ 𝔮(z) ≤ ‖Q⁰‖ + ‖Q¹‖`;
* `majAux_moment_kernel`, `majAux_moment_deriv`: the higher moments of `𝒴` and `∂ₜ𝒴` (concrete
  instances of `flowerKernel_lintegral_rpow_iSup_le`, with the support `|k - z| ≤ nR` and
  degree `n`);
* `majAux_tsum_env_le`: the summation over `z` with the lattice bound for the envelope `𝔮`;
* `flowerKernel_majorant_moment`: the `L^p(Ω)` bound of the majorant of the triangular FTC.

Helpers carry the prefix `majAux_`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory Set

set_option autoImplicit false

namespace WaveTurbulence

open Torus

section Env

variable {d : ℕ}

theorem majAux_flowerEnv_le (Q : Fin 2 → Multiplier d) (z : Fin d → ℝ) :
    flowerEnv Q z ≤ ‖Q 0‖ + ‖Q 1‖ := by
  refine ciSup_le fun c ↦ (slotEnv_le (fun p ↦ norm_signedMultiplier_le _ _ p) _ _).trans ?_
  rcases c with ⟨η, _⟩
  fin_cases η
  · exact le_add_of_nonneg_right (norm_nonneg _)
  · exact le_add_of_nonneg_left (norm_nonneg _)

theorem majAux_flowerEnv_nonneg (Q : Fin 2 → Multiplier d) (z : Fin d → ℝ) :
    0 ≤ flowerEnv Q z := by
  refine le_ciSup_of_le (Set.finite_range _).bddAbove ((0 : Fin 2), (1 : ℤˣ), (0 : Fin 5), true) ?_
  exact slotEnv_nonneg (fun p ↦ norm_signedMultiplier_le _ _ p) _ _

end Env

section Moments

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ}
variable (ε : ℝ) (Q : Fin 2 → Multiplier d)

/-- **Higher moments of `𝒴`**: `E (sup_{k,z} |𝒴(t,s,k,z)|)^p ≤ |B_{nR}| ∑_z ((p+1)^n σ 𝔮(z)²)^{p/2}`
from `E|𝒴(t,s,k,z)|² ≤ σ 𝔮(z)²`. -/
theorem majAux_moment_kernel {R : ℝ} (hR : 0 ≤ R) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M)
    (N m n : ℕ) (hm : 1 ≤ m) (η : Fin 2) (ι : ℤˣ) (η𝔣 : Fin 2) (ι𝔣 : ℤˣ) (t s : ℝ)
    {p σ : ℝ} (hp : 2 ≤ p) (hσ : 0 ≤ σ)
    (h2 : ∀ k z : Fin d → ℤ, ∫ ω, ‖flowerKernelSum ε Q (fIni ω) N m n hm η ι η𝔣 ι𝔣 t s k z‖ ^ 2
      ∂P ≤ σ * flowerEnv Q (freq L z) ^ 2) :
    ∫⁻ ω, (⨆ (k : Fin d → ℤ) (z : Fin d → ℤ),
        ‖flowerKernelSum ε Q (fIni ω) N m n hm η ι η𝔣 ι𝔣 t s k z‖ₑ) ^ p ∂P ≤
      (ballFinset L (n * R) d).card * ∑' z, ENNReal.ofReal
        (((p + 1) ^ n * (σ * flowerEnv Q (freq L z) ^ 2)) ^ (p / 2)) := by
  have hae := ae_flowerKernelSum_eq_poly ε Q hR hM fIni hdata
  have hz : ∀ᵐ ω ∂P, ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode (fIni ω) η ι k = 0 :=
    (hdata.ae_signedMode_eq_zero hL.out hR hM).mono fun ω hω η ι k hk ↦ hω η ι k hk
  refine flowerKernel_lintegral_rpow_iSup_le (hdata.hasGaussianLaw_modeFamily R)
    (hdata.integral_modeFamily R) (ballFinset L (n * R) d)
    (fun k z ω ↦ flowerKernelSum ε Q (fIni ω) N m n hm η ι η𝔣 ι𝔣 t s k z) hp hσ
    (fun z ↦ flowerEnv Q (freq L z)) (fun k z ↦ ?_) (fun k z _ ↦ h2 k z) (fun k z hb ↦ ?_)
  · exact ⟨_, flowerKernelPoly_mem ε L R Q N m n hm η ι η𝔣 ι𝔣 t s k z,
      hae.mono fun ω h ↦ (h N m n hm η ι η𝔣 ι𝔣 t s k z).1⟩
  · exact hz.mono fun ω h ↦
      schurAux_flowerKernelSum_eq_zero ε Q (fIni ω) hR h N m n hm η ι η𝔣 ι𝔣 t s k z hb

/-- **Higher moments of `∂ₜ𝒴`** (`0 ≤ s < t`, macroscopic times). -/
theorem majAux_moment_deriv (hε : 0 < ε) {R : ℝ} (hR : 0 ≤ R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M)
    (N m n : ℕ) (hm : 1 ≤ m) (η : Fin 2) (ι : ℤˣ) (η𝔣 : Fin 2) (ι𝔣 : ℤˣ) {t s : ℝ}
    (hs : 0 ≤ s) (hst : s < t) {p σ : ℝ} (hp : 2 ≤ p) (hσ : 0 ≤ σ)
    (h2 : ∀ k z : Fin d → ℤ, ∫ ω, ‖deriv (fun t' ↦ flowerKernelSum ε Q (fIni ω) N m n hm η ι η𝔣
      ι𝔣 (ε⁻¹ * t') (ε⁻¹ * s) k z) t‖ ^ 2 ∂P ≤ σ * flowerEnv Q (freq L z) ^ 2) :
    ∫⁻ ω, (⨆ (k : Fin d → ℤ) (z : Fin d → ℤ),
        ‖∑ F ∈ flowerTreesLeavesSC N m n ι η ι𝔣 η𝔣, F.derivKernel ε Q (fIni ω) hm t s k z‖ₑ) ^ p
        ∂P ≤
      (ballFinset L (n * R) d).card * ∑' z, ENNReal.ofReal
        (((p + 1) ^ n * (σ * flowerEnv Q (freq L z) ^ 2)) ^ (p / 2)) := by
  have hae := ae_flowerKernelSum_eq_poly ε Q hR hM fIni hdata
  have hz : ∀ᵐ ω ∂P, ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode (fIni ω) η ι k = 0 :=
    (hdata.ae_signedMode_eq_zero hL.out hR hM).mono fun ω hω η ι k hk ↦ hω η ι k hk
  have hD : ∀ ω k z, deriv (fun t' ↦ flowerKernelSum ε Q (fIni ω) N m n hm η ι η𝔣 ι𝔣
      (ε⁻¹ * t') (ε⁻¹ * s) k z) t =
      ∑ F ∈ flowerTreesLeavesSC N m n ι η ι𝔣 η𝔣, F.derivKernel ε Q (fIni ω) hm t s k z :=
    fun ω k z ↦ (hasDerivAt_flowerKernelSum_macro ε Q (fIni ω) hε N hm n η ι η𝔣 ι𝔣 hs hst k
      z).deriv
  refine flowerKernel_lintegral_rpow_iSup_le (hdata.hasGaussianLaw_modeFamily R)
    (hdata.integral_modeFamily R) (ballFinset L (n * R) d)
    (fun k z ω ↦ ∑ F ∈ flowerTreesLeavesSC N m n ι η ι𝔣 η𝔣, F.derivKernel ε Q (fIni ω) hm t s k z)
    hp hσ (fun z ↦ flowerEnv Q (freq L z)) (fun k z ↦ ?_) (fun k z _ ↦ ?_) (fun k z hb ↦ ?_)
  · exact ⟨_, flowerDerivPoly_mem ε L R Q N m n hm η ι η𝔣 ι𝔣 t s k z,
      hae.mono fun ω h ↦ (h N m n hm η ι η𝔣 ι𝔣 t s k z).2⟩
  · simpa only [hD] using h2 k z
  · refine hz.mono fun ω h ↦ ?_
    rw [← hD]
    have h0 : (fun t' ↦ flowerKernelSum ε Q (fIni ω) N m n hm η ι η𝔣 ι𝔣 (ε⁻¹ * t') (ε⁻¹ * s) k
        z) = fun _ ↦ 0 := funext fun t' ↦
      schurAux_flowerKernelSum_eq_zero ε Q (fIni ω) hR h N m n hm η ι η𝔣 ι𝔣 _ _ k z hb
    rw [h0, deriv_const]

set_option linter.unusedSectionVars false in
/-- **The summation over `z`** (with the lattice bound for `𝔮`, `lattice_flowerEnv_bound`): for
`p = 2P`, `|B| ∑_z ((p+1)^n σ 𝔮(z)²)^P ≤ |B| ((p+1)^n σ)^P B_Q^P Λ_q L^d`. -/
theorem majAux_tsum_env_le {Λq : ℝ} (hΛq : ∀ L' : ℝ, 1 ≤ L' →
      Summable (fun n : Fin d → ℤ ↦ flowerEnv Q (freq L' n) ^ (5 * d + 2)) ∧
        (L' ^ d)⁻¹ * ∑' n : Fin d → ℤ, flowerEnv Q (freq L' n) ^ (5 * d + 2) ≤ Λq)
    (hL1 : 1 ≤ L) (n : ℕ) {c σ : ℝ} (hc : 0 ≤ c) (hσ : 0 ≤ σ) :
    ∑' z : Fin d → ℤ, ENNReal.ofReal
        ((c ^ n * (σ * flowerEnv Q (freq L z) ^ 2)) ^ (((2 * (5 * d + 2) : ℕ) : ℝ) / 2)) ≤
      ENNReal.ofReal ((c ^ n * σ) ^ (5 * d + 2) * (‖Q 0‖ + ‖Q 1‖) ^ (5 * d + 2) *
        (Λq * L ^ d)) := by
  obtain ⟨hsum, hle⟩ := hΛq L hL1
  set P' := 5 * d + 2
  set BQ := ‖Q 0‖ + ‖Q 1‖
  have hL0 : 0 < L := by linarith
  have he : (((2 * P' : ℕ) : ℝ) / 2) = (P' : ℝ) := by push_cast; ring
  have hq0 : ∀ z : Fin d → ℤ, 0 ≤ flowerEnv Q (freq L z) := fun z ↦ majAux_flowerEnv_nonneg Q _
  have hpt : ∀ z : Fin d → ℤ, (c ^ n * (σ * flowerEnv Q (freq L z) ^ 2)) ^ (((2 * P' : ℕ) : ℝ) / 2)
      ≤ (c ^ n * σ) ^ P' * BQ ^ P' * flowerEnv Q (freq L z) ^ P' := by
    intro z
    rw [he, Real.rpow_natCast]
    have h1 : flowerEnv Q (freq L z) ^ 2 ≤ BQ * flowerEnv Q (freq L z) := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (majAux_flowerEnv_le Q _) (hq0 z)
    calc (c ^ n * (σ * flowerEnv Q (freq L z) ^ 2)) ^ P'
        ≤ (c ^ n * (σ * (BQ * flowerEnv Q (freq L z)))) ^ P' := by gcongr
      _ = (c ^ n * σ) ^ P' * BQ ^ P' * flowerEnv Q (freq L z) ^ P' := by ring_nf
  have hS : ∑' z : Fin d → ℤ, flowerEnv Q (freq L z) ^ P' ≤ Λq * L ^ d := by
    have : (L ^ d)⁻¹ * ∑' z : Fin d → ℤ, flowerEnv Q (freq L z) ^ P' ≤ Λq := hle
    rw [inv_mul_le_iff₀ (by positivity)] at this
    linarith
  have hK : 0 ≤ (c ^ n * σ) ^ P' * BQ ^ P' := by positivity
  calc ∑' z : Fin d → ℤ, ENNReal.ofReal
        ((c ^ n * (σ * flowerEnv Q (freq L z) ^ 2)) ^ (((2 * P' : ℕ) : ℝ) / 2))
      ≤ ∑' z : Fin d → ℤ, ENNReal.ofReal ((c ^ n * σ) ^ P' * BQ ^ P' *
          flowerEnv Q (freq L z) ^ P') :=
        ENNReal.tsum_le_tsum fun z ↦ ENNReal.ofReal_le_ofReal (hpt z)
    _ = ENNReal.ofReal (∑' z : Fin d → ℤ, (c ^ n * σ) ^ P' * BQ ^ P' *
          flowerEnv Q (freq L z) ^ P') :=
        (ENNReal.ofReal_tsum_of_nonneg (fun z ↦ by have := hq0 z; positivity)
          (hsum.mul_left _)).symm
    _ ≤ _ := by
        rw [tsum_mul_left]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hS hK)

end Moments

/-! ## The majorant of the triangular FTC -/

section Majorant

/-- **Hölder on an interval**: `(∫_{[a,b]} g)^p ≤ (b-a)^{p-1} ∫_{[a,b]} g^p` for `p > 1`. -/
theorem majAux_rpow_setLIntegral_le {a b : ℝ} {g : ℝ → ℝ≥0∞}
    (hg : AEMeasurable g (volume.restrict (Icc a b))) {p : ℝ} (hp : 1 < p) :
    (∫⁻ τ in Icc a b, g τ) ^ p ≤ ENNReal.ofReal (b - a) ^ (p - 1) * ∫⁻ τ in Icc a b, g τ ^ p := by
  have hpq := Real.HolderConjugate.conjExponent hp
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Icc a b)) hpq hg
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply,
    MeasurableSet.univ, univ_inter, Real.volume_Icc, one_mul] at h
  have hp0 : 0 < p := by linarith
  calc (∫⁻ τ in Icc a b, g τ) ^ p
      ≤ ((∫⁻ τ in Icc a b, g τ ^ p) ^ (1 / p) *
          ENNReal.ofReal (b - a) ^ (1 / p.conjExponent)) ^ p := ENNReal.rpow_le_rpow h hp0.le
    _ = (∫⁻ τ in Icc a b, g τ ^ p) * ENNReal.ofReal (b - a) ^ (p / p.conjExponent) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp0.ne', ENNReal.rpow_one, one_div, inv_mul_eq_div]
    _ = ENNReal.ofReal (b - a) ^ (p - 1) * ∫⁻ τ in Icc a b, g τ ^ p := by
        rw [mul_comm]
        congr 2
        rw [Real.conjExponent]
        field_simp

theorem majAux_ofReal_rpow_mul {x : ℝ} {p : ℝ} (hp : 1 ≤ p) :
    ENNReal.ofReal x ^ (p - 1) * ENNReal.ofReal x = ENNReal.ofReal x ^ p := by
  conv_rhs => rw [show p = (p - 1) + 1 by ring]
  rw [ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, ENNReal.rpow_one]

set_option linter.unusedVariables false in
/-- **The `L^p(Ω)` bound of the majorant of the triangular FTC**, abstract: with
`V = ∫_0^δ G(τ) dτ + ∫_0^δ ∫_τ^δ H(s,τ) ds dτ`, `E G(τ)^p ≤ M₁` and `E H(s,τ)^p ≤ M₂` (`τ < s`),
`E V^p ≤ 2^{p-1} (δ^p M₁ + δ^{2p} M₂)`. Hölder in time replaces Minkowski's integral inequality.
-/
theorem flowerKernel_majorant_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
    {δ : ℝ} (hδ : 0 ≤ δ) {p : ℝ} (hp : 1 < p) (G : Ω → ℝ → ℝ≥0∞) (H : Ω → ℝ → ℝ → ℝ≥0∞)
    (hGm : AEMeasurable (fun q : Ω × ℝ ↦ G q.1 q.2 ^ p) (P.prod (volume.restrict (Icc 0 δ))))
    (hGω : ∀ᵐ ω ∂P, AEMeasurable (G ω) (volume.restrict (Icc 0 δ)))
    (hV1 : AEMeasurable (fun ω ↦ ∫⁻ τ in Icc (0 : ℝ) δ, G ω τ) P)
    (hHm : AEMeasurable (fun q : Ω × ℝ ↦ ∫⁻ s in Icc q.2 δ, H q.1 s q.2 ^ p)
      (P.prod (volume.restrict (Icc 0 δ))))
    (hHm2 : ∀ τ, AEMeasurable (fun q : Ω × ℝ ↦ H q.1 q.2 τ ^ p)
      (P.prod (volume.restrict (Icc τ δ))))
    (hHω : ∀ᵐ ω ∂P, ∀ τ, AEMeasurable (fun s ↦ H ω s τ) (volume.restrict (Icc τ δ)))
    (hHω' : ∀ᵐ ω ∂P, AEMeasurable (fun τ ↦ ∫⁻ s in Icc τ δ, H ω s τ)
      (volume.restrict (Icc 0 δ)))
    {M₁ M₂ : ℝ≥0∞} (hM₁ : ∀ τ ∈ Icc (0 : ℝ) δ, ∫⁻ ω, G ω τ ^ p ∂P ≤ M₁)
    (hM₂ : ∀ τ s : ℝ, 0 ≤ τ → τ < s → s ≤ δ → ∫⁻ ω, H ω s τ ^ p ∂P ≤ M₂) :
    ∫⁻ ω, ((∫⁻ τ in Icc (0 : ℝ) δ, G ω τ) +
        ∫⁻ τ in Icc (0 : ℝ) δ, ∫⁻ s in Icc τ δ, H ω s τ) ^ p ∂P ≤
      2 ^ (p - 1) * (ENNReal.ofReal δ ^ p * M₁ + ENNReal.ofReal δ ^ (2 * p) * M₂) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 ≤ p - 1 := by linarith
  set D := ENNReal.ofReal δ
  have hvol : volume (Icc (0 : ℝ) δ) = D := by rw [Real.volume_Icc, sub_zero]
  -- the first term
  have h1 : ∫⁻ ω, (∫⁻ τ in Icc (0 : ℝ) δ, G ω τ) ^ p ∂P ≤ D ^ p * M₁ := by
    calc ∫⁻ ω, (∫⁻ τ in Icc (0 : ℝ) δ, G ω τ) ^ p ∂P
        ≤ ∫⁻ ω, D ^ (p - 1) * (∫⁻ τ in Icc (0 : ℝ) δ, G ω τ ^ p) ∂P := by
          refine lintegral_mono_ae (hGω.mono fun ω h ↦ ?_)
          simpa [D, sub_zero] using majAux_rpow_setLIntegral_le h hp
      _ = D ^ (p - 1) * ∫⁻ τ in Icc (0 : ℝ) δ, ∫⁻ ω, G ω τ ^ p ∂P := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp1 ENNReal.ofReal_ne_top),
            lintegral_lintegral_swap (f := fun ω τ ↦ G ω τ ^ p) hGm]
      _ ≤ D ^ (p - 1) * ∫⁻ _τ in Icc (0 : ℝ) δ, M₁ :=
          mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_Icc hM₁) zero_le
      _ = D ^ p * M₁ := by
          rw [setLIntegral_const, hvol, mul_comm M₁, ← mul_assoc, majAux_ofReal_rpow_mul hp.le]
  -- the second term
  have h2 : ∫⁻ ω, (∫⁻ τ in Icc (0 : ℝ) δ, ∫⁻ s in Icc τ δ, H ω s τ) ^ p ∂P ≤
      D ^ (2 * p) * M₂ := by
    have hpt : ∀ᵐ ω ∂P, (∫⁻ τ in Icc (0 : ℝ) δ, ∫⁻ s in Icc τ δ, H ω s τ) ^ p ≤
        D ^ (p - 1) * (D ^ (p - 1) * ∫⁻ τ in Icc (0 : ℝ) δ, ∫⁻ s in Icc τ δ, H ω s τ ^ p) := by
      filter_upwards [hHω, hHω'] with ω hω hω'
      refine (majAux_rpow_setLIntegral_le hω' hp).trans ?_
      rw [sub_zero]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp1 ENNReal.ofReal_ne_top)]
      refine setLIntegral_mono' measurableSet_Icc fun τ hτ ↦ ?_
      refine (majAux_rpow_setLIntegral_le (hω τ) hp).trans
        (mul_le_mul_of_nonneg_right ?_ zero_le)
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (by linarith [hτ.1])) hp1
    have hinner : ∀ τ ∈ Icc (0 : ℝ) δ, ∫⁻ ω, (∫⁻ s in Icc τ δ, H ω s τ ^ p) ∂P ≤ D * M₂ := by
      intro τ hτ
      rw [lintegral_lintegral_swap (f := fun ω s ↦ H ω s τ ^ p) (hHm2 τ),
        ← setLIntegral_congr Ioc_ae_eq_Icc]
      calc ∫⁻ s in Ioc τ δ, ∫⁻ ω, H ω s τ ^ p ∂P ≤ ∫⁻ _s in Ioc τ δ, M₂ :=
            setLIntegral_mono' measurableSet_Ioc fun s hs ↦ hM₂ τ s hτ.1 hs.1 hs.2
        _ ≤ D * M₂ := by
            rw [setLIntegral_const, Real.volume_Ioc, mul_comm]
            exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by linarith [hτ.1]))
              zero_le
    calc ∫⁻ ω, (∫⁻ τ in Icc (0 : ℝ) δ, ∫⁻ s in Icc τ δ, H ω s τ) ^ p ∂P
        ≤ ∫⁻ ω, D ^ (p - 1) * (D ^ (p - 1) *
            ∫⁻ τ in Icc (0 : ℝ) δ, ∫⁻ s in Icc τ δ, H ω s τ ^ p) ∂P := lintegral_mono_ae hpt
      _ = D ^ (p - 1) * (D ^ (p - 1) *
            ∫⁻ τ in Icc (0 : ℝ) δ, ∫⁻ ω, (∫⁻ s in Icc τ δ, H ω s τ ^ p) ∂P) := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp1 ENNReal.ofReal_ne_top),
            lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp1 ENNReal.ofReal_ne_top),
            lintegral_lintegral_swap (f := fun ω τ ↦ ∫⁻ s in Icc τ δ, H ω s τ ^ p) hHm]
      _ ≤ D ^ (p - 1) * (D ^ (p - 1) * ∫⁻ _τ in Icc (0 : ℝ) δ, D * M₂) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (setLIntegral_mono' measurableSet_Icc hinner) zero_le) zero_le
      _ = D ^ (2 * p) * M₂ := by
          rw [setLIntegral_const, hvol]
          have e : D ^ (2 * p) = (D ^ (p - 1) * D) * (D ^ (p - 1) * D) := by
            rw [majAux_ofReal_rpow_mul hp.le, ← ENNReal.rpow_add_of_nonneg _ _ hp0.le hp0.le,
              two_mul]
          rw [e]
          ring
  -- the sum
  calc ∫⁻ ω, ((∫⁻ τ in Icc (0 : ℝ) δ, G ω τ) +
        ∫⁻ τ in Icc (0 : ℝ) δ, ∫⁻ s in Icc τ δ, H ω s τ) ^ p ∂P
      ≤ ∫⁻ ω, 2 ^ (p - 1) * ((∫⁻ τ in Icc (0 : ℝ) δ, G ω τ) ^ p +
          (∫⁻ τ in Icc (0 : ℝ) δ, ∫⁻ s in Icc τ δ, H ω s τ) ^ p) ∂P :=
        lintegral_mono fun ω ↦ ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp.le
    _ = 2 ^ (p - 1) * (∫⁻ ω, (∫⁻ τ in Icc (0 : ℝ) δ, G ω τ) ^ p ∂P +
          ∫⁻ ω, (∫⁻ τ in Icc (0 : ℝ) δ, ∫⁻ s in Icc τ δ, H ω s τ) ^ p ∂P) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp1 ENNReal.ofNat_ne_top),
          lintegral_add_left' (hV1.pow_const p)]
    _ ≤ _ := by gcongr

end Majorant

end WaveTurbulence

