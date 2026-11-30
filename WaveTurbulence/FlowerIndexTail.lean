/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.FlowerMajorantMoments
public import WaveTurbulence.FlowerTailNumeric

/-!
# The tail bound for one order of the flower kernel sums

A step of the library's proof of Proposition 3.25 (bounds on the powers of the linear operator).
For one choice of `η, η_𝔣, ι, ι_𝔣, m, n = 4b`, the time-integrated supremum
`ε^{-1} U_{m,b} = sup_{t ≤ δε^{-1}} ∫_0^t sup_{k,k_𝔣} |𝒴_{m,4b}(t, t_𝔣, k, k_𝔣)| dt_𝔣` satisfies
`P(ε^{-1} U_{m,b} > Λ(Λδ)^b L^{d+(2d+A+2)/P}) ≤ L^{-A-2}`, with `P = 5d + 2`. The proof uses the
second moments of `𝒴` and of its time derivative (`FlowerMoments.lean`), the moment bound of the
majorant (`FlowerMajorantMoments.lean`) and Markov's inequality.

* `tailAux_aemeasurable_setLIntegral_pow`, `tailAux_measurable_deriv`: the measurability inputs of
  `flowerKernel_majorant_moment` (joint, and for a sample with the support condition `hz`);
* `tailAux_ofReal_combine`: the `ofReal` bookkeeping;
* `flowerIndex_tail_bound`: the tail bound, with `Λ, δ₀` from the model data and `L₀` from `δ`,
  uniform in `A`, `N`, the indices and the data.

Helpers carry the prefix `tailAux_`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory Set

set_option autoImplicit false

namespace WaveTurbulence

open Torus

section Meas

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ}
variable (ε : ℝ) (Q : Fin 2 → Multiplier d)

/-- `(ω, τ) ↦ ∫_τ^δ sup_{k,z}|∂_sY(s,τ,k,z)|^p ds` is a.e.-measurable for `P ⊗ ν`. -/
theorem tailAux_aemeasurable_setLIntegral_pow {R : ℝ} (hR : 0 ≤ R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M)
    (N m n : ℕ) (hm : 1 ≤ m) (η : Fin 2) (ι : ℤˣ) (η𝔣 : Fin 2) (ι𝔣 : ℤˣ) (δ p : ℝ)
    (ν : Measure ℝ) [SFinite ν] :
    AEMeasurable (fun q : Ω × ℝ ↦ ∫⁻ s in Icc q.2 δ, (⨆ (k : Fin d → ℤ) (z : Fin d → ℤ),
      ‖∑ F ∈ flowerTreesLeavesSC N m n ι η ι𝔣 η𝔣, F.derivKernel ε Q (fIni q.1) hm s q.2 k z‖ₑ) ^ p)
      (P.prod ν) := by
  set E := Fin (nModes L R d) → ℝ
  have h2 : Measurable fun q : (E × ℝ) × ℝ ↦ (⨆ (k : Fin d → ℤ) (z : Fin d → ℤ),
      ‖flowerDerivPoly ε L R Q N m n hm η ι η𝔣 ι𝔣 q.2 q.1.2 k z q.1.1‖ₑ) ^ p := by
    refine (Measurable.iSup fun k ↦ Measurable.iSup fun z ↦ Measurable.enorm ?_).pow_const p
    have hc : Continuous fun q : (E × ℝ) × ℝ ↦ ((q.2, q.1.2), q.1.1) := by fun_prop
    exact ((continuous_flowerDerivPoly ε L R Q N m n hm η ι η𝔣 ι𝔣 k z).comp hc).measurable
  have hΦ := measurable_setLIntegral_Icc_left δ
    (h := fun q s ↦ (⨆ (k : Fin d → ℤ) (z : Fin d → ℤ),
      ‖flowerDerivPoly ε L R Q N m n hm η ι η𝔣 ι𝔣 s q.2 k z q.1‖ₑ) ^ p) h2
  have hXm : AEMeasurable (modeVec R fIni) P := (hdata.hasGaussianLaw_modeFamily R).aemeasurable
  have hpair : AEMeasurable (fun q : Ω × ℝ ↦ (modeVec R fIni q.1, q.2)) (P.prod ν) :=
    (hXm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
      measurable_snd.aemeasurable
  refine (hΦ.comp_aemeasurable hpair).congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst (μ := P) (ν := ν) |>.ae
    (ae_flowerKernelSum_eq_poly ε Q hR hM fIni hdata)] with q hq
  simp only [Function.comp_apply, (hq N m n hm η ι η𝔣 ι𝔣 _ _ _ _).2]

/-- For a sample with the support condition `hz`: `s ↦ sup|∂_sY(s,τ)|` and
`τ ↦ ∫_τ^δ sup|∂_sY(s,τ)| ds` are measurable. -/
theorem tailAux_measurable_deriv {R : ℝ} (hR : 0 ≤ R) (f : Fin 2 → WienerAlgebra d L)
    (hz : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d → initialMode f η ι k = 0)
    (N m n : ℕ) (hm : 1 ≤ m) (η : Fin 2) (ι : ℤˣ) (η𝔣 : Fin 2) (ι𝔣 : ℤˣ) (δ : ℝ) :
    (∀ τ, Measurable fun s ↦ ⨆ (k : Fin d → ℤ) (z : Fin d → ℤ),
      ‖∑ F ∈ flowerTreesLeavesSC N m n ι η ι𝔣 η𝔣, F.derivKernel ε Q f hm s τ k z‖ₑ) ∧
    Measurable fun τ ↦ ∫⁻ s in Icc τ δ, ⨆ (k : Fin d → ℤ) (z : Fin d → ℤ),
      ‖∑ F ∈ flowerTreesLeavesSC N m n ι η ι𝔣 η𝔣, F.derivKernel ε Q f hm s τ k z‖ₑ := by
  simp_rw [sum_derivKernel_eq_flowerDerivPoly ε Q hR f hz]
  refine ⟨fun τ ↦ Measurable.iSup fun k ↦ Measurable.iSup fun z ↦ ?_, ?_⟩
  · have hc : Continuous fun s : ℝ ↦ ((s, τ), ballModeVec R f) := by fun_prop
    exact ((continuous_flowerDerivPoly ε L R Q N m n hm η ι η𝔣 ι𝔣 k z).comp hc).measurable.enorm
  have h2 : Measurable fun q : (Unit × ℝ) × ℝ ↦ ⨆ (k : Fin d → ℤ) (z : Fin d → ℤ),
      ‖flowerDerivPoly ε L R Q N m n hm η ι η𝔣 ι𝔣 q.2 q.1.2 k z (ballModeVec R f)‖ₑ := by
    refine Measurable.iSup fun k ↦ Measurable.iSup fun z ↦ Measurable.enorm ?_
    have hc : Continuous fun q : (Unit × ℝ) × ℝ ↦ ((q.2, q.1.2), ballModeVec R f) := by fun_prop
    exact ((continuous_flowerDerivPoly ε L R Q N m n hm η ι η𝔣 ι𝔣 k z).comp hc).measurable
  have hΦ := measurable_setLIntegral_Icc_left δ
    (h := fun q s ↦ ⨆ (k : Fin d → ℤ) (z : Fin d → ℤ),
      ‖flowerDerivPoly ε L R Q N m n hm η ι η𝔣 ι𝔣 s q.2 k z (ballModeVec R f)‖ₑ) h2
  exact hΦ.comp ((measurable_const (a := ())).prodMk measurable_id)

end Meas

/-- The `ofReal` bookkeeping of the tail bound. -/
theorem tailAux_ofReal_combine {e δ g k₁ k₂ : ℝ} (he : 0 ≤ e) (hδ : 0 ≤ δ) (hg : 0 ≤ g)
    (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) {q : ℕ} (hq : 1 ≤ q) :
    ENNReal.ofReal e ^ (q : ℝ) * (2 ^ ((q : ℝ) - 1) *
        (ENNReal.ofReal δ ^ (q : ℝ) * (ENNReal.ofReal g * ENNReal.ofReal k₁) +
          ENNReal.ofReal δ ^ (2 * (q : ℝ)) * (ENNReal.ofReal g * ENNReal.ofReal k₂))) =
      ENNReal.ofReal (e ^ q * (2 ^ (q - 1) * (δ ^ q * (g * k₁) + δ ^ (2 * q) * (g * k₂)))) := by
  have h1 : ((q : ℝ) - 1) = ((q - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hq, Nat.cast_one]
  have h2 : (2 * (q : ℝ)) = ((2 * q : ℕ) : ℝ) := by push_cast; ring
  rw [h1, h2, ENNReal.rpow_natCast, ENNReal.rpow_natCast, ENNReal.rpow_natCast,
    ENNReal.rpow_natCast, ← ENNReal.ofReal_mul hg, ← ENNReal.ofReal_mul hg,
    ← ENNReal.ofReal_pow he, ← ENNReal.ofReal_pow hδ, ← ENNReal.ofReal_pow hδ,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    show (2 : ℝ≥0∞) ^ (q - 1) = ENNReal.ofReal (2 ^ (q - 1)) by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat],
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]

/-! ## The single-index tail -/

/-- **The tail bound for one order**: for one choice of `η, η_𝔣, ι, ι_𝔣, m, n = 4b`,
`P(ε^{-1}U_{m,b} > Λ(Λδ)^b L^{d+(2d+A+2)/P}) ≤ L^{-A-2}` (`P = 5d + 2`), with `Λ, δ₀` from the
model data and `L₀` from `δ` only. -/
theorem flowerIndex_tail_bound {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    (Q : Fin 2 → Multiplier d) (hQint : ∀ η, Integrable fun p ↦ Q η p)
    (hQlip : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {R BM : ℝ} (hR : 0 < R)
    (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) :
    ∃ Λ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ L₀ > (0 : ℝ), ∀ L, L₀ ≤ L →
      ∀ [Fact (0 < L)] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        (fIni : Ω → Fin 2 → WienerAlgebra d L),
        IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M →
      ∀ (A : ℝ), 0 < A → ∀ (N : ℕ) {m : ℕ} (hm : 1 ≤ m) (b : ℕ) (η η𝔣 : Fin 2) (ι ι𝔣 : ℤˣ),
        1 ≤ b → ((2 * b : ℕ) : ℝ) ≤ |Real.log (L ^ (-1 / β))| ^ 3 →
        P {ω | ENNReal.ofReal (Λ * (Λ * δ) ^ b * L ^ ((d : ℝ) + (2 * d + A + 2) / (5 * d + 2))) <
          ⨆ t ∈ Icc (0 : ℝ) (δ * (L ^ (-1 / β))⁻¹), ∫⁻ t𝔣 in Icc (0 : ℝ) t,
            ⨆ (k : Fin d → ℤ) (k𝔣 : Fin d → ℤ),
              ‖flowerKernelSum (L ^ (-1 / β)) Q (fIni ω) N m (4 * b) hm η ι η𝔣 ι𝔣 t t𝔣 k k𝔣‖ₑ} ≤
          ENNReal.ofReal (L ^ (-A - 2)) := by
  obtain ⟨Λ₂, hΛ₂, δ₂, hδ₂, H2⟩ :=
    flowerKernelSum_second_moments hd hβ Q hQint hQlip M hR hMb hM
  obtain ⟨Λq, hΛq⟩ := lattice_flowerEnv_bound Q hQint hQlip
  have hΛq0 : 0 ≤ Λq := by
    obtain ⟨-, hle⟩ := hΛq 1 le_rfl
    refine le_trans ?_ hle
    simp only [one_pow, inv_one, one_mul]
    exact tsum_nonneg fun n ↦ pow_nonneg (majAux_flowerEnv_nonneg Q _) _
  have hBQ0 : 0 ≤ ‖Q 0‖ + ‖Q 1‖ := by positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 ^ (2 * (5 * d + 2) - 1) * (‖Q 0‖ + ‖Q 1‖) ^ (5 * d + 2) * Λq *
      ((Λ₂ ^ (5 * d + 2))⁻¹ + (Λ₂ ^ (3 * (5 * d + 2)))⁻¹) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨ΛF, hΛF⟩ : ∃ ΛF : ℝ, ΛF = max ((8 * R + 3) ^ d * (((2 * (5 * d + 2) : ℕ) : ℝ) + 1) ^ 2 *
      Λ₂) (K + 1) := ⟨_, rfl⟩
  have hF1 : (8 * R + 3) ^ d * (((2 * (5 * d + 2) : ℕ) : ℝ) + 1) ^ 2 * Λ₂ ≤ ΛF :=
    hΛF ▸ le_max_left _ _
  have hF1' : K + 1 ≤ ΛF := hΛF ▸ le_max_right _ _
  have hF2 : K ≤ ΛF ^ (2 * (5 * d + 2)) :=
    le_trans (by linarith) (hF1'.trans (le_self_pow₀ (by linarith) (by omega)))
  have hΛF0 : 0 < ΛF := by linarith
  refine ⟨ΛF, hΛF0, δ₂, hδ₂, fun δ hδ hδδ₂ ↦ ?_⟩
  obtain ⟨L₂, -, H2⟩ := H2 δ hδ hδδ₂
  refine ⟨max L₂ 1, lt_of_lt_of_le one_pos (le_max_right _ _),
    fun L hL _ Ω _ P fIni hdata A hA N m hm b η η𝔣 ι ι𝔣 hb hlog ↦ ?_⟩
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have hL0 : 0 < L := by linarith
  have := (hdata.hasGaussianLaw 0).isProbabilityMeasure
  have H2' := H2 L ((le_max_left _ _).trans hL) P fIni hdata N hm b η η𝔣 ι ι𝔣 hb hlog
  set ε : ℝ := L ^ (-1 / β) with hεdef
  have hε : 0 < ε := Real.rpow_pos_of_pos hL0 _
  have hp : (2 : ℝ) ≤ ((2 * (5 * d + 2) : ℕ) : ℝ) := by push_cast; linarith
  have hp1 : (1 : ℝ) < ((2 * (5 * d + 2) : ℕ) : ℝ) := by linarith
  have hzae : ∀ᵐ ω ∂P, ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode (fIni ω) η ι k = 0 :=
    (hdata.ae_signedMode_eq_zero hL0 hR.le hM).mono fun ω hω η ι k hk ↦ hω η ι k hk
  have hσ1 : 0 ≤ Λ₂ * ε ^ 2 * L ^ (2 * d) * (Λ₂ * δ) ^ (2 * b - 2) := by positivity
  have hσ2 : 0 ≤ if b = 1 then 0 else Λ₂ * ε ^ 2 * L ^ (2 * d) * (Λ₂ * δ) ^ (2 * b - 4) := by
    split_ifs <;> positivity
  -- the higher moments of `𝒴` and of its time derivative
  have hM1 : ∀ τ ∈ Icc (0 : ℝ) δ, ∫⁻ ω, (⨆ (k : Fin d → ℤ) (z : Fin d → ℤ),
      ‖flowerKernelSum ε Q (fIni ω) N m (4 * b) hm η ι η𝔣 ι𝔣 (ε⁻¹ * τ) (ε⁻¹ * τ) k z‖ₑ) ^
        ((2 * (5 * d + 2) : ℕ) : ℝ) ∂P ≤
      (ballFinset L ((4 * b : ℕ) * R) d).card * ENNReal.ofReal
        (((((2 * (5 * d + 2) : ℕ) : ℝ) + 1) ^ (4 * b) *
          (Λ₂ * ε ^ 2 * L ^ (2 * d) * (Λ₂ * δ) ^ (2 * b - 2))) ^ (5 * d + 2) *
          (‖Q 0‖ + ‖Q 1‖) ^ (5 * d + 2) * (Λq * L ^ d)) := by
    intro τ hτ
    refine (majAux_moment_kernel ε Q hR.le hM fIni hdata N m (4 * b) hm η ι η𝔣 ι𝔣 _ _ hp hσ1
      (fun k z ↦ ((H2' k z).1 τ τ hτ.1 le_rfl hτ.2).2)).trans ?_
    exact mul_le_mul_of_nonneg_left (majAux_tsum_env_le Q hΛq hL1 (4 * b) (by positivity) hσ1)
      zero_le
  have hM2 : ∀ τ s : ℝ, 0 ≤ τ → τ < s → s ≤ δ → ∫⁻ ω, (⨆ (k : Fin d → ℤ) (z : Fin d → ℤ),
      ‖∑ F ∈ flowerTreesLeavesSC N m (4 * b) ι η ι𝔣 η𝔣, F.derivKernel ε Q (fIni ω) hm s τ k z‖ₑ) ^
        ((2 * (5 * d + 2) : ℕ) : ℝ) ∂P ≤
      (ballFinset L ((4 * b : ℕ) * R) d).card * ENNReal.ofReal
        (((((2 * (5 * d + 2) : ℕ) : ℝ) + 1) ^ (4 * b) *
          (if b = 1 then 0 else Λ₂ * ε ^ 2 * L ^ (2 * d) * (Λ₂ * δ) ^ (2 * b - 4))) ^ (5 * d + 2) *
          (‖Q 0‖ + ‖Q 1‖) ^ (5 * d + 2) * (Λq * L ^ d)) := by
    intro τ s hτ hτs hs
    refine (majAux_moment_deriv ε Q hε hR.le hM fIni hdata N m (4 * b) hm η ι η𝔣 ι𝔣 hτ hτs hp hσ2
      (fun k z ↦ ?_)).trans ?_
    · obtain ⟨-, hle, h0⟩ := (H2' k z).2 s τ hτ hτs hs
      split_ifs with hb1
      · rw [h0 hb1, zero_mul]
      · exact hle
    · exact mul_le_mul_of_nonneg_left (majAux_tsum_env_le Q hΛq hL1 (4 * b) (by positivity) hσ2)
        zero_le
  -- the measurability inputs
  have hg1 : Measurable fun τ : ℝ ↦ (ε⁻¹ * τ, ε⁻¹ * τ) :=
    (measurable_const.mul measurable_id).prodMk (measurable_const.mul measurable_id)
  have hGm0 := aemeasurable_iSup_flowerKernelSum ε Q hR.le hM fIni hdata N m (4 * b) hm η ι η𝔣 ι𝔣
    (volume.restrict (Icc (0 : ℝ) δ)) hg1
  have hmaj := flowerKernel_majorant_moment hδ.le hp1
    (fun ω τ ↦ ⨆ (k : Fin d → ℤ) (z : Fin d → ℤ),
      ‖flowerKernelSum ε Q (fIni ω) N m (4 * b) hm η ι η𝔣 ι𝔣 (ε⁻¹ * τ) (ε⁻¹ * τ) k z‖ₑ)
    (fun ω s τ ↦ ⨆ (k : Fin d → ℤ) (z : Fin d → ℤ),
      ‖∑ F ∈ flowerTreesLeavesSC N m (4 * b) ι η ι𝔣 η𝔣, F.derivKernel ε Q (fIni ω) hm s τ k z‖ₑ)
    (hGm0.pow_const _)
    (hzae.mono fun ω hz ↦ (measurable_iSup_flowerKernelSum_diag ε Q hR.le (fIni ω) hz N m
      (4 * b) hm η ι η𝔣 ι𝔣).aemeasurable)
    hGm0.lintegral_prod_right'
    (tailAux_aemeasurable_setLIntegral_pow ε Q hR.le hM fIni hdata N m (4 * b) hm η ι η𝔣 ι𝔣 δ _
      (volume.restrict (Icc (0 : ℝ) δ)))
    (fun τ ↦ (aemeasurable_iSup_sum_derivKernel ε Q hR.le hM fIni hdata N m (4 * b) hm η ι η𝔣
      ι𝔣 (volume.restrict (Icc τ δ)) (measurable_id.prodMk measurable_const)).pow_const _)
    (hzae.mono fun ω hz τ ↦ ((tailAux_measurable_deriv ε Q hR.le (fIni ω) hz N m (4 * b) hm η ι
      η𝔣 ι𝔣 δ).1 τ).aemeasurable)
    (hzae.mono fun ω hz ↦ (tailAux_measurable_deriv ε Q hR.le (fIni ω) hz N m (4 * b) hm η ι η𝔣
      ι𝔣 δ).2.aemeasurable)
    hM1 hM2
  -- Markov's inequality
  have hy0 : 0 < ΛF * (ΛF * δ) ^ b * L ^ ((d : ℝ) + (2 * d + A + 2) / (5 * d + 2)) := by
    positivity
  have hX := hzae.mono fun ω hz ↦
    flower_kernel_norm_le_triangular ε Q hε hR.le (fIni ω) hz N m (4 * b) hm η ι η𝔣 ι𝔣 δ
  have hVm := (aemeasurable_flowerTriangularMajorant ε Q hR.le hM fIni hdata N m (4 * b) hm η ι
    η𝔣 ι𝔣 δ).const_mul (ENNReal.ofReal ε⁻¹)
  have hp0 : (0 : ℝ) < ((2 * (5 * d + 2) : ℕ) : ℝ) := by linarith
  refine (momAux_markov P hVm hX (ENNReal.ofReal_pos.2 hy0).ne' ENNReal.ofReal_ne_top hp0).trans ?_
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)]
  refine ENNReal.div_le_of_le_mul ?_
  have hcard : ((ballFinset L ((4 * b : ℕ) * R) d).card : ℝ≥0∞) ≤
      ENNReal.ofReal (((2 * ((4 * b : ℕ) * R) + 3) * L) ^ d) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (card_ballFinset_le hL1 (by positivity))
  have hF2' : 2 ^ (2 * (5 * d + 2) - 1) * (‖Q 0‖ + ‖Q 1‖) ^ (5 * d + 2) * Λq *
      ((Λ₂ ^ (5 * d + 2))⁻¹ + (Λ₂ ^ (3 * (5 * d + 2)))⁻¹) ≤ ΛF ^ (2 * (5 * d + 2)) := hK ▸ hF2
  calc ENNReal.ofReal ε⁻¹ ^ ((2 * (5 * d + 2) : ℕ) : ℝ) * ∫⁻ ω,
        ((∫⁻ τ in Icc (0 : ℝ) δ, ⨆ (k : Fin d → ℤ) (z : Fin d → ℤ),
          ‖flowerKernelSum ε Q (fIni ω) N m (4 * b) hm η ι η𝔣 ι𝔣 (ε⁻¹ * τ) (ε⁻¹ * τ) k z‖ₑ) +
        ∫⁻ τ in Icc (0 : ℝ) δ, ∫⁻ s in Icc τ δ, ⨆ (k : Fin d → ℤ) (z : Fin d → ℤ),
          ‖∑ F ∈ flowerTreesLeavesSC N m (4 * b) ι η ι𝔣 η𝔣,
            F.derivKernel ε Q (fIni ω) hm s τ k z‖ₑ) ^ ((2 * (5 * d + 2) : ℕ) : ℝ) ∂P
      ≤ ENNReal.ofReal ε⁻¹ ^ ((2 * (5 * d + 2) : ℕ) : ℝ) *
          (2 ^ (((2 * (5 * d + 2) : ℕ) : ℝ) - 1) *
            (ENNReal.ofReal δ ^ ((2 * (5 * d + 2) : ℕ) : ℝ) *
              (ENNReal.ofReal (((2 * ((4 * b : ℕ) * R) + 3) * L) ^ d) * ENNReal.ofReal
                (((((2 * (5 * d + 2) : ℕ) : ℝ) + 1) ^ (4 * b) *
                  (Λ₂ * ε ^ 2 * L ^ (2 * d) * (Λ₂ * δ) ^ (2 * b - 2))) ^ (5 * d + 2) *
                  (‖Q 0‖ + ‖Q 1‖) ^ (5 * d + 2) * (Λq * L ^ d))) +
            ENNReal.ofReal δ ^ (2 * ((2 * (5 * d + 2) : ℕ) : ℝ)) *
              (ENNReal.ofReal (((2 * ((4 * b : ℕ) * R) + 3) * L) ^ d) * ENNReal.ofReal
                (((((2 * (5 * d + 2) : ℕ) : ℝ) + 1) ^ (4 * b) *
                  (if b = 1 then 0 else Λ₂ * ε ^ 2 * L ^ (2 * d) * (Λ₂ * δ) ^ (2 * b - 4))) ^
                    (5 * d + 2) * (‖Q 0‖ + ‖Q 1‖) ^ (5 * d + 2) * (Λq * L ^ d))))) := by
        refine mul_le_mul_of_nonneg_left (hmaj.trans ?_) zero_le
        gcongr
    _ = ENNReal.ofReal (ε⁻¹ ^ (2 * (5 * d + 2)) * (2 ^ (2 * (5 * d + 2) - 1) *
          (δ ^ (2 * (5 * d + 2)) * ((((2 * ((4 * b : ℕ) * R) + 3) * L) ^ d) *
            (((((2 * (5 * d + 2) : ℕ) : ℝ) + 1) ^ (4 * b) *
              (Λ₂ * ε ^ 2 * L ^ (2 * d) * (Λ₂ * δ) ^ (2 * b - 2))) ^ (5 * d + 2) *
              (‖Q 0‖ + ‖Q 1‖) ^ (5 * d + 2) * (Λq * L ^ d))) +
          δ ^ (2 * (2 * (5 * d + 2))) * ((((2 * ((4 * b : ℕ) * R) + 3) * L) ^ d) *
            (((((2 * (5 * d + 2) : ℕ) : ℝ) + 1) ^ (4 * b) *
              (if b = 1 then 0 else Λ₂ * ε ^ 2 * L ^ (2 * d) * (Λ₂ * δ) ^ (2 * b - 4))) ^
                (5 * d + 2) * (‖Q 0‖ + ‖Q 1‖) ^ (5 * d + 2) * (Λq * L ^ d)))))) :=
        tailAux_ofReal_combine (inv_nonneg.2 hε.le) hδ.le (by positivity) (by positivity)
          (by positivity) (by omega)
    _ ≤ ENNReal.ofReal (L ^ (-A - 2) * (ΛF * (ΛF * δ) ^ b *
          L ^ ((d : ℝ) + (2 * d + A + 2) / (5 * d + 2))) ^ (2 * (5 * d + 2))) :=
        ENNReal.ofReal_le_ofReal (numAux_index_numeric rfl rfl hb hε hδ hL1 hR.le hΛ₂ hBQ0 hΛq0 hA
          hF1 hF2')
    _ = ENNReal.ofReal (L ^ (-A - 2)) * ENNReal.ofReal (ΛF * (ΛF * δ) ^ b *
          L ^ ((d : ℝ) + (2 * d + A + 2) / (5 * d + 2))) ^ ((2 * (5 * d + 2) : ℕ) : ℝ) := by
        rw [ENNReal.rpow_natCast, ← ENNReal.ofReal_pow hy0.le,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hL0.le _)]

end WaveTurbulence

