/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.FlowerKernelPoly

/-!
# The fundamental theorem of calculus on the triangular time domain

A step of the library's proof of Proposition 3.25: the time-integrated supremum of the flower
kernel sums is controlled by their values on the diagonal and by their time derivatives (the
paper's proof of Proposition 3.25 does not use time derivatives). With
`Y(t,τ,k,z) = 𝒴(ε^{-1}t, ε^{-1}τ, k, z)` and `U = sup_{0≤t≤δ} ∫_0^t sup_{k,z}|Y(t,τ,k,z)| dτ`,
`U ≤ ∫_0^δ sup_{k,z}|Y(τ,τ,k,z)| dτ + ∫_0^δ ∫_τ^δ sup_{k,z}|∂_sY(s,τ,k,z)| ds dτ`.

* `iSup_lintegral_iSup_le_of_hasDerivAt`: the abstract statement (suprema and integrals in
  `[0,∞]`), for any `Y` continuous in the upper time on `[τ,δ]` with a derivative continuous on
  `[τ,δ]`; the only measurability needed is that of `τ ↦ sup_{k,z}|Y(τ,τ,k,z)|` (to split
  `∫⁻ (f + g)`);
* `flower_triangular_ftc`: the triangular inequality for `𝒴`, on the event that the modes vanish
  outside `B_R` (the measurability comes from the polynomial representation of
  `FlowerKernelPoly.lean`);
* `iSup_setLIntegral_Icc_mul_eq`: the change of variables `t = ε^{-1}s`, `t_𝔣 = ε^{-1}τ`;
* `flower_kernel_norm_le_triangular`: the quantity bounded in `FlowerKernelNormBound` is at most
  `ε^{-1}` times the right-hand side of the triangular inequality.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory Set

set_option autoImplicit false

namespace WaveTurbulence

/-! ### The abstract triangular FTC -/

section Abstract

variable {K Z : Type*}

/-- Pointwise FTC: `|Y(t,τ)| ≤ |Y(τ,τ)| + ∫_τ^δ |∂_sY(s,τ)| ds` for `0 ≤ τ ≤ t ≤ δ`. -/
theorem enorm_le_add_lintegral_of_hasDerivAt {Y Y' : ℝ → ℂ} {τ t δ : ℝ} (hτt : τ ≤ t)
    (htδ : t ≤ δ) (hY : ContinuousOn Y (Icc τ δ))
    (hderiv : ∀ x ∈ Ioo τ t, HasDerivAt Y (Y' x) x) (hY' : ContinuousOn Y' (Icc τ δ)) :
    ‖Y t‖ₑ ≤ ‖Y τ‖ₑ + ∫⁻ s in Icc τ δ, ‖Y' s‖ₑ := by
  have hsub : Icc τ t ⊆ Icc τ δ := Icc_subset_Icc_right htδ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτt (hY.mono hsub) hderiv
    ((hY'.mono hsub).intervalIntegrable_of_Icc hτt)
  have e : Y t = Y τ + ∫ s in τ..t, Y' s := by rw [hftc]; ring
  rw [e]
  refine (enorm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [intervalIntegral.integral_of_le hτt]
  exact (enorm_integral_le_lintegral_enorm _).trans
    (lintegral_mono_set (Ioc_subset_Icc_self.trans hsub))

/-- **The triangular FTC** (abstract form):
`sup_{0≤t≤δ} ∫_0^t sup_{k,z}|Y(t,τ,k,z)| dτ ≤ ∫_0^δ sup_{k,z}|Y(τ,τ,k,z)| dτ
  + ∫_0^δ ∫_τ^δ sup_{k,z}|Y'(s,τ,k,z)| ds dτ`, all in `[0,∞]`. -/
theorem iSup_lintegral_iSup_le_of_hasDerivAt {δ : ℝ} (Y Y' : ℝ → ℝ → K → Z → ℂ)
    (hY : ∀ τ k z, 0 ≤ τ → τ ≤ δ → ContinuousOn (fun t ↦ Y t τ k z) (Icc τ δ))
    (hderiv : ∀ τ t k z, 0 ≤ τ → τ < t → t < δ →
      HasDerivAt (fun t' ↦ Y t' τ k z) (Y' t τ k z) t)
    (hY' : ∀ τ k z, 0 ≤ τ → τ ≤ δ → ContinuousOn (fun t ↦ Y' t τ k z) (Icc τ δ))
    (hmeas : AEMeasurable (fun τ ↦ ⨆ (k : K) (z : Z), ‖Y τ τ k z‖ₑ)
      (volume.restrict (Icc 0 δ))) :
    ⨆ t ∈ Icc (0 : ℝ) δ, ∫⁻ τ in Icc (0 : ℝ) t, ⨆ (k : K) (z : Z), ‖Y t τ k z‖ₑ ≤
      (∫⁻ τ in Icc (0 : ℝ) δ, ⨆ (k : K) (z : Z), ‖Y τ τ k z‖ₑ) +
        ∫⁻ τ in Icc (0 : ℝ) δ, ∫⁻ s in Icc τ δ, ⨆ (k : K) (z : Z), ‖Y' s τ k z‖ₑ := by
  have hpt : ∀ t τ, 0 ≤ τ → τ ≤ t → t ≤ δ →
      ⨆ (k : K) (z : Z), ‖Y t τ k z‖ₑ ≤ (⨆ (k : K) (z : Z), ‖Y τ τ k z‖ₑ) +
        ∫⁻ s in Icc τ δ, ⨆ (k : K) (z : Z), ‖Y' s τ k z‖ₑ := by
    intro t τ hτ hτt htδ
    refine iSup₂_le fun k z ↦ ?_
    refine (enorm_le_add_lintegral_of_hasDerivAt hτt htδ (hY τ k z hτ (hτt.trans htδ))
      (fun x hx ↦ hderiv τ x k z hτ hx.1 (hx.2.trans_le htδ))
      (hY' τ k z hτ (hτt.trans htδ))).trans ?_
    exact add_le_add (le_iSup₂ (f := fun k z ↦ ‖Y τ τ k z‖ₑ) k z)
      (lintegral_mono fun s ↦ le_iSup₂ (f := fun k z ↦ ‖Y' s τ k z‖ₑ) k z)
  refine iSup₂_le fun t ht ↦ ?_
  calc ∫⁻ τ in Icc (0 : ℝ) t, ⨆ (k : K) (z : Z), ‖Y t τ k z‖ₑ
      ≤ ∫⁻ τ in Icc (0 : ℝ) t, ((⨆ (k : K) (z : Z), ‖Y τ τ k z‖ₑ) +
          ∫⁻ s in Icc τ δ, ⨆ (k : K) (z : Z), ‖Y' s τ k z‖ₑ) :=
        setLIntegral_mono' measurableSet_Icc fun τ hτ ↦ hpt t τ hτ.1 hτ.2 ht.2
    _ ≤ ∫⁻ τ in Icc (0 : ℝ) δ, ((⨆ (k : K) (z : Z), ‖Y τ τ k z‖ₑ) +
          ∫⁻ s in Icc τ δ, ⨆ (k : K) (z : Z), ‖Y' s τ k z‖ₑ) :=
        lintegral_mono_set (Icc_subset_Icc_right ht.2)
    _ = _ := lintegral_add_left' hmeas _

end Abstract

/-! ### The change of variables `t = ε^{-1}s`, `t_𝔣 = ε^{-1}τ` -/

/-- `∫⁻ τ, h(cτ) = c⁻¹ ∫⁻ h` for `c > 0` (no measurability of `h` is needed). -/
theorem lintegral_comp_mul_left_of_pos {c : ℝ} (hc : 0 < c) (h : ℝ → ℝ≥0∞) :
    ∫⁻ τ, h (c * τ) = ENNReal.ofReal c⁻¹ * ∫⁻ y, h y := by
  have e := lintegral_map_equiv h (Homeomorph.mulLeft₀ c hc.ne').toMeasurableEquiv
    (μ := volume)
  have hmap : Measure.map (Homeomorph.mulLeft₀ c hc.ne').toMeasurableEquiv volume =
      ENNReal.ofReal |c⁻¹| • volume := Real.map_volume_mul_left hc.ne'
  rw [hmap, lintegral_smul_measure, abs_of_pos (inv_pos.mpr hc), smul_eq_mul] at e
  rw [e]
  rfl

/-- `∫⁻_{[0,ct]} h = c ∫⁻_{[0,t]} h(c·)` for `c > 0`. -/
theorem setLIntegral_Icc_mul_eq {c : ℝ} (hc : 0 < c) (t : ℝ) (h : ℝ → ℝ≥0∞) :
    ∫⁻ s in Icc (0 : ℝ) (c * t), h s = ENNReal.ofReal c * ∫⁻ τ in Icc (0 : ℝ) t, h (c * τ) := by
  rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
  have e : (fun τ ↦ (Icc (0 : ℝ) t).indicator (fun τ ↦ h (c * τ)) τ) =
      fun τ ↦ (Icc (0 : ℝ) (c * t)).indicator h (c * τ) := by
    funext τ
    have hiff : c * τ ∈ Icc (0 : ℝ) (c * t) ↔ τ ∈ Icc (0 : ℝ) t := by
      simp only [mem_Icc]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨nonneg_of_mul_nonneg_right (by linarith) hc, le_of_mul_le_mul_left h2 hc⟩
      · rintro ⟨h1, h2⟩
        exact ⟨mul_nonneg hc.le h1, mul_le_mul_of_nonneg_left h2 hc.le⟩
    by_cases hτ : τ ∈ Icc (0 : ℝ) t
    · rw [indicator_of_mem hτ, indicator_of_mem (hiff.mpr hτ)]
    · rw [indicator_of_notMem hτ, indicator_of_notMem (fun h' ↦ hτ (hiff.mp h'))]
  rw [e, lintegral_comp_mul_left_of_pos hc, ← mul_assoc, ← ENNReal.ofReal_mul hc.le,
    mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]

/-- **The change of variables** from microscopic to macroscopic time: with `c = ε^{-1}`,
`sup_{0≤t≤δc} ∫_0^t H(t,t_𝔣) dt_𝔣 = c · sup_{0≤t≤δ} ∫_0^t H(ct,cτ) dτ`. -/
theorem iSup_setLIntegral_Icc_mul_eq {c : ℝ} (hc : 0 < c) (δ : ℝ) (H : ℝ → ℝ → ℝ≥0∞) :
    ⨆ t ∈ Icc (0 : ℝ) (δ * c), ∫⁻ s in Icc (0 : ℝ) t, H t s =
      ENNReal.ofReal c * ⨆ t ∈ Icc (0 : ℝ) δ, ∫⁻ τ in Icc (0 : ℝ) t, H (c * t) (c * τ) := by
  have key : ∀ t, ∫⁻ s in Icc (0 : ℝ) (c * t), H (c * t) s =
      ENNReal.ofReal c * ∫⁻ τ in Icc (0 : ℝ) t, H (c * t) (c * τ) :=
    fun t ↦ setLIntegral_Icc_mul_eq hc t (H (c * t))
  rw [ENNReal.mul_iSup]
  simp_rw [ENNReal.mul_iSup, ← key]
  refine le_antisymm (iSup₂_le fun t ht ↦ ?_) (iSup₂_le fun t ht ↦ ?_)
  · have ht' : c⁻¹ * t ∈ Icc (0 : ℝ) δ := by
      refine ⟨mul_nonneg (inv_nonneg.mpr hc.le) ht.1, ?_⟩
      rw [inv_mul_le_iff₀ hc, mul_comm]
      exact ht.2
    have e : c * (c⁻¹ * t) = t := by field_simp
    refine le_iSup₂_of_le (c⁻¹ * t) ht' ?_
    rw [e]
  · have ht' : c * t ∈ Icc (0 : ℝ) (δ * c) :=
      ⟨mul_nonneg hc.le ht.1, by rw [mul_comm δ]; exact mul_le_mul_of_nonneg_left ht.2 hc.le⟩
    exact le_iSup₂_of_le (c * t) ht' le_rfl

/-! ### The flower kernel -/

section Flower

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]
variable (ε : ℝ) (Q : Fin 2 → Multiplier d)

/-- On the event `hzero`, `τ ↦ sup_{k,z}|Y(τ,τ,k,z)|` is measurable (`Y` jointly continuous). -/
theorem measurable_iSup_flowerKernelSum_diag {R : ℝ} (hR : 0 ≤ R) (f : Fin 2 → WienerAlgebra d L)
    (hzero : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode f η ι k = 0)
    (N m n : ℕ) (hm : 1 ≤ m) (η : Fin 2) (ι : ℤˣ) (η𝔣 : Fin 2) (ι𝔣 : ℤˣ) :
    Measurable fun τ : ℝ ↦ ⨆ (k : Fin d → ℤ) (z : Fin d → ℤ),
      ‖flowerKernelSum ε Q f N m n hm η ι η𝔣 ι𝔣 (ε⁻¹ * τ) (ε⁻¹ * τ) k z‖ₑ := by
  simp_rw [flowerKernelSum_eq_flowerKernelPoly ε Q hR f hzero]
  refine Measurable.iSup fun k ↦ Measurable.iSup fun z ↦ Measurable.enorm ?_
  have hc : Continuous fun τ : ℝ ↦ ((ε⁻¹ * τ, ε⁻¹ * τ), ballModeVec R f) := by fun_prop
  exact ((continuous_flowerKernelPoly ε L R Q N m n hm η ι η𝔣 ι𝔣 k z).comp hc).measurable

/-- **The triangular FTC for the flower kernel sums**, on the event that the modes vanish outside
`B_R`: with `Y(t,τ,k,z) = 𝒴_{m,n}^{η,ι,η_𝔣,ι_𝔣}(ε^{-1}t, ε^{-1}τ, k, z)` and
`∂_sY(s,τ,k,z) = ∑_T d/ds 𝒢_T(ε^{-1}s, ε^{-1}τ, k, z)` (`FlowerTree.derivKernel`),
`sup_{0≤t≤δ} ∫_0^t sup_{k,z}|Y(t,τ,k,z)| dτ ≤ ∫_0^δ sup_{k,z}|Y(τ,τ,k,z)| dτ
  + ∫_0^δ ∫_τ^δ sup_{k,z}|∂_sY(s,τ,k,z)| ds dτ`. -/
theorem flower_triangular_ftc (hε : 0 < ε) {R : ℝ} (hR : 0 ≤ R) (f : Fin 2 → WienerAlgebra d L)
    (hzero : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode f η ι k = 0)
    (N m n : ℕ) (hm : 1 ≤ m) (η : Fin 2) (ι : ℤˣ) (η𝔣 : Fin 2) (ι𝔣 : ℤˣ) (δ : ℝ) :
    ⨆ t ∈ Icc (0 : ℝ) δ, ∫⁻ τ in Icc (0 : ℝ) t, ⨆ (k : Fin d → ℤ) (z : Fin d → ℤ),
        ‖flowerKernelSum ε Q f N m n hm η ι η𝔣 ι𝔣 (ε⁻¹ * t) (ε⁻¹ * τ) k z‖ₑ ≤
      (∫⁻ τ in Icc (0 : ℝ) δ, ⨆ (k : Fin d → ℤ) (z : Fin d → ℤ),
          ‖flowerKernelSum ε Q f N m n hm η ι η𝔣 ι𝔣 (ε⁻¹ * τ) (ε⁻¹ * τ) k z‖ₑ) +
        ∫⁻ τ in Icc (0 : ℝ) δ, ∫⁻ s in Icc τ δ, ⨆ (k : Fin d → ℤ) (z : Fin d → ℤ),
          ‖∑ F ∈ flowerTreesLeavesSC N m n ι η ι𝔣 η𝔣, F.derivKernel ε Q f hm s τ k z‖ₑ :=
  iSup_lintegral_iSup_le_of_hasDerivAt
    (fun t τ k z ↦ flowerKernelSum ε Q f N m n hm η ι η𝔣 ι𝔣 (ε⁻¹ * t) (ε⁻¹ * τ) k z)
    (fun s τ k z ↦ ∑ F ∈ flowerTreesLeavesSC N m n ι η ι𝔣 η𝔣, F.derivKernel ε Q f hm s τ k z)
    (fun τ k z _ _ ↦
      (continuous_flowerKernelSum_macro ε Q f N hm n η ι η𝔣 ι𝔣 τ k z).continuousOn)
    (fun _ _ k z hτ hτt _ ↦
      hasDerivAt_flowerKernelSum_macro ε Q f hε N hm n η ι η𝔣 ι𝔣 hτ hτt k z)
    (fun τ k z _ _ ↦
      (continuous_sum_flowerTree_derivKernel ε Q f N hm n η ι η𝔣 ι𝔣 τ k z).continuousOn)
    (measurable_iSup_flowerKernelSum_diag ε Q hR f hzero N m n hm η ι η𝔣 ι𝔣).aemeasurable

/-- **The quantity bounded in `FlowerKernelNormBound` is `ε^{-1} U_{m,b}`** (the change of
variables `t = ε^{-1}s`, `t_𝔣 = ε^{-1}τ`). -/
theorem iSup_lintegral_flowerKernelSum_eq (hε : 0 < ε) (f : Fin 2 → WienerAlgebra d L)
    (N m n : ℕ) (hm : 1 ≤ m) (η : Fin 2) (ι : ℤˣ) (η𝔣 : Fin 2) (ι𝔣 : ℤˣ) (δ : ℝ) :
    ⨆ t ∈ Icc (0 : ℝ) (δ * ε⁻¹), ∫⁻ t𝔣 in Icc (0 : ℝ) t, ⨆ (k : Fin d → ℤ) (k𝔣 : Fin d → ℤ),
        ‖flowerKernelSum ε Q f N m n hm η ι η𝔣 ι𝔣 t t𝔣 k k𝔣‖ₑ =
      ENNReal.ofReal ε⁻¹ * ⨆ t ∈ Icc (0 : ℝ) δ, ∫⁻ τ in Icc (0 : ℝ) t,
        ⨆ (k : Fin d → ℤ) (z : Fin d → ℤ),
          ‖flowerKernelSum ε Q f N m n hm η ι η𝔣 ι𝔣 (ε⁻¹ * t) (ε⁻¹ * τ) k z‖ₑ :=
  iSup_setLIntegral_Icc_mul_eq (inv_pos.mpr hε) δ fun t s ↦
    ⨆ (k : Fin d → ℤ) (k𝔣 : Fin d → ℤ), ‖flowerKernelSum ε Q f N m n hm η ι η𝔣 ι𝔣 t s k k𝔣‖ₑ

/-- **Deterministic part of the tail bound**: on the event that the modes vanish outside `B_R`, the
quantity bounded in `FlowerKernelNormBound` is at most `ε^{-1}` times the right-hand side of the
triangular FTC. -/
theorem flower_kernel_norm_le_triangular (hε : 0 < ε) {R : ℝ} (hR : 0 ≤ R)
    (f : Fin 2 → WienerAlgebra d L)
    (hzero : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode f η ι k = 0)
    (N m n : ℕ) (hm : 1 ≤ m) (η : Fin 2) (ι : ℤˣ) (η𝔣 : Fin 2) (ι𝔣 : ℤˣ) (δ : ℝ) :
    ⨆ t ∈ Icc (0 : ℝ) (δ * ε⁻¹), ∫⁻ t𝔣 in Icc (0 : ℝ) t, ⨆ (k : Fin d → ℤ) (k𝔣 : Fin d → ℤ),
        ‖flowerKernelSum ε Q f N m n hm η ι η𝔣 ι𝔣 t t𝔣 k k𝔣‖ₑ ≤
      ENNReal.ofReal ε⁻¹ * ((∫⁻ τ in Icc (0 : ℝ) δ, ⨆ (k : Fin d → ℤ) (z : Fin d → ℤ),
          ‖flowerKernelSum ε Q f N m n hm η ι η𝔣 ι𝔣 (ε⁻¹ * τ) (ε⁻¹ * τ) k z‖ₑ) +
        ∫⁻ τ in Icc (0 : ℝ) δ, ∫⁻ s in Icc τ δ, ⨆ (k : Fin d → ℤ) (z : Fin d → ℤ),
          ‖∑ F ∈ flowerTreesLeavesSC N m n ι η ι𝔣 η𝔣, F.derivKernel ε Q f hm s τ k z‖ₑ) := by
  rw [iSup_lintegral_flowerKernelSum_eq ε Q hε f N m n hm η ι η𝔣 ι𝔣 δ]
  gcongr
  exact flower_triangular_ftc ε Q hε hR f hzero N m n hm η ι η𝔣 ι𝔣 δ

end Flower

end WaveTurbulence
