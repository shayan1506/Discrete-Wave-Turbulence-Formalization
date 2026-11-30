/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.EffectiveWellposed
public import WaveTurbulence.EffectiveCoeff

/-!
# The effective system and its Taylor series in `C([0,δ], X)`

`X = {(u⁰, u¹, u^×) ∈ B³ : u⁰, u¹ real-valued}` is the library's form of the space `X_eff` of
Section 1.2.2. The results of `EffectiveSystem`, `EffectiveCoeff` and `EffectiveWellposed` live in
`C([0,δ], B)³`: `effectiveSystemWellposed` (existence, the `2M_*` bound, uniqueness among all
`C([0,δ],B)³` solutions) and `hasSum_effCoeff`. This module adds the statements in `X` that
Proposition 4.1 makes.

## Real-valuedness of the diagonal components

The `B³` solution takes values in `X` when `M ∈ X`, i.e. when `M^{0,0}` and `M^{1,1}` are
real-valued. At a fixed `ξ`, `Im ∂ₜρ^η(t,ξ) = 2 Im ρ^η(t,ξ) A(t,ξ)` with `A` real
and `|A| ≤ 2‖Q^η‖ B²` (`B` a bound of `‖ρ^×(t)‖₁` on `[0,δ]`), so pointwise Gronwall gives
`Im ρ^η(·,ξ) ≡ 0` (`IsMSSolutionLib.im_eq_zero`).

## Absolute convergence of the Taylor series

Proposition 4.1 states that `ρ = ∑_{n≥0} ρ_n` converges absolutely in `C([0,δ], X_eff)` and is the
unique solution of eq. (4.2) in that space. Here this reads: every `ρ_n` is continuous on `[0,δ]`
with values in `X`; `∑ₙ sup_{t∈[0,δ]} ‖ρ_n(t)‖ < ∞` (the norm of `C([0,δ],X)` is the sup over
`[0,δ]` of the maximum norm of `B³`); the partial sums converge uniformly on `[0,δ]`; the sum is
the given solution, which lies in `X` and is the unique `C([0,δ],B)³` solution. The smallness of
`δ` takes the form `16KM_*²δ ≤ 1` of `hasSum_effCoeff`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Set

set_option autoImplicit false

namespace WaveTurbulence

variable {d : ℕ}

/-! ### Real-valuedness of the diagonal components -/

/-- `Im F^η(u, w)(ξ) = 2 Im u(ξ) ∑_{l ∈ {0,1}} ∫∫ Im(Q^η(slice) \bar w(-ξ₁) \bar w(-ξ₂))`: the
`l ≥ 2` terms of the diagonal field of (MS) are real. -/
theorem im_msDiagField (Q : Fin 2 → Multiplier d) (η : Fin 2) (u w : (Fin d → ℝ) → ℂ)
    (ξ : Fin d → ℝ) :
    (msDiagField Q η u w ξ).im = 2 * ((u ξ).im * ∑ l ∈ ({0, 1} : Finset (Fin 6)),
      ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
        (Q η (msSlice l p.1 p.2 ξ) * conj (w (-p.1)) * conj (w (-p.2))).im) := by
  simp only [msDiagField, Complex.mul_im, Complex.add_im, Complex.im_sum, Complex.ofReal_im,
    Complex.ofReal_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, mul_zero, add_zero, zero_add,
    Finset.sum_const_zero, Finset.mul_sum]

/-- The real coefficient of `Im ρ^η` is bounded by `‖Q^η‖ B²` when `‖w‖₁ ≤ B`. -/
theorem realAux_abs_integral_le (Q : Fin 2 → Multiplier d) (η : Fin 2) (l : Fin 6)
    {w : (Fin d → ℝ) → ℂ} (hw : Integrable w) {B : ℝ} (hwB : ∫ x, ‖w x‖ ≤ B)
    (ξ : Fin d → ℝ) :
    |∫ p : (Fin d → ℝ) × (Fin d → ℝ), (Q η (msSlice l p.1 p.2 ξ) *
      conj (crossOrient η w (-p.1)) * conj (crossOrient η w (-p.2))).im| ≤ ‖Q η‖ * B ^ 2 := by
  have hwn : Integrable fun x ↦ ‖w (-x)‖ := hw.comp_neg.norm
  have hwn' : ∫ x, ‖w (-x)‖ = ∫ x, ‖w x‖ := integral_norm_comp_neg w
  have hAw : 0 ≤ ∫ x, ‖w x‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have hB2 : (∫ x, ‖w x‖) * (∫ x, ‖w x‖) ≤ B ^ 2 := by nlinarith
  have hI := supAux_norm_integral_le (C := ‖Q η‖) (F := fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
    (Q η (msSlice l p.1 p.2 ξ) * conj (crossOrient η w (-p.1)) *
      conj (crossOrient η w (-p.2))).im) hwn hwn fun p ↦ by
    rw [Real.norm_eq_abs]
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj, supAux_norm_crossOrient,
      supAux_norm_crossOrient, mul_assoc]
    exact mul_le_mul_of_nonneg_right ((Q η).norm_coe_le_norm _) (by positivity)
  rw [hwn', Real.norm_eq_abs] at hI
  exact hI.trans (mul_le_mul_of_nonneg_left hB2 (norm_nonneg _))

/-- **The solution takes values in `X`**: if `M^{0,0}` and `M^{1,1}` are real-valued, every
solution of (MS) in `C([0,δ],B)³` has real-valued `ρ⁰` and `ρ¹` on `[0,δ]`. -/
theorem IsMSSolutionLib.im_eq_zero {Q : Fin 2 → Multiplier d}
    {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ} {δ : ℝ}
    {ρ : Fin 2 → ℝ → (Fin d → ℝ) → ℂ} {ρx : ℝ → (Fin d → ℝ) → ℂ}
    (h : IsMSSolutionLib Q M δ ρ ρx) (hMr : ∀ η ξ, (M η η ξ).im = 0) :
    ∀ t ∈ Icc 0 δ, ∀ η ξ, (ρ η t ξ).im = 0 := by
  intro t ht η ξ
  obtain ⟨B, hB⟩ := supAux_exists_integral_norm_le h.continuous_cross
  have hderiv : ∀ s ∈ Icc 0 δ, HasDerivWithinAt (fun τ ↦ (ρ η τ ξ).im)
      (msDiagField Q η (ρ η s) (crossOrient η (ρx s)) ξ).im (Icc 0 δ) s := fun s hs ↦ by
    have := (Complex.imCLM.hasFDerivAt (x := ρ η s ξ)).comp_hasDerivWithinAt s
      (h.hasDerivWithinAt_diag η ξ s hs)
    simpa [Function.comp_def] using this
  have hcont : ContinuousOn (fun τ ↦ (ρ η τ ξ).im) (Icc 0 δ) := fun s hs ↦
    (hderiv s hs).continuousWithinAt
  have hbound : ∀ s ∈ Ico 0 δ, ‖(msDiagField Q η (ρ η s) (crossOrient η (ρx s)) ξ).im‖ ≤
      4 * (‖Q η‖ * B ^ 2) * ‖(ρ η s ξ).im‖ + 0 := by
    intro s hs
    obtain ⟨hi, hiB⟩ := hB s (Ico_subset_Icc_self hs)
    rw [im_msDiagField, Real.norm_eq_abs, Real.norm_eq_abs, add_zero]
    have hsum : |∑ l ∈ ({0, 1} : Finset (Fin 6)), ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
        (Q η (msSlice l p.1 p.2 ξ) * conj (crossOrient η (ρx s) (-p.1)) *
          conj (crossOrient η (ρx s) (-p.2))).im| ≤ 2 * (‖Q η‖ * B ^ 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ _ fun l _ ↦
        realAux_abs_integral_le Q η l hi hiB ξ).trans_eq ?_
      rw [show ({0, 1} : Finset (Fin 6)).card = 2 from rfl, nsmul_eq_mul]
      norm_num
    rw [abs_mul, abs_mul, abs_two]
    calc 2 * (|(ρ η s ξ).im| * |∑ l ∈ ({0, 1} : Finset (Fin 6)), ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
          (Q η (msSlice l p.1 p.2 ξ) * conj (crossOrient η (ρx s) (-p.1)) *
            conj (crossOrient η (ρx s) (-p.2))).im|)
        ≤ 2 * (|(ρ η s ξ).im| * (2 * (‖Q η‖ * B ^ 2))) := by gcongr
      _ = 4 * (‖Q η‖ * B ^ 2) * |(ρ η s ξ).im| := by ring
  have h0 : ‖(ρ η 0 ξ).im‖ ≤ 0 := by
    rw [h.initial_diag η, hMr η ξ, norm_zero]
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hcont
    (fun s hs ↦ (hderiv s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs)) h0 hbound t ht
  rw [gronwallBound_ε0_δ0] at hgr
  exact norm_le_zero_iff.1 hgr

/-! ### The Taylor coefficients lie in `X` -/

/-- The functional `u ↦ Im u^η(ξ)` on `B³`; `X` is the intersection of the kernels. -/
def imDiagCLM (η : Fin 2) (ξ : Fin d → ℝ) : EffSpace d →L[ℝ] ℝ :=
  Complex.imCLM.comp ((BSpace.evalCLM ξ).comp ((ContinuousLinearMap.proj η).comp
    (ContinuousLinearMap.fst ℝ (Fin 2 → BSpace d) (BSpace d))))

theorem imDiagCLM_apply (η : Fin 2) (ξ : Fin d → ℝ) (u : EffSpace d) :
    imDiagCLM η ξ u = ((u.1 η) ξ).im := rfl

/-- `ℬ(u,v,w)^η` is real-valued when `w^η` is (the `l ≥ 2` terms are real; the `l ≤ 1` terms are
`w^η(ξ)` times a real number). -/
theorem imDiagCLM_effTri (Q : Fin 2 → Multiplier d)
    (hQ : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p) (u v w : EffSpace d) (η : Fin 2)
    (ξ : Fin d → ℝ) (hw : imDiagCLM η ξ w = 0) : imDiagCLM η ξ (effTri Q hQ u v w) = 0 := by
  rw [imDiagCLM_apply] at hw ⊢
  change (effDiagTri Q η u.toFun v.toFun w.toFun ξ).im = 0
  simp [effDiagTri, EffSpace.toFun, hw]

/-- A Bochner integral of `X`-valued paths is in `X` (coordinatewise; `0` if not integrable). -/
theorem imDiagCLM_intervalIntegral {F : ℝ → EffSpace d} {a b : ℝ} (η : Fin 2) (ξ : Fin d → ℝ)
    (hF : ∀ s, imDiagCLM η ξ (F s) = 0) : imDiagCLM η ξ (∫ s in a..b, F s) = 0 := by
  by_cases hi : IntervalIntegrable F volume a b
  · rw [← (imDiagCLM η ξ).intervalIntegral_comp_comm hi]
    simp [hF]
  · rw [intervalIntegral.integral_undef hi, map_zero]

/-- Every Taylor coefficient `ρ_n(t)` lies in `X` when `ρ_0 = M₀ ∈ X` (all `t`). -/
theorem imDiagCLM_effCoeff (Q : Fin 2 → Multiplier d)
    (hQ : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p) (M₀ : EffSpace d)
    (hM₀ : ∀ η ξ, imDiagCLM η ξ M₀ = 0) (n : ℕ) :
    ∀ t η ξ, imDiagCLM η ξ (effCoeff Q hQ M₀ n t) = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases n with _ | n
  · intro t η ξ
    rw [effCoeffAux_zero]
    exact hM₀ η ξ
  · intro t η ξ
    rw [effCoeffAux_succ, map_sum]
    refine Finset.sum_eq_zero fun p hp ↦ imDiagCLM_intervalIntegral η ξ fun s ↦ ?_
    have h2 : p 2 < n + 1 := by
      have := effCoeffAux_sum_eq hp
      omega
    exact imDiagCLM_effTri Q hQ _ _ _ η ξ (ih (p 2) h2 s η ξ)

/-! ### Absolute convergence in `C([0,δ], X)` -/

/-- **The Taylor series converges absolutely in `C([0,δ], X)`** (Proposition 4.1): for `δ > 0`
with `16KM_*²δ ≤ 1` and `M ∈ X` (`M^{0,0}, M^{1,1}` real-valued),
* every `ρ_n` is in `C([0,δ],X)`: continuous on `[0,δ]` into `B³`, with real `ρ_n⁰, ρ_n¹`;
* `∑ₙ sup_{t ∈ [0,δ]} ‖ρ_n(t)‖ < ∞` (absolute convergence in the norm of `C([0,δ],X)`; each sup
  is over a nonempty bounded set, so it is the genuine supremum);
* `∑_{n<N} ρ_n → ∑ₙ ρ_n` uniformly on `[0,δ]` in `B³`;
* the sum is the solution `ρ`, which lies in `X` and is the unique solution in `C([0,δ],B)³`. -/
theorem effective_series_converges_in_X (Q : Fin 2 → Multiplier d)
    (hQ : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) (hMd : ∀ η, MemW1InfW11 (M η η))
    (hMx : MemW1InfW11 (M 0 1)) (hMr : ∀ η ξ, (M η η ξ).im = 0) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ u v w : EffSpace d, ‖effTri Q hQ u v w‖ ≤ K * ‖u‖ * ‖v‖ * ‖w‖)
    {δ : ℝ} (hδ : 0 < δ) (hδK : 16 * K * (max 1 ‖effInit M hMd hMx‖) ^ 2 * δ ≤ 1)
    {ρ : Fin 2 → ℝ → (Fin d → ℝ) → ℂ} {ρx : ℝ → (Fin d → ℝ) → ℂ}
    (hρ : IsMSSolutionLib Q M δ ρ ρx) :
    (∀ n, ContinuousOn (effCoeff Q hQ (effInit M hMd hMx) n) (Icc 0 δ) ∧
      ∀ t ∈ Icc 0 δ, ∀ η ξ, ((effCoeff Q hQ (effInit M hMd hMx) n t).1 η ξ).im = 0) ∧
    (∀ n, BddAbove (Set.range fun t : Icc 0 δ ↦ ‖effCoeff Q hQ (effInit M hMd hMx) n t‖)) ∧
    Summable (fun n ↦ ⨆ t : Icc 0 δ, ‖effCoeff Q hQ (effInit M hMd hMx) n t‖) ∧
    TendstoUniformlyOn
      (fun N t ↦ ∑ n ∈ Finset.range N, effCoeff Q hQ (effInit M hMd hMx) n t)
      (fun t ↦ ∑' n, effCoeff Q hQ (effInit M hMd hMx) n t) atTop (Icc 0 δ) ∧
    (∀ t ∈ Icc 0 δ,
      (∀ η, ⇑((∑' n, effCoeff Q hQ (effInit M hMd hMx) n t).1 η) = ρ η t) ∧
      ⇑(∑' n, effCoeff Q hQ (effInit M hMd hMx) n t).2 = ρx t ∧
      ∀ η ξ, (ρ η t ξ).im = 0) ∧
    ∀ (ρ' : Fin 2 → ℝ → (Fin d → ℝ) → ℂ) (ρx' : ℝ → (Fin d → ℝ) → ℂ),
      IsMSSolutionLib Q M δ ρ' ρx' → ∀ t ∈ Icc 0 δ, (∀ η, ρ' η t = ρ η t) ∧ ρx' t = ρx t := by
  set Ms := max 1 ‖effInit M hMd hMx‖ with hMs_def
  set M₀ := effInit M hMd hMx with hM₀_def
  have hMs0 : 0 ≤ Ms := zero_le_one.trans (le_max_left _ _)
  set q := 8 * K * Ms ^ 2 * δ with hq_def
  have hq0 : 0 ≤ q := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK0) (sq_nonneg _)) hδ.le
  have hq1 : q < 1 := by
    have : q ≤ 1 / 2 := by rw [hq_def]; linarith
    linarith
  have hr0 : 0 ≤ K * Ms ^ 2 * δ := mul_nonneg (mul_nonneg hK0 (sq_nonneg _)) hδ.le
  have hcb := fun n ↦ effCoeffAux_main Q hQ M₀ (Ms := Ms) (Z := ∅) (le_max_right _ _) hK0 hK
    hδ.le (fun ξ hξ ↦ absurd hξ (Set.notMem_empty ξ)) n
  have hgeo : ∀ n, ∀ s ∈ Icc 0 δ, ‖effCoeff Q hQ M₀ n s‖ ≤ Ms * q ^ n := fun n s hs ↦ by
    calc _ ≤ Ms * (K * Ms ^ 2 * δ) ^ n * ternCatalan n := ((hcb n).2 s hs).2
      _ ≤ Ms * (K * Ms ^ 2 * δ) ^ n * 8 ^ n :=
          mul_le_mul_of_nonneg_left (ternCatalan_le n) (mul_nonneg hMs0 (pow_nonneg hr0 n))
      _ = Ms * q ^ n := by rw [hq_def, mul_pow]; ring
  have hgsum : Summable fun n ↦ Ms * q ^ n :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left Ms
  have hM₀X : ∀ η ξ, imDiagCLM η ξ M₀ = 0 := fun η ξ ↦ hMr η ξ
  have : Nonempty (Icc (0 : ℝ) δ) := ⟨⟨0, le_rfl, hδ.le⟩⟩
  refine ⟨fun n ↦ ⟨(hcb n).1, fun t _ η ξ ↦ imDiagCLM_effCoeff Q hQ M₀ hM₀X n t η ξ⟩,
    fun n ↦ ⟨Ms * q ^ n, by rintro _ ⟨t, rfl⟩; exact hgeo n t t.2⟩, ?_,
    tendstoUniformlyOn_tsum_nat hgsum fun n t ht ↦ hgeo n t ht, fun t ht ↦ ?_,
    fun ρ' ρx' h' t ht ↦ IsMSSolutionLib.unique hQ hρ h' t ht⟩
  · refine Summable.of_nonneg_of_le (fun n ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ciSup_le fun t ↦ hgeo n t t.2) hgsum
  · obtain ⟨-, h1, h2, -⟩ := hasSum_effCoeff Q hQ M hMd hMx hK0 hK hδ hδK hρ t ht
    exact ⟨h1, h2, hρ.im_eq_zero hMr t ht⟩

end WaveTurbulence
