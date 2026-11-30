/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.SimplexLaplace
public import Mathlib.Analysis.Fourier.Inversion

/-!
# The resolvent identity: Laplace inversion via Fourier inversion

Lemma 3.3 for the recursively defined simplex integrals `F_n(α)`. For `n ≥ 1`, `α ∈ ℝⁿ`,
`ν > 0` and `t ≥ 0`,
`F_n(α)(t) = (e^{νt}/2π) ∫_ℝ e^{-iξt}(ν - iξ)⁻¹ ∏_{i=1}^n (ν - i(ξ + ∑_{j ≥ i} α_j))⁻¹ dξ`
(`resolvent_simplexRec`).

The paper proves this by Laplace inversion along `Re z = ν`. Mathlib has no Laplace
inversion theorem, so we apply Mathlib's Fourier inversion theorem to
`g(s) = 1_{s > 0} e^{-νs} F_n(α)(s)`. Its Fourier transform is the Laplace transform at
`ν + 2πiw` (`laplace_simplexRec`). That transform is integrable because it decays like `|w|^{-2}`
when `n ≥ 1`. The substitution `ξ = -2πw` then gives the stated formula.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Complex
open scoped Topology FourierTransform Real

namespace WaveTurbulence

variable {n : ℕ}

/-- The Laplace symbol `z⁻¹ ∏_i (z - i∑_{j ≥ i} α_j)⁻¹`. -/
def laplaceSymbol (α : Fin n → ℝ) (z : ℂ) : ℂ := z⁻¹ * ∏ i, (z - I * tailSum α i)⁻¹

/-- `|ν + i(2πw - β)| ≥ 2πν/(2π + ν + |β|) · (1 + |w|)`. -/
theorem norm_inv_shift_le {ν : ℝ} (hν : 0 < ν) (β w : ℝ) :
    ‖((ν : ℂ) + 2 * π * I * w - I * β)⁻¹‖ ≤ (2 * π + ν + |β|) / (2 * π * ν) * (1 + |w|)⁻¹ := by
  set z : ℂ := (ν : ℂ) + 2 * π * I * w - I * β with hz
  have hre : z.re = ν := by simp [hz]
  have him : z.im = 2 * π * w - β := by simp [hz]
  set m := max ν |2 * π * w - β| with hm
  have hzm : m ≤ ‖z‖ := by
    refine max_le ?_ ?_
    · rw [← hre]
      exact (le_abs_self _).trans (abs_re_le_norm z)
    · rw [← him]
      exact abs_im_le_norm z
  have hm1 : ν ≤ m := le_max_left _ _
  have hm2 : |2 * π * w - β| ≤ m := le_max_right _ _
  have hπ := Real.pi_pos
  have hkey : 2 * π * ν * (1 + |w|) ≤ (2 * π + ν + |β|) * m := by
    have h1 : 2 * π * |w| - |β| ≤ |2 * π * w - β| := by
      have := abs_sub_abs_le_abs_sub (2 * π * w) β
      rwa [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at this
    nlinarith [abs_nonneg β, abs_nonneg w]
  have hmpos : 0 < m := hν.trans_le hm1
  rw [norm_inv]
  calc ‖z‖⁻¹ ≤ m⁻¹ := inv_anti₀ hmpos hzm
    _ = 1 / m := (one_div m).symm
    _ ≤ (2 * π + ν + |β|) / (2 * π * ν * (1 + |w|)) := by
        rw [div_le_div_iff₀ hmpos (by positivity)]
        linarith [hkey]
    _ = (2 * π + ν + |β|) / (2 * π * ν) * (1 + |w|)⁻¹ := by
        field_simp

theorem norm_inv_shift_le' {ν : ℝ} (hν : 0 < ν) (β w : ℝ) :
    ‖((ν : ℂ) + 2 * π * I * w - I * β)⁻¹‖ ≤ ν⁻¹ := by
  rw [norm_inv]
  refine inv_anti₀ hν ?_
  have := abs_re_le_norm ((ν : ℂ) + 2 * π * I * w - I * β)
  simp only [add_re, ofReal_re, mul_re, re_ofNat, im_ofNat, ofReal_im, I_re, I_im,
    sub_re] at this
  simp at this
  linarith [le_abs_self ν]

/-- The Laplace symbol along `Re z = ν` decays like `(1 + w²)⁻¹` when `n ≥ 1`. -/
theorem norm_laplaceSymbol_le {ν : ℝ} (hν : 0 < ν) (α : Fin (n + 1) → ℝ) :
    ∃ C, ∀ w : ℝ, ‖laplaceSymbol α ((ν : ℂ) + 2 * π * I * w)‖ ≤ C * (1 + w ^ 2)⁻¹ := by
  set c₀ := (2 * π + ν) / (2 * π * ν)
  set c₁ := (2 * π + ν + |tailSum α 0|) / (2 * π * ν)
  refine ⟨c₀ * c₁ * (ν⁻¹) ^ n, fun w ↦ ?_⟩
  have hπ := Real.pi_pos
  have h0 : ‖((ν : ℂ) + 2 * π * I * w)⁻¹‖ ≤ c₀ * (1 + |w|)⁻¹ := by
    have := norm_inv_shift_le hν 0 w
    simpa [c₀] using this
  have h1 := norm_inv_shift_le hν (tailSum α 0) w
  have hrest : ∏ i : Fin n, ‖((ν : ℂ) + 2 * π * I * w - I * tailSum α i.succ)⁻¹‖ ≤
      (ν⁻¹) ^ n := by
    calc ∏ i : Fin n, ‖((ν : ℂ) + 2 * π * I * w - I * tailSum α i.succ)⁻¹‖
        ≤ ∏ _i : Fin n, ν⁻¹ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ norm_inv_shift_le' hν _ _
      _ = (ν⁻¹) ^ n := by simp
  have hw : (1 + |w|)⁻¹ * (1 + |w|)⁻¹ ≤ (1 + w ^ 2)⁻¹ := by
    rw [← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    nlinarith [abs_nonneg w, sq_abs w]
  rw [laplaceSymbol, norm_mul, Fin.prod_univ_succ, norm_mul, norm_prod]
  calc ‖((ν : ℂ) + 2 * π * I * w)⁻¹‖ *
        (‖((ν : ℂ) + 2 * π * I * w - I * tailSum α 0)⁻¹‖ *
          ∏ i : Fin n, ‖((ν : ℂ) + 2 * π * I * w - I * tailSum α i.succ)⁻¹‖)
      ≤ (c₀ * (1 + |w|)⁻¹) * ((c₁ * (1 + |w|)⁻¹) * (ν⁻¹) ^ n) := by
        gcongr
    _ = c₀ * c₁ * (ν⁻¹) ^ n * ((1 + |w|)⁻¹ * (1 + |w|)⁻¹) := by ring
    _ ≤ c₀ * c₁ * (ν⁻¹) ^ n * (1 + w ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left hw (by positivity)

theorem continuous_laplaceSymbol {ν : ℝ} (hν : 0 < ν) (α : Fin n → ℝ) :
    Continuous fun w : ℝ ↦ laplaceSymbol α ((ν : ℂ) + 2 * π * I * w) := by
  have hne : ∀ (β w : ℝ), (ν : ℂ) + 2 * π * I * w - I * β ≠ 0 := fun β w h ↦ by
    have := congrArg Complex.re h
    simp at this
    linarith
  unfold laplaceSymbol
  refine Continuous.mul ?_ (continuous_finsetProd _ fun i _ ↦ ?_)
  · refine Continuous.inv₀ (by fun_prop) fun w ↦ ?_
    simpa using hne 0 w
  · exact Continuous.inv₀ (by fun_prop) fun w ↦ hne _ w

/-- The damped, cut-off simplex integral `g(s) = 1_{s>0} e^{-νs} F_n(α)(s)`. -/
def dampedSimplex (α : Fin n → ℝ) (ν : ℝ) : ℝ → ℂ :=
  (Ioi (0 : ℝ)).indicator fun s ↦ Complex.exp (-(ν : ℂ) * s) * simplexRec n α s

theorem integrable_dampedSimplex (α : Fin n → ℝ) {ν : ℝ} (hν : 0 < ν) :
    Integrable (dampedSimplex α ν) := by
  rw [dampedSimplex, integrable_indicator_iff measurableSet_Ioi]
  exact integrableOn_exp_mul_of_norm_le (z := ν) (by simpa using hν)
    (continuous_simplexRec n α) (C := 1 / n.factorial) (k := n)
    fun s hs ↦ by rw [one_div_mul_eq_div]; exact norm_simplexRec_le n α hs

theorem fourier_dampedSimplex (α : Fin n → ℝ) {ν : ℝ} (hν : 0 < ν) (w : ℝ) :
    𝓕 (dampedSimplex α ν) w = laplaceSymbol α ((ν : ℂ) + 2 * π * I * w) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hpt : ∀ s : ℝ, Complex.exp (↑(-2 * π * s * w) * I) • dampedSimplex α ν s =
      (Ioi (0 : ℝ)).indicator (fun s : ℝ ↦
        Complex.exp (-((ν : ℂ) + 2 * π * I * w) * s) * simplexRec n α s) s := by
    intro s
    by_cases hs : s ∈ Ioi (0 : ℝ)
    · rw [dampedSimplex, indicator_of_mem hs, indicator_of_mem hs, smul_eq_mul, ← mul_assoc,
        ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · rw [dampedSimplex, indicator_of_notMem hs, indicator_of_notMem hs, smul_zero]
  simp_rw [hpt]
  rw [integral_indicator measurableSet_Ioi, laplace_simplexRec n α (by simpa using hν)]
  rfl

theorem continuousAt_dampedSimplex (hn : 1 ≤ n) (α : Fin n → ℝ) {ν : ℝ} (hν : 0 < ν) {t : ℝ}
    (ht : 0 ≤ t) :
    ContinuousAt (dampedSimplex α ν) t := by
  have hcont : Continuous fun s : ℝ ↦ Complex.exp (-(ν : ℂ) * s) * simplexRec n α s :=
    (by fun_prop : Continuous fun s : ℝ ↦ Complex.exp (-(ν : ℂ) * s)).mul
      (continuous_simplexRec n α)
  rcases ht.lt_or_eq with ht | rfl
  · refine hcont.continuousAt.congr ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [dampedSimplex, indicator_of_mem hs]
  · have h0 : dampedSimplex α ν 0 = 0 := by
      rw [dampedSimplex, indicator_of_notMem (s := Ioi (0 : ℝ)) (by simp)]
    rw [ContinuousAt, h0]
    have hbound : Tendsto (fun s : ℝ ↦ |s| ^ n / n.factorial) (𝓝 0) (𝓝 0) := by
      have := ((continuous_abs.pow n).div_const (n.factorial : ℝ)).tendsto 0
      simpa [zero_pow (Nat.one_le_iff_ne_zero.mp hn)] using this
    refine squeeze_zero_norm (fun s ↦ ?_) hbound
    by_cases hs : s ∈ Ioi (0 : ℝ)
    · rw [dampedSimplex, indicator_of_mem hs, norm_mul, Complex.norm_exp]
      have hre : (-(ν : ℂ) * s).re = -ν * s := by simp
      rw [hre, abs_of_pos hs]
      calc Real.exp (-ν * s) * ‖simplexRec n α s‖ ≤ 1 * (s ^ n / n.factorial) := by
            refine mul_le_mul ?_ (norm_simplexRec_le n α (le_of_lt hs)) (norm_nonneg _)
              zero_le_one
            rw [Real.exp_le_one_iff]
            nlinarith [show (0 : ℝ) < s from hs]
        _ = s ^ n / n.factorial := one_mul _
    · rw [dampedSimplex, indicator_of_notMem hs, norm_zero]
      positivity

/-- **Resolvent identity** for the recursively defined simplex integrals: for `n ≥ 1`, `ν > 0`
and `t ≥ 0`,
`F_n(α)(t) = (e^{νt}/2π) ∫_ℝ e^{-iξt} (ν - iξ)⁻¹ ∏_i (ν - i(ξ + ∑_{j ≥ i} α_j))⁻¹ dξ`. -/
theorem resolvent_simplexRec (hn : 1 ≤ n) (α : Fin n → ℝ) {ν : ℝ} (hν : 0 < ν) {t : ℝ}
    (ht : 0 ≤ t) :
    simplexRec n α t = ((Real.exp (ν * t) / (2 * π) : ℝ) : ℂ) *
      ∫ ξ : ℝ, Complex.exp (-I * ξ * t) * ((ν : ℂ) - I * ξ)⁻¹ *
        ∏ i, ((ν : ℂ) - I * (ξ + tailSum α i))⁻¹ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hint := integrable_dampedSimplex α hν
  have h𝓕 : 𝓕 (dampedSimplex α ν) = fun w : ℝ ↦ laplaceSymbol α ((ν : ℂ) + 2 * π * I * w) :=
    funext (fourier_dampedSimplex α hν)
  have hint' : Integrable (𝓕 (dampedSimplex α ν)) := by
    rw [h𝓕]
    obtain ⟨C, hC⟩ := norm_laplaceSymbol_le hν α
    exact (integrable_inv_one_add_sq.const_mul C).mono'
      (continuous_laplaceSymbol hν α).aestronglyMeasurable (Filter.Eventually.of_forall hC)
  have hinv := hint.fourierInv_fourier_eq hint' (continuousAt_dampedSimplex hn α hν ht)
  have hg : dampedSimplex α ν t = Complex.exp (-(ν : ℂ) * t) * simplexRec (m + 1) α t := by
    rcases ht.lt_or_eq with ht' | rfl
    · rw [dampedSimplex, indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht')]
    · rw [dampedSimplex, indicator_of_notMem (s := Ioi (0 : ℝ)) (by simp),
        simplexRec_succ_zero, mul_zero]
  rw [hg, Real.fourierInv_eq', h𝓕] at hinv
  -- substitute `w = -ξ/(2π)`
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  set f : ℝ → ℂ := fun w ↦ Complex.exp (↑(2 * π * inner ℝ w t) * I) •
    laplaceSymbol α ((ν : ℂ) + 2 * π * I * w) with hf
  have hsub := Measure.integral_comp_mul_left f (-(2 * π)⁻¹)
  rw [inv_neg, inv_inv, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hsub
  have hfξ : ∀ ξ : ℝ, f (-(2 * π)⁻¹ * ξ) = Complex.exp (-I * ξ * t) * ((ν : ℂ) - I * ξ)⁻¹ *
      ∏ i, ((ν : ℂ) - I * (ξ + tailSum α i))⁻¹ := by
    intro ξ
    simp only [hf, laplaceSymbol, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    have harg : (ν : ℂ) + 2 * π * I * ↑(-(2 * π)⁻¹ * ξ) = (ν : ℂ) - I * ξ := by
      push_cast
      field_simp
      ring
    have hexp : (↑(2 * π * (t * (-(2 * π)⁻¹ * ξ))) : ℂ) * I = -I * ξ * t := by
      push_cast
      field_simp
    rw [harg, hexp, ← mul_assoc]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1
    ring
  simp_rw [hfξ] at hsub
  have hfeq : (fun w : ℝ ↦ Complex.exp (↑(2 * π * inner ℝ w t) * I) •
      laplaceSymbol α ((ν : ℂ) + 2 * π * I * w)) = f := rfl
  rw [hfeq, ← inv_smul_eq_iff₀ hπ] at hsub
  rw [← hsub] at hinv
  have hexp : Complex.exp ((ν : ℂ) * t) * Complex.exp (-(ν : ℂ) * t) = 1 := by
    rw [← Complex.exp_add]
    simp
  calc simplexRec (m + 1) α t
      = Complex.exp ((ν : ℂ) * t) * (Complex.exp (-(ν : ℂ) * t) * simplexRec (m + 1) α t) := by
        rw [← mul_assoc, hexp, one_mul]
    _ = _ := by
        rw [← hinv, Complex.real_smul]
        push_cast
        ring

end WaveTurbulence
