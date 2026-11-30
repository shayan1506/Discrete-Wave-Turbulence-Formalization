/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.XiIntegrals
public import WaveTurbulence.ResolventIntegrals
public import WaveTurbulence.DyadicResolvent
public import WaveTurbulence.OrderSimplex

/-!
# The `ξ`-analysis of the flower-couple kernel estimates

The contour integrals of the library's proof of Proposition 3.24 (flower-kernel estimate): the
integrals over `ξ` in the pinned resolvent representation, with the dampings `ν = s/δ` of the
nonempty time blocks; the same analysis serves for the time derivatives of the flower kernels.
The paper's counterparts are the small and the large contour bounds, eqs. (3.65) and (3.66).

The split of the library's proof of Proposition 3.16 (`X = ε^{-2}`, `|tailPhase| ≤ X/2`) does not
transfer: the stem phases grow with the unrestricted flower momentum `k_𝔣`. Instead each block is
cut at `|ξ_a| = ν_a ε^{-θh/2}`, and the tail bound is uniform in the phase shift (the paper cuts
at `max{|ξ|,|ξ'|} = (n/(2δ)) ε^{-2θg}`).

## One-dimensional estimates (`ν > 0`, `c ∈ ℝ` arbitrary)

* `lintegral_Icc_inv_norm_resolvent_le`: `∫_{|ξ| ≤ X} |ν - iξ|^{-1} ≤ 4 log(1 + X/ν)` (the
  logarithmic factor in eq. (3.65)).
* `lintegral_compl_resolvent_mul_le`:
  `∫_{|ξ| > X} |ν - iξ|^{-1} |ν - i(ξ + c)|^{-1} ≤ √(2π/(Xν))`, uniformly in `c` (the tail
  integral in eq. (3.66)).
* `lintegral_resolvent_mul_le`: `∫_ℝ |ν - iξ|^{-1} |ν - i(ξ + c)|^{-1} ≤ π/ν` (the full-line
  integral in eq. (3.66)).

The Cauchy–Schwarz step of eq. (3.66) is replaced by the pointwise AM–GM inequality
`ab ≤ (t a² + b²/t)/2` with the optimal `t`; this gives exactly the Cauchy–Schwarz constants.

## The block split (positive complexity)

`ι` indexes the nonempty time blocks (at most four; `ι` may be empty), `ξ ∈ ℝ^ι`.
* `lintegral_blockSplit_le`: central box `∏_a [-X_a, X_a]` plus the union of the complementary
  regions `{|ξ_a| > X_a}`, for a generic `[0,∞]`-valued decoration sum `A(ξ)` with the weighted
  class bound `A ≤ F_c` and the retained-resolvent bound
  `A(ξ) ≤ ∑_κ m_κ ∏_a |ν_a - i(ξ_a + c_{a,κ})|^{-1}`.
* `lintegral_blockSplit_gain` (cutoff `ν_a Z²`), `lintegral_blockSplit_eps` (cutoff
  `ν_a ε^{-2γ}`, `γ = θh/4`): the gain `ε^γ = ε^{θh/4}` with the explicit constant
  `xiGainConst q = 8^{q+1} q! + q π^q`.
* `lintegral_sum_blocks_le_eps`: the same, in the decoration-sum form of the class integral, with
  block factors `f_a(κ, ξ_a)`.
* `prod_block_le_retain`: retaining one internal resolvent of a block and bounding the others
  by `ν^{-1}`.

## Comparison with the paper

* The constants are explicit: `Λ = √(2π)` in the tail bound, and `Λ = 4` in the central bound.
* The paper absorbs the logarithmic factor `(1 + g|ln ε|)²` of eq. (3.65) into a power of `ε`.
  Keeping `log(1 + ε^{-θh/2})` instead gives the `θ`-independent constant `8^{q+1} q!`
  (`xiAux_log_pow_le`).
* In the complementary region one internal resolvent is retained in every nonempty block, as the
  factors of `μ` and `μ'` in the proof of eq. (3.66) (otherwise `∫_ℝ |ν - iξ|^{-1} dξ = ∞`). The
  retained-resolvent hypothesis is stated for all blocks.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

namespace FlowerXi

open MeasureTheory Set Real

theorem xiAux_add_abs_le_two_mul_norm (ν ξ : ℝ) :
    ν + |ξ| ≤ 2 * ‖(ν : ℂ) - Complex.I * (ξ : ℂ)‖ := by
  have h1 := le_norm_resolvent ν ξ
  have h2 := abs_le_norm_resolvent ν ξ
  linarith

theorem xiAux_inv_norm_sq (ν ξ : ℝ) :
    ‖(ν : ℂ) - Complex.I * (ξ : ℂ)‖⁻¹ ^ 2 = (ν ^ 2 + ξ ^ 2)⁻¹ := by
  rw [inv_pow, norm_resolvent_sq]

theorem xiAux_continuous_inv_norm {ν : ℝ} (hν : 0 < ν) (c : ℝ) :
    Continuous fun ξ : ℝ ↦ ‖(ν : ℂ) - Complex.I * ((ξ + c : ℝ) : ℂ)‖⁻¹ :=
  Continuous.inv₀ (continuous_const.sub (continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_id.add continuous_const)))).norm
    fun _ ↦ (norm_resolvent_pos hν _).ne'

theorem xiAux_measurable_inv_norm {ν : ℝ} (hν : 0 < ν) :
    Measurable fun ξ : ℝ ↦ ‖(ν : ℂ) - Complex.I * (ξ : ℂ)‖⁻¹ := by
  have := (xiAux_continuous_inv_norm hν 0).measurable
  simpa using this

theorem xiAux_integral_inv_add {ν X : ℝ} (hν : 0 < ν) (hX : 0 ≤ X) :
    ∫ x in (0 : ℝ)..X, (ν + x)⁻¹ = Real.log (1 + X / ν) := by
  rw [intervalIntegral.integral_comp_add_left (fun x ↦ x⁻¹) ν,
    integral_inv_of_pos (by linarith) (by linarith)]
  congr 1
  field_simp
  ring

theorem xiAux_lintegral_Icc_inv_add {ν X : ℝ} (hν : 0 < ν) (hX : 0 ≤ X) :
    ∫⁻ x in Icc 0 X, ENNReal.ofReal ((ν + x)⁻¹) = ENNReal.ofReal (Real.log (1 + X / ν)) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ (ν + x)⁻¹) (Icc 0 X) :=
    ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) fun x hx ↦ by
      have := hx.1
      positivity
  rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_compact isCompact_Icc)
    (ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ by
      have := hx.1
      positivity)]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hX,
    xiAux_integral_inv_add hν hX]

/-- **Central contour mass** (the logarithmic factor of eq. (3.65)):
`∫_{|ξ| ≤ X} dξ / |ν - iξ| ≤ 4 log(1 + X/ν)` for `ν > 0`, `X ≥ 0`. -/
theorem lintegral_Icc_inv_norm_resolvent_le {ν : ℝ} (hν : 0 < ν) {X : ℝ} (hX : 0 ≤ X) :
    ∫⁻ ξ in Icc (-X) X, ENNReal.ofReal ‖(ν : ℂ) - Complex.I * (ξ : ℂ)‖⁻¹ ≤
      ENNReal.ofReal (4 * Real.log (1 + X / ν)) := by
  set h : ℝ → ENNReal := (Icc 0 X).indicator fun x ↦ ENNReal.ofReal ((ν + x)⁻¹)
  have hmeas : Measurable h :=
    (ENNReal.measurable_ofReal.comp ((measurable_const.add measurable_id).inv)).indicator
      measurableSet_Icc
  have hpt : ∀ ξ, (Icc (-X) X).indicator
      (fun ξ ↦ ENNReal.ofReal ‖(ν : ℂ) - Complex.I * (ξ : ℂ)‖⁻¹) ξ ≤ 2 * (h ξ + h (-ξ)) := by
    intro ξ
    by_cases hξ : ξ ∈ Icc (-X) X
    · rw [indicator_of_mem hξ]
      have hpos : 0 < ν + |ξ| := by positivity
      have hle : ‖(ν : ℂ) - Complex.I * (ξ : ℂ)‖⁻¹ ≤ 2 * (ν + |ξ|)⁻¹ := by
        rw [inv_le_comm₀ (norm_resolvent_pos hν ξ) (by positivity), mul_inv, inv_inv]
        have := xiAux_add_abs_le_two_mul_norm ν ξ
        linarith
      refine (ENNReal.ofReal_le_ofReal hle).trans ?_
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      gcongr
      rcases le_total 0 ξ with h0 | h0
      · have hmem : ξ ∈ Icc 0 X := ⟨h0, hξ.2⟩
        rw [abs_of_nonneg h0]
        exact le_add_right (by rw [show h ξ = _ from indicator_of_mem hmem _])
      · have hmem : -ξ ∈ Icc 0 X := ⟨by linarith, by linarith [hξ.1]⟩
        rw [abs_of_nonpos h0]
        exact le_add_left (by rw [show h (-ξ) = _ from indicator_of_mem hmem _])
    · rw [indicator_of_notMem hξ]
      exact bot_le
  rw [← lintegral_indicator measurableSet_Icc]
  calc ∫⁻ ξ, (Icc (-X) X).indicator
        (fun ξ ↦ ENNReal.ofReal ‖(ν : ℂ) - Complex.I * (ξ : ℂ)‖⁻¹) ξ
      ≤ ∫⁻ ξ, 2 * (h ξ + h (-ξ)) := lintegral_mono hpt
    _ = 2 * ((∫⁻ ξ, h ξ) + ∫⁻ ξ, h (-ξ)) := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left hmeas]
    _ = 4 * ∫⁻ ξ, h ξ := by rw [lintegral_neg_eq_self, ← two_mul, ← mul_assoc]; norm_num
    _ = ENNReal.ofReal (4 * Real.log (1 + X / ν)) := by
        rw [lintegral_indicator measurableSet_Icc, xiAux_lintegral_Icc_inv_add hν hX,
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

/-- `∫_ℝ dξ / (ν² + (ξ + c)²) = π/ν`. -/
theorem xiAux_lintegral_inv_sq_add_sq_shift {ν : ℝ} (hν : 0 < ν) (c : ℝ) :
    ∫⁻ ξ : ℝ, ENNReal.ofReal ((ν ^ 2 + (ξ + c) ^ 2)⁻¹) = ENNReal.ofReal (π / ν) := by
  rw [lintegral_add_right_eq_self (fun ξ : ℝ ↦ ENNReal.ofReal ((ν ^ 2 + ξ ^ 2)⁻¹)) c,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_inv_sq_add_sq hν.ne')
      (Filter.Eventually.of_forall fun ξ ↦ by positivity),
    integral_inv_sq_add_sq hν.ne', abs_of_pos hν]

/-- Pointwise AM–GM: `ab ≤ (t a² + b²/t)/2` for `t > 0`. -/
theorem xiAux_mul_le_amgm (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    a * b ≤ t / 2 * a ^ 2 + 1 / (2 * t) * b ^ 2 := by
  have h : 0 ≤ (t * a - b) ^ 2 / (2 * t) := by positivity
  have e : t / 2 * a ^ 2 + 1 / (2 * t) * b ^ 2 - a * b = (t * a - b) ^ 2 / (2 * t) := by
    field_simp
    ring
  linarith

/-- **Full-line contour integral** (as in eq. (3.66)):
`∫_ℝ dξ / (|ν - iξ| |ν - i(ξ + c)|) ≤ π/ν`, uniformly in `c ∈ ℝ`. -/
theorem lintegral_resolvent_mul_le {ν : ℝ} (hν : 0 < ν) (c : ℝ) :
    ∫⁻ ξ : ℝ, ENNReal.ofReal (‖(ν : ℂ) - Complex.I * (ξ : ℂ)‖⁻¹ *
        ‖(ν : ℂ) - Complex.I * ((ξ + c : ℝ) : ℂ)‖⁻¹) ≤ ENNReal.ofReal (π / ν) := by
  have hpt : ∀ ξ : ℝ, ENNReal.ofReal (‖(ν : ℂ) - Complex.I * (ξ : ℂ)‖⁻¹ *
      ‖(ν : ℂ) - Complex.I * ((ξ + c : ℝ) : ℂ)‖⁻¹) ≤
      ENNReal.ofReal (1 / 2) * ENNReal.ofReal ((ν ^ 2 + (ξ + 0) ^ 2)⁻¹) +
        ENNReal.ofReal (1 / 2) * ENNReal.ofReal ((ν ^ 2 + (ξ + c) ^ 2)⁻¹) := by
    intro ξ
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((xiAux_mul_le_amgm _ _ one_pos).trans (le_of_eq ?_))
    rw [xiAux_inv_norm_sq, xiAux_inv_norm_sq, add_zero]
    ring
  have hm : ∀ c' : ℝ, Measurable fun ξ : ℝ ↦ ENNReal.ofReal (1 / 2) *
      ENNReal.ofReal ((ν ^ 2 + (ξ + c') ^ 2)⁻¹) := fun c' ↦
    measurable_const.mul (ENNReal.measurable_ofReal.comp (by fun_prop))
  calc ∫⁻ ξ : ℝ, ENNReal.ofReal (‖(ν : ℂ) - Complex.I * (ξ : ℂ)‖⁻¹ *
        ‖(ν : ℂ) - Complex.I * ((ξ + c : ℝ) : ℂ)‖⁻¹)
      ≤ ∫⁻ ξ : ℝ, (ENNReal.ofReal (1 / 2) * ENNReal.ofReal ((ν ^ 2 + (ξ + 0) ^ 2)⁻¹) +
          ENNReal.ofReal (1 / 2) * ENNReal.ofReal ((ν ^ 2 + (ξ + c) ^ 2)⁻¹)) := lintegral_mono hpt
    _ = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (π / ν) +
          ENNReal.ofReal (1 / 2) * ENNReal.ofReal (π / ν) := by
        rw [lintegral_add_left (hm 0), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          xiAux_lintegral_inv_sq_add_sq_shift hν, xiAux_lintegral_inv_sq_add_sq_shift hν]
    _ = ENNReal.ofReal (π / ν) := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        congr 1
        ring

/-- Tail AM–GM form: for every `t > 0`,
`∫_{|ξ| > X} dξ / (|ν - iξ| |ν - i(ξ + c)|) ≤ t/X + π/(2tν)`. -/
theorem xiAux_lintegral_compl_le_of_pos {ν : ℝ} (hν : 0 < ν) {X : ℝ} (hX : 0 < X) (c : ℝ)
    {t : ℝ} (ht : 0 < t) :
    ∫⁻ ξ in (Icc (-X) X)ᶜ, ENNReal.ofReal (‖(ν : ℂ) - Complex.I * (ξ : ℂ)‖⁻¹ *
        ‖(ν : ℂ) - Complex.I * ((ξ + c : ℝ) : ℂ)‖⁻¹) ≤
      ENNReal.ofReal (t / X + π / (2 * t * ν)) := by
  have hpt : ∀ ξ ∈ (Icc (-X) X)ᶜ, ENNReal.ofReal (‖(ν : ℂ) - Complex.I * (ξ : ℂ)‖⁻¹ *
      ‖(ν : ℂ) - Complex.I * ((ξ + c : ℝ) : ℂ)‖⁻¹) ≤
      ENNReal.ofReal (t / 2) * ENNReal.ofReal (|ξ| ^ (-(((1 : ℕ) : ℝ) + 1))) +
        ENNReal.ofReal (1 / (2 * t)) * ENNReal.ofReal ((ν ^ 2 + (ξ + c) ^ 2)⁻¹) := by
    intro ξ hξ
    have hξX : X < |ξ| := by
      simp only [mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hξ
      rcases hξ with h | h
      · rw [abs_of_neg (by linarith)]
        linarith
      · rw [abs_of_pos (by linarith)]
        exact h
    have hξ0 : 0 < |ξ| := hX.trans hξX
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((xiAux_mul_le_amgm _ _ ht).trans ?_)
    rw [xiAux_inv_norm_sq, xiAux_inv_norm_sq]
    gcongr
    have hpow : |ξ| ^ (-(((1 : ℕ) : ℝ) + 1)) = (ξ ^ 2)⁻¹ := by
      rw [Nat.cast_one, show -((1 : ℝ) + 1) = -(2 : ℝ) by norm_num, Real.rpow_neg hξ0.le,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    rw [hpow]
    exact inv_anti₀ (by rw [← sq_abs]; exact pow_pos hξ0 2) (by nlinarith [sq_nonneg ν])
  have hm1 : Measurable fun ξ : ℝ ↦ ENNReal.ofReal (t / 2) *
      ENNReal.ofReal (|ξ| ^ (-(((1 : ℕ) : ℝ) + 1))) :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.pow_const _))
  have hm2 : Measurable fun ξ : ℝ ↦ ENNReal.ofReal ((ν ^ 2 + (ξ + c) ^ 2)⁻¹) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  calc ∫⁻ ξ in (Icc (-X) X)ᶜ, ENNReal.ofReal (‖(ν : ℂ) - Complex.I * (ξ : ℂ)‖⁻¹ *
        ‖(ν : ℂ) - Complex.I * ((ξ + c : ℝ) : ℂ)‖⁻¹)
      ≤ ∫⁻ ξ in (Icc (-X) X)ᶜ, (ENNReal.ofReal (t / 2) *
          ENNReal.ofReal (|ξ| ^ (-(((1 : ℕ) : ℝ) + 1))) +
          ENNReal.ofReal (1 / (2 * t)) * ENNReal.ofReal ((ν ^ 2 + (ξ + c) ^ 2)⁻¹)) :=
        setLIntegral_mono' measurableSet_Icc.compl hpt
    _ = ENNReal.ofReal (t / 2) * (∫⁻ ξ in (Icc (-X) X)ᶜ,
          ENNReal.ofReal (|ξ| ^ (-(((1 : ℕ) : ℝ) + 1)))) +
        ENNReal.ofReal (1 / (2 * t)) * (∫⁻ ξ in (Icc (-X) X)ᶜ,
          ENNReal.ofReal ((ν ^ 2 + (ξ + c) ^ 2)⁻¹)) := by
        rw [lintegral_add_left hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (t / 2) * ENNReal.ofReal (2 * (X ^ (-((1 : ℕ) : ℝ)) / (1 : ℕ))) +
        ENNReal.ofReal (1 / (2 * t)) * ENNReal.ofReal (π / ν) := by
        gcongr
        · exact lintegral_tail_le hX le_rfl
        · exact (setLIntegral_le_lintegral _ _).trans
            (xiAux_lintegral_inv_sq_add_sq_shift hν c).le
    _ = ENNReal.ofReal (t / X + π / (2 * t * ν)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        rw [Nat.cast_one, Real.rpow_neg_one]
        field_simp

/-- **Cauchy–Schwarz tail** (as in eq. (3.66)): uniformly in the phase shift `c ∈ ℝ`,
`∫_{|ξ| > X} dξ / (|ν - iξ| |ν - i(ξ + c)|) ≤ √(2π / (Xν))`. -/
theorem lintegral_compl_resolvent_mul_le {ν : ℝ} (hν : 0 < ν) {X : ℝ} (hX : 0 < X) (c : ℝ) :
    ∫⁻ ξ in (Icc (-X) X)ᶜ, ENNReal.ofReal (‖(ν : ℂ) - Complex.I * (ξ : ℂ)‖⁻¹ *
        ‖(ν : ℂ) - Complex.I * ((ξ + c : ℝ) : ℂ)‖⁻¹) ≤
      ENNReal.ofReal (√(2 * π / (X * ν))) := by
  set s := √(2 * π / (X * ν))
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = 2 * π / (X * ν) := Real.sq_sqrt (by positivity)
  refine (xiAux_lintegral_compl_le_of_pos hν hX c (t := s * X / 2) (by positivity)).trans
    (le_of_eq (congrArg ENNReal.ofReal ?_))
  have h1 : s * X / 2 / X = s / 2 := by field_simp
  have h2 : π / (2 * (s * X / 2) * ν) = s / 2 := by
    rw [div_eq_iff (by positivity)]
    have : π = s ^ 2 * (X * ν) / 2 := by
      rw [hs2]
      field_simp
    rw [this]
    ring
  rw [h1, h2]
  ring

/-! ### Products over the blocks -/

theorem xiAux_lintegral_fin_prod : ∀ (n : ℕ) (f : Fin n → ℝ → ENNReal), (∀ i, Measurable (f i)) →
    ∫⁻ x : Fin n → ℝ, ∏ i, f i (x i) = ∏ i, ∫⁻ y, f i y
  | 0, f, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, one_mul]
    rw [volume_pi, Measure.pi_empty_univ]
  | n + 1, f, hf => by
    have hmp := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) ↦ (volume : Measure ℝ)) 0).symm
    rw [volume_pi, ← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
    simp only [Fin.insertNthEquiv, Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk,
      Fin.cons_succ, Fin.zero_succAbove, cast_eq, Fin.cons_zero]
    rw [lintegral_prod_mul (hf 0).aemeasurable
      (Finset.measurable_prod (f := fun i (y : Fin n → ℝ) ↦ f i.succ (y i)) _
        fun i _ ↦ (hf _).comp (measurable_pi_apply i)).aemeasurable]
    congr 1
    exact xiAux_lintegral_fin_prod n (fun i ↦ f i.succ) (fun i ↦ hf _)

/-- Tonelli for products of one-dimensional functions on `ℝ^ι`. -/
theorem xiAux_lintegral_fintype_prod {ι : Type*} [Fintype ι] (f : ι → ℝ → ENNReal)
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : ι → ℝ, ∏ i, f i (x i) = ∏ i, ∫⁻ y, f i y := by
  let e := (Fintype.equivFin ι).symm
  rw [volume_pi,
    ← (measurePreserving_piCongrLeft (fun _ : ι ↦ (volume : Measure ℝ)) e).lintegral_comp_emb
      (MeasurableEquiv.measurableEmbedding _)]
  simp_rw [← e.prod_comp, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  exact xiAux_lintegral_fin_prod _ (fun i ↦ f (e i)) (fun i ↦ hf _)

/-! ### The block split -/

theorem xiAux_measurable_pair {ν : ℝ} (hν : 0 < ν) (c : ℝ) :
    Measurable fun x : ℝ ↦ ENNReal.ofReal (‖(ν : ℂ) - Complex.I * (x : ℂ)‖⁻¹ *
      ‖(ν : ℂ) - Complex.I * ((x + c : ℝ) : ℂ)‖⁻¹) :=
  ENNReal.measurable_ofReal.comp
    ((xiAux_measurable_inv_norm hν).mul (xiAux_continuous_inv_norm hν c).measurable)

/-- **The block split.** Let `ι` index the nonempty time blocks, with dampings `ν_a > 0` and
cutoffs `X_a > 0`. Let `A(ξ)` be the decoration sum of the block resolvent products (any
`[0,∞]`-valued function of `ξ ∈ ℝ^ι`), with
* the weighted class bound `A(ξ) ≤ F_c` for every `ξ` (`hcentral`), and
* the retained-resolvent bound `A(ξ) ≤ ∑_{κ ∈ D} m_κ ∏_a |ν_a - i(ξ_a + c_{a,κ})|^{-1}`
  (`htail`): for each decoration one internal resolvent per block is kept, with an arbitrary phase
  shift `c_{a,κ}`, and the others are estimated by `ν_a^{-1}`.

Split `ℝ^ι` into the central box `∏_a [-X_a, X_a]` and the union of the complementary regions
`{|ξ_a| > X_a}`. Then
`∫_{ℝ^ι} A(ξ) ∏_a |ν_a - iξ_a|^{-1} dξ ≤ F_c ∏_a 4 log(1 + X_a/ν_a)
  + (∑_κ m_κ) ∑_a √(2π/(X_a ν_a)) ∏_{b ≠ a} π/ν_b`.
The bound is uniform in the shifts `c`. -/
theorem lintegral_blockSplit_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] {ν : ι → ℝ}
    (hν : ∀ a, 0 < ν a) {X : ι → ℝ} (hX : ∀ a, 0 < X a) (A : (ι → ℝ) → ENNReal) {Fc : ℝ}
    (hFc : 0 ≤ Fc) (hcentral : ∀ ξ, A ξ ≤ ENNReal.ofReal Fc) (D : Finset κ) (m : κ → ℝ)
    (hm : ∀ k ∈ D, 0 ≤ m k) (c : ι → κ → ℝ)
    (htail : ∀ ξ, A ξ ≤ ∑ k ∈ D, ENNReal.ofReal (m k *
      ∏ a, ‖(ν a : ℂ) - Complex.I * ((ξ a + c a k : ℝ) : ℂ)‖⁻¹)) :
    ∫⁻ ξ : ι → ℝ, ENNReal.ofReal (∏ a, ‖(ν a : ℂ) - Complex.I * (ξ a : ℂ)‖⁻¹) * A ξ ≤
      ENNReal.ofReal (Fc * ∏ a, (4 * Real.log (1 + X a / ν a)) +
        (∑ k ∈ D, m k) * ∑ a, √(2 * π / (X a * ν a)) * ∏ b ∈ Finset.univ.erase a, π / ν b) := by
  -- the one-dimensional pieces
  set r : ι → ℝ → ℝ := fun a x ↦ ‖(ν a : ℂ) - Complex.I * (x : ℂ)‖⁻¹ with hr
  set p : ι → κ → ℝ → ℝ := fun a k x ↦
    ‖(ν a : ℂ) - Complex.I * (x : ℂ)‖⁻¹ * ‖(ν a : ℂ) - Complex.I * ((x + c a k : ℝ) : ℂ)‖⁻¹
    with hp
  set g0 : ι → ℝ → ENNReal := fun a ↦ (Icc (-X a) (X a)).indicator fun x ↦ ENNReal.ofReal (r a x)
    with hg0
  set g : ι → ι → κ → ℝ → ENNReal := fun a b k ↦
    if b = a then (Icc (-X a) (X a))ᶜ.indicator (fun x ↦ ENNReal.ofReal (p b k x))
    else fun x ↦ ENNReal.ofReal (p b k x) with hg
  set T : ι → ι → ℝ := fun a b ↦ if b = a then √(2 * π / (X a * ν a)) else π / ν b with hT
  have hr0 : ∀ a x, 0 ≤ r a x := fun a x ↦ inv_nonneg.mpr (norm_nonneg _)
  have hp0 : ∀ a k x, 0 ≤ p a k x := fun a k x ↦
    mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (inv_nonneg.mpr (norm_nonneg _))
  have hT0 : ∀ a b, 0 ≤ T a b := fun a b ↦ by
    simp only [hT]
    split_ifs
    · exact Real.sqrt_nonneg _
    · exact div_nonneg Real.pi_pos.le (hν b).le
  have hlog0 : ∀ a, 0 ≤ 4 * Real.log (1 + X a / ν a) := fun a ↦
    mul_nonneg (by norm_num) (Real.log_nonneg (by
      have := div_pos (hX a) (hν a)
      linarith))
  have hmeas_g0 : ∀ a, Measurable (g0 a) := fun a ↦
    (ENNReal.measurable_ofReal.comp (xiAux_measurable_inv_norm (hν a))).indicator
      measurableSet_Icc
  have hmeas_p : ∀ b k, Measurable fun x ↦ ENNReal.ofReal (p b k x) := fun b k ↦
    xiAux_measurable_pair (hν b) (c b k)
  have hmeas_g : ∀ a b k, Measurable (g a b k) := by
    intro a b k
    simp only [hg]
    split_ifs
    · exact (hmeas_p b k).indicator measurableSet_Icc.compl
    · exact hmeas_p b k
  -- the pointwise majorant
  set H : (ι → ℝ) → ENNReal := fun ξ ↦ ENNReal.ofReal Fc * ∏ a, g0 a (ξ a) +
    ∑ a, ∑ k ∈ D, ENNReal.ofReal (m k) * ∏ b, g a b k (ξ b) with hH
  have hpt : ∀ ξ, ENNReal.ofReal (∏ a, r a (ξ a)) * A ξ ≤ H ξ := by
    intro ξ
    by_cases hbox : ∀ a, ξ a ∈ Icc (-X a) (X a)
    · refine le_add_right ?_
      rw [mul_comm]
      refine mul_le_mul' (hcentral ξ) (le_of_eq ?_)
      rw [ENNReal.ofReal_prod_of_nonneg (fun a _ ↦ hr0 a (ξ a))]
      exact Finset.prod_congr rfl fun a _ ↦ by
        simp only [hg0]
        rw [indicator_of_mem (hbox a)]
    · simp only [not_forall] at hbox
      obtain ⟨a₀, ha₀⟩ := hbox
      refine le_add_left ?_
      have hga : ∀ k b, g a₀ b k (ξ b) = ENNReal.ofReal (p b k (ξ b)) := by
        intro k b
        by_cases hb : b = a₀
        · subst hb
          simp only [hg, ↓reduceIte]
          exact indicator_of_mem ha₀ _
        · simp only [hg, hb, ↓reduceIte]
      calc ENNReal.ofReal (∏ a, r a (ξ a)) * A ξ
          ≤ ENNReal.ofReal (∏ a, r a (ξ a)) * ∑ k ∈ D, ENNReal.ofReal (m k *
              ∏ a, ‖(ν a : ℂ) - Complex.I * ((ξ a + c a k : ℝ) : ℂ)‖⁻¹) :=
            by gcongr; exact htail ξ
        _ = ∑ k ∈ D, ENNReal.ofReal (m k) * ∏ b, g a₀ b k (ξ b) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [Finset.prod_congr rfl fun b _ ↦ hga k b,
              ← ENNReal.ofReal_prod_of_nonneg (fun b _ ↦ hp0 b k (ξ b)),
              ← ENNReal.ofReal_mul (hm k hk),
              ← ENNReal.ofReal_mul (Finset.prod_nonneg fun a _ ↦ hr0 a (ξ a))]
            congr 1
            simp only [hp, hr, Finset.prod_mul_distrib]
            ring
        _ ≤ ∑ a, ∑ k ∈ D, ENNReal.ofReal (m k) * ∏ b, g a b k (ξ b) :=
            Finset.single_le_sum (f := fun a ↦ ∑ k ∈ D, ENNReal.ofReal (m k) * ∏ b, g a b k (ξ b))
              (fun _ _ ↦ bot_le) (Finset.mem_univ a₀)
  -- integrating the majorant
  have hmeasH1 : Measurable fun ξ : ι → ℝ ↦ ENNReal.ofReal Fc * ∏ a, g0 a (ξ a) :=
    measurable_const.mul (Finset.measurable_prod (f := fun a (ξ : ι → ℝ) ↦ g0 a (ξ a)) _
      fun a _ ↦ (hmeas_g0 a).comp (measurable_pi_apply a))
  have hmeasH2 : ∀ a k, Measurable fun ξ : ι → ℝ ↦ ENNReal.ofReal (m k) * ∏ b, g a b k (ξ b) :=
    fun a k ↦ measurable_const.mul (Finset.measurable_prod (f := fun b (ξ : ι → ℝ) ↦ g a b k (ξ b))
      _ fun b _ ↦ (hmeas_g a b k).comp (measurable_pi_apply b))
  have hint0 : ∀ a, ∫⁻ x, g0 a x ≤ ENNReal.ofReal (4 * Real.log (1 + X a / ν a)) := fun a ↦ by
    simp only [hg0]
    rw [lintegral_indicator measurableSet_Icc]
    exact lintegral_Icc_inv_norm_resolvent_le (hν a) (hX a).le
  have hint : ∀ a b k, ∫⁻ x, g a b k x ≤ ENNReal.ofReal (T a b) := by
    intro a b k
    simp only [hg, hT]
    split_ifs with hb
    · subst hb
      rw [lintegral_indicator measurableSet_Icc.compl]
      exact lintegral_compl_resolvent_mul_le (hν b) (hX b) (c b k)
    · exact lintegral_resolvent_mul_le (hν b) (c b k)
  have hHint : ∫⁻ ξ, H ξ ≤ ENNReal.ofReal (Fc * ∏ a, (4 * Real.log (1 + X a / ν a)) +
      ∑ a, ∑ k ∈ D, m k * ∏ b, T a b) := by
    simp only [hH]
    rw [lintegral_add_left hmeasH1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      xiAux_lintegral_fintype_prod _ hmeas_g0,
      lintegral_finsetSum _ fun a _ ↦ Finset.measurable_sum _ fun k _ ↦ hmeasH2 a k]
    simp_rw [lintegral_finsetSum _ fun k _ ↦ hmeasH2 _ k]
    simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp_rw [xiAux_lintegral_fintype_prod _ (hmeas_g _ · _)]
    have hsum0 : 0 ≤ ∑ a, ∑ k ∈ D, m k * ∏ b, T a b :=
      Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun k hk ↦
        mul_nonneg (hm k hk) (Finset.prod_nonneg fun b _ ↦ hT0 a b)
    rw [ENNReal.ofReal_add (mul_nonneg hFc (Finset.prod_nonneg fun a _ ↦ hlog0 a)) hsum0,
      ENNReal.ofReal_mul hFc, ENNReal.ofReal_prod_of_nonneg (fun a _ ↦ hlog0 a),
      ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ Finset.sum_nonneg fun k hk ↦
        mul_nonneg (hm k hk) (Finset.prod_nonneg fun b _ ↦ hT0 a b))]
    refine add_le_add (by gcongr with a; exact hint0 a) (Finset.sum_le_sum fun a _ ↦ ?_)
    rw [ENNReal.ofReal_sum_of_nonneg (fun k hk ↦
      mul_nonneg (hm k hk) (Finset.prod_nonneg fun b _ ↦ hT0 a b))]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [ENNReal.ofReal_mul (hm k hk), ENNReal.ofReal_prod_of_nonneg (fun b _ ↦ hT0 a b)]
    gcongr with b
    exact hint a b k
  -- the arithmetic of the final bound
  have hTprod : ∀ a, ∏ b, T a b = √(2 * π / (X a * ν a)) * ∏ b ∈ Finset.univ.erase a, π / ν b := by
    intro a
    rw [← Finset.mul_prod_erase Finset.univ (T a) (Finset.mem_univ a)]
    congr 1
    · simp [hT]
    · exact Finset.prod_congr rfl fun b hb ↦ by
        simp [hT, Finset.ne_of_mem_erase hb]
  have hfinal : ∑ a, ∑ k ∈ D, m k * ∏ b, T a b =
      (∑ k ∈ D, m k) * ∑ a, √(2 * π / (X a * ν a)) * ∏ b ∈ Finset.univ.erase a, π / ν b := by
    rw [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hTprod]
  calc ∫⁻ ξ : ι → ℝ, ENNReal.ofReal (∏ a, ‖(ν a : ℂ) - Complex.I * (ξ a : ℂ)‖⁻¹) * A ξ
      = ∫⁻ ξ : ι → ℝ, ENNReal.ofReal (∏ a, r a (ξ a)) * A ξ := rfl
    _ ≤ ∫⁻ ξ, H ξ := lintegral_mono hpt
    _ ≤ _ := hHint
    _ = _ := by rw [hfinal]

/-! ### The gain for positive complexity -/

/-- The constant `8^{q+1} q! + q π^q` of the block-split gain (`q` = number of nonempty blocks). -/
def xiGainConst (q : ℕ) : ℝ := 8 ^ (q + 1) * q.factorial + q * π ^ q

theorem xiGainConst_nonneg (q : ℕ) : 0 ≤ xiGainConst q := by
  unfold xiGainConst
  positivity

/-- `xiGainConst` is monotone; in particular `xiGainConst q ≤ xiGainConst 4` for the at most four
nonempty blocks of the flower kernels and of their time derivatives. -/
theorem xiGainConst_mono {q q' : ℕ} (h : q ≤ q') : xiGainConst q ≤ xiGainConst q' := by
  unfold xiGainConst
  have h1 : (8 : ℝ) ^ (q + 1) ≤ 8 ^ (q' + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : (q.factorial : ℝ) ≤ q'.factorial := by exact_mod_cast Nat.factorial_le h
  have h3 : (q : ℝ) ≤ q' := by exact_mod_cast h
  have h4 : π ^ q ≤ π ^ q' := pow_le_pow_right₀ (by linarith [Real.two_le_pi]) h
  gcongr

/-- Absorbing the logarithms: `(4 log(1 + Z²))^q ≤ 8^{q+1} q! Z³` for `Z ≥ 1`. -/
theorem xiAux_log_pow_le {Z : ℝ} (hZ : 1 ≤ Z) (q : ℕ) :
    (4 * Real.log (1 + Z ^ 2)) ^ q ≤ 8 ^ (q + 1) * q.factorial * Z ^ 3 := by
  have hZ0 : 0 < Z := by linarith
  set u := Real.log (1 + Z) with hu
  have hu0 : 0 ≤ u := Real.log_nonneg (by linarith)
  have h1 : Real.log (1 + Z ^ 2) ≤ 2 * u := by
    rw [hu, ← Real.log_rpow (by linarith), show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have h0 : 0 ≤ Real.log (1 + Z ^ 2) := Real.log_nonneg (by nlinarith)
  have h2 : (4 * Real.log (1 + Z ^ 2)) ^ q ≤ 8 ^ q * u ^ q := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) q
  have h3 : u ^ q ≤ q.factorial * (1 + Z) ^ 3 := by
    have he := Real.pow_div_factorial_le_exp (3 * u) (by positivity) q
    have hexp : Real.exp (3 * u) = (1 + Z) ^ 3 := by
      rw [show 3 * u = ((3 : ℕ) : ℝ) * u by norm_num, Real.exp_nat_mul, hu,
        Real.exp_log (by linarith)]
    rw [hexp, div_le_iff₀ (by positivity), mul_pow] at he
    have h3q : u ^ q ≤ 3 ^ q * u ^ q :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    nlinarith
  have h4 : (1 + Z) ^ 3 ≤ 8 * Z ^ 3 := by
    have : (1 + Z) ^ 3 ≤ (2 * Z) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    linarith [show (2 * Z) ^ 3 = 8 * Z ^ 3 by ring]
  calc (4 * Real.log (1 + Z ^ 2)) ^ q ≤ 8 ^ q * u ^ q := h2
    _ ≤ 8 ^ q * (q.factorial * (8 * Z ^ 3)) := by
        gcongr
        exact h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
    _ = 8 ^ (q + 1) * q.factorial * Z ^ 3 := by ring

set_option linter.unusedDecidableInType false in
/-- **Gain of the block split** (the analogue of eqs. (3.65) and (3.66)). Cut every block at
`|ξ_a| = ν_a Z²`. If the weighted class bound is `A(ξ) ≤ B Z^{-4}` and the retained-resolvent
weights satisfy `∑_κ m_κ ≤ B ∏_a ν_a`, then
`∫_{ℝ^ι} A(ξ) ∏_a |ν_a - iξ_a|^{-1} dξ ≤ (8^{q+1} q! + q π^q) B / Z`, `q = |ι|`. -/
theorem lintegral_blockSplit_gain {ι κ : Type*} [Fintype ι] [DecidableEq ι] {ν : ι → ℝ}
    (hν : ∀ a, 0 < ν a) (A : (ι → ℝ) → ENNReal) {Z B : ℝ} (hZ : 1 ≤ Z) (hB : 0 ≤ B)
    (hcentral : ∀ ξ, A ξ ≤ ENNReal.ofReal (B / Z ^ 4)) (D : Finset κ) (m : κ → ℝ)
    (hm : ∀ k ∈ D, 0 ≤ m k) (hmsum : ∑ k ∈ D, m k ≤ B * ∏ a, ν a) (c : ι → κ → ℝ)
    (htail : ∀ ξ, A ξ ≤ ∑ k ∈ D, ENNReal.ofReal (m k *
      ∏ a, ‖(ν a : ℂ) - Complex.I * ((ξ a + c a k : ℝ) : ℂ)‖⁻¹)) :
    ∫⁻ ξ : ι → ℝ, ENNReal.ofReal (∏ a, ‖(ν a : ℂ) - Complex.I * (ξ a : ℂ)‖⁻¹) * A ξ ≤
      ENNReal.ofReal (xiGainConst (Fintype.card ι) * B / Z) := by
  have hZ0 : 0 < Z := by linarith
  have hX : ∀ a, 0 < ν a * Z ^ 2 := fun a ↦ by have := hν a; positivity
  refine (lintegral_blockSplit_le hν hX A (by positivity) hcentral D m hm c htail).trans
    (ENNReal.ofReal_le_ofReal ?_)
  set q := Fintype.card ι
  -- central part
  have hXν : ∀ a, ν a * Z ^ 2 / ν a = Z ^ 2 := fun a ↦ mul_div_cancel_left₀ _ (hν a).ne'
  have hc : B / Z ^ 4 * ∏ a, (4 * Real.log (1 + ν a * Z ^ 2 / ν a)) ≤
      8 ^ (q + 1) * q.factorial * B / Z := by
    simp_rw [hXν]
    rw [Finset.prod_const, Finset.card_univ]
    have := xiAux_log_pow_le hZ q
    calc B / Z ^ 4 * (4 * Real.log (1 + Z ^ 2)) ^ q
        ≤ B / Z ^ 4 * (8 ^ (q + 1) * q.factorial * Z ^ 3) := by gcongr
      _ = 8 ^ (q + 1) * q.factorial * B / Z := by field_simp
  -- tail part
  have hsq : ∀ a, √(2 * π / (ν a * Z ^ 2 * ν a)) = √(2 * π) / (ν a * Z) := fun a ↦ by
    have := hν a
    rw [show 2 * π / (ν a * Z ^ 2 * ν a) = (√(2 * π) / (ν a * Z)) ^ 2 by
      rw [div_pow, Real.sq_sqrt (by positivity)]
      ring]
    exact Real.sqrt_sq (by positivity)
  have hsqπ : √(2 * π) ≤ π := by
    have h := Real.sqrt_le_sqrt (show 2 * π ≤ π ^ 2 by nlinarith [Real.two_le_pi, Real.pi_pos])
    rwa [Real.sqrt_sq Real.pi_pos.le] at h
  have hterm : ∀ a, (∏ b, ν b) * (√(2 * π / (ν a * Z ^ 2 * ν a)) *
      ∏ b ∈ Finset.univ.erase a, π / ν b) ≤ π ^ q / Z := by
    intro a
    have hνa := hν a
    have hE : (0 : ℝ) < ∏ b ∈ Finset.univ.erase a, ν b :=
      Finset.prod_pos fun b _ ↦ hν b
    rw [hsq, ← Finset.mul_prod_erase Finset.univ ν (Finset.mem_univ a), Finset.prod_div_distrib,
      show π ^ q = ∏ _b : ι, π by rw [Finset.prod_const, Finset.card_univ],
      ← Finset.mul_prod_erase Finset.univ (fun _ ↦ π) (Finset.mem_univ a)]
    have hπE : 0 ≤ ∏ b ∈ Finset.univ.erase a, (fun _ ↦ π) b :=
      Finset.prod_nonneg fun _ _ ↦ Real.pi_pos.le
    calc ν a * (∏ b ∈ Finset.univ.erase a, ν b) * (√(2 * π) / (ν a * Z) *
          ((∏ b ∈ Finset.univ.erase a, π) / ∏ b ∈ Finset.univ.erase a, ν b))
        = √(2 * π) * (∏ b ∈ Finset.univ.erase a, π) / Z := by
          field_simp
      _ ≤ π * (∏ b ∈ Finset.univ.erase a, (fun _ ↦ π) b) / Z := by gcongr
  have hS0 : 0 ≤ ∑ a, √(2 * π / (ν a * Z ^ 2 * ν a)) * ∏ b ∈ Finset.univ.erase a, π / ν b :=
    Finset.sum_nonneg fun a _ ↦ mul_nonneg (Real.sqrt_nonneg _)
      (Finset.prod_nonneg fun b _ ↦ div_nonneg Real.pi_pos.le (hν b).le)
  have ht : (∑ k ∈ D, m k) * ∑ a, √(2 * π / (ν a * Z ^ 2 * ν a)) *
      ∏ b ∈ Finset.univ.erase a, π / ν b ≤ q * π ^ q * B / Z := by
    calc (∑ k ∈ D, m k) * ∑ a, √(2 * π / (ν a * Z ^ 2 * ν a)) *
          ∏ b ∈ Finset.univ.erase a, π / ν b
        ≤ B * (∏ a, ν a) * ∑ a, √(2 * π / (ν a * Z ^ 2 * ν a)) *
          ∏ b ∈ Finset.univ.erase a, π / ν b := mul_le_mul_of_nonneg_right hmsum hS0
      _ = B * ∑ a, (∏ b, ν b) * (√(2 * π / (ν a * Z ^ 2 * ν a)) *
          ∏ b ∈ Finset.univ.erase a, π / ν b) := by rw [mul_assoc, Finset.mul_sum]
      _ ≤ B * ∑ _a : ι, π ^ q / Z := by gcongr with a; exact hterm a
      _ = q * π ^ q * B / Z := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  calc B / Z ^ 4 * ∏ a, (4 * Real.log (1 + ν a * Z ^ 2 / ν a)) +
        (∑ k ∈ D, m k) * ∑ a, √(2 * π / (ν a * Z ^ 2 * ν a)) *
          ∏ b ∈ Finset.univ.erase a, π / ν b
      ≤ 8 ^ (q + 1) * q.factorial * B / Z + q * π ^ q * B / Z := add_le_add hc ht
    _ = xiGainConst q * B / Z := by
        unfold xiGainConst
        ring

set_option linter.unusedDecidableInType false in
/-- **The `ε^{θh/4}` gain**, in the variables `ε`, `θ`, `h`: with the cutoffs
`|ξ_a| = ν_a ε^{-2γ}` (`γ = θh/4`), the weighted class bound `A(ξ) ≤ B ε^{4γ}` (`= B ε^{θh}`) and
`∑_κ m_κ ≤ B ∏_a ν_a` (the normalized supported-fibre count with one retained resolvent per block)
give `∫_{ℝ^ι} A(ξ) ∏_a |ν_a - iξ_a|^{-1} dξ ≤ (8^{q+1} q! + q π^q) B ε^γ`. -/
theorem lintegral_blockSplit_eps {ι κ : Type*} [Fintype ι] [DecidableEq ι] {ν : ι → ℝ}
    (hν : ∀ a, 0 < ν a) (A : (ι → ℝ) → ENNReal) {ε γ B : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hγ : 0 ≤ γ) (hB : 0 ≤ B) (hcentral : ∀ ξ, A ξ ≤ ENNReal.ofReal (B * ε ^ (4 * γ)))
    (D : Finset κ) (m : κ → ℝ) (hm : ∀ k ∈ D, 0 ≤ m k) (hmsum : ∑ k ∈ D, m k ≤ B * ∏ a, ν a)
    (c : ι → κ → ℝ)
    (htail : ∀ ξ, A ξ ≤ ∑ k ∈ D, ENNReal.ofReal (m k *
      ∏ a, ‖(ν a : ℂ) - Complex.I * ((ξ a + c a k : ℝ) : ℂ)‖⁻¹)) :
    ∫⁻ ξ : ι → ℝ, ENNReal.ofReal (∏ a, ‖(ν a : ℂ) - Complex.I * (ξ a : ℂ)‖⁻¹) * A ξ ≤
      ENNReal.ofReal (xiGainConst (Fintype.card ι) * B * ε ^ γ) := by
  have hZ : 1 ≤ ε ^ (-γ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε1 (by linarith)
  have he : 0 < ε ^ γ := Real.rpow_pos_of_pos hε γ
  have h4 : B / (ε ^ (-γ)) ^ 4 = B * ε ^ (4 * γ) := by
    rw [Real.rpow_neg hε.le, inv_pow, div_inv_eq_mul, show 4 * γ = γ * (4 : ℕ) by push_cast; ring,
      Real.rpow_mul_natCast hε.le]
  have h1 : xiGainConst (Fintype.card ι) * B / ε ^ (-γ) =
      xiGainConst (Fintype.card ι) * B * ε ^ γ := by
    rw [Real.rpow_neg hε.le, div_inv_eq_mul]
  rw [← h1]
  exact lintegral_blockSplit_gain hν A hZ hB (fun ξ ↦ (hcentral ξ).trans_eq (by rw [h4])) D m hm
    hmsum c htail

set_option linter.unusedDecidableInType false in
/-- **Retaining one internal resolvent** (as in the proof of eq. (3.66), where the denominators of
all resolvent factors but one in each block are bounded by the inverse damping). For a nonempty
block `S` with coefficients
`q_𝔫 ≥ 0` and phases `ω_𝔫`, and any `𝔫₀ ∈ S`,
`∏_{𝔫 ∈ S} q_𝔫 / |ν - i(x + ω_𝔫)| ≤ (∏_𝔫 q_𝔫) ν^{-(|S|-1)} |ν - i(x + ω_{𝔫₀})|^{-1}`. -/
theorem prod_block_le_retain {N : Type*} [DecidableEq N] {S : Finset N} {n₀ : N} (hn₀ : n₀ ∈ S)
    {ν : ℝ} (hν : 0 < ν) (q : N → ℝ) (hq : ∀ n ∈ S, 0 ≤ q n) (ω : N → ℝ) (x : ℝ) :
    ∏ n ∈ S, q n / ‖(ν : ℂ) - Complex.I * ((x + ω n : ℝ) : ℂ)‖ ≤
      (∏ n ∈ S, q n) * (ν ^ (S.card - 1))⁻¹ *
        ‖(ν : ℂ) - Complex.I * ((x + ω n₀ : ℝ) : ℂ)‖⁻¹ := by
  rw [← Finset.mul_prod_erase S _ hn₀, ← Finset.mul_prod_erase S q hn₀]
  have hrest : ∏ n ∈ S.erase n₀, q n / ‖(ν : ℂ) - Complex.I * ((x + ω n : ℝ) : ℂ)‖ ≤
      ∏ n ∈ S.erase n₀, q n * ν⁻¹ :=
    Finset.prod_le_prod₀ (fun n hn ↦ div_nonneg (hq n (Finset.mem_of_mem_erase hn)) (norm_nonneg _))
      fun n hn ↦ by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ hν (le_norm_resolvent ν _))
          (hq n (Finset.mem_of_mem_erase hn))
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem hn₀, inv_pow] at hrest
  have hq0 := hq n₀ hn₀
  rw [div_eq_mul_inv]
  calc q n₀ * ‖(ν : ℂ) - Complex.I * ((x + ω n₀ : ℝ) : ℂ)‖⁻¹ *
        ∏ n ∈ S.erase n₀, q n / ‖(ν : ℂ) - Complex.I * ((x + ω n : ℝ) : ℂ)‖
      ≤ q n₀ * ‖(ν : ℂ) - Complex.I * ((x + ω n₀ : ℝ) : ℂ)‖⁻¹ *
        ((∏ n ∈ S.erase n₀, q n) * (ν ^ (S.card - 1))⁻¹) :=
        mul_le_mul_of_nonneg_left hrest (mul_nonneg hq0 (inv_nonneg.mpr (norm_nonneg _)))
    _ = _ := by ring

set_option linter.unusedDecidableInType false in
/-- **The `ε^{θh/4}` gain, decoration-sum form** (the analogue of eq. (3.68) for one class). This
is the form in which the class integral appears: for each decoration
`κ` of the class `D` the block factors `f_a(κ, ξ_a) ≥ 0` (the products over the nodes of block `a`
of `|Q_𝔫| / |ν_a - i(ξ_a + ε^{-1}ω_𝔫)|`) satisfy
* `∑_{κ ∈ D} ∏_a f_a(κ, ξ_a) ≤ B ε^{4γ}` for every `ξ` (weighted class bound, `4γ = θh`);
* `f_a(κ, x) ≤ w_{a,κ} |ν_a - i(x + c_{a,κ})|^{-1}` (one retained resolvent, see
  `prod_block_le_retain`), with `∑_{κ ∈ D} ∏_a w_{a,κ} ≤ B ∏_a ν_a`.
Then `∫_{ℝ^ι} ∑_{κ ∈ D} ∏_a |ν_a - iξ_a|^{-1} f_a(κ, ξ_a) dξ ≤ (8^{q+1} q! + q π^q) B ε^γ`. -/
theorem lintegral_sum_blocks_le_eps {ι κ : Type*} [Fintype ι] [DecidableEq ι] {ν : ι → ℝ}
    (hν : ∀ a, 0 < ν a) {ε γ B : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hγ : 0 ≤ γ) (hB : 0 ≤ B)
    (D : Finset κ) (f : ι → κ → ℝ → ℝ) (hf0 : ∀ a, ∀ k ∈ D, ∀ x, 0 ≤ f a k x)
    (hcentral : ∀ ξ : ι → ℝ, ∑ k ∈ D, ∏ a, f a k (ξ a) ≤ B * ε ^ (4 * γ))
    (w : ι → κ → ℝ) (hw0 : ∀ a, ∀ k ∈ D, 0 ≤ w a k) (c : ι → κ → ℝ)
    (hretain : ∀ a, ∀ k ∈ D, ∀ x, f a k x ≤
      w a k * ‖(ν a : ℂ) - Complex.I * ((x + c a k : ℝ) : ℂ)‖⁻¹)
    (hwsum : ∑ k ∈ D, ∏ a, w a k ≤ B * ∏ a, ν a) :
    ∫⁻ ξ : ι → ℝ, ∑ k ∈ D, ENNReal.ofReal ((∏ a, ‖(ν a : ℂ) - Complex.I * (ξ a : ℂ)‖⁻¹) *
        ∏ a, f a k (ξ a)) ≤
      ENNReal.ofReal (xiGainConst (Fintype.card ι) * B * ε ^ γ) := by
  have hP0 : ∀ ξ : ι → ℝ, 0 ≤ ∏ a, ‖(ν a : ℂ) - Complex.I * (ξ a : ℂ)‖⁻¹ := fun ξ ↦
    Finset.prod_nonneg fun a _ ↦ inv_nonneg.mpr (norm_nonneg _)
  have hF0 : ∀ k ∈ D, ∀ ξ : ι → ℝ, 0 ≤ ∏ a, f a k (ξ a) := fun k hk ξ ↦
    Finset.prod_nonneg fun a _ ↦ hf0 a k hk _
  have hrw : ∀ ξ : ι → ℝ, ∑ k ∈ D, ENNReal.ofReal ((∏ a, ‖(ν a : ℂ) - Complex.I * (ξ a : ℂ)‖⁻¹) *
      ∏ a, f a k (ξ a)) = ENNReal.ofReal (∏ a, ‖(ν a : ℂ) - Complex.I * (ξ a : ℂ)‖⁻¹) *
      ∑ k ∈ D, ENNReal.ofReal (∏ a, f a k (ξ a)) := fun ξ ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ ENNReal.ofReal_mul (hP0 ξ)
  simp_rw [hrw]
  refine lintegral_blockSplit_eps hν (fun ξ ↦ ∑ k ∈ D, ENNReal.ofReal (∏ a, f a k (ξ a))) hε hε1
    hγ hB (fun ξ ↦ ?_) D (fun k ↦ ∏ a, w a k) (fun k hk ↦ Finset.prod_nonneg fun a _ ↦ hw0 a k hk)
    hwsum c (fun ξ ↦ ?_)
  · rw [← ENNReal.ofReal_sum_of_nonneg fun k hk ↦ hF0 k hk ξ]
    exact ENNReal.ofReal_le_ofReal (hcentral ξ)
  · refine Finset.sum_le_sum fun k hk ↦ ENNReal.ofReal_le_ofReal ?_
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun a _ ↦ hf0 a k hk _) fun a _ ↦ hretain a k hk (ξ a)

end FlowerXi

end WaveTurbulence
