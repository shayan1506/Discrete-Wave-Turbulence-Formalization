/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.HyperFamily
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Hypercontractivity at real exponents

Lemma A.2 (Gaussian hypercontractivity) of the paper is stated for every real `p ≥ 2`. Lyapunov's
inequality extends the even-exponent case `2p` (`hyper_gaussian_family`) to every real `r ≥ 2`,
with the constant `(r + 1)^m` in place of `(r - 1)^m`. This weaker constant suffices for the uses
in the library: the moment bound (3.44) in the proof of Corollary 3.17 (`2 ≤ p ≤ 8`) and the
higher moments of the flower kernels in Section 3.5.

* `integral_rpow_le_rpow_integral_rpow`: Lyapunov's inequality `E g^r ≤ (E g^{r'})^{r/r'}` for
  `0 < r ≤ r'` on a probability space;
* `hyper_gaussian_family_rpow`: `E|f(X)|^r ≤ ((r+1)^m E|f(X)|²)^{r/2}` for `r ≥ 2`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence.Hyper

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Lyapunov's inequality** on a probability space. -/
theorem integral_rpow_le_rpow_integral_rpow [IsProbabilityMeasure P] {g : Ω → ℝ}
    (hg0 : ∀ ω, 0 ≤ g ω) {r r' : ℝ} (hr : 0 < r) (hrr : r ≤ r')
    (hint' : Integrable (fun ω ↦ g ω ^ r') P) (hint : Integrable (fun ω ↦ g ω ^ r) P) :
    ∫ ω, g ω ^ r ∂P ≤ (∫ ω, g ω ^ r' ∂P) ^ (r / r') := by
  have hr' : 0 < r' := hr.trans_le hrr
  have hθ0 : 0 ≤ r / r' := (div_pos hr hr').le
  have hθ1 : r / r' ≤ 1 := (div_le_one hr').mpr hrr
  have hcomp : (fun ω ↦ (g ω ^ r') ^ (r / r')) = fun ω ↦ g ω ^ r := by
    funext ω
    rw [← Real.rpow_mul (hg0 ω), mul_div_cancel₀ _ hr'.ne']
  have h := (Real.concaveOn_rpow hθ0 hθ1).le_map_integral (f := fun ω ↦ g ω ^ r')
    (Real.continuous_rpow_const hθ0).continuousOn isClosed_Ici
    (Filter.Eventually.of_forall fun ω ↦ Set.mem_Ici.mpr (Real.rpow_nonneg (hg0 ω) _)) hint'
    (by simpa only [Function.comp_def, hcomp] using hint)
  simpa only [Function.comp_def, hcomp] using h

variable {N : ℕ} {X : Fin N → Ω → ℝ}

/-- **Gaussian hypercontractivity at a real exponent** `r ≥ 2`. -/
theorem hyper_gaussian_family_rpow {m : ℕ} {r : ℝ} (hr : 2 ≤ r)
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P) (hcent : ∀ i, ∫ ω, X i ω ∂P = 0)
    {f : (Fin N → ℝ) → ℂ} (hf : f ∈ polyFns (Fin N → ℝ) m) :
    Integrable (fun ω ↦ ‖f (fun i ↦ X i ω)‖ ^ r) P ∧
      ∫ ω, ‖f (fun i ↦ X i ω)‖ ^ r ∂P ≤
        ((r + 1) ^ m * ∫ ω, ‖f (fun i ↦ X i ω)‖ ^ 2 ∂P) ^ (r / 2) := by
  have := hX.isProbabilityMeasure
  set g : Ω → ℝ := fun ω ↦ ‖f (fun i ↦ X i ω)‖ with hg
  have hg0 : ∀ ω, 0 ≤ g ω := fun ω ↦ norm_nonneg _
  set q : ℕ := ⌈r / 2⌉₊ with hq
  have hrq : r ≤ 2 * q := by
    have := Nat.le_ceil (r / 2)
    linarith
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr fun h ↦ by
    rw [h, Nat.cast_zero] at hrq
    linarith
  have hq2 : (2 * q : ℝ) - 1 ≤ r + 1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ r / 2 by linarith)
    linarith
  -- integrability
  have hint2q : Integrable (fun ω ↦ g ω ^ (2 * q)) P := by
    have h := (integrable_poly hX (normPow_mem_polyFns hf q)).re
    exact h.congr (Filter.Eventually.of_forall fun ω ↦ by
      simp only [RCLike.re_to_complex, Complex.ofReal_re, hg])
  have hint2q' : Integrable (fun ω ↦ g ω ^ ((2 * q : ℕ) : ℝ)) P := by
    simpa only [Real.rpow_natCast] using hint2q
  have hmeas : AEStronglyMeasurable (fun ω ↦ g ω ^ r) P := by
    have hc := (continuous_polyBounded_of_mem hf).1
    exact ((hc.measurable.comp_aemeasurable hX.aemeasurable).norm.pow_const r).aestronglyMeasurable
  have hintr : Integrable (fun ω ↦ g ω ^ r) P := by
    refine ((integrable_const (1 : ℝ)).add hint2q).mono' hmeas
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hg0 ω) _)]
    change g ω ^ r ≤ 1 + g ω ^ (2 * q)
    rcases le_total (g ω) 1 with h1 | h1
    · have : g ω ^ r ≤ 1 := Real.rpow_le_one (hg0 ω) h1 (by linarith)
      linarith [pow_nonneg (hg0 ω) (2 * q)]
    · have : g ω ^ r ≤ g ω ^ ((2 * q : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1 (by exact_mod_cast hrq)
      rw [Real.rpow_natCast] at this
      linarith
  refine ⟨hintr, ?_⟩
  -- Lyapunov, then the even-exponent bound
  set I : ℝ := ∫ ω, g ω ^ 2 ∂P with hI
  have hI0 : 0 ≤ I := integral_nonneg fun ω ↦ by positivity
  have hly := integral_rpow_le_rpow_integral_rpow hg0 (by linarith) (by exact_mod_cast hrq)
    hint2q' hintr
  rw [show (fun ω ↦ g ω ^ ((2 * q : ℕ) : ℝ)) = fun ω ↦ g ω ^ (2 * q) from
    funext fun ω ↦ Real.rpow_natCast _ _] at hly
  have hG1 := hyper_gaussian_family hq1 hX hcent hf
  have hB0 : 0 ≤ (2 * q - 1 : ℝ) ^ m * I := mul_nonneg (pow_nonneg (by linarith) _) hI0
  have hexp : 0 ≤ r / ((2 * q : ℕ) : ℝ) := by positivity
  calc ∫ ω, g ω ^ r ∂P ≤ (∫ ω, g ω ^ (2 * q) ∂P) ^ (r / ((2 * q : ℕ) : ℝ)) := hly
    _ ≤ (((2 * q - 1 : ℝ) ^ m * I) ^ q) ^ (r / ((2 * q : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (integral_nonneg fun ω ↦ by positivity) hG1 hexp
    _ = ((2 * q - 1 : ℝ) ^ m * I) ^ (r / 2) := by
        rw [← Real.rpow_natCast _ q, ← Real.rpow_mul hB0]
        congr 1
        push_cast
        field_simp
    _ ≤ ((r + 1) ^ m * I) ^ (r / 2) := by
        refine Real.rpow_le_rpow hB0 ?_ (by linarith)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hq2 m) hI0

end WaveTurbulence.Hyper
