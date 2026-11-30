/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Oscillatory integrals over ordered simplices and their Laplace transforms

For `α ∈ ℝⁿ`, `F_n(α)(s) = ∫_{0 ≤ t₁ < ⋯ < t_n ≤ s} ∏_j e^{iα_j t_j} dt` satisfies
`F_0 = 1` and `F_{n+1}(α)(s) = ∫_0^s e^{iα_{n+1}u} F_n(α₁,…,α_n)(u) du`: integrate out the
largest time. We take this recursion as the definition (`simplexRec`). In `SimplexIntegral` it
is identified with the simplex integral.

Results:
* `norm_simplexRec_le`: `|F_n(α)(s)| ≤ sⁿ/n!` for `s ≥ 0`;
* `laplace_simplexRec`: for `Re z > 0`,
  `∫_0^∞ e^{-zs} F_n(α)(s) ds = z⁻¹ ∏_{i=1}^n (z - i∑_{j ≥ i} α_j)⁻¹`. This is the computation
  (3.3) in the proof of Lemma 3.3.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter intervalIntegral
open scoped Topology

namespace WaveTurbulence

/-- `F_n(α)(s)`: `F_0 = 1`, `F_{n+1}(α)(s) = ∫_0^s e^{iα_{n+1}u} F_n(α₁,…,α_n)(u) du`. -/
def simplexRec : (n : ℕ) → (Fin n → ℝ) → ℝ → ℂ
  | 0, _, _ => 1
  | n + 1, α, s => ∫ u in (0 : ℝ)..s,
      Complex.exp (Complex.I * α (Fin.last n) * u) * simplexRec n (Fin.init α) u

/-- The phase `e^{iau}`. -/
theorem norm_exp_I_mul (a u : ℝ) : ‖Complex.exp (Complex.I * a * u)‖ = 1 := by
  rw [show Complex.I * a * u = ((a * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

theorem continuous_simplexRec : ∀ (n : ℕ) (α : Fin n → ℝ), Continuous (simplexRec n α)
  | 0, _ => continuous_const
  | n + 1, α => by
    have hc : Continuous fun u : ℝ ↦
        Complex.exp (Complex.I * α (Fin.last n) * u) * simplexRec n (Fin.init α) u :=
      (by fun_prop : Continuous fun u : ℝ ↦ Complex.exp (Complex.I * α (Fin.last n) * u)).mul
        (continuous_simplexRec n _)
    exact continuous_primitive (fun a b ↦ hc.intervalIntegrable a b) 0

theorem hasDerivAt_simplexRec_succ (n : ℕ) (α : Fin (n + 1) → ℝ) (s : ℝ) :
    HasDerivAt (simplexRec (n + 1) α)
      (Complex.exp (Complex.I * α (Fin.last n) * s) * simplexRec n (Fin.init α) s) s := by
  have hc : Continuous fun u : ℝ ↦
      Complex.exp (Complex.I * α (Fin.last n) * u) * simplexRec n (Fin.init α) u :=
    (by fun_prop : Continuous fun u : ℝ ↦ Complex.exp (Complex.I * α (Fin.last n) * u)).mul
      (continuous_simplexRec n _)
  exact (hc.integral_hasStrictDerivAt 0 s).hasDerivAt

theorem simplexRec_succ_zero (n : ℕ) (α : Fin (n + 1) → ℝ) : simplexRec (n + 1) α 0 = 0 := by
  simp [simplexRec]

/-- `|F_n(α)(s)| ≤ sⁿ/n!` for `s ≥ 0`. -/
theorem norm_simplexRec_le : ∀ (n : ℕ) (α : Fin n → ℝ) {s : ℝ}, 0 ≤ s →
    ‖simplexRec n α s‖ ≤ s ^ n / n.factorial
  | 0, _, _, _ => by simp [simplexRec]
  | n + 1, α, s, hs => by
    rw [simplexRec]
    calc ‖∫ u in (0 : ℝ)..s,
          Complex.exp (Complex.I * α (Fin.last n) * u) * simplexRec n (Fin.init α) u‖
        ≤ ∫ u in (0 : ℝ)..s, u ^ n / n.factorial := by
          refine intervalIntegral.norm_integral_le_of_norm_le hs
            (Filter.Eventually.of_forall fun u hu ↦ ?_)
            (((continuous_pow n).div_const _).intervalIntegrable 0 s)
          rw [norm_mul, norm_exp_I_mul, one_mul]
          exact norm_simplexRec_le n _ hu.1.le
      _ = s ^ (n + 1) / (n + 1).factorial := by
          rw [intervalIntegral.integral_div, integral_pow, Nat.factorial_succ]
          push_cast
          field_simp
          ring

/-- Integrability of `e^{-zs} G(s)` on `(0, ∞)` for `G` of polynomial growth and `Re z > 0`. -/
theorem integrableOn_exp_mul_of_norm_le {z : ℂ} (hz : 0 < z.re) {G : ℝ → ℂ} (hG : Continuous G)
    {C : ℝ} {k : ℕ} (hb : ∀ s, 0 ≤ s → ‖G s‖ ≤ C * s ^ k) :
    IntegrableOn (fun s : ℝ ↦ Complex.exp (-z * s) * G s) (Ioi 0) := by
  have hint : IntegrableOn (fun s : ℝ ↦ C * (s ^ k * Real.exp (-z.re * s))) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (k : ℝ)) (p := 1) (b := z.re)
      (by have := Nat.cast_nonneg (α := ℝ) k; linarith) one_pos hz
    refine (h.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi).const_mul C
    simp [Real.rpow_natCast]
  refine hint.mono' (by fun_prop) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun s hs ↦ ?_)
  rw [norm_mul, Complex.norm_exp]
  have : (-z * s).re = -z.re * s := by simp
  rw [this]
  calc Real.exp (-z.re * s) * ‖G s‖ ≤ Real.exp (-z.re * s) * (C * s ^ k) :=
        mul_le_mul_of_nonneg_left (hb s (le_of_lt hs)) (Real.exp_pos _).le
    _ = C * (s ^ k * Real.exp (-z.re * s)) := by ring

theorem tendsto_exp_mul_of_norm_le {z : ℂ} (hz : 0 < z.re) {G : ℝ → ℂ} {C : ℝ} {k : ℕ}
    (hb : ∀ s, 0 ≤ s → ‖G s‖ ≤ C * s ^ k) :
    Tendsto (fun s : ℝ ↦ Complex.exp (-z * s) * G s) atTop (𝓝 0) := by
  have hlim : Tendsto (fun s : ℝ ↦ C * (s ^ (k : ℝ) * Real.exp (-z.re * s))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) z.re hz).const_mul C
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 0] with s hs
  rw [norm_mul, Complex.norm_exp, Real.rpow_natCast]
  have : (-z * s).re = -z.re * s := by simp
  rw [this]
  calc Real.exp (-z.re * s) * ‖G s‖ ≤ Real.exp (-z.re * s) * (C * s ^ k) :=
        mul_le_mul_of_nonneg_left (hb s hs) (Real.exp_pos _).le
    _ = C * (s ^ k * Real.exp (-z.re * s)) := by ring

/-- The tail sums `β_i = ∑_{j ≥ i} α_j`. -/
def tailSum {n : ℕ} (α : Fin n → ℝ) (i : Fin n) : ℝ := ∑ j, if i ≤ j then α j else 0

theorem tailSum_castSucc {n : ℕ} (α : Fin (n + 1) → ℝ) (i : Fin n) :
    tailSum α i.castSucc = tailSum (Fin.init α) i + α (Fin.last n) := by
  simp only [tailSum, Fin.sum_univ_castSucc, Fin.castSucc_le_castSucc_iff, Fin.init]
  rw [ite_eq_left (Fin.le_last _)]

theorem tailSum_last {n : ℕ} (α : Fin (n + 1) → ℝ) : tailSum α (Fin.last n) = α (Fin.last n) := by
  simp only [tailSum, Fin.sum_univ_castSucc]
  rw [Finset.sum_eq_zero fun j _ ↦ ite_eq_right (not_le.mpr (Fin.castSucc_lt_last j))]
  simp

/-- **Laplace transform of the simplex integrals**: for `Re z > 0`,
`∫_0^∞ e^{-zs} F_n(α)(s) ds = z⁻¹ ∏_i (z - i∑_{j ≥ i} α_j)⁻¹`. -/
theorem laplace_simplexRec : ∀ (n : ℕ) (α : Fin n → ℝ) {z : ℂ}, 0 < z.re →
    ∫ s in Ioi (0 : ℝ), Complex.exp (-z * s) * simplexRec n α s =
      z⁻¹ * ∏ i : Fin n, (z - Complex.I * tailSum α i)⁻¹
  | 0, α, z, hz => by
    simp only [simplexRec, mul_one, Finset.univ_eq_empty, Finset.prod_empty]
    rw [integral_exp_mul_complex_Ioi (by simpa using hz) 0]
    simp
  | n + 1, α, z, hz => by
    have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
    set F := simplexRec (n + 1) α with hF
    set h : ℝ → ℂ := fun s ↦
      Complex.exp (Complex.I * α (Fin.last n) * s) * simplexRec n (Fin.init α) s with hh
    set v : ℝ → ℂ := fun s ↦ -Complex.exp (-z * s) / z with hv
    have hFb : ∀ s, 0 ≤ s → ‖F s‖ ≤ (1 / (n + 1).factorial) * s ^ (n + 1) := fun s hs ↦ by
      rw [one_div_mul_eq_div]
      exact norm_simplexRec_le (n + 1) α hs
    have hhb : ∀ s, 0 ≤ s → ‖h s‖ ≤ (1 / n.factorial) * s ^ n := fun s hs ↦ by
      rw [hh, norm_mul, norm_exp_I_mul, one_mul, one_div_mul_eq_div]
      exact norm_simplexRec_le n _ hs
    have hFc : Continuous F := continuous_simplexRec (n + 1) α
    have hhc : Continuous h :=
      (by fun_prop : Continuous fun u : ℝ ↦ Complex.exp (Complex.I * α (Fin.last n) * u)).mul
        (continuous_simplexRec n _)
    have hvd : ∀ s : ℝ, HasDerivAt v (Complex.exp (-z * s)) s := fun s ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ -z * (s : ℂ)) (-z) s := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (-z))
      have h2 := (h1.cexp.neg).div_const z
      convert h2 using 1
      field_simp
    -- integration by parts
    have hibp := integral_Ioi_mul_deriv_eq_deriv_mul (a := 0) (a' := 0) (b' := 0)
      (u := F) (v := v) (u' := h) (v' := fun s ↦ Complex.exp (-z * s))
      (fun s _ ↦ hasDerivAt_simplexRec_succ n α s) (fun s _ ↦ hvd s)
      (by
        have := integrableOn_exp_mul_of_norm_le hz hFc hFb
        refine this.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
        simp only [Pi.mul_apply]
        ring)
      (by
        have : IntegrableOn (fun s : ℝ ↦ -z⁻¹ * (Complex.exp (-z * s) * h s)) (Ioi 0) :=
          (integrableOn_exp_mul_of_norm_le hz hhc hhb).const_mul (-z⁻¹)
        refine this.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
        simp only [Pi.mul_apply, hv]
        ring)
      (by
        have hcont : Continuous (F * v) := hFc.mul (by fun_prop)
        have h0 : (F * v) 0 = 0 := by simp [hF, simplexRec_succ_zero]
        rw [← h0]
        exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds)
      (by
        have := (tendsto_exp_mul_of_norm_le hz hFb).const_mul (-z⁻¹)
        rw [mul_zero] at this
        refine this.congr fun s ↦ ?_
        simp only [Pi.mul_apply, hv]
        ring)
    -- the right-hand side
    have hrhs : ∫ s in Ioi (0 : ℝ), h s * v s =
        -z⁻¹ * ∫ s in Ioi (0 : ℝ), Complex.exp (-(z - Complex.I * α (Fin.last n)) * s) *
          simplexRec n (Fin.init α) s := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      simp only [hh, hv]
      rw [show -(z - Complex.I * α (Fin.last n)) * s = -z * s + Complex.I * α (Fin.last n) * s by
        ring, Complex.exp_add]
      field_simp
    have hzre : 0 < (z - Complex.I * α (Fin.last n)).re := by simpa using hz
    have hlhs : ∫ s in Ioi (0 : ℝ), Complex.exp (-z * s) * simplexRec (n + 1) α s =
        ∫ s in Ioi (0 : ℝ), F s * Complex.exp (-z * s) :=
      setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ mul_comm _ _
    rw [hlhs, hibp, hrhs, laplace_simplexRec n (Fin.init α) hzre, Fin.prod_univ_castSucc,
      tailSum_last]
    simp_rw [tailSum_castSucc]
    have hfac : ∀ i : Fin n, z - Complex.I * α (Fin.last n) - Complex.I * tailSum (Fin.init α) i =
        z - Complex.I * ↑(tailSum (Fin.init α) i + α (Fin.last n)) := fun i ↦ by
      push_cast
      ring
    simp_rw [hfac]
    ring

end WaveTurbulence
