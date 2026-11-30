/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.DysonDerivativeBounds
public import Mathlib.Algebra.Order.Chebyshev

/-!
# The `L²(Ω)` bound on `∂_s \widehat{F_{n+1}^η}(s,k)`

The core step of the moment bounds for the time derivatives of the Dyson iterates
(`DysonDerivative.lean`): the derivative is the integrand of the Dyson recursion (2.1), and its
second moment is bounded through Gaussian hypercontractivity of the five factors and a count of
the frequencies.

`integral_sq_fourierHat_dysonIntegrand_le`: if for every `(n₁,…,n₅)` with `∑ n_a = n` and every
`(k₁,…,k₅)` the product `∏_a 9^{4n_a+1} E|\widehat{F_{n_a}^{η_a,ι_a}}(s,k_a)|²` is at most `W`,
then `|∂_s \widehat{F_{n+1}^η}(s,k)|²` is integrable and
`E|∂_s \widehat{F_{n+1}^η}(s,k)|² ≤ (A B)² (|ε| L^{-2d} |Q^η|)² W`, where `A` is the number of
`(n₁,…,n₅)` and `B = |box_n|^4` bounds the number of `(k₁,…,k₅)`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open MeasureTheory ProbabilityTheory Finset Torus LabelledTree WienerAlgebra Hyper

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {L : ℝ}
  [hL : Fact (0 < L)] {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ}

theorem integral_sq_fourierHat_dysonIntegrand_le (ε : ℝ) (Q : Fin 2 → Multiplier d) {R : ℝ}
    (hR : 0 < R) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M) (n : ℕ)
    (η : Fin 2) {s : ℝ} (hs : 0 ≤ s) (k : Fin d → ℤ) {W : ℝ} (hW0 : 0 ≤ W)
    (hW : ∀ m ∈ Nat.antidiagonalTuple 5 n, ∀ p : Fin 5 → Fin d → ℤ,
      ∏ i, ((2 * 5 - 1 : ℝ) ^ (4 * m i + 1) *
        ∫ ω, ‖fourierHat (signedDysonCoeff ε Q (fIni ω) (m i) (childColour η i)
          (childSign 1 i) s) (p i)‖ ^ 2 ∂P) ≤ W) :
    Integrable (fun ω ↦ ‖fourierHat (dysonIntegrand ε Q (fIni ω) n η s) k‖ ^ 2) P ∧
      ∫ ω, ‖fourierHat (dysonIntegrand ε Q (fIni ω) n η s) k‖ ^ 2 ∂P ≤
        (((Nat.antidiagonalTuple 5 n).card * (boxF (d := d) ⌈R * L⌉ n).card ^ 4 : ℕ) : ℝ) ^ 2 *
          (|ε| / L ^ (2 * d) * ‖Q η‖) ^ 2 * W := by
  have hL0 : 0 < L := hL.out
  set c₀ : ℝ := |ε| / L ^ (2 * d) * ‖Q η‖ with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  set A : ℕ := (Nat.antidiagonalTuple 5 n).card
  set B : ℕ := (boxF (d := d) ⌈R * L⌉ n).card ^ 4
  have hcR : 0 ≤ ⌈R * L⌉ := Int.ceil_nonneg (by positivity)
  set Z : (Fin 5 → ℕ) → Fin 5 → (Fin 5 → Fin d → ℤ) → Ω → ℂ := fun m i p ω ↦
    fourierHat (signedDysonCoeff ε Q (fIni ω) (m i) (childColour η i) (childSign 1 i) s) (p i)
    with hZ
  set Pi : (Fin 5 → ℕ) → (Fin 5 → Fin d → ℤ) → Ω → ℝ := fun m p ω ↦ ∏ i, ‖Z m i p ω‖ ^ 2
    with hPi
  have hmle : ∀ m ∈ Nat.antidiagonalTuple 5 n, ∀ i, m i ≤ n := fun m hm i ↦ by
    have h := (Nat.mem_antidiagonalTuple.mp hm)
    rw [← h]
    exact single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
  have hPcard : ∀ m ∈ Nat.antidiagonalTuple 5 n, ((Pset ⌈R * L⌉ m k).card : ℝ) ≤ B := by
    intro m hm
    exact_mod_cast card_Pset_le hcR (hmle m hm) k
  -- measurability and integrability of the products
  have hZm : ∀ m i p, AEStronglyMeasurable (Z m i p) P := fun m i p ↦
    aestronglyMeasurable_fourierHat_signedDysonCoeff ε Q hR hM fIni hdata _ _ _ hs _
  have hPim : ∀ m p, AEStronglyMeasurable (Pi m p) P := fun m p ↦
    Finset.aestronglyMeasurable_fun_prod _ fun i _ ↦ ((hZm m i p).norm.pow 2)
  have hPiint : ∀ m p, Integrable (Pi m p) P := by
    intro m p
    have hdom : Integrable (fun ω ↦ ∑ i, ‖Z m i p ω‖ ^ (2 * 5)) P :=
      integrable_finsetSum _ fun i _ ↦
        integrable_norm_pow_fourierHat_signedDysonCoeff ε Q hR hM fIni hdata 5 _ _ _ hs _
    refine hdom.mono' (hPim m p) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (prod_nonneg fun i _ ↦ by positivity)]
    have := prod_le_sum_pow_five (fun i ↦ ‖Z m i p ω‖ ^ 2) fun i ↦ by positivity
    simpa [← pow_mul] using this
  have hPiE : ∀ m ∈ Nat.antidiagonalTuple 5 n, ∀ p, ∫ ω, Pi m p ω ∂P ≤ W := by
    intro m hm p
    refine (integral_prod_sq_le_of_hyper (Z := fun i ↦ Z m i p)
      (c := fun i ↦ (2 * 5 - 1 : ℝ) ^ (4 * m i + 1)) (fun i ↦ by positivity)
      (fun i ↦ hZm m i p)
      (fun i ↦ integrable_norm_pow_fourierHat_signedDysonCoeff ε Q hR hM fIni hdata 5 _ _ _ hs _)
      (fun i ↦ hyper_fourierHat_signedDysonCoeff ε Q hR hM fIni hdata (by norm_num) _ _ _ hs _)
      ).trans (hW m hm p)
  -- the dominating function
  set g : Ω → ℝ := fun ω ↦
    (A * B : ℝ) * ∑ m ∈ Nat.antidiagonalTuple 5 n, ∑ p ∈ Pset ⌈R * L⌉ m k, c₀ ^ 2 * Pi m p ω
    with hg
  have hgint : Integrable g P :=
    (integrable_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun p _ ↦
      (hPiint m p).const_mul _).const_mul _
  -- the pointwise bound on the good event
  have hgood := hdata.ae_signedMode_eq_zero hL0 hR.le hM
  have hpt : ∀ᵐ ω ∂P, ‖fourierHat (dysonIntegrand ε Q (fIni ω) n η s) k‖ ^ 2 ≤ g ω := by
    filter_upwards [hgood] with ω hω
    have hzero : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
        initialMode (fIni ω) η ι k = 0 := fun η ι k hk ↦ hω η ι k hk
    have h1 := norm_fourierHat_dysonIntegrand_le ε Q (fIni ω) hzero n η hs k
    set y : (Fin 5 → ℕ) → ℝ := fun m ↦ c₀ * ∑ p ∈ Pset ⌈R * L⌉ m k, ∏ i, ‖Z m i p ω‖ with hy
    have hy0 : ∀ m, 0 ≤ y m := fun m ↦
      mul_nonneg hc₀0 (sum_nonneg fun p _ ↦ prod_nonneg fun i _ ↦ norm_nonneg _)
    have h2 : ‖fourierHat (dysonIntegrand ε Q (fIni ω) n η s) k‖ ^ 2 ≤
        (∑ m ∈ Nat.antidiagonalTuple 5 n, y m) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by simpa [hy, hc₀, mul_assoc] using h1) 2
    have h3 : (∑ m ∈ Nat.antidiagonalTuple 5 n, y m) ^ 2 ≤
        A * ∑ m ∈ Nat.antidiagonalTuple 5 n, y m ^ 2 := sq_sum_le_card_mul_sum_sq
    have h4 : ∀ m ∈ Nat.antidiagonalTuple 5 n,
        y m ^ 2 ≤ B * ∑ p ∈ Pset ⌈R * L⌉ m k, c₀ ^ 2 * Pi m p ω := by
      intro m hm
      have h5 : (∑ p ∈ Pset ⌈R * L⌉ m k, ∏ i, ‖Z m i p ω‖) ^ 2 ≤
          (Pset ⌈R * L⌉ m k).card * ∑ p ∈ Pset ⌈R * L⌉ m k, (∏ i, ‖Z m i p ω‖) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      have h6 : 0 ≤ ∑ p ∈ Pset ⌈R * L⌉ m k, (∏ i, ‖Z m i p ω‖) ^ 2 :=
        sum_nonneg fun p _ ↦ by positivity
      calc y m ^ 2 = c₀ ^ 2 * (∑ p ∈ Pset ⌈R * L⌉ m k, ∏ i, ‖Z m i p ω‖) ^ 2 := by
            rw [hy, mul_pow]
        _ ≤ c₀ ^ 2 * ((Pset ⌈R * L⌉ m k).card *
              ∑ p ∈ Pset ⌈R * L⌉ m k, (∏ i, ‖Z m i p ω‖) ^ 2) :=
            mul_le_mul_of_nonneg_left h5 (by positivity)
        _ ≤ c₀ ^ 2 * (B * ∑ p ∈ Pset ⌈R * L⌉ m k, (∏ i, ‖Z m i p ω‖) ^ 2) := by
            gcongr
            exact_mod_cast hPcard m hm
        _ = B * ∑ p ∈ Pset ⌈R * L⌉ m k, c₀ ^ 2 * Pi m p ω := by
            rw [hPi, mul_sum, mul_sum, mul_sum]
            refine sum_congr rfl fun p _ ↦ ?_
            rw [← prod_pow]
            ring
    calc ‖fourierHat (dysonIntegrand ε Q (fIni ω) n η s) k‖ ^ 2
        ≤ A * ∑ m ∈ Nat.antidiagonalTuple 5 n, y m ^ 2 := h2.trans h3
      _ ≤ A * ∑ m ∈ Nat.antidiagonalTuple 5 n, (B * ∑ p ∈ Pset ⌈R * L⌉ m k, c₀ ^ 2 * Pi m p ω) :=
          mul_le_mul_of_nonneg_left (sum_le_sum h4) (by positivity)
      _ = g ω := by
          rw [hg, ← mul_sum]
          ring
  -- measurability of the derivative
  have hDm : AEStronglyMeasurable (fun ω ↦ fourierHat (dysonIntegrand ε Q (fIni ω) n η s) k) P := by
    have hG : AEStronglyMeasurable (fun ω ↦ ∑ m ∈ Nat.antidiagonalTuple 5 n,
        -(Complex.I * (((1 : ℤˣ) : ℤ) : ℂ) * ε) / (L : ℂ) ^ (2 * d) *
          ∑ p ∈ Pset ⌈R * L⌉ m k, signedOperatorSummand Q η 1 s
            (fun i ↦ signedDysonCoeff ε Q (fIni ω) (m i) (childColour η i) (childSign 1 i) s)
              k p) P := by
      refine Finset.aestronglyMeasurable_fun_sum _ fun m _ ↦
        (Finset.aestronglyMeasurable_fun_sum _ fun p _ ↦ ?_).const_mul _
      unfold signedOperatorSummand
      exact (aestronglyMeasurable_const.mul aestronglyMeasurable_const).mul
        (Finset.aestronglyMeasurable_fun_prod _ fun i _ ↦ hZm m i p)
    refine hG.congr (hgood.mono fun ω hω ↦ ?_)
    have hzero : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
        initialMode (fIni ω) η ι k = 0 := fun η ι k hk ↦ hω η ι k hk
    exact (fourierHat_dysonIntegrand_eq_finite ε Q (fIni ω) hzero n η hs k).symm
  have hint : Integrable (fun ω ↦ ‖fourierHat (dysonIntegrand ε Q (fIni ω) n η s) k‖ ^ 2) P :=
    hgint.mono' (hDm.norm.pow 2) (hpt.mono fun ω h ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact h)
  refine ⟨hint, ?_⟩
  calc ∫ ω, ‖fourierHat (dysonIntegrand ε Q (fIni ω) n η s) k‖ ^ 2 ∂P
      ≤ ∫ ω, g ω ∂P := integral_mono_ae hint hgint hpt
    _ = (A * B : ℝ) * ∑ m ∈ Nat.antidiagonalTuple 5 n, ∑ p ∈ Pset ⌈R * L⌉ m k,
          c₀ ^ 2 * ∫ ω, Pi m p ω ∂P := by
        rw [hg, integral_const_mul, integral_finsetSum _ fun m _ ↦ integrable_finsetSum _
          fun p _ ↦ (hPiint m p).const_mul _]
        congr 1
        refine sum_congr rfl fun m _ ↦ ?_
        rw [integral_finsetSum _ fun p _ ↦ (hPiint m p).const_mul _]
        exact sum_congr rfl fun p _ ↦ integral_const_mul _ _
    _ ≤ (A * B : ℝ) * ∑ m ∈ Nat.antidiagonalTuple 5 n, ∑ _p ∈ Pset ⌈R * L⌉ m k, c₀ ^ 2 * W := by
        gcongr with m hm p
        exact hPiE m hm p
    _ ≤ (A * B : ℝ) * ∑ _m ∈ Nat.antidiagonalTuple 5 n, (B : ℝ) * (c₀ ^ 2 * W) := by
        gcongr with m hm
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hPcard m hm) (by positivity)
    _ = (((A * B : ℕ)) : ℝ) ^ 2 * c₀ ^ 2 * W := by
        rw [sum_const, nsmul_eq_mul]
        push_cast
        ring

end WaveTurbulence
