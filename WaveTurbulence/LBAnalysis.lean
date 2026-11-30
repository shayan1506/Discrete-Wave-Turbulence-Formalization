/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.ResonantDefs
public import WaveTurbulence.SobolevW11Char
public import WaveTurbulence.DysonDerivativeBounds

/-!
# The large-box limit: analysis lemmas

Lemmas for the proof of Theorem 1.1 (Section 5.4), in the library's convention.

* `hermitian_of_isGaussianInitialData`: `M^{η',η} = \overline{M^{η,η'}}` on the lattice, from the
  signed covariance eq. (1.6) and `integral_conj`.
* `exists_bound_of_memW1InfW11` (`memW1InfW11_iff`);
  `isProbabilityMeasure_of_isGaussianInitialData`.
* Geometric sums for the rate: `lbAux_sum_Icc_le`, `lbAux_sum_tail_le` and
  `lbAux_half_pow_floor_le` (`(1/2)^{⌊c log L⌋₊} ≤ 2 L^{-c log 2}`).
* `lb_cov_error`: the error of the correlations on the event `E` and on its complement, by a
  pointwise bound on `E` and Hölder `(1;2,2)` and `(2;4,4)` on `Eᶜ` (the counterpart of
  eqs. (5.16) and (5.17), with fourth moments of single modes in place of the eighth moment of the
  `H^s` norm).
* `lb_L4_truncated`: uniform fourth moments of the modes of the truncated Dyson series, from the
  second moments eq. (3.33), hypercontractivity at `p = 2` (`hyper_fourierHat_signedDysonCoeff`)
  and Minkowski; `C₄ = 2√(3Λ')`, `Λ' = max Λ (BM + 1)`.
* `lb_nonresonant_reduction_exp`: the correlations of the truncated Dyson series differ from the
  fully resonant sums `∑_{n ≤ N} ρ_{L,n}` by the non-resonant couples of the orders `n ≤ N` and by
  the orders `N < n ≤ 2N`. Proof: Proposition 2.12 for each pair of orders, the square
  `{a, b ≤ N}` cut along antidiagonals (`lbAux_sum_square`), `sum_coupleFinset_split` for `n ≤ N`,
  `coupleTerm_eq_sum_orderedCoupleTerm` and both bounds eqs. (3.31) and (3.32) of
  Proposition 3.16, with its explicit exponent `summedCoupleExponent d β`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal ComplexConjugate
open MeasureTheory Filter Topology Set

set_option autoImplicit false

namespace WaveTurbulence

open LabelledTree Torus

/-! ## The covariances and the probability space -/

/-- The lattice Hermitian property `M^{η',η}(k) = \overline{M^{η,η'}(k)}` follows from the Gaussian
covariance eq. (1.6). It is used for the reflection identities eq. (5.8) and in
Proposition 5.4. -/
theorem hermitian_of_isGaussianInitialData {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : ℝ} {μ : (Fin d → ℤ) → Fin 2 → Ω → ℂ}
    {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ} (h : IsGaussianInitialData P L μ M) :
    ∀ (η η' : Fin 2) (k : Fin d → ℤ), M η' η (freq L k) = conj (M η η' (freq L k)) := by
  have key : ∀ (η η' : Fin 2) (k : Fin d → ℤ),
      ∫ ω, μ k η ω * conj (μ k η' ω) ∂P = M η η' (freq L k) := by
    intro η η' k
    have := h.integral_signedMode_mul k (-k) η η' 1 (-1)
    simpa [signedMode, signConj, neg_one_ne_one_units] using this
  intro η η' k
  rw [← key η' η k, ← key η η' k, ← integral_conj]
  congr 1
  funext ω
  simp [mul_comm]

/-- `M` is bounded (from `memW1InfW11_iff`). -/
theorem exists_bound_of_memW1InfW11 {d : ℕ} {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ}
    (hMB : ∀ η η', MemW1InfW11 (M η η')) : ∃ BM : ℝ, ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM := by
  choose C hC using fun η η' ↦ ((memW1InfW11_iff (M η η')).1 (hMB η η')).1
  refine ⟨∑ η, ∑ η', |C η η'|, fun η η' ξ ↦ ?_⟩
  calc ‖M η η' ξ‖ ≤ C η η' := hC η η' ξ
    _ ≤ |C η η'| := le_abs_self _
    _ ≤ ∑ η', |C η η'| :=
        Finset.single_le_sum (f := fun η' ↦ |C η η'|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ _)
    _ ≤ ∑ η, ∑ η', |C η η'| :=
        Finset.single_le_sum (f := fun η ↦ ∑ η', |C η η'|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)

/-- Gaussian data live on a probability space. -/
theorem isProbabilityMeasure_of_isGaussianInitialData {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : ℝ} {μ : (Fin d → ℤ) → Fin 2 → Ω → ℂ}
    {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ} (h : IsGaussianInitialData P L μ M) :
    IsProbabilityMeasure P := by
  exact (h.hasGaussianLaw 0).isProbabilityMeasure

/-! ## Geometric sums for the rate -/

theorem lbAux_rpow_le {L a b : ℝ} (hL : 1 ≤ L) (hab : b ≤ a) : L ^ (-a) ≤ L ^ (-b) :=
  Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg hab)

theorem lbAux_sum_Icc_le (N : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) :
    ∑ n ∈ Finset.Icc 1 N, q ^ n ≤ 2 := by
  calc ∑ n ∈ Finset.Icc 1 N, q ^ n ≤ ∑ n ∈ Finset.range (N + 1), q ^ n := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ ?_) fun _ _ _ ↦ pow_nonneg hq0 _
        simp only [Finset.mem_Icc] at hn
        simp only [Finset.mem_range]
        omega
    _ ≤ ∑ n ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ n :=
        Finset.sum_le_sum fun n _ ↦ pow_le_pow_left₀ hq0 hq n
    _ ≤ 2 := sum_geometric_two_le _

theorem lbAux_sum_tail_le (N : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) :
    ∑ n ∈ Finset.Icc (N + 1) (2 * N), q ^ n ≤ (1 / 2) ^ N := by
  have e : Finset.Icc (N + 1) (2 * N) = Finset.Ico (N + 1) (2 * N + 1) := rfl
  rw [e, Finset.sum_Ico_eq_sum_range]
  calc ∑ j ∈ Finset.range (2 * N + 1 - (N + 1)), q ^ (N + 1 + j)
      ≤ ∑ j ∈ Finset.range (2 * N + 1 - (N + 1)), (1 / 2 : ℝ) ^ (N + 1 + j) :=
        Finset.sum_le_sum fun n _ ↦ pow_le_pow_left₀ hq0 hq _
    _ = (1 / 2) ^ (N + 1) * ∑ j ∈ Finset.range (2 * N + 1 - (N + 1)), (1 / 2 : ℝ) ^ j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ pow_add _ _ _
    _ ≤ (1 / 2) ^ (N + 1) * 2 :=
        mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)
    _ = (1 / 2) ^ N := by rw [pow_succ]; ring

/-- `(1/2)^{⌊x⌋₊} ≤ 2 (1/2)^x`, and `(1/2)^{c log L} = L^{-c log 2}`. -/
theorem lbAux_half_pow_floor_le {L c : ℝ} (hL : 0 < L) :
    (1 / 2 : ℝ) ^ ⌊c * Real.log L⌋₊ ≤ 2 * L ^ (-(c * Real.log 2)) := by
  have h1 : (1 / 2 : ℝ) ^ ⌊c * Real.log L⌋₊ = (1 / 2 : ℝ) ^ (⌊c * Real.log L⌋₊ : ℝ) :=
    (Real.rpow_natCast _ _).symm
  have h2 : (1 / 2 : ℝ) ^ (⌊c * Real.log L⌋₊ : ℝ) ≤ (1 / 2 : ℝ) ^ (c * Real.log L - 1) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      (Nat.sub_one_lt_floor _).le
  have h3 : (1 / 2 : ℝ) ^ (c * Real.log L - 1) = 2 * L ^ (-(c * Real.log 2)) := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one, Real.rpow_def_of_pos (by norm_num),
      Real.rpow_def_of_pos hL, one_div, Real.log_inv]
    field_simp
  rw [h1]
  exact h2.trans h3.le

/-! ## Hölder on the event -/

theorem lbAux_holderTriple_four : ENNReal.HolderTriple 4 4 2 := by
  refine ⟨?_⟩
  rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
    ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

theorem lbAux_integral_norm_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℂ} {B : ℝ} (hB : 0 ≤ B) (hX : MemLp X 4 P)
    (hXB : eLpNorm X 4 P ≤ ENNReal.ofReal B) : ∫ ω, ‖X ω‖ ∂P ≤ B := by
  have h1 : eLpNorm X 1 P ≤ eLpNorm X 4 P := eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
  rw [integral_norm_eq_lintegral_enorm hX.aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_enorm hX.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hB (h1.trans hXB)

/-- Hölder `(2,4,4)` on `Eᶜ`: `E[𝟙_{Eᶜ} |X| |Y|] ≤ P(Eᶜ)^{1/2} ‖X‖₄ ‖Y‖₄`. -/
theorem lbAux_holder_compl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Set Ω} (hE : MeasurableSet E) {X Y : Ω → ℂ} {B p : ℝ}
    (hB : 0 ≤ B) (hp : 0 ≤ p) (hX : MemLp X 4 P) (hY : MemLp Y 4 P)
    (hXB : eLpNorm X 4 P ≤ ENNReal.ofReal B) (hYB : eLpNorm Y 4 P ≤ ENNReal.ofReal B)
    (hPE : P Eᶜ ≤ ENNReal.ofReal p) :
    ∫ ω, ‖Eᶜ.indicator (fun ω ↦ X ω * conj (Y ω)) ω‖ ∂P ≤ B ^ 2 * √p := by
  have := lbAux_holderTriple_four
  set φ : Ω → ℂ := Eᶜ.indicator fun _ ↦ (1 : ℂ) with hφ
  have hφm : AEStronglyMeasurable φ P :=
    (aestronglyMeasurable_const.indicator hE.compl)
  have hYs : MemLp (star Y) 4 P := hY.star
  have e1 : (Eᶜ.indicator fun ω ↦ X ω * conj (Y ω)) = φ • (X • star Y) := by
    funext ω
    by_cases hω : ω ∈ E <;> simp [hφ, hω]
  have hm : AEStronglyMeasurable (φ • (X • star Y)) P :=
    hφm.smul (hX.aestronglyMeasurable.smul hYs.aestronglyMeasurable)
  rw [integral_norm_eq_lintegral_enorm (by rw [e1]; exact hm),
    ← eLpNorm_one_eq_lintegral_enorm (by rw [e1]; exact hm), e1]
  have h1 : eLpNorm (φ • (X • star Y)) 1 P ≤ eLpNorm φ 2 P * eLpNorm (X • star Y) 2 P :=
    eLpNorm_smul_le_mul_eLpNorm hφm (hX.aestronglyMeasurable.smul hYs.aestronglyMeasurable)
  have h2 : eLpNorm (X • star Y) 2 P ≤ eLpNorm X 4 P * eLpNorm (star Y) 4 P :=
    eLpNorm_smul_le_mul_eLpNorm hX.aestronglyMeasurable hYs.aestronglyMeasurable
  have h3 : eLpNorm φ 2 P ≤ ENNReal.ofReal √p := by
    rw [hφ, eLpNorm_indicator_const hE.compl.nullMeasurableSet (by norm_num) (by norm_num)]
    simp only [enorm_one, one_mul, ENNReal.toReal_ofNat]
    calc P Eᶜ ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal p ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hPE (by norm_num)
      _ = ENNReal.ofReal √p := by
          rw [ENNReal.ofReal_rpow_of_nonneg hp (by norm_num), Real.sqrt_eq_rpow]
  rw [eLpNorm_star] at h2
  have h4 : eLpNorm (φ • (X • star Y)) 1 P ≤ ENNReal.ofReal (√p * (B * B)) := by
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_mul hB]
    calc eLpNorm (φ • (X • star Y)) 1 P ≤ eLpNorm φ 2 P * eLpNorm (X • star Y) 2 P := h1
      _ ≤ ENNReal.ofReal √p * (ENNReal.ofReal B * ENNReal.ofReal B) :=
          mul_le_mul' h3 (h2.trans (mul_le_mul' hXB hYB))
  calc (eLpNorm (φ • (X • star Y)) 1 P).toReal ≤ √p * (B * B) :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) h4
    _ = B ^ 2 * √p := by ring

/-- **The event errors** (the counterpart of eqs. (5.16) and (5.17)): if `|X' - X|, |Y' - Y| ≤ r`
on `E`, `‖X‖₄, ‖Y‖₄ ≤ B` and `P(Eᶜ) ≤ p`, then
`|E[𝟙_E X' \overline{Y'}] - E[X \overline{Y}]| ≤ 2Br + r² + B²√p`, by Hölder `(2,4,4)` on `Eᶜ`. -/
theorem lb_cov_error {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Set Ω} (hE : MeasurableSet E) {X Y X' Y' : Ω → ℂ} {B r p : ℝ} (hB : 0 ≤ B)
    (hr : 0 ≤ r) (hp : 0 ≤ p) (hX : MemLp X 4 P) (hY : MemLp Y 4 P)
    (hXB : eLpNorm X 4 P ≤ ENNReal.ofReal B) (hYB : eLpNorm Y 4 P ≤ ENNReal.ofReal B)
    (hX' : AEStronglyMeasurable (E.indicator X') P) (hY' : AEStronglyMeasurable (E.indicator Y') P)
    (hXr : ∀ ω ∈ E, ‖X' ω - X ω‖ ≤ r) (hYr : ∀ ω ∈ E, ‖Y' ω - Y ω‖ ≤ r)
    (hPE : P Eᶜ ≤ ENNReal.ofReal p) :
    Integrable (E.indicator fun ω ↦ X' ω * conj (Y' ω)) P ∧
      ‖(∫ ω, E.indicator (fun ω ↦ X' ω * conj (Y' ω)) ω ∂P) - ∫ ω, X ω * conj (Y ω) ∂P‖ ≤
        2 * B * r + r ^ 2 + B ^ 2 * √p := by
  have := lbAux_holderTriple_four
  have hX1 : Integrable X P := memLp_one_iff_integrable.1 (hX.mono_exponent (by norm_num))
  have hY1 : Integrable Y P := memLp_one_iff_integrable.1 (hY.mono_exponent (by norm_num))
  have hXY2 : MemLp (X * star Y) 2 P := hX.mul hY.star
  have hXY : Integrable (fun ω ↦ X ω * conj (Y ω)) P :=
    memLp_one_iff_integrable.1 (hXY2.mono_exponent (by norm_num))
  have hIc : Integrable (Eᶜ.indicator fun ω ↦ X ω * conj (Y ω)) P := hXY.indicator hE.compl
  have hXn := lbAux_integral_norm_le hB hX hXB
  have hYn := lbAux_integral_norm_le hB hY hYB
  have hHold := lbAux_holder_compl hE hB hp hX hY hXB hYB hPE
  set g : Ω → ℝ := fun ω ↦
    r ^ 2 + r * ‖Y ω‖ + r * ‖X ω‖ + ‖Eᶜ.indicator (fun ω ↦ X ω * conj (Y ω)) ω‖ with hgdef
  have hg : Integrable g P :=
    (((integrable_const _).add (hY1.norm.const_mul r)).add (hX1.norm.const_mul r)).add hIc.norm
  have hpt : ∀ ω, ‖E.indicator (fun ω ↦ X' ω * conj (Y' ω)) ω - X ω * conj (Y ω)‖ ≤ g ω := by
    intro ω
    by_cases hω : ω ∈ E
    · have hωc : ω ∉ Eᶜ := fun h ↦ h hω
      simp only [hgdef, Set.indicator_of_mem hω, Set.indicator_of_notMem hωc, norm_zero,
        add_zero]
      have e : X' ω * conj (Y' ω) - X ω * conj (Y ω) =
          (X' ω - X ω) * conj (Y' ω - Y ω) + (X' ω - X ω) * conj (Y ω) +
            X ω * conj (Y' ω - Y ω) := by
        simp only [map_sub]
        ring
      rw [e]
      have ha := hXr ω hω
      have hb := hYr ω hω
      calc ‖(X' ω - X ω) * conj (Y' ω - Y ω) + (X' ω - X ω) * conj (Y ω) +
            X ω * conj (Y' ω - Y ω)‖
          ≤ ‖X' ω - X ω‖ * ‖Y' ω - Y ω‖ + ‖X' ω - X ω‖ * ‖Y ω‖ +
              ‖X ω‖ * ‖Y' ω - Y ω‖ := by
            refine (norm_add₃_le).trans ?_
            simp only [norm_mul, Complex.norm_conj, le_refl]
        _ ≤ r * r + r * ‖Y ω‖ + ‖X ω‖ * r := by
            gcongr
        _ = r ^ 2 + r * ‖Y ω‖ + r * ‖X ω‖ := by ring
    · have hωc : ω ∈ Eᶜ := hω
      simp only [hgdef, Set.indicator_of_notMem hω, Set.indicator_of_mem hωc, zero_sub,
        norm_neg]
      have : 0 ≤ r ^ 2 + r * ‖Y ω‖ + r * ‖X ω‖ := by positivity
      linarith
  have hmeas : AEStronglyMeasurable (E.indicator fun ω ↦ X' ω * conj (Y' ω)) P := by
    have e : (E.indicator fun ω ↦ X' ω * conj (Y' ω)) = E.indicator X' * star (E.indicator Y') := by
      funext ω
      by_cases hω : ω ∈ E <;> simp [hω]
    rw [e]
    exact hX'.mul hY'.star
  have hint : Integrable (E.indicator fun ω ↦ X' ω * conj (Y' ω)) P := by
    refine Integrable.mono' (hg.add hXY.norm) hmeas (ae_of_all _ fun ω ↦ ?_)
    calc ‖E.indicator (fun ω ↦ X' ω * conj (Y' ω)) ω‖
        = ‖(E.indicator (fun ω ↦ X' ω * conj (Y' ω)) ω - X ω * conj (Y ω)) +
            X ω * conj (Y ω)‖ := by rw [sub_add_cancel]
      _ ≤ ‖E.indicator (fun ω ↦ X' ω * conj (Y' ω)) ω - X ω * conj (Y ω)‖ +
            ‖X ω * conj (Y ω)‖ := norm_add_le _ _
      _ ≤ g ω + ‖X ω * conj (Y ω)‖ := by gcongr; exact hpt ω
  refine ⟨hint, ?_⟩
  rw [← integral_sub hint hXY]
  have hgi : ∫ ω, g ω ∂P = r ^ 2 + r * ∫ ω, ‖Y ω‖ ∂P + r * ∫ ω, ‖X ω‖ ∂P +
      ∫ ω, ‖Eᶜ.indicator (fun ω ↦ X ω * conj (Y ω)) ω‖ ∂P := by
    have i1 : Integrable (fun ω ↦ r ^ 2 + r * ‖Y ω‖) P :=
      (integrable_const _).add (hY1.norm.const_mul r)
    have i2 : Integrable (fun ω ↦ r ^ 2 + r * ‖Y ω‖ + r * ‖X ω‖) P :=
      i1.add (hX1.norm.const_mul r)
    have i3 : Integrable (fun ω ↦ r * ‖X ω‖) P := hX1.norm.const_mul r
    have i4 : Integrable (fun ω ↦ r * ‖Y ω‖) P := hY1.norm.const_mul r
    simp only [hgdef]
    rw [integral_add i2 hIc.norm, integral_add i1 i3, integral_add (integrable_const _) i4,
      integral_const, integral_const_mul, integral_const_mul]
    simp
  calc ‖∫ ω, (E.indicator (fun ω ↦ X' ω * conj (Y' ω)) ω - X ω * conj (Y ω)) ∂P‖
      ≤ ∫ ω, g ω ∂P := norm_integral_le_of_norm_le hg (ae_of_all _ hpt)
    _ ≤ r ^ 2 + r * B + r * B + B ^ 2 * √p := by
        rw [hgi]
        gcongr
    _ = 2 * B * r + r ^ 2 + B ^ 2 * √p := by ring

/-! ## The Dyson modes: measurability, moments, hypercontractivity -/

section DysonModes

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ}

theorem lbAux_aesm (ε : ℝ) (Q : Fin 2 → Multiplier d) {R : ℝ} (hR : 0 < R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M) (j : ℕ)
    (η : Fin 2) {s : ℝ} (hs : 0 ≤ s) (k : Fin d → ℤ) :
    AEStronglyMeasurable (fun ω ↦ fourierHat (dysonCoeff ε Q (fIni ω) j η s) k) P := by
  have h := aestronglyMeasurable_fourierHat_signedDysonCoeff ε Q hR hM fIni hdata j η 1 hs k
  simpa only [signedDysonCoeff, WienerAlgebra.signConjugate_one] using h

theorem lbAux_integrable_pow (ε : ℝ) (Q : Fin 2 → Multiplier d) {R : ℝ} (hR : 0 < R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M) (q j : ℕ)
    (η : Fin 2) {s : ℝ} (hs : 0 ≤ s) (k : Fin d → ℤ) :
    Integrable (fun ω ↦ ‖fourierHat (dysonCoeff ε Q (fIni ω) j η s) k‖ ^ (2 * q)) P := by
  have h := integrable_norm_pow_fourierHat_signedDysonCoeff ε Q hR hM fIni hdata q j η 1 hs k
  simpa only [signedDysonCoeff, WienerAlgebra.signConjugate_one] using h

theorem lbAux_memLp_two (ε : ℝ) (Q : Fin 2 → Multiplier d) {R : ℝ} (hR : 0 < R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M) (j : ℕ)
    (η : Fin 2) {s : ℝ} (hs : 0 ≤ s) (k : Fin d → ℤ) :
    MemLp (fun ω ↦ fourierHat (dysonCoeff ε Q (fIni ω) j η s) k) 2 P :=
  (memLp_two_iff_integrable_sq_norm (lbAux_aesm ε Q hR hM fIni hdata j η hs k)).2
    (by simpa using lbAux_integrable_pow ε Q hR hM fIni hdata 1 j η hs k)

theorem lbAux_memLp_four (ε : ℝ) (Q : Fin 2 → Multiplier d) {R : ℝ} (hR : 0 < R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M) (j : ℕ)
    (η : Fin 2) {s : ℝ} (hs : 0 ≤ s) (k : Fin d → ℤ) :
    MemLp (fun ω ↦ fourierHat (dysonCoeff ε Q (fIni ω) j η s) k) 4 P := by
  refine (integrable_norm_rpow_iff (lbAux_aesm ε Q hR hM fIni hdata j η hs k) (by norm_num)
    (by norm_num)).1 ?_
  have h := lbAux_integrable_pow ε Q hR hM fIni hdata 2 j η hs k
  refine h.congr (ae_of_all _ fun ω ↦ ?_)
  simp only
  norm_num

theorem lbAux_hyper (ε : ℝ) (Q : Fin 2 → Multiplier d) {R : ℝ} (hR : 0 < R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M) (j : ℕ)
    (η : Fin 2) {s : ℝ} (hs : 0 ≤ s) (k : Fin d → ℤ) :
    ∫ ω, ‖fourierHat (dysonCoeff ε Q (fIni ω) j η s) k‖ ^ 4 ∂P ≤
      (3 ^ (4 * j + 1) * ∫ ω, ‖fourierHat (dysonCoeff ε Q (fIni ω) j η s) k‖ ^ 2 ∂P) ^ 2 := by
  have h := hyper_fourierHat_signedDysonCoeff ε Q hR hM fIni hdata (p := 2) (by norm_num) j η 1
    hs k
  simp only [signedDysonCoeff, WienerAlgebra.signConjugate_one] at h
  convert h using 3
  norm_num

end DysonModes

theorem lbAux_eLpNorm_four_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℂ}
    (hf : MemLp f 4 P) {c : ℝ} (hc : 0 ≤ c) (h : ∫ ω, ‖f ω‖ ^ 4 ∂P ≤ c ^ 4) :
    eLpNorm f 4 P ≤ ENNReal.ofReal c := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : ((4 : ℝ≥0∞).toReal) = ((4 : ℕ) : ℝ) := by norm_num
  have e : ∫ ω, ‖f ω‖ ^ (4 : ℝ≥0∞).toReal ∂P = ∫ ω, ‖f ω‖ ^ 4 ∂P := by
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [h4, Real.rpow_natCast]
  rw [e, h4]
  have h0 : 0 ≤ ∫ ω, ‖f ω‖ ^ 4 ∂P := integral_nonneg fun ω ↦ by positivity
  calc (∫ ω, ‖f ω‖ ^ 4 ∂P) ^ ((4 : ℕ) : ℝ)⁻¹ ≤ (c ^ 4) ^ ((4 : ℕ) : ℝ)⁻¹ :=
        Real.rpow_le_rpow h0 h (by positivity)
    _ = c := by
        rw [← Real.rpow_natCast c 4, ← Real.rpow_mul hc]
        norm_num

/-! ## Fourth moments of the truncated Dyson series -/

/-- **Fourth moments of the truncated Dyson series**: a uniform `L⁴(Ω)` bound of the modes of
`F_{≤N}`, with `C₄` independent of `A, L, N, t, k` (the second-moment bound eq. (3.33),
`hyper_fourierHat_signedDysonCoeff`, Minkowski). -/
theorem lb_L4_truncated {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    (Q : Fin 2 → Multiplier d) (hQint : ∀ η, Integrable fun p ↦ Q η p)
    (hQlip : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {R BM : ℝ} (hR : 0 < R)
    (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) :
    ∃ C₄ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ L₀ > (0 : ℝ), ∀ L, L₀ ≤ L →
      ∀ N : ℕ, (2 * N : ℝ) ≤ |Real.log (L ^ (-1 / β))| ^ 3 →
      ∀ [Fact (0 < L)] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        (fIni : Ω → Fin 2 → WienerAlgebra d L),
        IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M →
        ∀ (η : Fin 2), ∀ t ∈ Icc 0 δ, ∀ k : Fin d → ℤ,
          MemLp (fun ω ↦ dysonTrunc (L ^ (-1 / β)) Q (fIni ω) N η ((L ^ (-1 / β))⁻¹ * t) k) 4 P ∧
          eLpNorm (fun ω ↦ dysonTrunc (L ^ (-1 / β)) Q (fIni ω) N η ((L ^ (-1 / β))⁻¹ * t) k)
            4 P ≤ ENNReal.ofReal C₄ := by
  obtain ⟨Λ, hΛ, ν, -, δ₁, hδ₁, hE1⟩ :=
    summedOrdinaryCoupleEstimate hd hβ Q hQint hQlip M hR hMb hM
  set Λ' : ℝ := max Λ (BM + 1) with hΛ'
  have hΛ'pos : 0 < Λ' := lt_max_of_lt_left hΛ
  have hΛΛ' : Λ ≤ Λ' := le_max_left _ _
  have hBΛ' : BM ≤ Λ' := (lt_add_one BM).le.trans (le_max_right _ _)
  refine ⟨2 * √(3 * Λ'), by positivity, min δ₁ (1 / (18 * Λ')), lt_min hδ₁ (by positivity),
    fun δ hδ hδle ↦ ?_⟩
  obtain ⟨L₀, hL₀, hE1L⟩ := hE1 δ hδ (hδle.trans (min_le_left _ _))
  have hq : 9 * Λ' * δ ≤ 1 / 2 := by
    have h1 : δ ≤ 1 / (18 * Λ') := hδle.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  refine ⟨L₀, hL₀, fun L hL N hN _ Ω _ P fIni hG η t ht k ↦ ?_⟩
  have hmom := (hE1L L hL).2 P fIni hG
  have hLpos : 0 < L := hL₀.trans_le hL
  have hε : 0 < L ^ (-1 / β) := Real.rpow_pos_of_pos hLpos _
  have hs : 0 ≤ (L ^ (-1 / β))⁻¹ * t := mul_nonneg (inv_nonneg.2 hε.le) ht.1
  set s : ℝ := (L ^ (-1 / β))⁻¹ * t with hsdef
  set F : ℕ → Ω → ℂ := fun j ω ↦ fourierHat (dysonCoeff (L ^ (-1 / β)) Q (fIni ω) j η s) k
    with hFdef
  have hsum : (fun ω ↦ dysonTrunc (L ^ (-1 / β)) Q (fIni ω) N η s k) =
      ∑ j ∈ Finset.range (N + 1), F j := by
    funext ω
    simp only [dysonTrunc, Finset.sum_apply, hFdef]
  have hF4 : ∀ j, MemLp (F j) 4 P := fun j ↦ lbAux_memLp_four _ Q hR hM fIni hG j η hs k
  -- second moments
  have hm2 : ∀ j ∈ Finset.range (N + 1),
      ∫ ω, ‖F j ω‖ ^ 2 ∂P ≤ Λ' * (Λ' * δ) ^ (2 * j) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · have h0 := integral_sq_fourierHat_signedDysonCoeff_zero_le (L ^ (-1 / β)) Q hMb fIni hG
        η 1 s k
      simp only [signedDysonCoeff, WienerAlgebra.signConjugate_one] at h0
      simpa using h0.trans hBΛ'
    · have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h2j : (2 * j : ℝ) ≤ |Real.log (L ^ (-1 / β))| ^ 3 :=
        le_trans (by exact_mod_cast Nat.mul_le_mul_left 2 hjN) hN
      have h := (hmom j hj1 h2j η t ht k).2
      calc ∫ ω, ‖F j ω‖ ^ 2 ∂P ≤ Λ * (Λ * δ) ^ (2 * j) := h
        _ ≤ Λ' * (Λ' * δ) ^ (2 * j) := by gcongr
  -- the per-order `L⁴` bound
  have hFb : ∀ j ∈ Finset.range (N + 1),
      eLpNorm (F j) 4 P ≤ ENNReal.ofReal (√(3 * Λ') * (9 * Λ' * δ) ^ j) := by
    intro j hj
    refine lbAux_eLpNorm_four_le (hF4 j) (by positivity) ?_
    have hhyp := lbAux_hyper (L ^ (-1 / β)) Q hR hM fIni hG j η hs k
    have hm := hm2 j hj
    have e : (√(3 * Λ') * (9 * Λ' * δ) ^ j) ^ 4 =
        (3 ^ (4 * j + 1) * (Λ' * (Λ' * δ) ^ (2 * j))) ^ 2 := by
      have hsq : (√(3 * Λ')) ^ 2 = 3 * Λ' := Real.sq_sqrt (by positivity)
      have ha4 : (√(3 * Λ')) ^ 4 = (3 * Λ') ^ 2 := by
        rw [show (√(3 * Λ')) ^ 4 = ((√(3 * Λ')) ^ 2) ^ 2 by ring, hsq]
      have e9 : (9 * Λ' * δ) ^ j = ((3 : ℝ) ^ j) ^ 2 * Λ' ^ j * δ ^ j := by
        rw [mul_pow, mul_pow, show (9 : ℝ) = 3 ^ 2 by norm_num, ← pow_mul, mul_comm 2 j,
          pow_mul]
      have e3 : (3 : ℝ) ^ (4 * j + 1) = 3 * ((3 : ℝ) ^ j) ^ 4 := by
        rw [pow_succ, mul_comm 4 j, pow_mul]
        ring
      have eL : (Λ' * δ) ^ (2 * j) = (Λ' ^ j * δ ^ j) ^ 2 := by
        rw [mul_comm 2 j, pow_mul, mul_pow]
      rw [e9, e3, eL]
      rw [show (√(3 * Λ') * (((3 : ℝ) ^ j) ^ 2 * Λ' ^ j * δ ^ j)) ^ 4 =
        (√(3 * Λ')) ^ 4 * (((3 : ℝ) ^ j) ^ 2 * Λ' ^ j * δ ^ j) ^ 4 by ring, ha4]
      ring
    rw [e]
    refine hhyp.trans ?_
    have h0 : 0 ≤ ∫ ω, ‖F j ω‖ ^ 2 ∂P := integral_nonneg fun ω ↦ by positivity
    gcongr
  refine ⟨?_, ?_⟩
  · rw [hsum]
    exact memLp_finsetSum' _ fun j _ ↦ hF4 j
  · rw [hsum]
    refine (eLpNorm_sum_le (by norm_num)).trans ?_
    refine (Finset.sum_le_sum hFb).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by positivity]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Finset.mul_sum]
    have hg : ∑ j ∈ Finset.range (N + 1), (9 * Λ' * δ) ^ j ≤ 2 :=
      (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (by positivity) hq j).trans
        (sum_geometric_two_le _)
    nlinarith [Real.sqrt_nonneg (3 * Λ')]

/-! ## Rectangular truncation and non-resonant couples -/

theorem lbAux_sum_square (N : ℕ) (G : ℕ → ℕ → ℂ) :
    ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1), G a b =
      ∑ n ∈ Finset.range (N + 1), ∑ a ∈ Finset.range (n + 1), G a (n - a) +
        ∑ n ∈ Finset.Icc (N + 1) (2 * N),
          ∑ p ∈ (Finset.antidiagonal n).filter (fun p ↦ p.1 ≤ N ∧ p.2 ≤ N), G p.1 p.2 := by
  rw [← Finset.sum_product' (f := G)]
  have hmaps : ∀ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
      p.1 + p.2 ∈ Finset.range (2 * N + 1) := by
    intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps,
    ← Finset.sum_range_add_sum_Ico _ (show N + 1 ≤ 2 * N + 1 by omega)]
  congr 1
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_range] at hn
    have e : (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p ↦ p.1 + p.2 = n) =
        Finset.antidiagonal n := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_antidiagonal]
      omega
    rw [e, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  · have e : Finset.Icc (N + 1) (2 * N) = Finset.Ico (N + 1) (2 * N + 1) := rfl
    rw [e]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_antidiagonal]
    omega

theorem lbAux_le_sum4 (f : Fin 2 → Fin 2 → ℤˣ → ℤˣ → ℝ) (hf : ∀ a b c e, 0 ≤ f a b c e)
    (a : Fin 2) (b : Fin 2) (c : ℤˣ) (e : ℤˣ) :
    f a b c e ≤ ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : ℤˣ, ∑ e : ℤˣ, f a b c e := by
  have h4 : ∀ a b c, f a b c e ≤ ∑ e : ℤˣ, f a b c e := fun a b c ↦
    Finset.single_le_sum (f := fun e ↦ f a b c e) (fun _ _ ↦ hf _ _ _ _) (Finset.mem_univ e)
  have h3 : ∀ a b, ∑ e : ℤˣ, f a b c e ≤ ∑ c : ℤˣ, ∑ e : ℤˣ, f a b c e := fun a b ↦
    Finset.single_le_sum (f := fun c ↦ ∑ e : ℤˣ, f a b c e)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hf _ _ _ _) (Finset.mem_univ c)
  have h2 : ∀ a, ∑ c : ℤˣ, ∑ e : ℤˣ, f a b c e ≤ ∑ b : Fin 2, ∑ c : ℤˣ, ∑ e : ℤˣ, f a b c e :=
    fun a ↦ Finset.single_le_sum (f := fun b ↦ ∑ c : ℤˣ, ∑ e : ℤˣ, f a b c e)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hf _ _ _ _)
      (Finset.mem_univ b)
  have h1 : ∑ b : Fin 2, ∑ c : ℤˣ, ∑ e : ℤˣ, f a b c e ≤
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : ℤˣ, ∑ e : ℤˣ, f a b c e :=
    Finset.single_le_sum (f := fun a ↦ ∑ b : Fin 2, ∑ c : ℤˣ, ∑ e : ℤˣ, f a b c e)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ hf _ _ _ _) (Finset.mem_univ a)
  exact (h4 a b c).trans ((h3 a b).trans ((h2 a).trans h1))

/-- **Rectangular truncation and non-resonant couples**, with the explicit exponent
`ν = summedCoupleExponent d β` of Proposition 3.16: the correlation of the truncated Dyson series
`F_{≤N}` differs from `∑_{n ≤ N} ρ_{L,n}` by at most
`∑_{n=1}^N Λ(Λδ)ⁿ ε^ν + ∑_{n=N+1}^{2N} Λ(Λδ)ⁿ`. From Proposition 2.12
(`couple_expectation_identity`), both bounds of Proposition 3.16
(`summedOrdinaryCoupleEstimateExp`) and `coupleTerm_eq_sum_orderedCoupleTerm`; the fully resonant
part is `∑_{n ≤ N} ρ_{L,n}` by the definition of `resonantCoeff` (eq. (5.7)). `Λ, δ₀` are those of
Proposition 3.16. -/
theorem lb_nonresonant_reduction_exp {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    (Q : Fin 2 → Multiplier d) (hQint : ∀ η, Integrable fun p ↦ Q η p)
    (hQlip : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {R BM : ℝ} (hR : 0 < R)
    (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) :
    ∃ Λ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ →
      ∃ L₀ > (0 : ℝ), ∀ L, L₀ ≤ L → ∀ N : ℕ, 1 ≤ N →
      (2 * N : ℝ) ≤ |Real.log (L ^ (-1 / β))| ^ 3 →
      ∀ [Fact (0 < L)] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        (fIni : Ω → Fin 2 → WienerAlgebra d L),
        IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M →
        ∀ (η η' : Fin 2), ∀ t ∈ Icc 0 δ, ∀ k : Fin d → ℤ,
          ‖(∫ ω, dysonTrunc (L ^ (-1 / β)) Q (fIni ω) N η ((L ^ (-1 / β))⁻¹ * t) k *
                conj (dysonTrunc (L ^ (-1 / β)) Q (fIni ω) N η' ((L ^ (-1 / β))⁻¹ * t) k) ∂P) -
              ∑ n ∈ Finset.range (N + 1), resonantCoeff d (L ^ (-1 / β)) L Q M n 1 η η' t k‖ ≤
            ∑ n ∈ Finset.Icc 1 N,
                Λ * (Λ * δ) ^ n * (L ^ (-1 / β)) ^ summedCoupleExponent d β +
              ∑ n ∈ Finset.Icc (N + 1) (2 * N), Λ * (Λ * δ) ^ n := by
  classical
  obtain ⟨Λ, hΛ, δ₁, hδ₁, hE1⟩ :=
    summedOrdinaryCoupleEstimateExp.{0} hd hβ Q hQint hQlip M hR hMb hM
  set ν : ℝ := summedCoupleExponent d β
  refine ⟨Λ, hΛ, δ₁, hδ₁, fun δ hδ hδle ↦ ?_⟩
  obtain ⟨L₀, hL₀, hE1L⟩ := hE1 δ hδ hδle
  refine ⟨L₀, hL₀, fun L hL N hN1 hN _ Ω _ P fIni hG η η' t ht k ↦ ?_⟩
  have hb := (hE1L L hL).1
  have hLpos : 0 < L := hL₀.trans_le hL
  have hε : 0 < L ^ (-1 / β) := Real.rpow_pos_of_pos hLpos _
  have hs : 0 ≤ (L ^ (-1 / β))⁻¹ * t := mul_nonneg (inv_nonneg.2 hε.le) ht.1
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isGaussianInitialData hG
  set F : Fin 2 → ℕ → Ω → ℂ := fun η j ω ↦
    fourierHat (dysonCoeff (L ^ (-1 / β)) Q (fIni ω) j η ((L ^ (-1 / β))⁻¹ * t)) k with hF
  set J : Couple → ℂ := fun C ↦ C.coupleTerm (L ^ (-1 / β)) L Q M t k with hJ
  set G : ℕ → ℕ → ℂ := fun a b ↦ ∑ C ∈ coupleFinset a b η η' 1 (-1), J C with hGdef
  -- Proposition 2.12 for each pair of orders
  have hpair : ∀ a b, ∫ ω, F η a ω * conj (F η' b ω) ∂P = G a b := by
    intro a b
    have h := couple_expectation_identity hε Q M hR hM fIni hG η η' 1 (-1) a b ht.1 k
    rw [hGdef]
    simp only [hJ]
    rw [← h]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp [hF, signedDysonCoeff, WienerAlgebra.signConjugate, WienerAlgebra.fourierHat_conj]
  have hint : ∀ a b, Integrable (fun ω ↦ F η a ω * conj (F η' b ω)) P := by
    intro a b
    have h1 := lbAux_memLp_two (L ^ (-1 / β)) Q hR hM fIni hG a η hs k
    have h2 := (lbAux_memLp_two (L ^ (-1 / β)) Q hR hM fIni hG b η' hs k).star
    exact h1.integrable_mul h2
  have hexp : ∫ ω, dysonTrunc (L ^ (-1 / β)) Q (fIni ω) N η ((L ^ (-1 / β))⁻¹ * t) k *
        conj (dysonTrunc (L ^ (-1 / β)) Q (fIni ω) N η' ((L ^ (-1 / β))⁻¹ * t) k) ∂P =
      ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1), G a b := by
    have e : (fun ω ↦ dysonTrunc (L ^ (-1 / β)) Q (fIni ω) N η ((L ^ (-1 / β))⁻¹ * t) k *
          conj (dysonTrunc (L ^ (-1 / β)) Q (fIni ω) N η' ((L ^ (-1 / β))⁻¹ * t) k)) =
        fun ω ↦ ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
          F η a ω * conj (F η' b ω) := by
      funext ω
      simp only [dysonTrunc, map_sum, Finset.sum_mul_sum, hF]
    rw [e, integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint a b]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum _ fun b _ ↦ hint a b]
    exact Finset.sum_congr rfl fun b _ ↦ hpair a b
  rw [hexp, lbAux_sum_square N G]
  -- the fully resonant / non-resonant split at each order `n ≤ N`
  set NR : ℕ → ℂ := fun n ↦ ∑ n₁ ∈ Finset.range (n + 1),
    ∑ C ∈ (coupleFinset n₁ (n - n₁) η η' 1 (-1)).filter (fun C ↦ C.resCount d ≠ n), J C with hNR
  have hsplit : ∀ n, ∑ a ∈ Finset.range (n + 1), G a (n - a) =
      resonantCoeff d (L ^ (-1 / β)) L Q M n 1 η η' t k + NR n :=
    fun n ↦ sum_coupleFinset_split d n η η' 1 J
  simp only [hsplit, Finset.sum_add_distrib]
  have e3 : ∀ a b c : ℂ, a + b + c - a = b + c := fun a b c ↦ by ring
  rw [e3]
  -- `J_C` through the ordered couple terms
  have hJle : ∀ {n n₁ : ℕ} {η₁ η₂ : Fin 2} {ι₁ ι₂ : ℤˣ} (C : Couple), 1 ≤ n → n₁ ≤ n →
      C ∈ coupleFinset n₁ (n - n₁) η₁ η₂ ι₁ ι₂ →
      ‖J C‖ ≤ ∑ e ∈ C.compatibleOrders,
        ‖C.orderedCoupleTerm (L ^ (-1 / β)) L δ Q M t k e‖ := by
    intro n n₁ η₁ η₂ ι₁ ι₂ C hn hn₁ hC
    have hcard : 1 ≤ Fintype.card C.Node := by
      rw [Couple.card_node_of_mem_coupleFinset hC]
      omega
    simp only [hJ]
    rw [Couple.coupleTerm_eq_sum_orderedCoupleTerm C hcard hδ hLpos hR.le _ Q hM ht.1 k]
    exact norm_sum_le _ _
  have hlog : ∀ n : ℕ, n ≤ 2 * N → (n : ℝ) ≤ |Real.log (L ^ (-1 / β))| ^ 3 := fun n hn ↦
    le_trans (by exact_mod_cast hn) hN
  have htt : ∀ (C : Couple) (e : Fin (Fintype.card C.Node) ≃ C.Node),
      (fun (_ : Couple) (_ : Fin (Fintype.card C.Node) ≃ C.Node) ↦ t) C e ∈ Icc 0 δ :=
    fun _ _ ↦ ht
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · -- non-resonant couples, `n ≤ N`
    have hNR0 : NR 0 = 0 := by
      simp only [hNR]
      refine Finset.sum_eq_zero fun n₁ hn₁ ↦ Finset.sum_eq_zero fun C hC ↦ ?_
      exfalso
      obtain ⟨hC1, hC2⟩ := Finset.mem_filter.mp hC
      have hcard : Fintype.card C.Node = 0 := by
        rw [Couple.card_node_of_mem_coupleFinset hC1]
        have := Finset.mem_range.mp hn₁
        omega
      have hfull : C.IsFullyResonant d := fun v ↦
        absurd (Fintype.card_pos_iff.mpr ⟨v⟩) (by omega)
      rw [Couple.isFullyResonant_iff_resCount, hcard] at hfull
      exact hC2 hfull
    have hNRn : ∀ n, 1 ≤ n → n ≤ N →
        ‖NR n‖ ≤ Λ * (Λ * δ) ^ n * (L ^ (-1 / β)) ^ ν := by
      intro n hn1 hnN
      have hE := (hb n hn1 (hlog n (by omega)) _ (fun _ _ ↦ k) htt).1
      refine le_trans ?_ hE
      simp only [hNR]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₁ hn₁ ↦ ?_)
      have hn₁' : n₁ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn₁)
      refine (norm_sum_le _ _).trans ?_
      refine le_trans (Finset.sum_le_sum fun C hC ↦
        hJle C hn1 hn₁' (Finset.mem_filter.mp hC).1) ?_
      exact lbAux_le_sum4 (fun a b c e ↦ ∑ C ∈ (coupleFinset n₁ (n - n₁) a b c e).filter
          (fun C ↦ C.resCount d ≠ n), ∑ e ∈ C.compatibleOrders,
            ‖C.orderedCoupleTerm (L ^ (-1 / β)) L δ Q M t k e‖)
        (fun _ _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        η η' 1 (-1)
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_range_succ', hNR0, norm_zero, add_zero]
    have e : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := rfl
    rw [e, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [add_comm 1 i]
    exact hNRn (i + 1) (by omega) (by have := Finset.mem_range.mp hi; omega)
  · -- the corner `N < n ≤ 2N`
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
    obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
    have hE := (hb n (by omega) (hlog n hn2) _ (fun _ _ ↦ k) htt).2
    refine le_trans ?_ hE
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ norm_nonneg _) ?_
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_le_sum fun n₁ hn₁ ↦ ?_
    have hn₁' : n₁ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn₁)
    simp only [hGdef]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun C hC ↦ hJle C (by omega) hn₁' hC) ?_
    exact lbAux_le_sum4 (fun a b c e ↦ ∑ C ∈ coupleFinset n₁ (n - n₁) a b c e,
        ∑ e ∈ C.compatibleOrders, ‖C.orderedCoupleTerm (L ^ (-1 / β)) L δ Q M t k e‖)
      (fun _ _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      η η' 1 (-1)

end WaveTurbulence
