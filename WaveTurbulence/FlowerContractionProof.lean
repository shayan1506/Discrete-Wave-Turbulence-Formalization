/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.FlowerContraction
public import WaveTurbulence.DysonSobolev

/-!
# Proposition 3.26 from the operator-power bound and Corollary 3.17

The rest of the proof of Proposition 3.26 (microscopic well-posedness). The deterministic core,
for one sample, is `microscopic_contraction_of_bounds` (`FlowerContraction.lean`); this file adds:

* the asymptotics in `L`: `q^N ≤ q₀^{-1} L^{-c_A |ln q₀|}` and `2N(4N+1) ≤ |ln ε|³` for
  `N = ⌊c_A ln L⌋` (the first lines of the proof of Proposition 3.26), and the numerical
  conditions behind eqs. (3.81) and (3.82);
* the event `𝓔_{L,A}` (the complement of measurable hulls of the two bad sets, with the
  probability exponent `B = A + 2`).

`microscopic_contraction_of_operatorBound_ge` proves the conclusion of Proposition 3.26 with
`N = ⌊c_A ln L⌋` and the ball radius `L^{-α}` for some `c_A ≥ 1` and `α ≥ 1`
(`c_A = max(γ, γ/|ln q₀|)`, `α = κ + 3a + 2`), from Corollary 3.17
(`dysonHighProbabilityEstimate`) and the operator-power bound `hOpBound` (the statement of
`normEstimatesOnOperator`). The universe of `Ω` is a fixed `u`, so that `hOpBound` can be
instantiated at the sample space of the conclusion.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal ComplexConjugate
open MeasureTheory Set Filter

set_option autoImplicit false

universe u

namespace WaveTurbulence

open Torus Sobolev

/-! ## Asymptotics in `L` -/

/-- **The truncation**: `q^N ≤ q₀^N ≤ q₀^{-1} L^{c_A ln q₀}` for `N = ⌊c_A ln L⌋`. -/
theorem contrAux_pow_floor_le {q q₀ cA L : ℝ} (hq0 : 0 ≤ q) (hqq₀ : q ≤ q₀) (hq₀0 : 0 < q₀)
    (hq₀1 : q₀ < 1) (hL : 1 ≤ L) :
    q ^ ⌊cA * Real.log L⌋₊ ≤ q₀⁻¹ * L ^ (cA * Real.log q₀) := by
  set N := ⌊cA * Real.log L⌋₊
  have hL0 : 0 < L := by linarith
  have hlog : Real.log q₀ < 0 := Real.log_neg hq₀0 hq₀1
  have hN : cA * Real.log L - 1 ≤ N := by
    have := Nat.lt_floor_add_one (cA * Real.log L); linarith
  calc q ^ N ≤ q₀ ^ N := pow_le_pow_left₀ hq0 hqq₀ N
    _ = Real.exp (N * Real.log q₀) := by
        rw [← Real.log_pow, Real.exp_log (pow_pos hq₀0 N)]
    _ ≤ Real.exp ((cA * Real.log L - 1) * Real.log q₀) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonpos_right hN hlog.le)
    _ = q₀⁻¹ * L ^ (cA * Real.log q₀) := by
        rw [Real.rpow_def_of_pos hL0, show (cA * Real.log L - 1) * Real.log q₀ =
          -Real.log q₀ + Real.log L * (cA * Real.log q₀) by ring, Real.exp_add, Real.exp_neg,
          Real.exp_log hq₀0]

/-- `c_A ln L + 1 ≤ (5 c_A + 1) L^{1/5}` for `L ≥ 1`. -/
theorem contrAux_log_le {cA L : ℝ} (hcA : 0 ≤ cA) (hL : 1 ≤ L) :
    cA * Real.log L + 1 ≤ (5 * cA + 1) * L ^ (1 / 5 : ℝ) := by
  have h1 := Real.log_le_rpow_div (x := L) (by linarith) (by norm_num : (0 : ℝ) < 1 / 5)
  have h2 : 1 ≤ L ^ (1 / 5 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have h3 : cA * Real.log L ≤ cA * (L ^ (1 / 5 : ℝ) / (1 / 5)) := mul_le_mul_of_nonneg_left h1 hcA
  have h4 : cA * (L ^ (1 / 5 : ℝ) / (1 / 5)) = 5 * cA * L ^ (1 / 5 : ℝ) := by ring
  nlinarith

/-- Eventually `K L^{-c} ≤ b` (`c, b > 0`). -/
theorem contrAux_eventually_rpow_neg_le {c K b : ℝ} (hc : 0 < c) (hb : 0 < b) :
    ∀ᶠ L in atTop, K * L ^ (-c) ≤ b := by
  have h := (tendsto_rpow_neg_atTop hc).const_mul K
  rw [mul_zero] at h
  exact h.eventually (Iic_mem_nhds hb)

/-- Eventually `1 ≤ N` and `2N(4N+1) ≤ |ln ε|³` for `N = ⌊c_A ln L⌋`, `ε = L^{-1/β}`. -/
theorem contrAux_eventually_N {cA β : ℝ} (hcA : 0 < cA) (hβ : 0 < β) :
    ∀ᶠ L in atTop, 1 ≤ ⌊cA * Real.log L⌋₊ ∧
      ((2 * ⌊cA * Real.log L⌋₊ * (4 * ⌊cA * Real.log L⌋₊ + 1) : ℕ) : ℝ) ≤
        |Real.log (L ^ (-1 / β))| ^ 3 := by
  have hlog := Real.tendsto_log_atTop
  filter_upwards [(hlog.const_mul_atTop hcA).eventually_ge_atTop 1,
    hlog.eventually_ge_atTop (max 1 (β ^ 3 * (8 * cA ^ 2 + 2 * cA))),
    eventually_gt_atTop 0] with L h1 h2 hL0
  refine ⟨(Nat.one_le_floor_iff _).2 h1, ?_⟩
  set y := Real.log L
  have hy1 : 1 ≤ y := (le_max_left _ _).trans h2
  have hy2 : β ^ 3 * (8 * cA ^ 2 + 2 * cA) ≤ y := (le_max_right _ _).trans h2
  have hN : (⌊cA * y⌋₊ : ℝ) ≤ cA * y := Nat.floor_le (by positivity)
  have habs : |Real.log (L ^ (-1 / β))| = y / β := by
    rw [Real.log_rpow hL0, abs_mul, abs_of_nonneg (show 0 ≤ y by linarith), abs_div, abs_neg,
      abs_one, abs_of_pos hβ]
    ring
  rw [habs]
  push_cast
  have hN0 : (0 : ℝ) ≤ ⌊cA * y⌋₊ := Nat.cast_nonneg _
  calc 2 * (⌊cA * y⌋₊ : ℝ) * (4 * ⌊cA * y⌋₊ + 1) ≤ 2 * (cA * y) * (4 * (cA * y) + 1) := by
        gcongr
    _ = y * (y * (8 * cA ^ 2) + 2 * cA) := by ring
    _ ≤ y * (y * (8 * cA ^ 2) + y * (2 * cA)) :=
        mul_le_mul_of_nonneg_left (by
          have := le_mul_of_one_le_left (show (0 : ℝ) ≤ 2 * cA by positivity) hy1
          linarith) (by linarith)
    _ = y ^ 2 * (8 * cA ^ 2 + 2 * cA) := by ring
    _ ≤ y ^ 2 * (y / β ^ 3) := by
        gcongr
        rw [le_div_iff₀ (by positivity)]
        linarith
    _ = (y / β) ^ 3 := by field_simp

/-- **The numerical conditions** behind eqs. (3.81) and (3.82), for `C_F = √Λ L^a`, `C_L = Λ L^κ`,
`r = L^{-α}`, `T ‖\tilde C‖ ≤ C₀ B_Q δ`, with `α = κ + 3a + 2` and `γ = κ + 5a + α + 3`. -/
theorem flowerContraction_numerics {L Λ q₀ q δ₀ δ C₀ BQ cA a κ α γ : ℝ} {N : ℕ} (hL : 1 ≤ L)
    (hΛ : 1 ≤ Λ) (hq₀ : 0 < q₀) (hq0 : 0 ≤ q) (hδ : 0 ≤ δ) (hδδ₀ : δ ≤ δ₀) (hC₀ : 0 ≤ C₀)
    (hBQ : 0 ≤ BQ) (hcA : 0 ≤ cA) (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hα : α = κ + 3 * a + 2)
    (hγ : γ = κ + 5 * a + α + 3) (hqN : q ^ N ≤ q₀⁻¹ * L ^ (-γ))
    (hN : (N : ℝ) + 1 ≤ (5 * cA + 1) * L ^ (1 / 5 : ℝ))
    (hK : (2 * (1 + Λ) * (C₀ * BQ * δ₀) * ((5 * cA + 1) ^ 5 * (√Λ ^ 5 * q₀⁻¹)) +
      2 * (1 + Λ) * (C₀ * BQ * δ₀) * (156 * (2 * √Λ + 1) ^ 3) +
      2 * (1 + Λ) * (C₀ * BQ * δ₀) * (780 * (2 * √Λ + 1) ^ 3) + Λ * q₀⁻¹ + 4) *
        L ^ (-2 : ℝ) ≤ 1 / 2) :
    Λ * L ^ κ * q ^ N ≤ 1 / 2 ∧
    2 * (1 + Λ * L ^ κ) * (C₀ * BQ * δ * ((N + 1) ^ 5 * ((√Λ * L ^ a) ^ 5 * q ^ N)) +
      C₀ * BQ * δ * (156 * (L ^ (-α) * L ^ (-α) * (2 * (√Λ * L ^ a) + L ^ (-α)) ^ 3))) ≤
      L ^ (-α) ∧
    2 * (1 + Λ * L ^ κ) * (C₀ * BQ * δ * (780 * (L ^ (-α) * (2 * (√Λ * L ^ a) +
      L ^ (-α)) ^ 3))) < 1 := by
  have hL0 : 0 < L := by linarith
  have hmul : ∀ x y : ℝ, L ^ x * L ^ y = L ^ (x + y) := fun x y ↦ (Real.rpow_add hL0 x y).symm
  have hpow : ∀ (x : ℝ) (n : ℕ), (L ^ x) ^ n = L ^ (n * x) := fun x n ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, mul_comm]
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hLκ : 1 ≤ L ^ κ := Real.one_le_rpow hL hκ
  have hLa : 1 ≤ L ^ a := Real.one_le_rpow hL ha
  have hr1 : L ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by linarith)
  have hr0 : 0 ≤ L ^ (-α) := by positivity
  have hsq : 0 ≤ √Λ := Real.sqrt_nonneg Λ
  have hΛ0 : 0 ≤ Λ := by linarith
  have hδ₀ : 0 ≤ δ₀ := hδ.trans hδδ₀
  set TC := C₀ * BQ * δ₀ with hTC
  have hTC0 : 0 ≤ TC := by positivity
  have hTCδ : C₀ * BQ * δ ≤ TC := mul_le_mul_of_nonneg_left hδδ₀ (by positivity)
  have hTCδ0 : 0 ≤ C₀ * BQ * δ := by positivity
  set K₁ := 2 * (1 + Λ) * TC * ((5 * cA + 1) ^ 5 * (√Λ ^ 5 * q₀⁻¹))
  set K₂ := 2 * (1 + Λ) * TC * (156 * (2 * √Λ + 1) ^ 3)
  set K₃ := 2 * (1 + Λ) * TC * (780 * (2 * √Λ + 1) ^ 3)
  have hK₁ : 0 ≤ K₁ := by positivity
  have hK₂ : 0 ≤ K₂ := by positivity
  have hK₃ : 0 ≤ K₃ := by positivity
  have hm2 : 0 ≤ L ^ (-2 : ℝ) := by positivity
  have hCL : 1 + Λ * L ^ κ ≤ (1 + Λ) * L ^ κ := by
    have : (1 + Λ) * L ^ κ = L ^ κ + Λ * L ^ κ := by ring
    linarith
  have hCF : 2 * (√Λ * L ^ a) + L ^ (-α) ≤ (2 * √Λ + 1) * L ^ a := by
    have : (2 * √Λ + 1) * L ^ a = 2 * (√Λ * L ^ a) + L ^ a := by ring
    linarith
  have hCF0 : 0 ≤ 2 * (√Λ * L ^ a) + L ^ (-α) := by positivity
  have hN5 : ((N : ℝ) + 1) ^ 5 ≤ (5 * cA + 1) ^ 5 * L ^ (1 : ℝ) := by
    calc ((N : ℝ) + 1) ^ 5 ≤ ((5 * cA + 1) * L ^ (1 / 5 : ℝ)) ^ 5 :=
          pow_le_pow_left₀ (by positivity) hN 5
      _ = (5 * cA + 1) ^ 5 * L ^ (1 : ℝ) := by
          rw [mul_pow, hpow]; norm_num
  -- the three exponent identities
  have e1 : L ^ κ * (L ^ (1 : ℝ) * (L ^ ((5 : ℕ) * a) * L ^ (-γ))) = L ^ (-α) * L ^ (-2 : ℝ) := by
    rw [hmul, hmul, hmul, hmul]
    congr 1
    push_cast
    rw [hγ]; ring
  have e2 : L ^ κ * (L ^ (-α) * L ^ (-α) * (L ^ ((3 : ℕ) * a))) = L ^ (-α) * L ^ (-2 : ℝ) := by
    rw [hmul, hmul, hmul, hmul]
    congr 1
    push_cast
    rw [hα]; ring
  have e3 : L ^ κ * (L ^ (-α) * L ^ ((3 : ℕ) * a)) = L ^ (-2 : ℝ) := by
    rw [hmul, hmul]
    congr 1
    push_cast
    rw [hα]; ring
  have e4 : L ^ κ * L ^ (-γ) ≤ L ^ (-2 : ℝ) := by
    rw [hmul]
    exact Real.rpow_le_rpow_of_exponent_le hL (by rw [hγ, hα]; linarith)
  have hK' : K₁ * L ^ (-2 : ℝ) + K₂ * L ^ (-2 : ℝ) + K₃ * L ^ (-2 : ℝ) +
      Λ * q₀⁻¹ * L ^ (-2 : ℝ) + 4 * L ^ (-2 : ℝ) ≤ 1 / 2 := by
    have : (K₁ + K₂ + K₃ + Λ * q₀⁻¹ + 4) * L ^ (-2 : ℝ) = K₁ * L ^ (-2 : ℝ) +
        K₂ * L ^ (-2 : ℝ) + K₃ * L ^ (-2 : ℝ) + Λ * q₀⁻¹ * L ^ (-2 : ℝ) + 4 * L ^ (-2 : ℝ) := by
      ring
    linarith
  have hp1 : 0 ≤ K₁ * L ^ (-2 : ℝ) := mul_nonneg hK₁ hm2
  have hp2 : 0 ≤ K₂ * L ^ (-2 : ℝ) := mul_nonneg hK₂ hm2
  have hp3 : 0 ≤ K₃ * L ^ (-2 : ℝ) := mul_nonneg hK₃ hm2
  have hp4 : 0 ≤ Λ * q₀⁻¹ * L ^ (-2 : ℝ) := by positivity
  have hp5 : 0 ≤ 4 * L ^ (-2 : ℝ) := by positivity
  have hKs : K₁ * L ^ (-2 : ℝ) + K₂ * L ^ (-2 : ℝ) ≤ 1 / 2 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · calc Λ * L ^ κ * q ^ N ≤ Λ * L ^ κ * (q₀⁻¹ * L ^ (-γ)) :=
          mul_le_mul_of_nonneg_left hqN (by positivity)
      _ = Λ * q₀⁻¹ * (L ^ κ * L ^ (-γ)) := by ring
      _ ≤ Λ * q₀⁻¹ * L ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left e4 (by positivity)
      _ ≤ 1 / 2 := by linarith
  · have t1 : 2 * (1 + Λ * L ^ κ) * (C₀ * BQ * δ * ((N + 1) ^ 5 * ((√Λ * L ^ a) ^ 5 * q ^ N))) ≤
        L ^ (-α) * (K₁ * L ^ (-2 : ℝ)) := by
      calc 2 * (1 + Λ * L ^ κ) * (C₀ * BQ * δ * ((N + 1) ^ 5 * ((√Λ * L ^ a) ^ 5 * q ^ N)))
          ≤ 2 * ((1 + Λ) * L ^ κ) * (TC * (((5 * cA + 1) ^ 5 * L ^ (1 : ℝ)) *
              (√Λ ^ 5 * L ^ ((5 : ℕ) * a) * (q₀⁻¹ * L ^ (-γ))))) := by
            rw [mul_pow, hpow]
            gcongr
        _ = K₁ * (L ^ κ * (L ^ (1 : ℝ) * (L ^ ((5 : ℕ) * a) * L ^ (-γ)))) := by ring
        _ = L ^ (-α) * (K₁ * L ^ (-2 : ℝ)) := by rw [e1]; ring
    have t2 : 2 * (1 + Λ * L ^ κ) * (C₀ * BQ * δ * (156 * (L ^ (-α) * L ^ (-α) *
        (2 * (√Λ * L ^ a) + L ^ (-α)) ^ 3))) ≤ L ^ (-α) * (K₂ * L ^ (-2 : ℝ)) := by
      calc 2 * (1 + Λ * L ^ κ) * (C₀ * BQ * δ * (156 * (L ^ (-α) * L ^ (-α) *
            (2 * (√Λ * L ^ a) + L ^ (-α)) ^ 3)))
          ≤ 2 * ((1 + Λ) * L ^ κ) * (TC * (156 * (L ^ (-α) * L ^ (-α) *
              ((2 * √Λ + 1) * L ^ a) ^ 3))) := by gcongr
        _ = K₂ * (L ^ κ * (L ^ (-α) * L ^ (-α) * (L ^ a) ^ 3)) := by ring
        _ = L ^ (-α) * (K₂ * L ^ (-2 : ℝ)) := by rw [hpow, e2]; ring
    calc _ ≤ L ^ (-α) * (K₁ * L ^ (-2 : ℝ)) + L ^ (-α) * (K₂ * L ^ (-2 : ℝ)) := by
          rw [mul_add]; exact add_le_add t1 t2
      _ = L ^ (-α) * (K₁ * L ^ (-2 : ℝ) + K₂ * L ^ (-2 : ℝ)) := by ring
      _ ≤ L ^ (-α) * 1 := mul_le_mul_of_nonneg_left (by linarith) hr0
      _ = L ^ (-α) := mul_one _
  · calc 2 * (1 + Λ * L ^ κ) * (C₀ * BQ * δ * (780 * (L ^ (-α) * (2 * (√Λ * L ^ a) +
          L ^ (-α)) ^ 3)))
        ≤ 2 * ((1 + Λ) * L ^ κ) * (TC * (780 * (L ^ (-α) * ((2 * √Λ + 1) * L ^ a) ^ 3))) := by
          gcongr
      _ = K₃ * (L ^ κ * (L ^ (-α) * (L ^ a) ^ 3)) := by ring
      _ = K₃ * L ^ (-2 : ℝ) := by rw [hpow, e3]
      _ ≤ 1 / 2 := by linarith
      _ < 1 := by norm_num

/-! ## The good event -/

/-- The event `𝓔_{L,A}` of the proof of Proposition 3.26: the complement of measurable hulls of
two bad sets of probability `≤ x` each, with `2x ≤ y`, has probability `≥ 1 - y`. -/
theorem flowerContraction_good_event {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (S₁ S₂ : Set Ω) {x y : ℝ} (h₁ : P S₁ ≤ ENNReal.ofReal x) (h₂ : P S₂ ≤ ENNReal.ofReal x)
    (hx : 0 ≤ x) (hxy : 2 * x ≤ y) :
    ∃ E : Set Ω, MeasurableSet E ∧ ENNReal.ofReal (1 - y) ≤ P E ∧
      ∀ ω ∈ E, ω ∉ S₁ ∧ ω ∉ S₂ := by
  have hmU : MeasurableSet (toMeasurable P S₁ ∪ toMeasurable P S₂) :=
    (measurableSet_toMeasurable P S₁).union (measurableSet_toMeasurable P S₂)
  refine ⟨(toMeasurable P S₁ ∪ toMeasurable P S₂)ᶜ, hmU.compl, ?_, fun ω hω ↦ ?_⟩
  · rw [prob_compl_eq_one_sub hmU]
    have hU : P (toMeasurable P S₁ ∪ toMeasurable P S₂) ≤ ENNReal.ofReal y := by
      calc P (toMeasurable P S₁ ∪ toMeasurable P S₂)
          ≤ P (toMeasurable P S₁) + P (toMeasurable P S₂) := measure_union_le _ _
        _ = P S₁ + P S₂ := by rw [measure_toMeasurable, measure_toMeasurable]
        _ ≤ ENNReal.ofReal x + ENNReal.ofReal x := add_le_add h₁ h₂
        _ = ENNReal.ofReal (2 * x) := by rw [two_mul, ENNReal.ofReal_add hx hx]
        _ ≤ ENNReal.ofReal y := ENNReal.ofReal_le_ofReal hxy
    rw [ENNReal.ofReal_sub _ (by linarith), ENNReal.ofReal_one]
    exact tsub_le_tsub_left hU 1
  · simp only [mem_compl_iff, mem_union, not_or] at hω
    exact ⟨fun h ↦ hω.1 (subset_toMeasurable P S₁ h), fun h ↦ hω.2 (subset_toMeasurable P S₂ h)⟩

/-! ## Proposition 3.26 for one sample -/

/-- **Proposition 3.26 for one sample**: the conclusion of the proposition at a sample `ω` from
the Dyson bounds of Corollary 3.17 (`h3`) and the operator-power bounds (`h7`) at that sample and
the numerical conditions `hLN`, `hball` and `hlip`. -/
theorem microscopic_contraction_of_sample {d : ℕ} {L : ℝ} [Fact (0 < L)] {s : ℝ}
    {hs : (d : ℝ) / 2 < s}
    (ε : ℝ) (Q : Fin 2 → Multiplier d) (fIni : Fin 2 → WienerAlgebra d L) {R : ℝ}
    (hz : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode fIni η ι k = 0)
    {N : ℕ} (hN1 : 1 ≤ N) {T δ Λ Λ₃ Λ₇ C₀ BQ a e3 κ r X : ℝ} (hε : 0 < ε) (hTdef : T = δ * ε⁻¹)
    (hδ : 0 < δ) (hq : Λ * δ ≤ 1 / 2) (hL1 : 1 ≤ L) (hΛ1 : 1 ≤ Λ) (hΛ₃ : 0 < Λ₃) (hΛ3 : Λ₃ ≤ Λ)
    (hΛ₇ : 0 < Λ₇)
    (hΛ7 : Λ₇ ≤ Λ) (hC₀ : 0 ≤ C₀) (hr : 0 ≤ r) (he3 : e3 = 2 * a)
    (hC₀b : ∀ (η : Fin 2) (t : ℝ) (f : Fin 5 → Sobolev d L s hs),
      ‖signedOperatorHs ε Q η 1 t f‖ ≤ C₀ * |ε| * ‖Q η‖ * ∏ i, ‖f i‖)
    (hQ : ∀ η, ‖Q η‖ ≤ BQ) (hNX : ((2 * N * (4 * N + 1) : ℕ) : ℝ) ≤ X)
    (h3 : ∀ (η : Fin 2) (j : ℕ), (2 * j : ℝ) ≤ X → ∀ τ ∈ Icc (0 : ℝ) T,
      hsNormSq s (dysonCoeff ε Q fIni j η τ) ≤ ENNReal.ofReal (Λ₃ * (Λ₃ * δ) ^ (2 * j) * L ^ e3))
    (h7 : ∀ m : ℕ, 1 ≤ m → m ≤ N →
      ‖flowerLinearX ε Q (dysonPartialSumX hs ε Q fIni hz N T) ^ m‖ ≤
        Λ₇ * (Λ₇ * δ) ^ m * L ^ κ)
    (hLN : Λ * L ^ κ * (Λ * δ) ^ N ≤ 1 / 2)
    (hball : 2 * (1 + Λ * L ^ κ) * (C₀ * BQ * δ * ((N + 1) ^ 5 * ((√Λ * L ^ a) ^ 5 *
      (Λ * δ) ^ N)) + C₀ * BQ * δ * (156 * (r * r * (2 * (√Λ * L ^ a) + r) ^ 3))) ≤ r)
    (hlip : 2 * (1 + Λ * L ^ κ) * (C₀ * BQ * δ * (780 * (r * (2 * (√Λ * L ^ a) + r) ^ 3))) <
      1) :
    ∃ hU : IsUnit (1 - flowerLinearX ε Q (dysonPartialSumX hs ε Q fIni hz N T)),
      MapsTo (microPsi ε Q (dysonPartialSumX hs ε Q fIni hz N T) (dysonX hs ε Q fIni hz 0 T) hU)
        {v | ‖v‖ ≤ r} {v | ‖v‖ ≤ r} ∧
      (∃ K : ℝ≥0, K < 1 ∧ LipschitzOnWith K (microPsi ε Q (dysonPartialSumX hs ε Q fIni hz N T)
        (dysonX hs ε Q fIni hz 0 T) hU) {v | ‖v‖ ≤ r}) ∧
      ∃ v ∈ {v : PathPair d L s hs T | ‖v‖ ≤ r}, microPsi ε Q (dysonPartialSumX hs ε Q fIni hz N T)
          (dysonX hs ε Q fIni hz 0 T) hU v = v ∧
        (∀ w ∈ {v : PathPair d L s hs T | ‖v‖ ≤ r}, microPsi ε Q
          (dysonPartialSumX hs ε Q fIni hz N T) (dysonX hs ε Q fIni hz 0 T) hU w = w → w = v) ∧
        (∀ w ∈ {v : PathPair d L s hs T | ‖v‖ ≤ r},
          IsIPSolutionX ε Q fIni (dysonPartialSumX hs ε Q fIni hz N T + w) ↔ w = v) ∧
        (∀ G : PathPair d L s hs T,
          IsIPSolutionX ε Q fIni G ↔ G = dysonPartialSumX hs ε Q fIni hz N T + v) ∧
        ∃ f : Fin 2 → ℝ → Sobolev d L s hs,
          (∀ (η : Fin 2) (t : Icc (0 : ℝ) T),
            f η t = Sobolev.expILaplacian t ((dysonPartialSumX hs ε Q fIni hz N T + v) η t)) ∧
          IsQNLSSolution ε Q T fIni f ∧
          ∀ g, IsQNLSSolution ε Q T fIni g → ∀ η, EqOn (g η) (f η) (Icc 0 T) := by
  have hL0 : 0 < L := by linarith
  have hT0 : 0 ≤ T := by rw [hTdef]; exact mul_nonneg hδ.le (inv_nonneg.2 hε.le)
  have hq0 : 0 ≤ Λ * δ := by positivity
  have hBQ : 0 ≤ BQ := (norm_nonneg _).trans (hQ 0)
  -- the Dyson coefficients (Corollary 3.17): `‖F_j‖ ≤ √Λ L^a (Λδ)^j`
  have hF : ∀ j ≤ N, ‖dysonX hs ε Q fIni hz j T‖ ≤ √Λ * L ^ a * (Λ * δ) ^ j := by
    intro j hj
    have hY0 : 0 ≤ √Λ * L ^ a * (Λ * δ) ^ j := by positivity
    refine (pi_norm_le_iff_of_nonneg hY0).2 fun η ↦ ?_
    have hjX : (2 * j : ℝ) ≤ X := by
      have h1 : 2 * j ≤ 2 * N * (4 * N + 1) :=
        (Nat.mul_le_mul_left 2 hj).trans (Nat.le_mul_of_pos_right _ (by omega))
      have h2 : ((2 * j : ℕ) : ℝ) ≤ ((2 * N * (4 * N + 1) : ℕ) : ℝ) := Nat.cast_le.2 h1
      push_cast at h2
      exact h2.trans (by exact_mod_cast hNX)
    have hsq : ‖dysonPath hs ε Q fIni hz j η T‖ ^ 2 ≤ Λ₃ * (Λ₃ * δ) ^ (2 * j) * L ^ e3 := by
      refine (Sobolev.norm_path_sq_le_iff _ (by positivity)).2 fun τ ↦ ?_
      rw [Sobolev.toWiener_dysonPath]
      exact h3 η j hjX τ τ.2
    have hLa2 : (L ^ a) ^ 2 = L ^ e3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, he3]
      ring_nf
    have hY2 : Λ₃ * (Λ₃ * δ) ^ (2 * j) * L ^ e3 ≤ (√Λ * L ^ a * (Λ * δ) ^ j) ^ 2 := by
      have e : (√Λ * L ^ a * (Λ * δ) ^ j) ^ 2 = Λ * L ^ e3 * (Λ * δ) ^ (2 * j) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), hLa2, ← pow_mul, mul_comm j 2]
      rw [e]
      have : Λ₃ * (Λ₃ * δ) ^ (2 * j) ≤ Λ * (Λ * δ) ^ (2 * j) := by gcongr
      calc Λ₃ * (Λ₃ * δ) ^ (2 * j) * L ^ e3 ≤ Λ * (Λ * δ) ^ (2 * j) * L ^ e3 :=
            mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hL0.le e3)
        _ = Λ * L ^ e3 * (Λ * δ) ^ (2 * j) := by ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hY0 two_ne_zero).1 (hsq.trans hY2)
  -- the operator powers: `‖𝓛^m‖ ≤ Λ L^κ (Λδ)^m`
  have hLm : ∀ m, 1 ≤ m → m ≤ N →
      ‖flowerLinearX ε Q (dysonPartialSumX hs ε Q fIni hz N T) ^ m‖ ≤
        Λ * L ^ κ * (Λ * δ) ^ m := by
    intro m hm1 hmN
    refine (h7 m hm1 hmN).trans ?_
    have : Λ₇ * (Λ₇ * δ) ^ m ≤ Λ * (Λ * δ) ^ m := by gcongr
    calc Λ₇ * (Λ₇ * δ) ^ m * L ^ κ
        ≤ Λ * (Λ * δ) ^ m * L ^ κ := mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hL0.le κ)
      _ = Λ * L ^ κ * (Λ * δ) ^ m := by ring
  -- the quintic constant
  have hCq : ‖tildeCX (L := L) (hs := hs) ε Q T‖ ≤ C₀ * ε * BQ := by
    refine contrAux_norm_tildeCX_le ε Q (by positivity) fun η t f ↦ ?_
    refine (hC₀b η t f).trans ?_
    rw [abs_of_pos hε]
    have := hQ η
    gcongr
  have hTC : ∀ Y : ℝ, T * (C₀ * ε * BQ * Y) = C₀ * BQ * δ * Y := fun Y ↦ by
    rw [hTdef]; field_simp
  have hball' : 2 * (1 + Λ * L ^ κ) * (T * (C₀ * ε * BQ * ((N + 1) ^ 5 * ((√Λ * L ^ a) ^ 5 *
      (Λ * δ) ^ N))) + T * (C₀ * ε * BQ * (156 * (r * r * (2 * (√Λ * L ^ a) + r) ^ 3)))) ≤ r := by
    rw [hTC, hTC]; exact hball
  have hlip' : 2 * (1 + Λ * L ^ κ) * (T * (C₀ * ε * BQ * (780 * (r *
      (2 * (√Λ * L ^ a) + r) ^ 3)))) < 1 := by
    rw [hTC]; exact hlip
  exact microscopic_contraction_of_bounds ε Q fIni hz hN1 hT0 (by positivity) (by positivity) hq0
    hq hr hCq hF hLm hLN hball' hlip'

/-! ## Proposition 3.26 from the operator-power bound and Corollary 3.17 -/

/-- **Proposition 3.26 (microscopic well-posedness), conditional on the operator-power bound,
with `c_A ≥ 1` and `α ≥ 1`**: the conclusion of Proposition 3.26 with `N = ⌊c_A ln L⌋` and the
ball radius `L^{-α}` for some `c_A ≥ 1` and `α ≥ 1`, from the operator-power bound `hOpBound` (the
statement of `normEstimatesOnOperator`, for the same model data) and Corollary 3.17
(`dysonHighProbabilityEstimate`). The truncation coefficient is `c_A = max(γ, γ/|ln q₀|)` (any
`c_A ≥ γ/|ln q₀|` gives `q^N ≤ q₀^{-1} L^{-γ}`), and `α = κ + 3a + 2 ≥ 2`. -/
theorem microscopic_contraction_of_operatorBound_ge {d : ℕ} (hd : 0 < d) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) {β : ℝ} (hβ : 0 < β)
    (Q : Fin 2 → Multiplier d) (hQint : ∀ η, Integrable fun p ↦ Q η p)
    (hQlip : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {R BM : ℝ} (hR : 0 < R)
    (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (hOpBound : ∃ Λ₁ > (0 : ℝ), ∃ Λ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ A : ℝ, 0 < A → ∀ δ, 0 < δ →
      δ ≤ δ₀ → ∃ L₀ > (0 : ℝ), ∀ L, L₀ ≤ L → ∀ N : ℕ, 1 ≤ N →
      ((2 * N * (4 * N + 1) : ℕ) : ℝ) ≤ |Real.log (L ^ (-1 / β))| ^ 3 →
      ∀ [Fact (0 < L)] {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
        (fIni : Ω → Fin 2 → WienerAlgebra d L),
        IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M →
        P {ω | ¬ FlowerKernelNormBound (L ^ (-1 / β)) Q (fIni ω) N Λ₁ δ A} ≤
            ENNReal.ofReal (L ^ (-A)) ∧
        (∀ ω, FlowerKernelNormBound (L ^ (-1 / β)) Q (fIni ω) N Λ₁ δ A →
          ∀ hz : (∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
            initialMode (fIni ω) η ι k = 0),
          ∀ m : ℕ, 1 ≤ m → m ≤ N →
            ‖flowerLinearX (L ^ (-1 / β)) Q (dysonPartialSumX hs (L ^ (-1 / β)) Q (fIni ω) hz N
                (δ * (L ^ (-1 / β))⁻¹)) ^ m‖ ≤
              Λ * (Λ * δ) ^ m * L ^ ((d : ℝ) + (2 * d + A + 2) / (5 * d + 2))) ∧
        P {ω | ¬ ∃ hz : (∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
            initialMode (fIni ω) η ι k = 0),
          ∀ m : ℕ, 1 ≤ m → m ≤ N →
            ‖flowerLinearX (L ^ (-1 / β)) Q (dysonPartialSumX hs (L ^ (-1 / β)) Q (fIni ω) hz N
                (δ * (L ^ (-1 / β))⁻¹)) ^ m‖ ≤
              Λ * (Λ * δ) ^ m * L ^ ((d : ℝ) + (2 * d + A + 2) / (5 * d + 2))} ≤
          ENNReal.ofReal (L ^ (-A))) :
    ∃ δ₀ > (0 : ℝ), ∀ A : ℝ, 0 < A → ∃ cA ≥ (1 : ℝ), ∃ α ≥ (1 : ℝ),
      ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ L₀ > (0 : ℝ), ∀ L, L₀ ≤ L →
      ∀ [Fact (0 < L)] {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
        (fIni : Ω → Fin 2 → WienerAlgebra d L),
        IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M →
        ∃ E : Set Ω, MeasurableSet E ∧ ENNReal.ofReal (1 - L ^ (-A)) ≤ P E ∧
          ∀ ω ∈ E, ∃ hz : (∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
              initialMode (fIni ω) η ι k = 0),
            let ε : ℝ := L ^ (-1 / β)
            let T : ℝ := δ * ε⁻¹
            let N : ℕ := ⌊cA * Real.log L⌋₊
            let F : PathPair d L s hs T := dysonPartialSumX hs ε Q (fIni ω) hz N T
            let F₀ : PathPair d L s hs T := dysonX hs ε Q (fIni ω) hz 0 T
            let Z : Set (PathPair d L s hs T) := {v | ‖v‖ ≤ L ^ (-α)}
            -- `Id - 𝓛` is invertible on `𝒳²`
            ∃ hU : IsUnit (1 - flowerLinearX ε Q F),
              -- `Ψ` maps `𝒵` into itself and is a strict contraction there
              MapsTo (microPsi ε Q F F₀ hU) Z Z ∧
              (∃ K : ℝ≥0, K < 1 ∧ LipschitzOnWith K (microPsi ε Q F F₀ hU) Z) ∧
              -- its fixed point `v` is the unique fixed point and the unique remainder in `𝒵`
              ∃ v ∈ Z, microPsi ε Q F F₀ hU v = v ∧
                (∀ w ∈ Z, microPsi ε Q F F₀ hU w = w → w = v) ∧
                (∀ w ∈ Z, IsIPSolutionX ε Q (fIni ω) (F + w) ↔ w = v) ∧
                -- `F_{≤N} + v` is the unique solution in `𝒳²` of the interaction-picture equation
                (∀ G : PathPair d L s hs T, IsIPSolutionX ε Q (fIni ω) G ↔ G = F + v) ∧
                -- it yields the unique solution of (qNLS)
                ∃ f : Fin 2 → ℝ → Sobolev d L s hs,
                  (∀ (η : Fin 2) (t : Icc (0 : ℝ) T),
                    f η t = Sobolev.expILaplacian t ((F + v) η t)) ∧
                  IsQNLSSolution ε Q T (fIni ω) f ∧
                  ∀ g, IsQNLSSolution ε Q T (fIni ω) g → ∀ η, EqOn (g η) (f η) (Icc 0 T) := by
  obtain ⟨Λ₁, -, Λ₇, hΛ₇, δ₇, hδ₇, H7⟩ := hOpBound
  obtain ⟨δ₃, hδ₃, H3⟩ := dysonHighProbabilityEstimate hd hβ Q hQint hQlip M hR hMb hM
  obtain ⟨Λ₃, hΛ₃, H3⟩ := H3 s hs
  obtain ⟨C₀, hC₀, hC₀b⟩ := Sobolev.exists_norm_signedOperatorHs_le hs
  obtain ⟨BQ, hBQdef⟩ : ∃ BQ : ℝ, BQ = ‖Q 0‖ + ‖Q 1‖ := ⟨_, rfl⟩
  have hBQ0 : 0 ≤ BQ := by rw [hBQdef]; positivity
  have hQ : ∀ η, ‖Q η‖ ≤ BQ := fun η ↦ by
    rw [hBQdef]
    fin_cases η
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · exact le_add_of_nonneg_left (norm_nonneg _)
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ : ℝ, Λ = max (max Λ₃ Λ₇) 1 := ⟨_, rfl⟩
  have hΛ1 : 1 ≤ Λ := hΛdef ▸ le_max_right _ _
  have hΛ3 : Λ₃ ≤ Λ := hΛdef ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hΛ7 : Λ₇ ≤ Λ := hΛdef ▸ (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨δ₀, hδ₀def⟩ : ∃ δ₀ : ℝ, δ₀ = min (min δ₃ δ₇) (1 / (4 * Λ)) := ⟨_, rfl⟩
  have hδ₀0 : 0 < δ₀ := hδ₀def ▸ lt_min (lt_min hδ₃ hδ₇) (by positivity)
  have hδ₀3 : δ₀ ≤ δ₃ := hδ₀def ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hδ₀7 : δ₀ ≤ δ₇ := hδ₀def ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hδ₀Λ : δ₀ ≤ 1 / (4 * Λ) := hδ₀def ▸ min_le_right _ _
  obtain ⟨q₀, hq₀def⟩ : ∃ q₀ : ℝ, q₀ = Λ * δ₀ := ⟨_, rfl⟩
  have hq₀0 : 0 < q₀ := by rw [hq₀def]; positivity
  have hq₀4 : q₀ ≤ 1 / 4 := by
    calc q₀ = Λ * δ₀ := hq₀def
      _ ≤ Λ * (1 / (4 * Λ)) := mul_le_mul_of_nonneg_left hδ₀Λ (by linarith)
      _ = 1 / 4 := by field_simp
  have hlogq₀ : Real.log q₀ < 0 := Real.log_neg hq₀0 (by linarith)
  refine ⟨δ₀, hδ₀0, fun A hA ↦ ?_⟩
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = A + 2 := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hBdef]; linarith
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = 3 * d / 2 + B := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [hadef]; positivity
  have hκ0 : (0 : ℝ) ≤ (d : ℝ) + (2 * d + B + 2) / (5 * d + 2) := by positivity
  obtain ⟨α, hαdef⟩ : ∃ α : ℝ, α = ((d : ℝ) + (2 * d + B + 2) / (5 * d + 2)) + 3 * a + 2 :=
    ⟨_, rfl⟩
  have hα0 : 0 < α := by rw [hαdef]; positivity
  have hα1 : 1 ≤ α := by rw [hαdef]; linarith
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ, γ = ((d : ℝ) + (2 * d + B + 2) / (5 * d + 2)) + 5 * a + α + 3 :=
    ⟨_, rfl⟩
  have hγ0 : 0 < γ := by rw [hγdef]; positivity
  have hγ1 : 1 ≤ γ := by rw [hγdef]; linarith
  obtain ⟨cA, hcAdef⟩ : ∃ cA : ℝ, cA = max γ (γ / (-Real.log q₀)) := ⟨_, rfl⟩
  have hcA1 : 1 ≤ cA := hγ1.trans (hcAdef ▸ le_max_left _ _)
  have hcA0 : 0 < cA := by linarith
  have hcAγ : cA * Real.log q₀ ≤ -γ := by
    have h1 : γ / (-Real.log q₀) ≤ cA := hcAdef ▸ le_max_right _ _
    have h2 : γ / (-Real.log q₀) * Real.log q₀ = -γ := by
      rw [div_mul_eq_mul_div, div_eq_iff (neg_ne_zero.2 hlogq₀.ne)]
      ring
    calc cA * Real.log q₀ ≤ γ / (-Real.log q₀) * Real.log q₀ :=
          mul_le_mul_of_nonpos_right h1 hlogq₀.le
      _ = -γ := h2
  refine ⟨cA, hcA1, α, hα1, fun δ hδ hδδ₀ ↦ ?_⟩
  obtain ⟨L₃, -, H3⟩ := H3 B hB0 δ hδ (hδδ₀.trans hδ₀3)
  obtain ⟨L₇, -, H7⟩ := H7 B hB0 δ hδ (hδδ₀.trans hδ₀7)
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 2 * (1 + Λ) * (C₀ * BQ * δ₀) * ((5 * cA + 1) ^ 5 *
      (√Λ ^ 5 * q₀⁻¹)) + 2 * (1 + Λ) * (C₀ * BQ * δ₀) * (156 * (2 * √Λ + 1) ^ 3) +
      2 * (1 + Λ) * (C₀ * BQ * δ₀) * (780 * (2 * √Λ + 1) ^ 3) + Λ * q₀⁻¹ + 4 := ⟨_, rfl⟩
  have hK4 : 4 ≤ K := by
    have h1 : 0 ≤ 2 * (1 + Λ) * (C₀ * BQ * δ₀) * ((5 * cA + 1) ^ 5 * (√Λ ^ 5 * q₀⁻¹)) := by
      positivity
    have h2 : 0 ≤ 2 * (1 + Λ) * (C₀ * BQ * δ₀) * (156 * (2 * √Λ + 1) ^ 3) := by positivity
    have h3 : 0 ≤ 2 * (1 + Λ) * (C₀ * BQ * δ₀) * (780 * (2 * √Λ + 1) ^ 3) := by positivity
    have h4 : 0 ≤ Λ * q₀⁻¹ := by positivity
    rw [hKdef]
    linarith
  have hev := (contrAux_eventually_N hcA0 (by linarith : (0 : ℝ) < β)).and
    ((contrAux_eventually_rpow_neg_le (K := K) (c := 2) (by norm_num)
      (by norm_num : (0 : ℝ) < 1 / 2)).and (eventually_ge_atTop (max (max L₃ L₇) 1)))
  obtain ⟨L₈, hL₈⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max L₈ 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun L hL _ Ω _ P fIni hdata ↦ ?_⟩
  obtain ⟨⟨hN1, hNlog⟩, hKL, hLmax⟩ := hL₈ L ((le_max_left _ _).trans hL)
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hLmax
  have hL0 : 0 < L := by linarith
  have hLL₃ : L₃ ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hLmax
  have hLL₇ : L₇ ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hLmax
  have hm2 : 0 ≤ L ^ (-2 : ℝ) := by positivity
  have := (hdata.hasGaussianLaw 0).isProbabilityMeasure
  have H3L := H3 L hLL₃ P fIni hdata
  obtain ⟨-, -, H7L⟩ := H7 L hLL₇ ⌊cA * Real.log L⌋₊ hN1 hNlog P fIni hdata
  have hxy : 2 * L ^ (-B) ≤ L ^ (-A) := by
    have e : L ^ (-B) = L ^ (-A) * L ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hL0, hBdef]; ring_nf
    rw [e]
    have h4 : 4 * L ^ (-2 : ℝ) ≤ K * L ^ (-2 : ℝ) := mul_le_mul_of_nonneg_right hK4 hm2
    have h2 : 2 * L ^ (-2 : ℝ) ≤ 1 := by linarith
    have hA0 : 0 ≤ L ^ (-A) := Real.rpow_nonneg hL0.le (-A)
    calc 2 * (L ^ (-A) * L ^ (-2 : ℝ)) = L ^ (-A) * (2 * L ^ (-2 : ℝ)) := by ring
      _ ≤ L ^ (-A) * 1 := mul_le_mul_of_nonneg_left h2 hA0
      _ = L ^ (-A) := mul_one _
  obtain ⟨E, hEm, hEP, hE⟩ := flowerContraction_good_event P _ _ H3L H7L (by positivity) hxy
  refine ⟨E, hEm, hEP, fun ω hω ↦ ?_⟩
  obtain ⟨hω3, hω7⟩ := hE ω hω
  simp only [mem_ofPred_eq, not_not] at hω7
  obtain ⟨hz, hLm⟩ := hω7
  simp only [mem_ofPred_eq, not_exists, not_and, not_lt] at hω3
  refine ⟨hz, ?_⟩
  have hε0 : 0 < L ^ (-1 / β) := Real.rpow_pos_of_pos hL0 _
  have hqq₀ : Λ * δ ≤ q₀ := hq₀def ▸ mul_le_mul_of_nonneg_left hδδ₀ (by linarith)
  have hqN : (Λ * δ) ^ ⌊cA * Real.log L⌋₊ ≤ q₀⁻¹ * L ^ (-γ) :=
    (contrAux_pow_floor_le (by positivity) hqq₀ hq₀0 (by linarith) hL1).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 hcAγ)
        (inv_nonneg.2 hq₀0.le))
  have hNb : ((⌊cA * Real.log L⌋₊ : ℕ) : ℝ) + 1 ≤ (5 * cA + 1) * L ^ (1 / 5 : ℝ) := by
    have hlog0 : 0 ≤ cA * Real.log L := mul_nonneg hcA0.le (Real.log_nonneg hL1)
    have h1 : ((⌊cA * Real.log L⌋₊ : ℕ) : ℝ) ≤ cA * Real.log L := Nat.floor_le hlog0
    have h2 := contrAux_log_le hcA0.le hL1
    linarith
  obtain ⟨hLN, hball, hlip⟩ := flowerContraction_numerics hL1 hΛ1 hq₀0 (by positivity) hδ.le hδδ₀
    hC₀.le hBQ0 hcA0.le ha0 hκ0 hαdef hγdef hqN hNb (hKdef ▸ hKL)
  have hLπ : 1 ≤ 2 * Real.pi * L :=
    hL1.trans (le_mul_of_one_le_left (by linarith) (by linarith [Real.two_le_pi]))
  exact microscopic_contraction_of_sample (L ^ (-1 / β)) Q (fIni ω) hz hN1 hε0 rfl hδ
    (hqq₀.trans (by linarith)) hL1 hΛ1 hΛ₃ hΛ3 hΛ₇ hΛ7 hC₀.le (by positivity)
    (by rw [hadef]; ring) (fun η t f ↦ hC₀b L hLπ _ Q η 1 t f) hQ hNlog hω3 hLm hLN hball hlip

end WaveTurbulence
