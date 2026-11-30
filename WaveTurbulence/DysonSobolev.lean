/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.DysonSobolevBound

/-!
# The high-probability Sobolev estimate for the Dyson coefficients (Corollary 3.17)

This file proves the high-probability estimate (3.43) of Corollary 3.17 (Dyson Sobolev bounds) of
the paper, for `s > d/2`; as in the paper, the case of general `s` follows by monotonicity of the
Sobolev norms in `s`. The proof differs from the paper's: the supremum in time is controlled one
Fourier mode at a time by a temporal Sobolev inequality, using the moment bounds for the time
derivatives of the Dyson iterates (`DysonDerivative.lean`).

* `measure_bad_le`: Markov's inequality for `‖F_n^η(τ)‖²_{H^s}` given dominating functions for
  the modes on the box `|k_i| ≤ (4n+1)⌈RL⌉`;
* `measure_bad_zero_le` (`n = 0`, from `E|μ_k|² ≤ B_M`) and `measure_bad_succ_le` (`n ≥ 1`, from
  the temporal Sobolev inequality with `λ = L^{2d} δ⁻¹`, the second moment bound (3.33) of
  Proposition 3.16 and the moment bounds for the time derivatives);
* `measure_exists_le`, `union_count_le`: the union bound over `η` and `2n ≤ |log ε|³`;
* `dysonHighProbabilityEstimate`: the estimate (3.43) for `d ≥ 1` and every `β > 0`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open MeasureTheory ProbabilityTheory Finset Torus LabelledTree WienerAlgebra Hyper
open scoped ENNReal

/-! ### Arithmetic -/

/-- `|box_n| ≤ (5^n (2R+3) L)^d`. -/
theorem card_boxF_le_pow {d n : ℕ} {R L : ℝ} (hR : 0 ≤ R) (hL1 : 1 ≤ L) :
    ((boxF (d := d) ⌈R * L⌉ n).card : ℝ) ≤ ((5 : ℝ) ^ n * (2 * R + 3) * L) ^ d := by
  have hc0 : 0 ≤ ⌈R * L⌉ := Int.ceil_nonneg (by nlinarith)
  have hcL : (2 * (⌈R * L⌉ : ℝ) + 1) ≤ (2 * R + 3) * L := by
    have := (Int.ceil_lt_add_one (R * L)).le
    nlinarith
  have hn4 : (4 * (n : ℝ) + 1) ≤ 5 ^ n := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 4 by norm_num) n
    norm_num at this ⊢
    linarith
  refine (card_boxF_le hc0 n).trans (pow_le_pow_left₀ (by positivity) ?_ d)
  calc (4 * n + 1 : ℝ) * (2 * ⌈R * L⌉ + 1) ≤ 5 ^ n * ((2 * R + 3) * L) :=
        mul_le_mul hn4 hcL (by positivity) (by positivity)
    _ = 5 ^ n * (2 * R + 3) * L := by ring

/-- The arithmetic of the bound for `n = 0`. -/
theorem zero_arith {d : ℕ} {R L W₀ c25 BM δ Λ X : ℝ} (hR : 0 ≤ R) (hL1 : 1 ≤ L) (hW₀ : 0 ≤ W₀)
    (hBM : 0 ≤ BM) (ha : (2 * R + 3) ^ d * W₀ * BM ≤ Λ)
    (hX : X ≤ ((5 : ℝ) ^ 0 * (2 * R + 3) * L) ^ d) :
    X * (W₀ * c25 ^ 0) * BM ≤ Λ * (Λ * δ) ^ (2 * 0) * L ^ (3 * d) := by
  have hLd : L ^ d ≤ L ^ (3 * d) := pow_le_pow_right₀ hL1 (by omega)
  have hLd0 : 0 ≤ L ^ d := by positivity
  simp only [pow_zero, one_mul, mul_one, mul_zero] at hX ⊢
  rw [mul_pow] at hX
  calc X * W₀ * BM ≤ (2 * R + 3) ^ d * L ^ d * W₀ * BM := by gcongr
    _ = ((2 * R + 3) ^ d * W₀ * BM) * L ^ d := by ring
    _ ≤ Λ * L ^ (3 * d) := mul_le_mul ha hLd hLd0 ((by positivity : (0 : ℝ) ≤ _).trans ha)

/-- The arithmetic of the bound for `n ≥ 1`. -/
theorem main_arith {d n : ℕ} {R L W₀ c25 Λ₃ δ Λ : ℝ} (hR : 0 ≤ R) (hL1 : 1 ≤ L) (hW₀ : 0 ≤ W₀)
    (hc25 : 0 ≤ c25) (hΛ₃ : 1 ≤ Λ₃) (hδ : 0 < δ)
    (ha : 3 * (2 * R + 3) ^ d * W₀ * Λ₃ ≤ Λ) (hb : 5 ^ d * c25 * Λ₃ ^ 2 ≤ Λ ^ 2) {X : ℝ}
    (hX : X ≤ ((5 : ℝ) ^ n * (2 * R + 3) * L) ^ d) :
    X * (W₀ * c25 ^ n) * (3 * L ^ (2 * d) * Λ₃ * (Λ₃ * δ) ^ (2 * n)) ≤
      Λ * (Λ * δ) ^ (2 * n) * L ^ (3 * d) := by
  have hΛ0 : 0 ≤ Λ := le_trans (by positivity) ha
  calc X * (W₀ * c25 ^ n) * (3 * L ^ (2 * d) * Λ₃ * (Λ₃ * δ) ^ (2 * n))
      ≤ ((5 : ℝ) ^ n * (2 * R + 3) * L) ^ d * (W₀ * c25 ^ n) *
          (3 * L ^ (2 * d) * Λ₃ * (Λ₃ * δ) ^ (2 * n)) := by gcongr
    _ = (3 * (2 * R + 3) ^ d * W₀ * Λ₃) * (5 ^ d * c25 * Λ₃ ^ 2) ^ n * δ ^ (2 * n) *
          L ^ (3 * d) := by
        rw [mul_pow, mul_pow, mul_pow (5 ^ d * c25) (Λ₃ ^ 2), mul_pow ((5 : ℝ) ^ d) c25,
          mul_pow Λ₃ δ]
        simp only [← pow_mul]
        ring
    _ ≤ Λ * (Λ ^ 2) ^ n * δ ^ (2 * n) * L ^ (3 * d) := by gcongr
    _ = Λ * (Λ * δ) ^ (2 * n) * L ^ (3 * d) := by
        rw [mul_pow Λ δ, pow_mul]
        ring

/-- The temporal Sobolev constant with `λ = L^{2d} δ⁻¹`. -/
theorem mode_arith {d m : ℕ} {L δ Λ₁ Λ₂ Λ₃ : ℝ} (hL1 : 1 ≤ L) (hδ : 0 < δ) (hΛ₁ : 0 < Λ₁)
    (hΛ₂ : 0 < Λ₂) (h1 : Λ₁ ≤ Λ₃) (h2 : Λ₂ ≤ Λ₃) (h3 : 1 ≤ Λ₃) :
    (δ⁻¹ + L ^ (2 * d) * δ⁻¹) * δ * (Λ₁ * (Λ₁ * δ) ^ (2 * (m + 1))) +
        (L ^ (2 * d) * δ⁻¹)⁻¹ * δ * (Λ₂ * L ^ (4 * d) * (Λ₂ * δ) ^ (2 * (m + 1) - 2)) ≤
      3 * L ^ (2 * d) * Λ₃ * (Λ₃ * δ) ^ (2 * (m + 1)) := by
  have hL0 : 0 < L := by linarith
  have hLd : 1 ≤ L ^ (2 * d) := one_le_pow₀ hL1
  have hLd0 : 0 < L ^ (2 * d) := by positivity
  have e1 : (δ⁻¹ + L ^ (2 * d) * δ⁻¹) * δ = 1 + L ^ (2 * d) := by field_simp
  have e2 : (L ^ (2 * d) * δ⁻¹)⁻¹ * δ * (Λ₂ * L ^ (4 * d) * (Λ₂ * δ) ^ (2 * (m + 1) - 2)) =
      L ^ (2 * d) * (Λ₂ * Λ₂ ^ (2 * m) * δ ^ (2 * m + 2)) := by
    rw [show 2 * (m + 1) - 2 = 2 * m by omega, show 4 * d = 2 * d + 2 * d by ring, pow_add,
      mul_pow, pow_add δ]
    field_simp
  have hA : Λ₁ * (Λ₁ * δ) ^ (2 * (m + 1)) ≤ Λ₃ * (Λ₃ * δ) ^ (2 * (m + 1)) := by gcongr
  have hB : Λ₂ * Λ₂ ^ (2 * m) * δ ^ (2 * m + 2) ≤ Λ₃ * (Λ₃ * δ) ^ (2 * (m + 1)) := by
    calc Λ₂ * Λ₂ ^ (2 * m) * δ ^ (2 * m + 2) ≤ Λ₃ * Λ₃ ^ (2 * m) * δ ^ (2 * m + 2) := by gcongr
      _ ≤ Λ₃ * Λ₃ ^ (2 * m + 2) * δ ^ (2 * m + 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ h3 (by omega : 2 * m ≤ 2 * m + 2)) (by positivity)) (by positivity)
      _ = Λ₃ * (Λ₃ * δ) ^ (2 * (m + 1)) := by
          rw [mul_pow, show 2 * (m + 1) = 2 * m + 2 by ring]
          ring
  have hX0 : 0 ≤ Λ₃ * (Λ₃ * δ) ^ (2 * (m + 1)) := by positivity
  rw [e1, e2]
  nlinarith [mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 1 + L ^ (2 * d)),
    mul_le_mul_of_nonneg_left hB hLd0.le, mul_le_mul_of_nonneg_right hLd hX0]

/-- `E / T = L^{-2A}` for `E = Λ (Λδ)^{2n} L^{3d}` and `T = Λ (Λδ)^{2n} L^{3d+2A}`. -/
theorem div_threshold {d n : ℕ} {Λ δ L A : ℝ} (hΛ : 0 < Λ) (hδ : 0 < δ) (hL : 0 < L) :
    Λ * (Λ * δ) ^ (2 * n) * L ^ (3 * d) / (Λ * (Λ * δ) ^ (2 * n) * L ^ (3 * d + 2 * A)) =
      L ^ (-(2 * A)) := by
  have h3 : L ^ ((3 : ℝ) * d) = L ^ (3 * d) := by norm_cast
  have h0 : 0 < L ^ (3 * d) := by positivity
  have h1 : 0 < L ^ (2 * A) := Real.rpow_pos_of_pos hL _
  rw [Real.rpow_add hL, h3, Real.rpow_neg hL.le]
  field_simp

/-- **The union-bound count** `2 (⌊|log ε|³/2⌋ + 1) L^{-2A} ≤ L^{-A}` for `ε = L^{-1/β}` small. -/
theorem union_count_le {L β A : ℝ} (hL1 : 1 ≤ L) (hβ : 0 < β)
    (hsmall : 2 * (|Real.log (L ^ (-1 / β))| + 1) ^ 3 * (L ^ (-1 / β)) ^ (A * β) ≤ 1) :
    2 * ((⌊|Real.log (L ^ (-1 / β))| ^ 3 / 2⌋₊ : ℝ) + 1) * L ^ (-(2 * A)) ≤ L ^ (-A) := by
  set ℓ := |Real.log (L ^ (-1 / β))| with hℓdef
  have hL0 : 0 < L := by linarith
  have hℓ : 0 ≤ ℓ := abs_nonneg _
  have hpow : (L ^ (-1 / β)) ^ (A * β) = L ^ (-A) := by
    rw [← Real.rpow_mul hL0.le, show -1 / β * (A * β) = -A by field_simp]
  rw [hpow] at hsmall
  have hN : (⌊ℓ ^ 3 / 2⌋₊ : ℝ) + 1 ≤ (ℓ + 1) ^ 3 := by
    have := Nat.floor_le (show 0 ≤ ℓ ^ 3 / 2 by positivity)
    nlinarith [pow_nonneg hℓ 2, pow_nonneg hℓ 3]
  have hsplit : L ^ (-(2 * A)) = L ^ (-A) * L ^ (-A) := by
    rw [← Real.rpow_add hL0, show -A + -A = -(2 * A) by ring]
  have hLA : 0 < L ^ (-A) := Real.rpow_pos_of_pos hL0 _
  calc 2 * ((⌊ℓ ^ 3 / 2⌋₊ : ℝ) + 1) * L ^ (-(2 * A))
      ≤ 2 * (ℓ + 1) ^ 3 * L ^ (-A) * L ^ (-A) := by
        rw [hsplit, ← mul_assoc]
        gcongr
    _ ≤ 1 * L ^ (-A) := by gcongr
    _ = L ^ (-A) := one_mul _

/-! ### Probability -/

/-- **The union bound** over `η ∈ {0, 1}` and `2n ≤ ℓ³`. -/
theorem measure_exists_le {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) {ℓ b : ℝ}
    (B : Fin 2 → ℕ → Set Ω)
    (hB : ∀ η (n : ℕ), (2 * n : ℝ) ≤ ℓ ^ 3 → P (B η n) ≤ ENNReal.ofReal b) (hb : 0 ≤ b) :
    P {ω | ∃ η : Fin 2, ∃ n : ℕ, (2 * n : ℝ) ≤ ℓ ^ 3 ∧ ω ∈ B η n} ≤
      ENNReal.ofReal (2 * ((⌊ℓ ^ 3 / 2⌋₊ : ℝ) + 1) * b) := by
  set N := ⌊ℓ ^ 3 / 2⌋₊ with hN
  set S : Fin 2 → ℕ → Set Ω := fun η (n : ℕ) ↦ {ω | (2 * n : ℝ) ≤ ℓ ^ 3 ∧ ω ∈ B η n} with hS
  have hsub : {ω | ∃ η : Fin 2, ∃ n : ℕ, (2 * n : ℝ) ≤ ℓ ^ 3 ∧ ω ∈ B η n} ⊆
      ⋃ η, ⋃ n ∈ Finset.range (N + 1), S η n := by
    rintro ω ⟨η, n, hn, hω⟩
    simp only [Set.mem_iUnion]
    refine ⟨η, n, ?_, hn, hω⟩
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.le_floor (by linarith)
  have hSb : ∀ η n, P (S η n) ≤ ENNReal.ofReal b := by
    intro η n
    by_cases h : (2 * n : ℝ) ≤ ℓ ^ 3
    · exact (measure_mono fun ω hω ↦ hω.2).trans (hB η n h)
    · simp [hS, h]
  have hsum : (2 * ((N : ℝ) + 1) * b : ℝ) = ∑ _η : Fin 2, ∑ _n ∈ Finset.range (N + 1), b := by
    simp [sum_const, card_range]
    ring
  calc P {ω | ∃ η : Fin 2, ∃ n : ℕ, (2 * n : ℝ) ≤ ℓ ^ 3 ∧ ω ∈ B η n}
      ≤ P (⋃ η, ⋃ n ∈ Finset.range (N + 1), S η n) := measure_mono hsub
    _ ≤ ∑ η, ∑ n ∈ Finset.range (N + 1), P (S η n) :=
        (measure_iUnion_fintype_le _ _).trans
          (sum_le_sum fun η _ ↦ measure_biUnion_finset_le _ _)
    _ ≤ ∑ _η : Fin 2, ∑ _n ∈ Finset.range (N + 1), ENNReal.ofReal b :=
        sum_le_sum fun η _ ↦ sum_le_sum fun n _ ↦ hSb η n
    _ = ENNReal.ofReal (2 * ((N : ℝ) + 1) * b) := by
        rw [hsum, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ hb]
        exact sum_congr rfl fun _ _ ↦ (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ hb).symm

section Bad

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ}

/-- **Markov's inequality for the Sobolev norm**, given dominating functions `Ψ_k` for the
modes `|\widehat{F_n^η}(τ,k)|²` with `E Ψ_k ≤ C`. -/
theorem measure_bad_le (ε : ℝ) (Q : Fin 2 → Multiplier d) {R : ℝ} (hR : 0 < R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M) {s : ℝ}
    (hs : 0 ≤ s) (hL1 : 1 ≤ L) (n : ℕ) (η : Fin 2) {a C E T : ℝ}
    (Ψ : (Fin d → ℤ) → Ω → ℝ≥0∞) (hΨm : ∀ k, AEMeasurable (Ψ k) P)
    (hΨ : ∀ k ω, ∀ τ ∈ Set.Icc 0 a,
      ENNReal.ofReal (‖fourierHat (dysonCoeff ε Q (fIni ω) n η τ) k‖ ^ 2) ≤ Ψ k ω)
    (hΨE : ∀ k, ∫⁻ ω, Ψ k ω ∂P ≤ ENNReal.ofReal C)
    (hE : ((boxF (d := d) ⌈R * L⌉ n).card : ℝ) *
      ((1 + d * (R + 1) ^ 2) ^ s * ((25 : ℝ) ^ s) ^ n) * C ≤ E) (hT : 0 < T) :
    P {ω | ∃ τ ∈ Set.Icc 0 a,
      ENNReal.ofReal T < hsNormSq s (dysonCoeff ε Q (fIni ω) n η τ)} ≤
      ENNReal.ofReal (E / T) := by
  set W : ℝ := (1 + d * (R + 1) ^ 2) ^ s * ((25 : ℝ) ^ s) ^ n with hW
  have hW0 : 0 ≤ W := by positivity
  set Φ : Ω → ℝ≥0∞ := fun ω ↦ ∑ k ∈ boxF ⌈R * L⌉ n, ENNReal.ofReal W * Ψ k ω with hΦ
  have hΦm : AEMeasurable Φ P := Finset.aemeasurable_fun_sum _ fun k _ ↦ (hΨm k).const_mul _
  have hΦE : ∫⁻ ω, Φ ω ∂P ≤ ENNReal.ofReal E := by
    calc ∫⁻ ω, Φ ω ∂P = ∑ k ∈ boxF ⌈R * L⌉ n, ENNReal.ofReal W * ∫⁻ ω, Ψ k ω ∂P := by
          rw [hΦ, lintegral_finsetSum' _ fun k _ ↦ (hΨm k).const_mul _]
          exact sum_congr rfl fun k _ ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ∑ k ∈ boxF ⌈R * L⌉ n, ENNReal.ofReal W * ENNReal.ofReal C := by
          gcongr with k
          exact hΨE k
      _ = ENNReal.ofReal ((boxF (d := d) ⌈R * L⌉ n).card * W * C) := by
          rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_mul hW0, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1
          ring
      _ ≤ ENNReal.ofReal E := ENNReal.ofReal_le_ofReal hE
  have hgood := hdata.ae_signedMode_eq_zero hL.out hR.le hM
  refine measure_le_of_lintegral hΦm hT hΦE (N := {ω | ¬ ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ),
    k ∉ ballFinset L R d → initialMode (fIni ω) η ι k = 0}) ?_ ?_
  · rintro ω ⟨τ, hτ, hlt⟩
    by_cases hz : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
        initialMode (fIni ω) η ι k = 0
    · refine Or.inl (le_of_lt (hlt.trans_le
        ((hsNormSq_le_of_good ε Q hR (fIni ω) hz hs hL1 n η hτ.1).trans ?_)))
      exact sum_le_sum fun k _ ↦ by gcongr; exact hΨ k ω τ hτ
    · exact Or.inr hz
  · exact ae_iff.mp (hgood.mono fun ω hω η ι k hk ↦ hω η ι k hk)

/-- **The bound for `n = 0`**, from `E|μ_k|² ≤ B_M`. -/
theorem measure_bad_zero_le (ε : ℝ) (Q : Fin 2 → Multiplier d) {R : ℝ} (hR : 0 < R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) {BM : ℝ}
    (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM) (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M) {s : ℝ}
    (hs : 0 ≤ s) (hL1 : 1 ≤ L) (η : Fin 2) {a E T : ℝ}
    (hE : ((boxF (d := d) ⌈R * L⌉ 0).card : ℝ) *
      ((1 + d * (R + 1) ^ 2) ^ s * ((25 : ℝ) ^ s) ^ 0) * BM ≤ E) (hT : 0 < T) :
    P {ω | ∃ τ ∈ Set.Icc 0 a,
      ENNReal.ofReal T < hsNormSq s (dysonCoeff ε Q (fIni ω) 0 η τ)} ≤
      ENNReal.ofReal (E / T) := by
  refine measure_bad_le ε Q hR hM fIni hdata hs hL1 0 η
    (fun k ω ↦ ENNReal.ofReal (‖fourierHat (fIni ω η) k‖ ^ 2))
    (fun k ↦ ENNReal.measurable_ofReal.comp_aemeasurable
      (((hdata.hasGaussianLaw_mode k η).aemeasurable.norm).pow_const 2)) ?_ ?_ hE hT
  · intro k ω τ _
    rw [dysonCoeff_zero]
  · intro k
    have hint := integrable_norm_pow_fourierHat_signedDysonCoeff ε Q hR hM fIni hdata 1 0 η 1
      le_rfl k
    have hle := integral_sq_fourierHat_signedDysonCoeff_zero_le ε Q hMb fIni hdata η 1 0 k
    simp only [signedDysonCoeff, signConjugate_one, dysonCoeff_zero, mul_one] at hint hle
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun ω ↦ by positivity)]
    exact ENNReal.ofReal_le_ofReal hle

/-- **The bound for `n ≥ 1`**, from the temporal Sobolev inequality with `λ = L^{2d} δ⁻¹`. -/
theorem measure_bad_succ_le (ε : ℝ) (hε : 0 < ε) (Q : Fin 2 → Multiplier d) {R : ℝ}
    (hR : 0 < R) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M) {s : ℝ}
    (hs : 0 ≤ s) (hL1 : 1 ≤ L) (m : ℕ) (η : Fin 2) {δ Λ₁ Λ₂ Λ₃ E T : ℝ} (hδ : 0 < δ)
    (hΛ₁ : 0 < Λ₁) (hΛ₂ : 0 < Λ₂) (h1 : Λ₁ ≤ Λ₃) (h2 : Λ₂ ≤ Λ₃) (h3 : 1 ≤ Λ₃)
    (hE1 : ∀ t ∈ Set.Icc 0 δ, ∀ k : Fin d → ℤ,
      Integrable (fun ω ↦
        ‖fourierHat (dysonCoeff ε Q (fIni ω) (m + 1) η (ε⁻¹ * t)) k‖ ^ 2) P ∧
      ∫ ω, ‖fourierHat (dysonCoeff ε Q (fIni ω) (m + 1) η (ε⁻¹ * t)) k‖ ^ 2 ∂P ≤
        Λ₁ * (Λ₁ * δ) ^ (2 * (m + 1)))
    (hE2 : ∀ t ∈ Set.Icc 0 δ, ∀ k : Fin d → ℤ,
      Integrable (fun ω ↦ ‖deriv (fun t' ↦
        fourierHat (dysonCoeff ε Q (fIni ω) (m + 1) η (ε⁻¹ * t')) k) t‖ ^ 2) P ∧
      ∫ ω, ‖deriv (fun t' ↦
        fourierHat (dysonCoeff ε Q (fIni ω) (m + 1) η (ε⁻¹ * t')) k) t‖ ^ 2 ∂P ≤
        Λ₂ * L ^ (4 * d) * (Λ₂ * δ) ^ (2 * (m + 1) - 2))
    (hE : ((boxF (d := d) ⌈R * L⌉ (m + 1)).card : ℝ) *
      ((1 + d * (R + 1) ^ 2) ^ s * ((25 : ℝ) ^ s) ^ (m + 1)) *
        (3 * L ^ (2 * d) * Λ₃ * (Λ₃ * δ) ^ (2 * (m + 1))) ≤ E) (hT : 0 < T) :
    P {ω | ∃ τ ∈ Set.Icc 0 (δ * ε⁻¹),
      ENNReal.ofReal T < hsNormSq s (dysonCoeff ε Q (fIni ω) (m + 1) η τ)} ≤
      ENNReal.ofReal (E / T) := by
  have hL0 : 0 < L := hL.out
  have hlam : 0 < L ^ (2 * d) * δ⁻¹ := by positivity
  have hder : ∀ k ω u,
      HasDerivAt (modeT ε Q fIni (m + 1) η k ω) (modeD ε Q fIni m η k ω u) u :=
    fun k ω u ↦ (hasDerivAt_comp_mul (inv_pos.mpr hε)
      (hasDerivAt_fourierHat_dysonCoeff_succ ε Q (fIni ω) m η (ε⁻¹ * u) k)).1
  have hB₁ : ∀ k, ∀ t ∈ Set.Icc 0 δ,
      Integrable (fun ω ↦ ‖modeD ε Q fIni m η k ω t‖ ^ 2) P ∧
      ∫ ω, ‖modeD ε Q fIni m η k ω t‖ ^ 2 ∂P ≤
        Λ₂ * L ^ (4 * d) * (Λ₂ * δ) ^ (2 * (m + 1) - 2) := by
    intro k t ht
    have h := hE2 t ht k
    have e : ∀ ω, deriv (fun t' ↦
        fourierHat (dysonCoeff ε Q (fIni ω) (m + 1) η (ε⁻¹ * t')) k) t =
        modeD ε Q fIni m η k ω t := fun ω ↦ (hder k ω t).deriv
    simp only [e] at h
    exact h
  have hex := fun k ↦ exists_sup_mode_bound ε hε Q hR hM fIni hdata m η k hδ hlam
    (fun t ht ↦ hE1 t ht k) (hB₁ k)
  choose Ψ hΨm hΨ hΨE using hex
  refine measure_bad_le ε Q hR hM fIni hdata hs hL1 (m + 1) η Ψ hΨm ?_ hΨE ?_ hT
  · intro k ω τ hτ
    have ht : ε * τ ∈ Set.Icc 0 δ := by
      refine ⟨mul_nonneg hε.le hτ.1, ?_⟩
      calc ε * τ ≤ ε * (δ * ε⁻¹) := mul_le_mul_of_nonneg_left hτ.2 hε.le
        _ = δ := by field_simp
    have e : ε⁻¹ * (ε * τ) = τ := inv_mul_cancel_left₀ hε.ne' τ
    have := hΨ k ω (ε * τ) ht
    simpa only [modeT, e] using this
  · refine le_trans ?_ hE
    gcongr
    exact mode_arith hL1 hδ hΛ₁ hΛ₂ h1 h2 h3

end Bad

/-- **Corollary 3.17 (Dyson Sobolev bounds), eq. (3.43)**, for `s > d/2`, with `δ₀` independent
of `s` and `A`, and `Λ` independent of `A`. With `ε = L^{-1/β}`, outside an event of
probability at most `L^{-A}`, `‖F_n^η(τ)‖²_{H^s} ≤ Λ (Λδ)^{2n} L^{3d+2A}` for all `η`, all `n` with
`2n ≤ |log ε|³` and all `τ ∈ [0, δ ε⁻¹]`. For `d ≥ 1` and every `β > 0`. -/
theorem dysonHighProbabilityEstimate {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    (Q : Fin 2 → Multiplier d) (hQint : ∀ η, Integrable fun p ↦ Q η p)
    (hQlip : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {R BM : ℝ} (hR : 0 < R)
    (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) :
    ∃ δ₀ > (0 : ℝ), ∀ s : ℝ, (d : ℝ) / 2 < s → ∃ Λ > (0 : ℝ), ∀ A : ℝ, 0 < A →
      ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ L₀ > (0 : ℝ), ∀ L, L₀ ≤ L →
      ∀ [Fact (0 < L)] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        (fIni : Ω → Fin 2 → WienerAlgebra d L),
        IsGaussianInitialData P L (fun k η ω ↦ Torus.fourierHat (fIni ω η) k) M →
        P {ω | ∃ η : Fin 2, ∃ n : ℕ, (2 * n : ℝ) ≤ |Real.log (L ^ (-1 / β))| ^ 3 ∧
            ∃ τ ∈ Set.Icc 0 (δ * (L ^ (-1 / β))⁻¹),
              ENNReal.ofReal (Λ * (Λ * δ) ^ (2 * n) * L ^ (3 * d + 2 * A)) <
                hsNormSq s (dysonCoeff (L ^ (-1 / β)) Q (fIni ω) n η τ)} ≤
          ENNReal.ofReal (L ^ (-A)) := by
  obtain ⟨Λ₁, hΛ₁, _ν, _hν, δ₁, hδ₁, hE1⟩ :=
    summedOrdinaryCoupleEstimate hd hβ Q hQint hQlip M hR hMb hM
  obtain ⟨Λ₂, hΛ₂, δ₂, hδ₂, hE2⟩ := dysonDerivativeMomentBounds hd hβ Q hQint hQlip M hR hMb hM
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs ↦ ?_⟩
  have hβ0 : 0 < β := hβ
  have hs0 : 0 ≤ s := le_trans (by positivity) hs.le
  have hBM : 0 ≤ BM := (norm_nonneg _).trans (hMb 0 0 0)
  obtain ⟨Λ₃, hΛ₃⟩ : ∃ Λ₃ : ℝ, Λ₃ = max (max Λ₁ Λ₂) 1 := ⟨_, rfl⟩
  have h1 : Λ₁ ≤ Λ₃ := hΛ₃ ▸ (le_max_left _ _).trans (le_max_left _ _)
  have h2 : Λ₂ ≤ Λ₃ := hΛ₃ ▸ (le_max_right _ _).trans (le_max_left _ _)
  have h3 : 1 ≤ Λ₃ := hΛ₃ ▸ le_max_right _ _
  obtain ⟨W₀, hW₀⟩ : ∃ W₀ : ℝ, W₀ = (1 + d * (R + 1) ^ 2) ^ s := ⟨_, rfl⟩
  have hW₀0 : 0 ≤ W₀ := hW₀ ▸ by positivity
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = max (max (3 * (2 * R + 3) ^ d * W₀ * Λ₃ +
      (2 * R + 3) ^ d * W₀ * BM) (5 ^ d * (25 : ℝ) ^ s * Λ₃ ^ 2)) 1 := ⟨_, rfl⟩
  have hΛ1 : 1 ≤ Λ := hΛ ▸ le_max_right _ _
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ1
  have hΛab : 3 * (2 * R + 3) ^ d * W₀ * Λ₃ + (2 * R + 3) ^ d * W₀ * BM ≤ Λ :=
    hΛ ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hΛa : 3 * (2 * R + 3) ^ d * W₀ * Λ₃ ≤ Λ := by
    have : 0 ≤ (2 * R + 3) ^ d * W₀ * BM := by positivity
    linarith
  have hΛz : (2 * R + 3) ^ d * W₀ * BM ≤ Λ := by
    have : 0 ≤ 3 * (2 * R + 3) ^ d * W₀ * Λ₃ := by positivity
    linarith
  have hΛb : 5 ^ d * (25 : ℝ) ^ s * Λ₃ ^ 2 ≤ Λ ^ 2 :=
    (hΛ ▸ (le_max_right _ _).trans (le_max_left _ _) :
      5 ^ d * (25 : ℝ) ^ s * Λ₃ ^ 2 ≤ Λ).trans (by nlinarith)
  refine ⟨Λ, hΛ0, fun A hA δ hδ hδle ↦ ?_⟩
  obtain ⟨L₁, -, hE1δ⟩ := hE1 δ hδ (hδle.trans (min_le_left _ _))
  obtain ⟨L₂, -, hE2δ⟩ := hE2 δ hδ (hδle.trans (min_le_right _ _))
  obtain ⟨ε₀, hε₀, -, hsmall⟩ := exists_poly_log_mul_rpow_le 2 3 (c := A * β) (by positivity)
  refine ⟨max (max L₁ L₂) (max 1 (ε₀ ^ (-β))),
    lt_of_lt_of_le one_pos ((le_max_left _ _).trans (le_max_right _ _)), fun L hL ↦ ?_⟩
  intro _ Ω _ P fIni hdata
  have hL1 : 1 ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL0 : 0 < L := by linarith
  have hL₁ : L₁ ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hL₂ : L₂ ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hε : 0 < L ^ (-1 / β) := Real.rpow_pos_of_pos hL0 _
  have hεε₀ : L ^ (-1 / β) ≤ ε₀ := by
    have hneg : -1 / β ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hβ0.le
    have h1 : ε₀ ^ (-β) ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
    calc L ^ (-1 / β) ≤ (ε₀ ^ (-β)) ^ (-1 / β) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h1 hneg
      _ = ε₀ := by
          rw [← Real.rpow_mul hε₀.le, show -β * (-1 / β) = 1 by field_simp, Real.rpow_one]
  have hbad : ∀ (η : Fin 2) (n : ℕ), (2 * n : ℝ) ≤ |Real.log (L ^ (-1 / β))| ^ 3 →
      P {ω | ∃ τ ∈ Set.Icc 0 (δ * (L ^ (-1 / β))⁻¹),
        ENNReal.ofReal (Λ * (Λ * δ) ^ (2 * n) * L ^ (3 * d + 2 * A)) <
          hsNormSq s (dysonCoeff (L ^ (-1 / β)) Q (fIni ω) n η τ)} ≤
        ENNReal.ofReal (L ^ (-(2 * A))) := by
    intro η n hn
    have hT : 0 < Λ * (Λ * δ) ^ (2 * n) * L ^ (3 * d + 2 * A) := by
      have := Real.rpow_pos_of_pos hL0 (3 * d + 2 * A)
      positivity
    rw [← div_threshold (d := d) (n := n) hΛ0 hδ hL0]
    rcases n with _ | m
    · exact measure_bad_zero_le _ Q hR hM hMb fIni hdata hs0 hL1 η
        (hW₀ ▸ zero_arith hR.le hL1 hW₀0 hBM hΛz (card_boxF_le_pow hR.le hL1)) hT
    · exact measure_bad_succ_le _ hε Q hR hM fIni hdata hs0 hL1 m η hδ hΛ₁ hΛ₂ h1 h2 h3
        (fun t ht k ↦ (hE1δ L hL₁).2 P fIni hdata (m + 1) (by omega) hn η t ht k)
        (fun t ht k ↦ ⟨(hE2δ L hL₂ P fIni hdata (m + 1) (by omega) hn η t ht k).2.1,
          (hE2δ L hL₂ P fIni hdata (m + 1) (by omega) hn η t ht k).2.2.1⟩)
        (hW₀ ▸ main_arith hR.le hL1 hW₀0 (by positivity) h3 hδ hΛa hΛb
          (card_boxF_le_pow hR.le hL1)) hT
  refine (measure_exists_le P (fun η n ↦ {ω | ∃ τ ∈ Set.Icc 0 (δ * (L ^ (-1 / β))⁻¹),
    ENNReal.ofReal (Λ * (Λ * δ) ^ (2 * n) * L ^ (3 * d + 2 * A)) <
      hsNormSq s (dysonCoeff (L ^ (-1 / β)) Q (fIni ω) n η τ)}) hbad
    (Real.rpow_pos_of_pos hL0 _).le).trans ?_
  exact ENNReal.ofReal_le_ofReal (union_count_le hL1 hβ0 (hsmall _ hε hεε₀))

end WaveTurbulence
