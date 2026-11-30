/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.FlowerOperatorSchur
public import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Bounds on the powers of the linear operator, from the high-probability bound

`norm_estimates_on_operator_of_normEstimate` proves the operator-power bound behind
Proposition 3.25 from the high-probability bound on the flower kernel sums (hypothesis `hNormY`, the
statement of `normEstimateOnY`), with:

* part (a): `hNormY` itself (`Λ₁` = the constant of `normEstimateOnY`);
* part (b): on the event of (a), `‖𝓛^m‖ ≤ Λ (Λδ)^m L^{d+(2d+A+2)/(5d+2)}` for `1 ≤ m ≤ N`, from
  `schurAux_norm_flowerLinearX_pow_le` (`FlowerOperatorSchur.lean`) and the geometric series over
  `n ∈ I_m^N` (`powAux_sum_bound`);
* part (c): (b) and the almost sure vanishing of the modes outside `B_R`: with probability at
  least `1 - L^{-A}`, the bound of (b) holds for all `1 ≤ m ≤ N`.

Since `d + (2d+A+2)/(5d+2) ≤ 2d + A` (`operatorPower_exponent_le`), part (c) gives Proposition 3.25
(`linear_operator_power_estimates`). The universe of `Ω` is a fixed `u`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal ComplexConjugate
open MeasureTheory Set

set_option autoImplicit false

universe u

namespace WaveTurbulence

open Torus Sobolev WienerAlgebra

/-! ## The geometric series over `n ∈ I_m^N` -/

theorem powAux_sum_filter_pow_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2) (m X : ℕ) :
    ∑ n ∈ Finset.Icc (4 * m) X, (if 4 ∣ n then ρ ^ (n / 4) else 0) ≤ 2 * ρ ^ m := by
  rw [← Finset.sum_filter]
  have hinj : Set.InjOn (fun n : ℕ ↦ n / 4) ↑((Finset.Icc (4 * m) X).filter (4 ∣ ·)) := by
    intro n hn n' hn' h
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hn hn'
    have h1 := Nat.div_mul_cancel hn.2
    have h2 := Nat.div_mul_cancel hn'.2
    simp only at h
    rw [← h1, ← h2, h]
  rw [← Finset.sum_image (f := fun b ↦ ρ ^ b) hinj]
  have hsub : ((Finset.Icc (4 * m) X).filter (4 ∣ ·)).image (fun n ↦ n / 4) ⊆
      Finset.Ico m (X / 4 + 1) := by
    intro b hb
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at hb
    obtain ⟨n, ⟨⟨h1, h2⟩, -⟩, rfl⟩ := hb
    simp only [Finset.mem_Ico]
    exact ⟨(Nat.le_div_iff_mul_le (by norm_num)).2 (by omega),
      Nat.lt_succ_of_le (Nat.div_le_div_right h2)⟩
  calc ∑ b ∈ ((Finset.Icc (4 * m) X).filter (4 ∣ ·)).image (fun n ↦ n / 4), ρ ^ b
      ≤ ∑ b ∈ Finset.Ico m (X / 4 + 1), ρ ^ b :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ ↦ pow_nonneg hρ0 b
    _ ≤ ρ ^ m / (1 - ρ) := geom_sum_Ico_le_of_lt_one hρ0 (by linarith)
    _ ≤ 2 * ρ ^ m := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [pow_nonneg hρ0 m]

/-- `C_n (2nR+3)^d ≤ 2^{s/2} 3^d D^n` with `D = (1+R)^{s+d}`. -/
theorem powAux_C_le {s R : ℝ} (hs0 : 0 ≤ s) (hR : 0 ≤ R) (d n : ℕ) :
    schurAux_C s R n * (2 * (n * R) + 3) ^ d ≤
      2 ^ (s / 2) * 3 ^ d * ((1 + R) ^ (s + d)) ^ n := by
  have hR1 : 1 ≤ 1 + R := by linarith
  have hB : 1 + (n : ℝ) * R ≤ (1 + R) ^ n := one_add_mul_le_pow (by linarith) n
  have h1 : 1 + ((n : ℝ) * R) ^ 2 ≤ ((1 + R) ^ n) ^ 2 := by
    have : 0 ≤ (n : ℝ) * R := by positivity
    nlinarith
  have h2 : (1 + ((n : ℝ) * R) ^ 2) ^ (s / 2) ≤ ((1 + R) ^ s) ^ n := by
    calc (1 + ((n : ℝ) * R) ^ 2) ^ (s / 2) ≤ (((1 + R) ^ n) ^ 2) ^ (s / 2) :=
          Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = ((1 + R) ^ s) ^ n := by
          rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1; push_cast; ring
  have h3 : 2 * ((n : ℝ) * R) + 3 ≤ 3 * (1 + R) ^ n := by
    nlinarith [mul_nonneg (Nat.cast_nonneg n) hR]
  have h4 : (2 * ((n : ℝ) * R) + 3) ^ d ≤ 3 ^ d * ((1 + R) ^ (d : ℝ)) ^ n := by
    calc (2 * ((n : ℝ) * R) + 3) ^ d ≤ (3 * (1 + R) ^ n) ^ d :=
          pow_le_pow_left₀ (by positivity) h3 d
      _ = 3 ^ d * ((1 + R) ^ (d : ℝ)) ^ n := by
          rw [mul_pow, Real.rpow_natCast, ← pow_mul, ← pow_mul, mul_comm n d]
  have e : ((1 + R) ^ (s + d)) ^ n = ((1 + R) ^ s) ^ n * ((1 + R) ^ (d : ℝ)) ^ n := by
    rw [Real.rpow_add (by positivity), mul_pow]
  rw [e, schurAux_C]
  calc 2 ^ (s / 2) * (1 + ((n : ℝ) * R) ^ 2) ^ (s / 2) * (2 * ((n : ℝ) * R) + 3) ^ d
      ≤ 2 ^ (s / 2) * ((1 + R) ^ s) ^ n * (3 ^ d * ((1 + R) ^ (d : ℝ)) ^ n) := by
        gcongr
    _ = _ := by ring

/-- **The geometric series over the orders**: with `b_n = Λ₁(Λ₁δ)^{n/4} L^κ` for `4 ∣ n`,
`∑_{n ∈ I_m^N} 4 C_n (2nR+3)^d b_n ≤ 2 (4 · 2^{s/2} 3^d) Λ₁ (D⁴ Λ₁ δ)^m L^κ` when `D⁴Λ₁δ ≤ 1/2`. -/
theorem powAux_sum_bound {s R Λ₁ δ Lk : ℝ} (hs0 : 0 ≤ s) (hR : 0 ≤ R) (hΛ₁ : 0 ≤ Λ₁)
    (hδ : 0 ≤ δ) (hLk : 0 ≤ Lk) (d m X : ℕ)
    (hρ : ((1 + R) ^ (s + d)) ^ 4 * (Λ₁ * δ) ≤ 1 / 2) :
    ∑ n ∈ Finset.Icc (4 * m) X, 4 * (schurAux_C s R n * (2 * (n * R) + 3) ^ d *
        (if 4 ∣ n then Λ₁ * (Λ₁ * δ) ^ (n / 4) * Lk else 0)) ≤
      2 * (4 * 2 ^ (s / 2) * 3 ^ d) * Λ₁ * (((1 + R) ^ (s + d)) ^ 4 * (Λ₁ * δ)) ^ m * Lk := by
  set D := (1 + R) ^ (s + d) with hD
  set K₀ : ℝ := 4 * 2 ^ (s / 2) * 3 ^ d
  set ρ := D ^ 4 * (Λ₁ * δ)
  have hD0 : 0 ≤ D := by positivity
  have hρ0 : 0 ≤ ρ := by positivity
  have hterm : ∀ n ∈ Finset.Icc (4 * m) X, 4 * (schurAux_C s R n * (2 * (n * R) + 3) ^ d *
      (if 4 ∣ n then Λ₁ * (Λ₁ * δ) ^ (n / 4) * Lk else 0)) ≤
      K₀ * Λ₁ * Lk * (if 4 ∣ n then ρ ^ (n / 4) else 0) := by
    intro n _
    by_cases h4 : 4 ∣ n
    · rw [ite_eq_left h4, ite_eq_left h4]
      have hC := powAux_C_le hs0 hR d n
      have hn : D ^ n = (D ^ 4) ^ (n / 4) := by rw [← pow_mul, Nat.mul_div_cancel' h4]
      calc 4 * (schurAux_C s R n * (2 * (n * R) + 3) ^ d * (Λ₁ * (Λ₁ * δ) ^ (n / 4) * Lk))
          ≤ 4 * (2 ^ (s / 2) * 3 ^ d * D ^ n * (Λ₁ * (Λ₁ * δ) ^ (n / 4) * Lk)) := by gcongr
        _ = K₀ * Λ₁ * Lk * ρ ^ (n / 4) := by rw [hn, mul_pow]; ring
    · rw [ite_eq_right h4, ite_eq_right h4]; simp
  calc _ ≤ ∑ n ∈ Finset.Icc (4 * m) X, K₀ * Λ₁ * Lk * (if 4 ∣ n then ρ ^ (n / 4) else 0) :=
        Finset.sum_le_sum hterm
    _ = K₀ * Λ₁ * Lk * ∑ n ∈ Finset.Icc (4 * m) X, (if 4 ∣ n then ρ ^ (n / 4) else 0) := by
        rw [Finset.mul_sum]
    _ ≤ K₀ * Λ₁ * Lk * (2 * ρ ^ m) :=
        mul_le_mul_of_nonneg_left (powAux_sum_filter_pow_le hρ0 hρ m X) (by positivity)
    _ = 2 * K₀ * Λ₁ * ρ ^ m * Lk := by ring

/-! ## The operator powers from the high-probability bound -/

set_option linter.unusedVariables false in
/-- **The bounds on the powers of the linear operator, conditional on the high-probability
bound**: from the hypothesis `hNormY` (the statement of `normEstimateOnY`, for the same model data),
with probability at least `1 - L^{-A}`, `‖𝓛^m‖ ≤ Λ (Λδ)^m L^{d+(2d+A+2)/(5d+2)}` for all
`1 ≤ m ≤ N`; this implies Proposition 3.25. -/
theorem norm_estimates_on_operator_of_normEstimate {d : ℕ} (hd : 0 < d) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) {β : ℝ} (hβ : 0 < β)
    (Q : Fin 2 → Multiplier d) (hQint : ∀ η, Integrable fun p ↦ Q η p)
    (hQlip : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {R BM : ℝ} (hR : 0 < R)
    (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (hNormY : ∃ Λ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ A : ℝ, 0 < A →
      ∃ L₀ > (0 : ℝ), ∀ L, L₀ ≤ L → ∀ N : ℕ, 1 ≤ N →
      ((2 * N * (4 * N + 1) : ℕ) : ℝ) ≤ |Real.log (L ^ (-1 / β))| ^ 3 →
      ∀ [Fact (0 < L)] {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
        (fIni : Ω → Fin 2 → WienerAlgebra d L),
        IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M →
        P {ω | ¬ FlowerKernelNormBound (L ^ (-1 / β)) Q (fIni ω) N Λ δ A} ≤
          ENNReal.ofReal (L ^ (-A))) :
    ∃ Λ₁ > (0 : ℝ), ∃ Λ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ A : ℝ, 0 < A → ∀ δ, 0 < δ → δ ≤ δ₀ →
      ∃ L₀ > (0 : ℝ), ∀ L, L₀ ≤ L → ∀ N : ℕ, 1 ≤ N →
      ((2 * N * (4 * N + 1) : ℕ) : ℝ) ≤ |Real.log (L ^ (-1 / β))| ^ 3 →
      ∀ [Fact (0 < L)] {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
        (fIni : Ω → Fin 2 → WienerAlgebra d L),
        IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M →
        -- the event of the high-probability bound `FlowerKernelNormBound` (its constant `Λ₁`)
        P {ω | ¬ FlowerKernelNormBound (L ^ (-1 / β)) Q (fIni ω) N Λ₁ δ A} ≤
            ENNReal.ofReal (L ^ (-A)) ∧
        -- on that event (where `F_{≤N} ∈ 𝒳²`), simultaneously for `1 ≤ m ≤ N`
        (∀ ω, FlowerKernelNormBound (L ^ (-1 / β)) Q (fIni ω) N Λ₁ δ A →
          ∀ hz : (∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
            initialMode (fIni ω) η ι k = 0),
          ∀ m : ℕ, 1 ≤ m → m ≤ N →
            ‖flowerLinearX (L ^ (-1 / β)) Q (dysonPartialSumX hs (L ^ (-1 / β)) Q (fIni ω) hz N
                (δ * (L ^ (-1 / β))⁻¹)) ^ m‖ ≤
              Λ * (Λ * δ) ^ m * L ^ ((d : ℝ) + (2 * d + A + 2) / (5 * d + 2))) ∧
        -- in particular, with probability at least `1 - L^{-A}`
        P {ω | ¬ ∃ hz : (∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
            initialMode (fIni ω) η ι k = 0),
          ∀ m : ℕ, 1 ≤ m → m ≤ N →
            ‖flowerLinearX (L ^ (-1 / β)) Q (dysonPartialSumX hs (L ^ (-1 / β)) Q (fIni ω) hz N
                (δ * (L ^ (-1 / β))⁻¹)) ^ m‖ ≤
              Λ * (Λ * δ) ^ m * L ^ ((d : ℝ) + (2 * d + A + 2) / (5 * d + 2))} ≤
          ENNReal.ofReal (L ^ (-A)) := by
  obtain ⟨Λ₁, hΛ₁, δ₁, hδ₁, HY⟩ := hNormY
  have hs0 : 0 ≤ s := le_trans (by positivity) hs.le
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = (1 + R) ^ (s + d) := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := hDdef ▸ Real.one_le_rpow (by linarith) (by positivity)
  obtain ⟨K₀, hK₀def⟩ : ∃ K₀ : ℝ, K₀ = 4 * 2 ^ (s / 2) * 3 ^ d := ⟨_, rfl⟩
  have hK₀ : 0 < K₀ := by rw [hK₀def]; positivity
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ : ℝ, Λ = max (2 * K₀ * Λ₁) (D ^ 4 * Λ₁) := ⟨_, rfl⟩
  have hΛa : 2 * K₀ * Λ₁ ≤ Λ := hΛdef ▸ le_max_left _ _
  have hΛb : D ^ 4 * Λ₁ ≤ Λ := hΛdef ▸ le_max_right _ _
  have hΛ0 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛa
  obtain ⟨δ₀, hδ₀def⟩ : ∃ δ₀ : ℝ, δ₀ = min δ₁ (1 / (2 * (D ^ 4 * Λ₁))) := ⟨_, rfl⟩
  have hδ₀0 : 0 < δ₀ := hδ₀def ▸ lt_min hδ₁ (by positivity)
  have hδ₀1 : δ₀ ≤ δ₁ := hδ₀def ▸ min_le_left _ _
  have hδ₀2 : δ₀ ≤ 1 / (2 * (D ^ 4 * Λ₁)) := hδ₀def ▸ min_le_right _ _
  refine ⟨Λ₁, hΛ₁, Λ, hΛ0, δ₀, hδ₀0, fun A hA δ hδ hδδ₀ ↦ ?_⟩
  obtain ⟨L₀, -, H⟩ := HY δ hδ (hδδ₀.trans hδ₀1) A hA
  refine ⟨max L₀ 1, lt_of_lt_of_le one_pos (le_max_right _ _),
    fun L hL N hN hNlog _ Ω _ P fIni hdata ↦ ?_⟩
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have hL0 : 0 < L := by linarith
  have hPa := H L ((le_max_left _ _).trans hL) N hN hNlog P fIni hdata
  have hρ : ((1 + R) ^ (s + d)) ^ 4 * (Λ₁ * δ) ≤ 1 / 2 := by
    rw [← hDdef]
    have h1 : δ ≤ 1 / (2 * (D ^ 4 * Λ₁)) := hδδ₀.trans hδ₀2
    have h2 : 0 < D ^ 4 * Λ₁ := by positivity
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hb : ∀ ω, FlowerKernelNormBound (L ^ (-1 / β)) Q (fIni ω) N Λ₁ δ A →
      ∀ hz : (∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
        initialMode (fIni ω) η ι k = 0),
      ∀ m : ℕ, 1 ≤ m → m ≤ N →
        ‖flowerLinearX (L ^ (-1 / β)) Q (dysonPartialSumX hs (L ^ (-1 / β)) Q (fIni ω) hz N
            (δ * (L ^ (-1 / β))⁻¹)) ^ m‖ ≤
          Λ * (Λ * δ) ^ m * L ^ ((d : ℝ) + (2 * d + A + 2) / (5 * d + 2)) := by
    intro ω hK hz m hm hmN
    set Lk := L ^ ((d : ℝ) + (2 * d + A + 2) / (5 * d + 2)) with hLk
    have hLk0 : 0 ≤ Lk := by positivity
    have hT : 0 ≤ δ * (L ^ (-1 / β))⁻¹ := by positivity
    refine (schurAux_norm_flowerLinearX_pow_le (L ^ (-1 / β)) Q (fIni ω) hR.le hs0 hL1 hz N hm hT
      (fun n ↦ if 4 ∣ n then Λ₁ * (Λ₁ * δ) ^ (n / 4) * Lk else 0)
      (fun n ↦ by split_ifs <;> positivity)
      (fun η η𝔣 ι𝔣 n h4 h4m hn t ht ↦ ?_)).trans ?_
    · simp only [ite_eq_left h4]
      exact (le_iSup₂ (f := fun (t : ℝ) (_ : t ∈ Icc (0 : ℝ) (δ * (L ^ (-1 / β))⁻¹)) ↦
        ∫⁻ t𝔣 in Icc (0 : ℝ) t, ⨆ (k : Fin d → ℤ) (k𝔣 : Fin d → ℤ),
          ‖flowerKernelSum (L ^ (-1 / β)) Q (fIni ω) N m n hm η 1 η𝔣 ι𝔣 t t𝔣 k k𝔣‖ₑ) t ht).trans
        (hK η η𝔣 1 ι𝔣 m hm hmN n h4 h4m hn)
    · refine (powAux_sum_bound hs0 hR.le hΛ₁.le hδ.le hLk0 d m _ hρ).trans ?_
      rw [← hDdef, ← hK₀def]
      have h1 : D ^ 4 * (Λ₁ * δ) ≤ Λ * δ := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hΛb hδ.le
      have h2 : 2 * K₀ * Λ₁ * (D ^ 4 * (Λ₁ * δ)) ^ m * Lk ≤ Λ * (Λ * δ) ^ m * Lk := by gcongr
      exact h2
  -- (c)
  refine ⟨hPa, hb, ?_⟩
  have hnull : P {ω | ¬ ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode (fIni ω) η ι k = 0} = 0 :=
    ae_iff.1 (hdata.ae_initialMode_eq_zero hR.le hM)
  calc _ ≤ P ({ω | ¬ FlowerKernelNormBound (L ^ (-1 / β)) Q (fIni ω) N Λ₁ δ A} ∪
        {ω | ¬ ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
          initialMode (fIni ω) η ι k = 0}) := by
        refine measure_mono fun ω hω ↦ ?_
        simp only [mem_ofPred_eq, mem_union] at hω ⊢
        by_contra hcon
        rw [not_or, not_not, not_not] at hcon
        exact hω ⟨hcon.2, hb ω hcon.1 hcon.2⟩
    _ ≤ _ := measure_union_le _ _
    _ = P {ω | ¬ FlowerKernelNormBound (L ^ (-1 / β)) Q (fIni ω) N Λ₁ δ A} := by
        rw [hnull, add_zero]
    _ ≤ _ := hPa

end WaveTurbulence

