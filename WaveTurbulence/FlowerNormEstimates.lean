/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.FlowerIndexTail
public import WaveTurbulence.FlowerOperatorPower
public import WaveTurbulence.FlowerContractionProof

/-!
# The high-probability bound on the flower kernel sums

A step of the library's proof of Proposition 3.25 (bounds on the powers of the linear operator):
with probability at least `1 - L^{-A}`, for all `η, η_𝔣 ∈ {0,1}`, `ι, ι_𝔣 ∈ {±}`, `1 ≤ m ≤ N` and
`n ∈ 4ℕ` with `4m ≤ n ≤ 4m(4N+1)`,
`sup_{0≤t≤δε⁻¹} ∫_0^t sup_{k,k_𝔣} |𝒴_{m,n}^{η,ι,η_𝔣,ι_𝔣}(t,t_𝔣,k,k_𝔣)| dt_𝔣
  ≤ Λ (Λδ)^{n/4} L^{d+(2d+A+2)/(5d+2)}` (`FlowerKernelNormBound`). The paper's proof of
Proposition 3.25 uses instead the moment bounds of the flower kernel sums at fixed times from the
proof of Proposition 3.24.

* `normEstimateOnY` (for `d ≥ 1` and every `β > 0`): the union bound over the `16 N²(4N+1)`
  indices of `flowerIndex_tail_bound`; the count is at most `4 |log ε|⁶ = 4 (log L)⁶/β⁶ ≤ L²` (from
  `2N(4N+1) ≤ |log ε|³`, `L ≥ 4 · 6⁶/β⁶`), so `L² L^{-A-2} = L^{-A}`.

`norm_estimates_on_operator_of_normEstimate` (`FlowerOperatorPower.lean`) turns this bound into
the operator-power bound `normEstimatesOnOperator`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal ComplexConjugate
open MeasureTheory Set

set_option autoImplicit false

universe u

namespace WaveTurbulence

open Torus Sobolev

/-! ## The high-probability bound -/

/-- **The high-probability bound on the flower kernel sums** (`FlowerKernelNormBound`), for
`d ≥ 1` and every `β > 0`. The union bound over the `16 N²(4N+1) ≤ 4 (log L)⁶ / β⁶` indices costs
at most `L²` once `L ≥ 4 · 6⁶ / β⁶`. -/
theorem normEstimateOnY {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    (Q : Fin 2 → Multiplier d) (hQint : ∀ η, Integrable fun p ↦ Q η p)
    (hQlip : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {R BM : ℝ} (hR : 0 < R)
    (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) :
    ∃ Λ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ A : ℝ, 0 < A →
      ∃ L₀ > (0 : ℝ), ∀ L, L₀ ≤ L → ∀ N : ℕ, 1 ≤ N →
      ((2 * N * (4 * N + 1) : ℕ) : ℝ) ≤ |Real.log (L ^ (-1 / β))| ^ 3 →
      ∀ [Fact (0 < L)] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        (fIni : Ω → Fin 2 → WienerAlgebra d L),
        IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M →
        P {ω | ¬ FlowerKernelNormBound (L ^ (-1 / β)) Q (fIni ω) N Λ δ A} ≤
          ENNReal.ofReal (L ^ (-A)) := by
  obtain ⟨Λ, hΛ, δ₀, hδ₀, H⟩ := flowerIndex_tail_bound hd hβ Q hQint hQlip M hR hMb hM
  refine ⟨Λ, hΛ, δ₀, hδ₀, fun δ hδ hδδ₀ A hA ↦ ?_⟩
  obtain ⟨L₁, hL₁, H⟩ := H δ hδ hδδ₀
  refine ⟨max L₁ (max 1 (4 * 6 ^ 6 / β ^ 6)), lt_of_lt_of_le hL₁ (le_max_left _ _),
    fun L hL N hN hNlog _ Ω _ P fIni hdata ↦ ?_⟩
  have hLbig : (4 : ℝ) * 6 ^ 6 / β ^ 6 ≤ L :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hL1 : 1 ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL0 : 0 < L := by linarith
  have hLL₁ : L₁ ≤ L := (le_max_left _ _).trans hL
  -- the index set and the bad events
  set S : Finset (Fin 2 × Fin 2 × ℤˣ × ℤˣ × ℕ × ℕ) := Finset.univ ×ˢ Finset.univ ×ˢ
    Finset.univ ×ˢ Finset.univ ×ˢ Finset.Icc 1 N ×ˢ Finset.Icc 1 (N * (4 * N + 1)) with hS
  set B : Fin 2 × Fin 2 × ℤˣ × ℤˣ × ℕ × ℕ → Set Ω := fun i ↦
    if hm : 1 ≤ i.2.2.2.2.1 then {ω | ENNReal.ofReal (Λ * (Λ * δ) ^ i.2.2.2.2.2 *
        L ^ ((d : ℝ) + (2 * d + A + 2) / (5 * d + 2))) <
      ⨆ t ∈ Icc (0 : ℝ) (δ * (L ^ (-1 / β))⁻¹), ∫⁻ t𝔣 in Icc (0 : ℝ) t,
        ⨆ (k : Fin d → ℤ) (k𝔣 : Fin d → ℤ),
          ‖flowerKernelSum (L ^ (-1 / β)) Q (fIni ω) N i.2.2.2.2.1 (4 * i.2.2.2.2.2) hm i.1
            i.2.2.1 i.2.1 i.2.2.2.1 t t𝔣 k k𝔣‖ₑ} else ∅ with hB
  have hsub : {ω | ¬ FlowerKernelNormBound (L ^ (-1 / β)) Q (fIni ω) N Λ δ A} ⊆
      ⋃ i ∈ S, B i := by
    intro ω hω
    simp only [mem_ofPred_eq, FlowerKernelNormBound, not_forall, not_le] at hω
    obtain ⟨η, η𝔣, ι, ι𝔣, m, hm, hmN, n, ⟨b, rfl⟩, h4m, hn, hlt⟩ := hω
    rw [Nat.mul_div_cancel_left b (by norm_num)] at hlt
    have hmb : m ≤ b := by omega
    have hbN : b ≤ N * (4 * N + 1) := by
      have : b ≤ m * (4 * N + 1) := by
        have h' : 4 * b ≤ 4 * (m * (4 * N + 1)) := by rw [← mul_assoc]; exact hn
        omega
      exact this.trans (Nat.mul_le_mul_right _ hmN)
    refine mem_iUnion₂.2 ⟨(η, η𝔣, ι, ι𝔣, m, b), ?_, ?_⟩
    · simp only [hS, Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]
      exact ⟨⟨hm, hmN⟩, by omega, hbN⟩
    · simp only [hB, dite_eq_left hm]
      exact hlt
  have hlogN : ((2 * N * (4 * N + 1) : ℕ) : ℝ) ≤ |Real.log (L ^ (-1 / β))| ^ 3 := hNlog
  have hBi : ∀ i ∈ S, P (B i) ≤ ENNReal.ofReal (L ^ (-A - 2)) := by
    intro i hi
    simp only [hS, Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and] at hi
    obtain ⟨⟨hm1, -⟩, hb1, hbN⟩ := hi
    simp only [hB, dite_eq_left hm1]
    refine H L hLL₁ P fIni hdata A hA N hm1 _ _ _ _ _ hb1 (le_trans ?_ hlogN)
    have : 2 * i.2.2.2.2.2 ≤ 2 * N * (4 * N + 1) := by rw [mul_assoc]; omega
    exact_mod_cast this
  -- the count
  have hcard : S.card = 16 * (N * (N * (4 * N + 1))) := by
    simp only [hS, Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.card_Icc,
      schurAux_card_units_int, Nat.add_sub_cancel]
    ring
  have hX : |Real.log (L ^ (-1 / β))| = Real.log L / β := by
    rw [Real.log_rpow hL0, abs_mul, abs_of_nonneg (Real.log_nonneg hL1), abs_div, abs_neg,
      abs_one, abs_of_pos hβ]
    ring
  have hlog6 : Real.log L ^ 6 ≤ 6 ^ 6 * L := by
    have h1 := Real.log_le_rpow_div hL0.le (by norm_num : (0 : ℝ) < 1 / 6)
    have h2 : (L ^ (1 / 6 : ℝ)) ^ 6 = L := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
    calc Real.log L ^ 6 ≤ (L ^ (1 / 6 : ℝ) / (1 / 6)) ^ 6 :=
          pow_le_pow_left₀ (Real.log_nonneg hL1) h1 6
      _ = 6 ^ 6 * L := by rw [div_pow, h2]; ring
  have hcount : ((S.card : ℕ) : ℝ) ≤ L ^ (2 : ℝ) := by
    rw [hcard]
    set X := |Real.log (L ^ (-1 / β))| ^ 3 with hXdef
    have hX3 : X = (Real.log L / β) ^ 3 := by rw [hXdef, hX]
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hc : ((2 * N * (4 * N + 1) : ℕ) : ℝ) = 2 * (N * (4 * N + 1)) := by push_cast; ring
    rw [hc] at hlogN
    have hNN : (N : ℝ) ≤ N * (4 * N + 1) := by nlinarith
    have hY : (N : ℝ) * (4 * N + 1) ≤ X / 2 := by linarith
    have hY0 : (0 : ℝ) ≤ N * (4 * N + 1) := by positivity
    push_cast
    calc 16 * ((N : ℝ) * (N * (4 * N + 1))) ≤ 16 * ((X / 2) * (X / 2)) := by
          gcongr; linarith
      _ = 4 * X ^ 2 := by ring
      _ = 4 * Real.log L ^ 6 / β ^ 6 := by rw [hX3]; ring
      _ ≤ 4 * (6 ^ 6 * L) / β ^ 6 := by gcongr
      _ = (4 * 6 ^ 6 / β ^ 6) * L := by ring
      _ ≤ L * L := mul_le_mul_of_nonneg_right hLbig hL0.le
      _ = L ^ (2 : ℝ) := by rw [Real.rpow_two, sq]
  calc P {ω | ¬ FlowerKernelNormBound (L ^ (-1 / β)) Q (fIni ω) N Λ δ A}
      ≤ P (⋃ i ∈ S, B i) := measure_mono hsub
    _ ≤ ∑ i ∈ S, P (B i) := measure_biUnion_finset_le S B
    _ ≤ S.card • ENNReal.ofReal (L ^ (-A - 2)) := Finset.sum_le_card_nsmul _ _ _ hBi
    _ = ENNReal.ofReal ((S.card : ℝ) * L ^ (-A - 2)) := by
        rw [nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (L ^ (-A)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc (S.card : ℝ) * L ^ (-A - 2) ≤ L ^ (2 : ℝ) * L ^ (-A - 2) :=
              mul_le_mul_of_nonneg_right hcount (Real.rpow_nonneg hL0.le _)
          _ = L ^ (-A) := by rw [← Real.rpow_add hL0]; ring_nf

end WaveTurbulence
