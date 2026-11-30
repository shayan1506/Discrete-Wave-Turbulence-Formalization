/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.SummedCoupleAsymptotics
public import WaveTurbulence.SummedCoupleDyson
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Proposition 3.16 (summed couple estimate)

This file proves Proposition 3.16 (summed couple estimate) of the paper, the bounds (3.31),
(3.32) and (3.33).

The constants: `B_Q = |Q^0| + |Q^1|`, `K_η` Lipschitz constants of `Q^η`, `P = 5d + 2`,
`θ = 1/(40P)`, `C_tr = ∑_{η,ι} traceConst(d, P, B_Q, K_η, ∫|Q^{η,ι}|)`, `K` the weighted piece
constant, `Λ_r` the constant of the count of couples with `q` resonant nodes
(`resonant_couple_count`). The gain base is `ε' = ε^κ`, `κ = min(1, 2β)` (`gainBase_spec`), so the
exponent is `ν = κθ/2`; `δ₀ = 1`, and for `δ ∈ (0, 1]` the threshold `L₀` is chosen so that
`ε = L^{-1/β}` satisfies the four polylogarithmic smallness conditions of
`SummedCoupleAsymptotics`.

* `summedOrdinaryCoupleEstimateExp`: the proposition for `d ≥ 1` and every `β > 0` with its
  explicit exponent `summedCoupleExponent d β = κθ/2`, which depends only on `d` and `β`.
* `summedOrdinaryCoupleEstimate`: the proposition for `d ≥ 1` and every `β > 0` with an
  existential exponent, a corollary of `summedOrdinaryCoupleEstimateExp`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open MeasureTheory Finset Torus
open scoped NNReal

theorem le_sum_of_mem {ι : Type*} {s : Finset ι} {f : ι → ℝ} (h0 : ∀ i ∈ s, 0 ≤ f i) {a : ι}
    (ha : a ∈ s) {x : ℝ} (hx : x ≤ f a) : x ≤ ∑ i ∈ s, f i :=
  hx.trans (single_le_sum h0 ha)

/-- The exponent obtained here for Proposition 3.16, for `d ≥ 1` and `β > 0`:
`ν = min(1, 2β) · θ/2`, `θ = 1/(40P)`, `P = 5d + 2`. It depends only on `d` and `β`. -/
def summedCoupleExponent (d : ℕ) (β : ℝ) : ℝ :=
  min 1 (2 * β) * (1 / (40 * ((5 * d + 2 : ℕ) : ℝ)) / 2)

theorem summedCoupleExponent_pos (d : ℕ) {β : ℝ} (hβ : 0 < β) : 0 < summedCoupleExponent d β := by
  have : 0 < min 1 (2 * β) := lt_min one_pos (by linarith)
  unfold summedCoupleExponent
  positivity

/-- **Proposition 3.16 (summed couple estimate)** for `d ≥ 1` and every `β > 0`, with the
explicit exponent `ν = summedCoupleExponent d β = min(1, 2β) · θ/2`, `θ = 1/(40P)`, from the gain
base `ε' = ε^{min(1,2β)}`. -/
theorem summedOrdinaryCoupleEstimateExp {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    (Q : Fin 2 → Multiplier d) (hQint : ∀ η, Integrable fun p ↦ Q η p)
    (hQlip : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {R BM : ℝ} (hR : 0 < R)
    (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) :
    ∃ Λ > 0, ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ L₀ > 0, ∀ L, L₀ ≤ L →
      (∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ |Real.log (L ^ (-1 / β))| ^ 3 →
        ∀ (tt : ∀ C : Couple, (Fin (Fintype.card C.Node) ≃ C.Node) → ℝ)
          (kk : ∀ C : Couple, (Fin (Fintype.card C.Node) ≃ C.Node) → Fin d → ℤ),
          (∀ C e, tt C e ∈ Set.Icc 0 δ) →
          (∑ n₁ ∈ range (n + 1), ∑ η : Fin 2, ∑ η' : Fin 2, ∑ ι : ℤˣ, ∑ ι' : ℤˣ,
            ∑ C ∈ (coupleFinset n₁ (n - n₁) η η' ι ι').filter (fun C ↦ C.resCount d ≠ n),
              ∑ e ∈ C.compatibleOrders,
                ‖C.orderedCoupleTerm (L ^ (-1 / β)) L δ Q M (tt C e) (kk C e) e‖) ≤
            Λ * (Λ * δ) ^ n * (L ^ (-1 / β)) ^ summedCoupleExponent d β ∧
          (∑ n₁ ∈ range (n + 1), ∑ η : Fin 2, ∑ η' : Fin 2, ∑ ι : ℤˣ, ∑ ι' : ℤˣ,
            ∑ C ∈ coupleFinset n₁ (n - n₁) η η' ι ι',
              ∑ e ∈ C.compatibleOrders,
                ‖C.orderedCoupleTerm (L ^ (-1 / β)) L δ Q M (tt C e) (kk C e) e‖) ≤
            Λ * (Λ * δ) ^ n) ∧
      (∀ [Fact (0 < L)] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        (fIni : Ω → Fin 2 → WienerAlgebra d L),
        IsGaussianInitialData P L (fun k η ω ↦ Torus.fourierHat (fIni ω η) k) M →
        ∀ j : ℕ, 1 ≤ j → (2 * j : ℝ) ≤ |Real.log (L ^ (-1 / β))| ^ 3 →
        ∀ (η : Fin 2) (t : ℝ), t ∈ Set.Icc 0 δ → ∀ k : Fin d → ℤ,
          Integrable (fun ω ↦ ‖Torus.fourierHat (dysonCoeff (L ^ (-1 / β)) Q (fIni ω) j η
            ((L ^ (-1 / β))⁻¹ * t)) k‖ ^ 2) P ∧
          ∫ ω, ‖Torus.fourierHat (dysonCoeff (L ^ (-1 / β)) Q (fIni ω) j η
            ((L ^ (-1 / β))⁻¹ * t)) k‖ ^ 2 ∂P ≤ Λ * (Λ * δ) ^ (2 * j)) := by
  have hd0 : 0 < d := hd
  have hκ0 : 0 < min 1 (2 * β) := lt_min one_pos (by linarith)
  obtain ⟨Λr, hΛr0, hΛr⟩ := resonant_couple_count hd0
  choose K hK using hQlip
  -- the constants
  set BQ : ℝ := ‖Q 0‖ + ‖Q 1‖ with hBQdef
  have hBQ : ∀ η, ‖Q η‖ ≤ BQ := Fin.forall_fin_two.mpr
    ⟨le_add_of_nonneg_right (norm_nonneg _), le_add_of_nonneg_left (norm_nonneg _)⟩
  have hBQ0 : 0 ≤ BQ := by positivity
  have hBM0 : 0 ≤ BM := (norm_nonneg _).trans (hMb 0 0 0)
  set p : ℕ := 5 * d + 2 with hp
  have hP : 5 * d + 1 ≤ p := by omega
  set θ : ℝ := 1 / (40 * (p : ℝ)) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ / 2 ≤ 1 := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
    rw [hθ, div_div, div_le_one (by positivity)]
    linarith
  have htr0 : ∀ η (ι : ℤˣ),
      0 ≤ traceConst d p BQ (K η) (∫ x, ‖signedMultiplier (Q η) ι x‖) := by
    intro η ι
    have : 0 ≤ ∫ x, ‖signedMultiplier (Q η) ι x‖ := integral_nonneg fun x ↦ norm_nonneg _
    unfold traceConst
    positivity
  set Ctr : ℝ := ∑ η : Fin 2, ∑ ι : ℤˣ,
    traceConst d p BQ (K η) (∫ x, ‖signedMultiplier (Q η) ι x‖) with hCtrdef
  have hCtr : ∀ (C : Couple) w, C.neutralConst d p Q BQ K w ≤ Ctr := by
    intro C w
    unfold Couple.neutralConst
    exact (single_le_sum (f := fun ι : ℤˣ ↦ traceConst d p BQ (K (C.nodeColour w))
        (∫ x, ‖signedMultiplier (Q (C.nodeColour w)) ι x‖)) (fun ι _ ↦ htr0 _ ι)
        (mem_univ (C.nodeSign w))).trans
      (single_le_sum (f := fun η : Fin 2 ↦ ∑ ι : ℤˣ,
        traceConst d p BQ (K η) (∫ x, ‖signedMultiplier (Q η) ι x‖))
        (fun η _ ↦ sum_nonneg fun ι _ ↦ htr0 η ι) (mem_univ (C.nodeColour w)))
  set Kc : ℝ := Couple.pieceKc d R Ctr BQ with hKcdef
  have hKc0 : 0 ≤ Kc := Couple.pieceKc_nonneg d hR.le Ctr BQ
  set c₀ : ℝ := 16 * (40 * Real.exp 1) ^ 2 * BM * 6 / (2 * Real.pi) with hc₀
  set c₁ : ℝ := 40 * Real.exp 1 * Real.exp 1 * BM ^ 2 *
    (200000 * Kc + (2 * R + 3) ^ (2 * d) * (2 * BQ)) with hc₁
  set c₂ : ℝ := Λr * BM / 2 with hc₂
  set c₃ : ℝ := Λr * Real.exp 1 * BM ^ 2 * (2 * R + 3) ^ (2 * d) * BQ with hc₃
  have hc₀0 : 0 ≤ c₀ := by positivity
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hc₂0 : 0 ≤ c₂ := by positivity
  have hc₃0 : 0 ≤ c₃ := by positivity
  set Λ₀ : ℝ := c₀ + c₁ + c₂ + c₃ + 1 with hΛ₀
  have hΛ₀0 : 0 < Λ₀ := by positivity
  have hexp : summedCoupleExponent d β = min 1 (2 * β) * (θ / 2) := rfl
  rw [hexp]
  refine ⟨2 * Λ₀, by positivity, 1, one_pos, fun δ hδ hδ1 ↦ ?_⟩
  -- the smallness conditions
  obtain ⟨ε₀, hε₀, hε₀1, hsmall⟩ := exists_eps_and
    (exists_eps_and
      (exists_poly_log_mul_rpow_le (BQ ^ p * 2 ^ (p + 1) * (10 * (R + 1)) ^ (5 * d) * 7 / δ)
        (15 * d + 3) (c := min 1 (2 * β) / 4) (by positivity))
      (exists_poly_log_mul_rpow_le (48 * d * (R + 1) ^ 2) 9 one_pos))
    (exists_eps_and
      (exists_poly_log_mul_rpow_le 512 19 (c := min 1 (2 * β) * (θ / 2))
        (mul_pos hκ0 (by positivity)))
      (exists_poly_log_mul_rpow_le (32 / δ) 15 one_pos))
  have hβ0 : 0 < β := hβ
  refine ⟨max 1 (ε₀ ^ (-β)), by positivity, fun L hL ↦ ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 < L := by linarith
  have hε : 0 < L ^ (-1 / β) := Real.rpow_pos_of_pos hL0 _
  have hneg : -1 / β ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hβ0.le
  have hεε₀ : L ^ (-1 / β) ≤ ε₀ := by
    have h1 : ε₀ ^ (-β) ≤ L := (le_max_right _ _).trans hL
    calc L ^ (-1 / β) ≤ (ε₀ ^ (-β)) ^ (-1 / β) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h1 hneg
      _ = ε₀ := by
          rw [← Real.rpow_mul hε₀.le, show -β * (-1 / β) = 1 by field_simp, Real.rpow_one]
  have hε1 : L ^ (-1 / β) ≤ 1 := hεε₀.trans hε₀1
  obtain ⟨hε'0, hεε', hε'1, hLε'⟩ := gainBase_spec hL1 hβ
  obtain ⟨⟨hA1, hA2⟩, hA3, hA4⟩ := hsmall _ hε hεε₀
  rw [Real.rpow_one] at hA2 hA4
  set ε : ℝ := L ^ (-1 / β) with hεdef
  set ε' : ℝ := ε ^ min 1 (2 * β) with hε'def
  have hA1' : BQ ^ p * 2 ^ (p + 1) * (10 * (R + 1)) ^ (5 * d) * 7 / δ *
      (|Real.log ε| + 1) ^ (15 * d + 3) * ε' ^ (1 / 4 : ℝ) ≤ 1 := by
    rw [hε'def, ← Real.rpow_mul hε.le, show min 1 (2 * β) * (1 / 4 : ℝ) = min 1 (2 * β) / 4 by
      ring]
    exact hA1
  have hA3' : 512 * (|Real.log ε| + 1) ^ 19 * ε' ^ (θ / 2) ≤ 1 := by
    rw [hε'def, ← Real.rpow_mul hε.le]
    exact hA3
  have hεν' : ε' ^ (θ / 2) = ε ^ (min 1 (2 * β) * (θ / 2)) := by
    rw [hε'def, ← Real.rpow_mul hε.le]
  set ℓ : ℝ := |Real.log ε| + 1 with hℓdef
  have hℓ1 : 1 ≤ ℓ := by linarith [abs_nonneg (Real.log ε)]
  have hlog : Real.log (1 + ε⁻¹ ^ 2) ≤ 2 * ℓ := log_one_add_inv_sq_le hε hε1
  have hεν : ε' ^ (θ / 2) ≤ 1 := Real.rpow_le_one hε'0.le hε'1 (by positivity)
  have hεν0 : 0 ≤ ε' ^ (θ / 2) := by positivity
  have hmono : ∀ n : ℕ, Λ₀ * (Λ₀ * δ) ^ n ≤ 2 * Λ₀ * (2 * Λ₀ * δ) ^ n := fun n ↦ by
    gcongr <;> linarith
  -- the ordered part
  have hord : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ |Real.log ε| ^ 3 →
      ∀ (tt : ∀ C : Couple, (Fin (Fintype.card C.Node) ≃ C.Node) → ℝ)
        (kk : ∀ C : Couple, (Fin (Fintype.card C.Node) ≃ C.Node) → Fin d → ℤ),
        (∀ C e, tt C e ∈ Set.Icc 0 δ) →
        (∑ n₁ ∈ range (n + 1), ∑ η : Fin 2, ∑ η' : Fin 2, ∑ ι : ℤˣ, ∑ ι' : ℤˣ,
          ∑ C ∈ (coupleFinset n₁ (n - n₁) η η' ι ι').filter (fun C ↦ C.resCount d ≠ n),
            ∑ e ∈ C.compatibleOrders,
              ‖C.orderedCoupleTerm ε L δ Q M (tt C e) (kk C e) e‖) ≤
          2 * Λ₀ * (2 * Λ₀ * δ) ^ n * ε' ^ (θ / 2) ∧
        (∑ n₁ ∈ range (n + 1), ∑ η : Fin 2, ∑ η' : Fin 2, ∑ ι : ℤˣ, ∑ ι' : ℤˣ,
          ∑ C ∈ coupleFinset n₁ (n - n₁) η η' ι ι',
            ∑ e ∈ C.compatibleOrders,
              ‖C.orderedCoupleTerm ε L δ Q M (tt C e) (kk C e) e‖) ≤
          2 * Λ₀ * (2 * Λ₀ * δ) ^ n := by
    intro n hn hnl tt kk htt
    have hℓn : (n : ℝ) + 1 ≤ ℓ ^ 3 := add_one_le_of_le_log_cube hnl
    have htt' : ∀ C e, tt C e ≤ δ := fun C e ↦ (htt C e).2
    have hgood : ∀ q ≤ 5 * d, Couple.goodConst L ε ((n : ℝ) / δ) p BQ
        ((2 * (n : ℤ) + 1) * ⌈R * L⌉) q ≤ ε' ^ (1 / 4 : ℝ) := fun q hq ↦
      goodConst_le_of_small hL1 hε hεε' hLε' hδ hδ1 hn hR.le hBQ0 hq hℓ1 hℓn hA1'
    have htail := tail_small hR.le hε hℓ1 hℓn hA2
    have hS := series_small (ε := ε) hε'0 hε'1 hθ0 hℓ1 hℓn hlog hA3'
    have hH := tailH_small hn hε hεε' hε'1 hθ1 hδ hℓ1 hℓn hA4
    have hnon := (sum_nonres_total_le hd0 hn hδ hδ1 hL1 hε hεε' hε'1 hLε' hR.le hP hBQ hK hQint
      hCtr hMb hM hgood htail tt kk htt').trans
      (nonres_closed_le (d := d) (ε := ε) hn hδ hε'0 hBM0 hBQ0 hR.le hKc0 hS hH)
    have hres := sum_res_total_le hΛr hn hδ hL1 hR.le hMb hM ε hBQ tt kk htt'
    rw [res_closed_eq] at hres
    have h0 : c₀ ≤ Λ₀ := by linarith
    have h1 : c₁ ≤ Λ₀ := by linarith
    have h2 : c₂ ≤ Λ₀ := by linarith
    have h3 : c₃ ≤ Λ₀ := by linarith
    have hnon' : c₀ * c₁ ^ n * δ ^ n * ε' ^ (θ / 2) ≤ Λ₀ * (Λ₀ * δ) ^ n * ε' ^ (θ / 2) :=
      calc c₀ * c₁ ^ n * δ ^ n * ε' ^ (θ / 2) ≤ Λ₀ * Λ₀ ^ n * δ ^ n * ε' ^ (θ / 2) := by gcongr
        _ = Λ₀ * (Λ₀ * δ) ^ n * ε' ^ (θ / 2) := by rw [mul_pow, ← mul_assoc]
    have hres' : c₂ * c₃ ^ n * δ ^ n ≤ Λ₀ * (Λ₀ * δ) ^ n :=
      calc c₂ * c₃ ^ n * δ ^ n ≤ Λ₀ * Λ₀ ^ n * δ ^ n := by gcongr
        _ = Λ₀ * (Λ₀ * δ) ^ n := by rw [mul_pow, ← mul_assoc]
    have hnonres : (∑ n₁ ∈ range (n + 1), ∑ η : Fin 2, ∑ η' : Fin 2, ∑ ι : ℤˣ, ∑ ι' : ℤˣ,
          ∑ C ∈ (coupleFinset n₁ (n - n₁) η η' ι ι').filter (fun C ↦ C.resCount d ≠ n),
            ∑ e ∈ C.compatibleOrders,
              ‖C.orderedCoupleTerm ε L δ Q M (tt C e) (kk C e) e‖) ≤
        Λ₀ * (Λ₀ * δ) ^ n * ε' ^ (θ / 2) := hnon.trans hnon'
    have hresb := hres.trans hres'
    refine ⟨hnonres.trans (mul_le_mul_of_nonneg_right (hmono n) hεν0), ?_⟩
    have hsplit : (∑ n₁ ∈ range (n + 1), ∑ η : Fin 2, ∑ η' : Fin 2, ∑ ι : ℤˣ, ∑ ι' : ℤˣ,
          ∑ C ∈ coupleFinset n₁ (n - n₁) η η' ι ι',
            ∑ e ∈ C.compatibleOrders,
              ‖C.orderedCoupleTerm ε L δ Q M (tt C e) (kk C e) e‖) =
        (∑ n₁ ∈ range (n + 1), ∑ η : Fin 2, ∑ η' : Fin 2, ∑ ι : ℤˣ, ∑ ι' : ℤˣ,
          ∑ C ∈ (coupleFinset n₁ (n - n₁) η η' ι ι').filter (fun C ↦ C.resCount d ≠ n),
            ∑ e ∈ C.compatibleOrders,
              ‖C.orderedCoupleTerm ε L δ Q M (tt C e) (kk C e) e‖) +
        (∑ n₁ ∈ range (n + 1), ∑ η : Fin 2, ∑ η' : Fin 2, ∑ ι : ℤˣ, ∑ ι' : ℤˣ,
          ∑ C ∈ (coupleFinset n₁ (n - n₁) η η' ι ι').filter (fun C ↦ C.resCount d = n),
            ∑ e ∈ C.compatibleOrders,
              ‖C.orderedCoupleTerm ε L δ Q M (tt C e) (kk C e) e‖) := by
      simp only [← sum_add_distrib]
      refine sum_congr rfl fun n₁ _ ↦ sum_congr rfl fun η _ ↦ sum_congr rfl fun η' _ ↦
        sum_congr rfl fun ι _ ↦ sum_congr rfl fun ι' _ ↦ ?_
      rw [add_comm]
      exact (sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit]
    calc _ ≤ Λ₀ * (Λ₀ * δ) ^ n * ε' ^ (θ / 2) + Λ₀ * (Λ₀ * δ) ^ n := add_le_add hnonres hresb
      _ ≤ Λ₀ * (Λ₀ * δ) ^ n * 1 + Λ₀ * (Λ₀ * δ) ^ n := by gcongr
      _ = 2 * (Λ₀ * (Λ₀ * δ) ^ n) := by ring
      _ ≤ 2 * (Λ₀ * (2 * Λ₀ * δ) ^ n) := by
          gcongr
          linarith
      _ = 2 * Λ₀ * (2 * Λ₀ * δ) ^ n := by ring
  refine ⟨fun n hn hnl tt kk htt ↦ ?_, ?_⟩
  · rw [← hεν']
    exact hord n hn hnl tt kk htt
  -- the Dyson coefficients
  intro hFact Ω mΩ P fIni hdata j hj hjl η t ht k
  obtain ⟨hint, hle⟩ := dyson_second_moment_le hε Q M hR hM fIni hdata hj η ht.1 k hδ
  refine ⟨hint, hle.trans ?_⟩
  have hfull := (hord (2 * j) (by omega) (by exact_mod_cast hjl) (fun _ _ ↦ t)
    (fun _ _ ↦ k) (fun _ _ ↦ ht)).2
  refine le_trans ?_ hfull
  have hj2 : 2 * j - j = j := by omega
  refine le_sum_of_mem (fun _ _ ↦ by positivity) (mem_range.mpr (by omega : j < 2 * j + 1)) ?_
  refine le_sum_of_mem (fun _ _ ↦ by positivity) (mem_univ η) ?_
  refine le_sum_of_mem (fun _ _ ↦ by positivity) (mem_univ η) ?_
  refine le_sum_of_mem (fun _ _ ↦ by positivity) (mem_univ (1 : ℤˣ)) ?_
  refine le_sum_of_mem (fun _ _ ↦ by positivity) (mem_univ (-1 : ℤˣ)) ?_
  simp only [hj2]
  exact le_rfl

/-- **Proposition 3.16 (summed couple estimate)** for `d ≥ 1` and every `β > 0`, with an
existential exponent `ν`; it is `ν = summedCoupleExponent d β`
(`summedOrdinaryCoupleEstimateExp`). -/
theorem summedOrdinaryCoupleEstimate {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    (Q : Fin 2 → Multiplier d) (hQint : ∀ η, Integrable fun p ↦ Q η p)
    (hQlip : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {R BM : ℝ} (hR : 0 < R)
    (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) :
    ∃ Λ > 0, ∃ ν > (0 : ℝ), ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ L₀ > 0, ∀ L, L₀ ≤ L →
      (∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ |Real.log (L ^ (-1 / β))| ^ 3 →
        ∀ (tt : ∀ C : Couple, (Fin (Fintype.card C.Node) ≃ C.Node) → ℝ)
          (kk : ∀ C : Couple, (Fin (Fintype.card C.Node) ≃ C.Node) → Fin d → ℤ),
          (∀ C e, tt C e ∈ Set.Icc 0 δ) →
          (∑ n₁ ∈ range (n + 1), ∑ η : Fin 2, ∑ η' : Fin 2, ∑ ι : ℤˣ, ∑ ι' : ℤˣ,
            ∑ C ∈ (coupleFinset n₁ (n - n₁) η η' ι ι').filter (fun C ↦ C.resCount d ≠ n),
              ∑ e ∈ C.compatibleOrders,
                ‖C.orderedCoupleTerm (L ^ (-1 / β)) L δ Q M (tt C e) (kk C e) e‖) ≤
            Λ * (Λ * δ) ^ n * (L ^ (-1 / β)) ^ ν ∧
          (∑ n₁ ∈ range (n + 1), ∑ η : Fin 2, ∑ η' : Fin 2, ∑ ι : ℤˣ, ∑ ι' : ℤˣ,
            ∑ C ∈ coupleFinset n₁ (n - n₁) η η' ι ι',
              ∑ e ∈ C.compatibleOrders,
                ‖C.orderedCoupleTerm (L ^ (-1 / β)) L δ Q M (tt C e) (kk C e) e‖) ≤
            Λ * (Λ * δ) ^ n) ∧
      (∀ [Fact (0 < L)] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        (fIni : Ω → Fin 2 → WienerAlgebra d L),
        IsGaussianInitialData P L (fun k η ω ↦ Torus.fourierHat (fIni ω η) k) M →
        ∀ j : ℕ, 1 ≤ j → (2 * j : ℝ) ≤ |Real.log (L ^ (-1 / β))| ^ 3 →
        ∀ (η : Fin 2) (t : ℝ), t ∈ Set.Icc 0 δ → ∀ k : Fin d → ℤ,
          Integrable (fun ω ↦ ‖Torus.fourierHat (dysonCoeff (L ^ (-1 / β)) Q (fIni ω) j η
            ((L ^ (-1 / β))⁻¹ * t)) k‖ ^ 2) P ∧
          ∫ ω, ‖Torus.fourierHat (dysonCoeff (L ^ (-1 / β)) Q (fIni ω) j η
            ((L ^ (-1 / β))⁻¹ * t)) k‖ ^ 2 ∂P ≤ Λ * (Λ * δ) ^ (2 * j)) := by
  obtain ⟨Λ, hΛ, δ₀, hδ₀, H⟩ := summedOrdinaryCoupleEstimateExp hd hβ Q hQint hQlip M hR hMb hM
  exact ⟨Λ, hΛ, summedCoupleExponent d β, summedCoupleExponent_pos d hβ, δ₀, hδ₀, H⟩

end WaveTurbulence
