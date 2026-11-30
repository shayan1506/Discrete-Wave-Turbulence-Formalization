/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.Paper.Section3Resolvent
public import WaveTurbulence.HyperLyapunov

/-!
# Proposition 3.16, Corollary 3.17 and the moment bound (3.44)

Statements of Sections 3.2–3.3 of the paper (the summed couple estimate and the bounds on the
Dyson iterates), in the library's convention (the torus `(ℝ/2πLℤ)^d`, frequencies `n/L`, spatial
measure `(2π)^{-d}` times Lebesgue measure), with the paper's formulas verbatim (`ε = L^{-1/β}`,
the window `n ≤ |ln ε|³`, the probability `1 − L^{-A}`, powers of `L`):

* `summed_ordinary_couple_estimate`: Proposition 3.16 (summed couple estimate), with
  `ν = ν(d,β)` chosen before the model data;
* `dyson_sobolev_bounds`: Corollary 3.17 (`s ∈ ℝ`, `L^{3d+2A}`);
* `dyson_fixed_time_sobolev_moment`: the moment bound (3.44) (`2 ≤ p ≤ 8`, `ΛL^{d/2}(Λδ)^n`).

`summed_ordinary_couple_estimate_explicit` is `summedOrdinaryCoupleEstimate` with the
exponent `ν = min(1, 2β)/(80(5d+2))` of its proof written in the statement (the proof is copied).
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open MeasureTheory Finset Torus
open scoped NNReal

/-! ### Proposition 3.16 (summed couple estimate) -/

/-- **Proposition 3.16 with the exponent of the proof**: the statement of
`summedOrdinaryCoupleEstimate` with `ν = min(1, 2β) θ/2`, `θ = 1/(40(5d+2))` (the proof is that of
`summedOrdinaryCoupleEstimate`). -/
theorem summed_ordinary_couple_estimate_explicit {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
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
            Λ * (Λ * δ) ^ n *
              (L ^ (-1 / β)) ^ (min 1 (2 * β) * (1 / (40 * ((5 * d + 2 : ℕ) : ℝ)) / 2)) ∧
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

/-- For a couple of `𝒞_{n₁,n-n₁}`, "not every node is resonant" (Definition 3.6) is
`resCount d C ≠ n`. -/
theorem not_forall_isResonantNode_iff {d : ℕ} (hd : 0 < d) {n n₁ : ℕ} (hn₁ : n₁ ≤ n)
    {η η' : Fin 2} {ι ι' : ℤˣ} {C : Couple} (hC : C ∈ coupleFinset n₁ (n - n₁) η η' ι ι') :
    (¬∀ w, IsResonantNode C d w) ↔ C.resCount d ≠ n := by
  classical
  have hcard : Fintype.card C.Node = n :=
    (Couple.card_node_of_mem_coupleFinset hC).trans (by omega)
  have hCc := mem_coupleFinset.mp hC
  have hres : C.resCount d = n ↔ ∀ w, C.IsResonant d w := by
    rw [Couple.resCount, Couple.resSet, ← hcard, ← card_univ, card_filter_eq_iff]
    simp
  rw [ne_eq, hres]
  exact not_congr (forall_congr' fun w ↦ (resonant_node_definition hd hCc w).1)

open Classical in
/-- **Proposition 3.16 (summed couple estimate).**

There exist `ν = ν(d,β) > 0` (chosen before the model data `Q`, `M`, `R`, `B_M`) and `Λ` such that,
for sufficiently small fixed `δ > 0` and sufficiently large `L`, uniformly for
`1 ≤ n ≤ |ln ε|³`, `ε = L^{-1/β}`:
* eq. (3.31): `∑_{C ∈ 𝒞_n ∖ ℛ_n} ∑_{<'} sup_{t ∈ [0,δ], k} |J_C^{<'}(ε⁻¹t,k)| ≤ Λ(Λδ)^n ε^ν`, with
  `ℛ_n` the couples all of whose nodes are resonant (Definition 3.6, `IsResonantNode`);
* eq. (3.32): the same sum over `𝒞_n` is at most `Λ(Λδ)^n`;
* eq. (3.33): in particular, for `j ≥ 1` with `2j ≤ |ln ε|³`,
  `sup_{t ∈ [0,δ], k} E|\hat F_j^η(ε⁻¹t,k)|² ≤ Λ(Λδ)^{2j}`.

As in `summedOrdinaryCoupleEstimate`, `𝒞_n = ⊔_{n₁+n₂=n} 𝒞_{n₁,n₂}` is the sum over `n₁ ≤ n`, the
colours and the signs; the suprema over `t, k` are taken per couple and order through arbitrary
choices `tt C e ∈ [0, δ]`, `kk C e`; integrability of `|\hat F_j^η|²` is part of the third claim.
The proof gives `ν = min(1,2β)/(80(5d+2))`. -/
theorem summed_ordinary_couple_estimate {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β) :
    ∃ ν > (0 : ℝ), ∀ (Q : Fin 2 → Multiplier d), (∀ η, Integrable fun p ↦ Q η p) →
      (∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p) →
      ∀ (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) (R BM : ℝ), 0 < R →
        (∀ η η' ξ, ‖M η η' ξ‖ ≤ BM) → (∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) →
      ∃ Λ > 0, ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ L₀ > 0, ∀ L, L₀ ≤ L →
        (∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ |Real.log (L ^ (-1 / β))| ^ 3 →
          ∀ (tt : ∀ C : Couple, (Fin (Fintype.card C.Node) ≃ C.Node) → ℝ)
            (kk : ∀ C : Couple, (Fin (Fintype.card C.Node) ≃ C.Node) → Fin d → ℤ),
            (∀ C e, tt C e ∈ Set.Icc 0 δ) →
            (∑ n₁ ∈ range (n + 1), ∑ η : Fin 2, ∑ η' : Fin 2, ∑ ι : ℤˣ, ∑ ι' : ℤˣ,
              ∑ C ∈ (coupleFinset n₁ (n - n₁) η η' ι ι').filter
                  (fun C ↦ ¬∀ w, IsResonantNode C d w),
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
  have hκ0 : 0 < min 1 (2 * β) := lt_min one_pos (by linarith)
  refine ⟨min 1 (2 * β) * (1 / (40 * ((5 * d + 2 : ℕ) : ℝ)) / 2), by positivity,
    fun Q hQint hQlip M R BM hR hMb hM ↦ ?_⟩
  obtain ⟨Λ, hΛ, δ₀, hδ₀, H⟩ :=
    summed_ordinary_couple_estimate_explicit hd hβ Q hQint hQlip M hR hMb hM
  refine ⟨Λ, hΛ, δ₀, hδ₀, fun δ hδ hδδ₀ ↦ ?_⟩
  obtain ⟨L₀, hL₀, H⟩ := H δ hδ hδδ₀
  refine ⟨L₀, hL₀, fun L hL ↦ ?_⟩
  obtain ⟨H1, H2⟩ := H L hL
  refine ⟨fun n hn hnl tt kk htt ↦ ?_, H2⟩
  obtain ⟨h1, h2⟩ := H1 n hn hnl tt kk htt
  refine ⟨le_of_eq_of_le ?_ h1, h2⟩
  refine sum_congr rfl fun n₁ hn₁ ↦ sum_congr rfl fun η _ ↦ sum_congr rfl fun η' _ ↦
    sum_congr rfl fun ι _ ↦ sum_congr rfl fun ι' _ ↦ ?_
  refine sum_congr (filter_congr fun C hC ↦ ?_) fun _ _ ↦ rfl
  exact not_forall_isResonantNode_iff hd (Nat.lt_succ_iff.mp (mem_range.mp hn₁)) hC

/-! ### Corollary 3.17 (Sobolev bounds for the Dyson iterates) -/

/-- **Monotonicity of Sobolev norms in `s`**: `‖f‖_{H^s} ≤ ‖f‖_{H^{s'}}` for `s ≤ s'`. -/
theorem hsNormSq_mono {d : ℕ} {L : ℝ} [Fact (0 < L)] {s s' : ℝ} (hss' : s ≤ s')
    (f : WienerAlgebra d L) : hsNormSq s f ≤ hsNormSq s' f := by
  unfold hsNormSq
  refine ENNReal.tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal ?_
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h1 : 1 ≤ 1 + sqNorm (Torus.freq L k) := by
    have := Couple.sqNorm_nonneg' (Torus.freq L k)
    linarith
  exact Real.rpow_le_rpow_of_exponent_le h1 hss'

/-- **Corollary 3.17**, eq. (3.43).

Let `s ∈ ℝ` and `A > 0`. There is `Λ` such that, for sufficiently small `δ > 0` and sufficiently
large `L`, with probability at least `1 − L^{-A}`, uniformly in `η ∈ {0,1}` and
`0 ≤ 2n ≤ |ln ε|³` (`ε = L^{-1/β}`),
`‖F_n^η‖²_{C([0,δε⁻¹], H^s)} ≤ Λ(Λδ)^{2n} L^{3d+2A}`.

As in `dysonHighProbabilityEstimate`: the bad event is stated with `∃ τ ∈ [0, δε⁻¹]` (the supremum
over `τ` exceeds the bound iff some value does), `P(bad) ≤ L^{-A}`; `Λ` does not depend on `A`
(the paper's convention on `Λ`, stated at the end of Section 1.3).

`δ₀` is independent of `s` and `A` (`∃ δ₀` before `s`). The paper does not state this, but its
uses need it: Proposition 3.26 applies the corollary with `A + 2`, and Theorem 1.1 fixes `δ`
before `A`. -/
theorem dyson_sobolev_bounds {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    (Q : Fin 2 → Multiplier d) (hQint : ∀ η, Integrable fun p ↦ Q η p)
    (hQlip : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {R BM : ℝ} (hR : 0 < R)
    (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) :
    ∃ δ₀ > (0 : ℝ), ∀ s : ℝ, ∃ Λ > (0 : ℝ), ∀ A : ℝ, 0 < A →
      ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ L₀ > (0 : ℝ), ∀ L, L₀ ≤ L →
      ∀ [Fact (0 < L)] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        (fIni : Ω → Fin 2 → WienerAlgebra d L),
        IsGaussianInitialData P L (fun k η ω ↦ Torus.fourierHat (fIni ω η) k) M →
        P {ω | ∃ η : Fin 2, ∃ n : ℕ, (2 * n : ℝ) ≤ |Real.log (L ^ (-1 / β))| ^ 3 ∧
            ∃ τ ∈ Set.Icc 0 (δ * (L ^ (-1 / β))⁻¹),
              ENNReal.ofReal (Λ * (Λ * δ) ^ (2 * n) * L ^ (3 * d + 2 * A)) <
                hsNormSq s (dysonCoeff (L ^ (-1 / β)) Q (fIni ω) n η τ)} ≤
          ENNReal.ofReal (L ^ (-A)) := by
  obtain ⟨δ₀, hδ₀, H⟩ :=
    WaveTurbulence.dysonHighProbabilityEstimate hd hβ Q hQint hQlip M hR hMb hM
  refine ⟨δ₀, hδ₀, fun s ↦ ?_⟩
  have hs' : (d : ℝ) / 2 < max s ((d : ℝ) / 2 + 1) :=
    lt_of_lt_of_le (by linarith) (le_max_right _ _)
  obtain ⟨Λ, hΛ, H⟩ := H (max s ((d : ℝ) / 2 + 1)) hs'
  refine ⟨Λ, hΛ, fun A hA δ hδ hδδ₀ ↦ ?_⟩
  obtain ⟨L₀, hL₀, H⟩ := H A hA δ hδ hδδ₀
  refine ⟨L₀, hL₀, fun L hL _ Ω _ P fIni hdata ↦ ?_⟩
  refine le_trans (measure_mono ?_) (H L hL P fIni hdata)
  rintro ω ⟨η, n, hn, τ, hτ, hlt⟩
  exact ⟨η, n, hn, τ, hτ, hlt.trans_le (hsNormSq_mono (le_max_left _ _) _)⟩

/-! ### The moment bound (3.44) -/

section Moment

open scoped ENNReal

/-- `‖W |f|²‖_{L^q} ≤ W B` from `E|f|^{2q} ≤ B^q` (`q ≥ 1`, `W, B ≥ 0`). -/
theorem eLpNorm_mul_norm_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℂ}
    (hf : AEStronglyMeasurable f P) {W q B : ℝ} (hW : 0 ≤ W) (hq : 1 ≤ q) (hB : 0 ≤ B)
    (hint : Integrable (fun ω ↦ ‖f ω‖ ^ (2 * q)) P) (h : ∫ ω, ‖f ω‖ ^ (2 * q) ∂P ≤ B ^ q) :
    eLpNorm (fun ω ↦ W * ‖f ω‖ ^ 2) (ENNReal.ofReal q) P ≤ ENNReal.ofReal (W * B) := by
  have hq0 : 0 < q := by linarith
  have hm : AEStronglyMeasurable (fun ω ↦ W * ‖f ω‖ ^ 2) P :=
    (hf.norm.pow 2).const_mul W
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hq0]) ENNReal.ofReal_ne_top hm,
    ENNReal.toReal_ofReal hq0.le]
  have hpt : ∀ ω, ‖W * ‖f ω‖ ^ 2‖ₑ ^ q = ENNReal.ofReal (W ^ q * ‖f ω‖ ^ (2 * q)) := by
    intro ω
    rw [Real.enorm_eq_ofReal (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le,
      Real.mul_rpow hW (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  simp_rw [hpt]
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
    (ae_of_all _ fun ω ↦ by positivity), integral_const_mul,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (W ^ q * ∫ ω, ‖f ω‖ ^ (2 * q) ∂P) ^ (1 / q) ≤ (W ^ q * B ^ q) ^ (1 / q) :=
        Real.rpow_le_rpow (mul_nonneg (by positivity) (integral_nonneg fun ω ↦ by positivity))
          (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)
    _ = W * B := by
        rw [← Real.mul_rpow hW hB, ← Real.rpow_mul (by positivity), mul_one_div_cancel hq0.ne',
          Real.rpow_one]

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ}

/-- **Gaussian hypercontractivity at a real exponent `r ≥ 2`** for the Fourier modes of the Dyson
iterates (polynomials of degree `4n + 1` in the Gaussian initial data). -/
theorem hyper_rpow_fourierHat_dysonCoeff (ε : ℝ) (Q : Fin 2 → Multiplier d) {R : ℝ} (hR : 0 < R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M) (n : ℕ)
    (η : Fin 2) {τ : ℝ} (hτ : 0 ≤ τ) (k : Fin d → ℤ) {r : ℝ} (hr : 2 ≤ r) :
    Integrable (fun ω ↦ ‖fourierHat (dysonCoeff ε Q (fIni ω) n η τ) k‖ ^ r) P ∧
      ∫ ω, ‖fourierHat (dysonCoeff ε Q (fIni ω) n η τ) k‖ ^ r ∂P ≤
        ((r + 1) ^ (4 * n + 1) *
          ∫ ω, ‖fourierHat (dysonCoeff ε Q (fIni ω) n η τ) k‖ ^ 2 ∂P) ^ (r / 2) := by
  have hae := ae_fourierHat_signedDysonCoeff_eq ε Q hR hM fIni hdata n η 1 hτ k
  simp only [signedDysonCoeff, WienerAlgebra.signConjugate_one] at hae
  obtain ⟨hint, hle⟩ := Hyper.hyper_gaussian_family_rpow hr (hdata.hasGaussianLaw_modeFamily R)
    (hdata.integral_modeFamily R) (polyF_mem ε R Q n η 1 τ k)
  refine ⟨hint.congr (hae.mono fun ω h ↦ by simp only [h]), ?_⟩
  have h1 : ∫ ω, ‖fourierHat (dysonCoeff ε Q (fIni ω) n η τ) k‖ ^ r ∂P =
      ∫ ω, ‖polyF ε L R Q n η 1 τ k
        (fun i ↦ modeFamily L R (fun k η ω ↦ fourierHat (fIni ω η) k) i ω)‖ ^ r ∂P :=
    integral_congr_ae (hae.mono fun ω h ↦ by simp only [h])
  have h2 : ∫ ω, ‖fourierHat (dysonCoeff ε Q (fIni ω) n η τ) k‖ ^ 2 ∂P =
      ∫ ω, ‖polyF ε L R Q n η 1 τ k
        (fun i ↦ modeFamily L R (fun k η ω ↦ fourierHat (fIni ω η) k) i ω)‖ ^ 2 ∂P :=
    integral_congr_ae (hae.mono fun ω h ↦ by simp only [h])
  rw [h1, h2]
  exact hle

/-- **The Sobolev norms are dominated by the modes in the box** `B_{(4n+1)R}`, almost surely:
`sup_η ‖F_n^η(τ)‖²_{H^s} ≤ ∑_η ∑_{k ∈ box} W |\hat F_n^η(τ,k)|²` (`s ≥ 0`, `L ≥ 1`). -/
theorem ae_iSup_hsNormSq_le (ε : ℝ) (Q : Fin 2 → Multiplier d) {R : ℝ} (hR : 0 < R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M) {s : ℝ}
    (hs : 0 ≤ s) (hL1 : 1 ≤ L) (n : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∀ᵐ ω ∂P, (⨆ η : Fin 2, hsNormSq s (dysonCoeff ε Q (fIni ω) n η τ)) ≤
      ENNReal.ofReal (∑ i ∈ (univ : Finset (Fin 2)) ×ˢ boxF (d := d) ⌈R * L⌉ n,
        (1 + d * (R + 1) ^ 2) ^ s * ((25 : ℝ) ^ s) ^ n *
          ‖fourierHat (dysonCoeff ε Q (fIni ω) n i.1 τ) i.2‖ ^ 2) := by
  filter_upwards [hdata.ae_signedMode_eq_zero hL.out hR.le hM] with ω hω
  have hz : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode (fIni ω) η ι k = 0 := fun η ι k hk ↦ hω η ι k hk
  set W : ℝ := (1 + d * (R + 1) ^ 2) ^ s * ((25 : ℝ) ^ s) ^ n with hWdef
  have hW : 0 ≤ W := by positivity
  refine iSup_le fun η ↦ ?_
  refine (hsNormSq_le_of_good ε Q hR (fIni ω) hz hs hL1 n η hτ).trans ?_
  rw [← hWdef, sum_product]
  have e : ∑ k ∈ boxF (d := d) ⌈R * L⌉ n, ENNReal.ofReal W *
      ENNReal.ofReal (‖fourierHat (dysonCoeff ε Q (fIni ω) n η τ) k‖ ^ 2) =
      ENNReal.ofReal (∑ k ∈ boxF (d := d) ⌈R * L⌉ n,
        W * ‖fourierHat (dysonCoeff ε Q (fIni ω) n η τ) k‖ ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity]
    exact sum_congr rfl fun k _ ↦ (ENNReal.ofReal_mul hW).symm
  rw [e]
  refine ENNReal.ofReal_le_ofReal ?_
  exact single_le_sum (f := fun η' : Fin 2 ↦ ∑ k ∈ boxF (d := d) ⌈R * L⌉ n,
      W * ‖fourierHat (dysonCoeff ε Q (fIni ω) n η' τ) k‖ ^ 2)
    (fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity) (mem_univ η)

/-- **The fixed-time Sobolev moment for one order** (eq. (3.44), first two lines: Minkowski in
`L^{p/2}(Ω)` over the almost-sure support, then hypercontractivity of degree `4n + 1`): with
`E|\hat F_n^η(τ,k)|² ≤ C`,
`(E sup_η ‖F_n^η(τ)‖^p_{H^s})^{1/p} ≤ (2 |box| W (p+1)^{4n+1} C)^{1/2}`. -/
theorem dyson_moment_le (ε : ℝ) (Q : Fin 2 → Multiplier d) {R : ℝ} (hR : 0 < R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M) {s : ℝ}
    (hs : 0 ≤ s) (hL1 : 1 ≤ L) (n : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) {p : ℝ} (hp : 2 ≤ p) {C : ℝ}
    (hC : 0 ≤ C)
    (hm2 : ∀ η k, ∫ ω, ‖fourierHat (dysonCoeff ε Q (fIni ω) n η τ) k‖ ^ 2 ∂P ≤ C) :
    (∫⁻ ω, (⨆ η : Fin 2, hsNormSq s (dysonCoeff ε Q (fIni ω) n η τ)) ^ (p / 2) ∂P) ^ (1 / p) ≤
      ENNReal.ofReal (Real.sqrt (2 * (boxF (d := d) ⌈R * L⌉ n).card *
        ((1 + d * (R + 1) ^ 2) ^ s * ((25 : ℝ) ^ s) ^ n * ((p + 1) ^ (4 * n + 1) * C)))) := by
  classical
  set q : ℝ := p / 2 with hqdef
  have hq : 1 ≤ q := by rw [hqdef]; linarith
  have hq0 : 0 < q := by linarith
  set W : ℝ := (1 + d * (R + 1) ^ 2) ^ s * ((25 : ℝ) ^ s) ^ n with hWdef
  have hW : 0 ≤ W := by positivity
  set B : ℝ := (p + 1) ^ (4 * n + 1) * C with hBdef
  have hB : 0 ≤ B := by positivity
  set I : Finset (Fin 2 × (Fin d → ℤ)) := (univ : Finset (Fin 2)) ×ˢ boxF (d := d) ⌈R * L⌉ n
    with hIdef
  set X : Fin 2 × (Fin d → ℤ) → Ω → ℂ := fun i ω ↦ fourierHat (dysonCoeff ε Q (fIni ω) n i.1 τ) i.2
    with hXdef
  set g : Fin 2 × (Fin d → ℤ) → Ω → ℝ := fun i ω ↦ W * ‖X i ω‖ ^ 2 with hgdef
  have hXm : ∀ i, AEStronglyMeasurable (X i) P := fun i ↦ by
    have h := aestronglyMeasurable_fourierHat_signedDysonCoeff ε Q hR hM fIni hdata n i.1 1 hτ i.2
    simpa only [signedDysonCoeff, WienerAlgebra.signConjugate_one] using h
  have hGm : AEStronglyMeasurable (∑ i ∈ I, g i) P :=
    Finset.aestronglyMeasurable_sum _ fun i _ ↦ ((hXm i).norm.pow 2).const_mul W
  -- each term
  have hgi : ∀ i, eLpNorm (g i) (ENNReal.ofReal q) P ≤ ENNReal.ofReal (W * B) := by
    intro i
    obtain ⟨hint, hle⟩ := hyper_rpow_fourierHat_dysonCoeff ε Q hR hM fIni hdata n i.1 hτ i.2 hp
    have e2q : 2 * q = p := by rw [hqdef]; ring
    refine eLpNorm_mul_norm_sq_le (hXm i) hW hq hB (by rw [e2q]; exact hint) ?_
    rw [e2q]
    refine hle.trans (Real.rpow_le_rpow (by
      have := integral_nonneg (μ := P) fun ω ↦ sq_nonneg ‖X i ω‖
      positivity) ?_ (by positivity))
    exact mul_le_mul_of_nonneg_left (hm2 i.1 i.2) (by positivity)
  -- Minkowski
  have hG : eLpNorm (∑ i ∈ I, g i) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (I.card * (W * B)) := by
    refine (eLpNorm_sum_le (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq)).trans
      ?_
    refine (sum_le_sum fun i _ ↦ hgi i).trans ?_
    rw [sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  -- the Sobolev norms
  have hdom := ae_iSup_hsNormSq_le ε Q hR hM fIni hdata hs hL1 n hτ
  have hZ : (∫⁻ ω, (⨆ η : Fin 2, hsNormSq s (dysonCoeff ε Q (fIni ω) n η τ)) ^ q ∂P) ^ (1 / q) ≤
      eLpNorm (∑ i ∈ I, g i) (ENNReal.ofReal q) P := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hq0]) ENNReal.ofReal_ne_top hGm,
      ENNReal.toReal_ofReal hq0.le]
    refine ENNReal.rpow_le_rpow (lintegral_mono_ae (hdom.mono fun ω hω ↦ ?_)) (by positivity)
    refine ENNReal.rpow_le_rpow (hω.trans (le_of_eq ?_)) hq0.le
    rw [Finset.sum_apply, Real.enorm_eq_ofReal (sum_nonneg fun i _ ↦ by positivity)]
  -- the exponents
  have hcard : (I.card : ℝ) = 2 * (boxF (d := d) ⌈R * L⌉ n).card := by
    rw [hIdef, card_product, card_univ, Fintype.card_fin]
    push_cast
    ring
  have hexp : 1 / p = 1 / q * (1 / 2) := by rw [hqdef]; field_simp
  calc (∫⁻ ω, (⨆ η : Fin 2, hsNormSq s (dysonCoeff ε Q (fIni ω) n η τ)) ^ q ∂P) ^ (1 / p)
      = ((∫⁻ ω, (⨆ η : Fin 2, hsNormSq s (dysonCoeff ε Q (fIni ω) n η τ)) ^ q ∂P) ^ (1 / q)) ^
          (1 / 2 : ℝ) := by rw [hexp, ENNReal.rpow_mul]
    _ ≤ (ENNReal.ofReal (I.card * (W * B))) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (hZ.trans hG) (by norm_num)
    _ = ENNReal.ofReal (Real.sqrt (2 * (boxF (d := d) ⌈R * L⌉ n).card * (W * B))) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
          hcard]

end Moment

/-- The arithmetic of the moment bound: the constant of `dyson_moment_le` with `p ≤ 8` and
`C = Λ₂(Λ₂δ)^{2n}` is at most `(Λ L^{d/2} (Λδ)^n)²`. -/
theorem moment_arith {d n : ℕ} {R L s Λ₂ δ p Λ : ℝ} (hR : 0 < R) (hL1 : 1 ≤ L)
    (hΛ₂ : 0 ≤ Λ₂) (hδ : 0 ≤ δ) (hp : 2 ≤ p) (hp8 : p ≤ 8) {X : ℝ}
    (hX : X ≤ ((5 : ℝ) ^ n * (2 * R + 3) * L) ^ d)
    (hc₁ : 2 * 9 * (2 * R + 3) ^ d * (1 + d * (R + 1) ^ 2) ^ s * Λ₂ ≤ Λ ^ 2)
    (hc₂ : 5 ^ d * (25 : ℝ) ^ s * 9 ^ 4 * Λ₂ ^ 2 ≤ Λ ^ 2) :
    2 * X * ((1 + d * (R + 1) ^ 2) ^ s * ((25 : ℝ) ^ s) ^ n *
      ((p + 1) ^ (4 * n + 1) * (Λ₂ * (Λ₂ * δ) ^ (2 * n)))) ≤
      (Λ * L ^ ((d : ℝ) / 2) * (Λ * δ) ^ n) ^ 2 := by
  have hL0 : 0 < L := by linarith
  have hW₀ : 0 ≤ (1 + d * (R + 1) ^ 2) ^ s := by positivity
  have hp9 : (p + 1) ^ (4 * n + 1) ≤ (9 : ℝ) ^ (4 * n + 1) :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have hLd : (L ^ ((d : ℝ) / 2)) ^ 2 = L ^ d := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    norm_num
  calc 2 * X * ((1 + d * (R + 1) ^ 2) ^ s * ((25 : ℝ) ^ s) ^ n *
        ((p + 1) ^ (4 * n + 1) * (Λ₂ * (Λ₂ * δ) ^ (2 * n))))
      ≤ 2 * ((5 : ℝ) ^ n * (2 * R + 3) * L) ^ d * ((1 + d * (R + 1) ^ 2) ^ s * ((25 : ℝ) ^ s) ^ n *
          ((9 : ℝ) ^ (4 * n + 1) * (Λ₂ * (Λ₂ * δ) ^ (2 * n)))) := by gcongr
    _ = (2 * 9 * (2 * R + 3) ^ d * (1 + d * (R + 1) ^ 2) ^ s * Λ₂) * L ^ d *
          ((5 ^ d * (25 : ℝ) ^ s * 9 ^ 4 * Λ₂ ^ 2) ^ n * δ ^ (2 * n)) := by
        rw [show ((5 : ℝ) ^ n * (2 * R + 3) * L) ^ d = (5 ^ d) ^ n * (2 * R + 3) ^ d * L ^ d by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm n d],
          show (9 : ℝ) ^ (4 * n + 1) = 9 * (9 ^ 4) ^ n by
            rw [pow_succ, ← pow_mul, mul_comm 4 n]; ring]
        ring
    _ ≤ Λ ^ 2 * L ^ d * ((Λ ^ 2) ^ n * δ ^ (2 * n)) := by gcongr
    _ = (Λ * L ^ ((d : ℝ) / 2) * (Λ * δ) ^ n) ^ 2 := by
        rw [mul_pow, mul_pow, hLd]
        ring

/-- **The moment bound (3.44)** (in the proof of Corollary 3.17).

For `2 ≤ p ≤ 8`, `0 ≤ 2n ≤ |ln ε|³` (`ε = L^{-1/β}`) and `t ∈ [0, δ]`,
`(E‖F_n(ε⁻¹t)‖^p_{H^s(𝕋_L^d)²})^{1/p} ≤ ΛL^{d/2}(Λδ)^n`, for sufficiently small `δ` and
sufficiently large `L`, with `F_n = (F_n^0, F_n^1)` and the norm of `H^s(𝕋_L^d)²` the maximum of the
two component norms (`‖F_n‖² = sup_η ‖F_n^η‖²_{H^s}`, so `‖F_n‖^p = (sup_η ‖F_n^η‖²_{H^s})^{p/2}`).
`Λ` depends on `s` but not on `p`.

The paper states the bound inside the proof of the corollary, after the reduction to `s > d/2`;
it is stated here for every `s ∈ ℝ` (the reduction is the monotonicity of the Sobolev norms in
`s`), with `δ₀` independent of `s` as in the corollary (it is the `δ₀` of Proposition 3.16). -/
theorem dyson_fixed_time_sobolev_moment {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    (Q : Fin 2 → Multiplier d) (hQint : ∀ η, Integrable fun p ↦ Q η p)
    (hQlip : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {R BM : ℝ} (hR : 0 < R)
    (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) :
    ∃ δ₀ > (0 : ℝ), ∀ s : ℝ, ∃ Λ > (0 : ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ L₀ > (0 : ℝ),
      ∀ L, L₀ ≤ L →
      ∀ [Fact (0 < L)] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        (fIni : Ω → Fin 2 → WienerAlgebra d L),
        IsGaussianInitialData P L (fun k η ω ↦ Torus.fourierHat (fIni ω η) k) M →
        ∀ p : ℝ, 2 ≤ p → p ≤ 8 → ∀ n : ℕ, (2 * n : ℝ) ≤ |Real.log (L ^ (-1 / β))| ^ 3 →
        ∀ t ∈ Set.Icc 0 δ,
          (∫⁻ ω, (⨆ η : Fin 2, hsNormSq s (dysonCoeff (L ^ (-1 / β)) Q (fIni ω) n η
              ((L ^ (-1 / β))⁻¹ * t))) ^ (p / 2) ∂P) ^ (1 / p) ≤
            ENNReal.ofReal (Λ * L ^ ((d : ℝ) / 2) * (Λ * δ) ^ n) := by
  obtain ⟨Λ₁, hΛ₁, _ν, _hν, δ₁, hδ₁, hE1⟩ :=
    WaveTurbulence.summedOrdinaryCoupleEstimate hd hβ Q hQint hQlip M hR hMb hM
  have hBM0 : 0 ≤ BM := (norm_nonneg _).trans (hMb 0 0 0)
  refine ⟨δ₁, hδ₁, fun s ↦ ?_⟩
  set s' : ℝ := max s 0 with hs'def
  have hs' : 0 ≤ s' := le_max_right _ _
  set Λ₂ : ℝ := max Λ₁ BM with hΛ₂def
  have hΛ₂ : 0 ≤ Λ₂ := le_trans hΛ₁.le (le_max_left _ _)
  set c₁ : ℝ := 2 * 9 * (2 * R + 3) ^ d * (1 + d * (R + 1) ^ 2) ^ s' * Λ₂ with hc₁def
  set c₂ : ℝ := 5 ^ d * (25 : ℝ) ^ s' * 9 ^ 4 * Λ₂ ^ 2 with hc₂def
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hc₂0 : 0 ≤ c₂ := by positivity
  set Λ : ℝ := max (max (Real.sqrt c₁) (Real.sqrt c₂)) 1 with hΛdef
  have hΛ1 : 1 ≤ Λ := le_max_right _ _
  have hΛc : ∀ c : ℝ, 0 ≤ c → Real.sqrt c ≤ Λ → c ≤ Λ ^ 2 := fun c hc h ↦ by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg c) h 2
    rwa [Real.sq_sqrt hc] at this
  have hΛ₁c : c₁ ≤ Λ ^ 2 := hΛc c₁ hc₁0 ((le_max_left _ _).trans (le_max_left _ _))
  have hΛ₂c : c₂ ≤ Λ ^ 2 := hΛc c₂ hc₂0 ((le_max_right _ _).trans (le_max_left _ _))
  refine ⟨Λ, by linarith, fun δ hδ hδδ₁ ↦ ?_⟩
  obtain ⟨L₁, hL₁, H⟩ := hE1 δ hδ hδδ₁
  refine ⟨max L₁ 1, lt_of_lt_of_le one_pos (le_max_right _ _),
    fun L hL _ Ω _ P fIni hdata p hp2 hp8 n hn t ht ↦ ?_⟩
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have hL0 : 0 < L := by linarith
  set ε : ℝ := L ^ (-1 / β) with hεdef
  have hε : 0 < ε := Real.rpow_pos_of_pos hL0 _
  have hτ : 0 ≤ ε⁻¹ * t := mul_nonneg (inv_nonneg.mpr hε.le) ht.1
  -- the second moments
  have hm2 : ∀ η k, ∫ ω, ‖fourierHat (dysonCoeff ε Q (fIni ω) n η (ε⁻¹ * t)) k‖ ^ 2 ∂P ≤
      Λ₂ * (Λ₂ * δ) ^ (2 * n) := by
    intro η k
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · have h0 := integral_sq_fourierHat_signedDysonCoeff_zero_le ε Q hMb fIni hdata η 1
        (ε⁻¹ * t) k
      simp only [signedDysonCoeff, WienerAlgebra.signConjugate_one] at h0
      simp only [mul_zero, pow_zero, mul_one]
      exact h0.trans (le_max_right _ _)
    · have h := ((H L ((le_max_left _ _).trans hL)).2 P fIni hdata n hn1 hn η t ht k).2
      refine h.trans ?_
      have hΛΛ : Λ₁ ≤ Λ₂ := le_max_left _ _
      gcongr
  -- the monotonicity in `s`
  have hmono : (∫⁻ ω, (⨆ η : Fin 2, hsNormSq s (dysonCoeff ε Q (fIni ω) n η (ε⁻¹ * t))) ^
        (p / 2) ∂P) ^ (1 / p) ≤
      (∫⁻ ω, (⨆ η : Fin 2, hsNormSq s' (dysonCoeff ε Q (fIni ω) n η (ε⁻¹ * t))) ^
        (p / 2) ∂P) ^ (1 / p) := by
    refine ENNReal.rpow_le_rpow (lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow
      (iSup_mono fun η ↦ hsNormSq_mono (le_max_left _ _) _) (by positivity)) (by positivity)
  refine hmono.trans ((dyson_moment_le ε Q hR hM fIni hdata hs' hL1 n hτ hp2 (by positivity)
    hm2).trans ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  have harith := moment_arith (n := n) hR hL1 hΛ₂ hδ.le hp2 hp8
    (card_boxF_le_pow hR.le hL1) hΛ₁c hΛ₂c
  calc Real.sqrt (2 * (boxF (d := d) ⌈R * L⌉ n).card *
        ((1 + d * (R + 1) ^ 2) ^ s' * ((25 : ℝ) ^ s') ^ n *
          ((p + 1) ^ (4 * n + 1) * (Λ₂ * (Λ₂ * δ) ^ (2 * n)))))
      ≤ Real.sqrt ((Λ * L ^ ((d : ℝ) / 2) * (Λ * δ) ^ n) ^ 2) := Real.sqrt_le_sqrt harith
    _ = Λ * L ^ ((d : ℝ) / 2) * (Λ * δ) ^ n := Real.sqrt_sq (by positivity)

end WaveTurbulence
