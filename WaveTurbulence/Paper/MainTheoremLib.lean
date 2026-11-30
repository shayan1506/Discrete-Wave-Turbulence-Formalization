/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.LBContinuumLimit

/-!
# The main theorem in the library's convention

`mainTheoremLib` is the conclusion of Theorem 1.1 in the library's convention: the torus
`(ℝ/2πLℤ)^d` with frequencies `n/L` and spatial measure `(2π)^{-d}` times Lebesgue measure, and
solutions of (MS) in `C([0,δ], B)³` (`IsMSSolutionLib`). `mainTheorem`
(`WaveTurbulence.Paper.MainTheorem`) obtains the paper's statement from it by rescaling. In the
statement:

1. the exponent `ν = ν(A)` is chosen before `s, Q, M, R`; here `ν(A) = mainRateExponent d β` does
   not even depend on `A`;
2. the constant `Λ` is chosen before `A` (here `Λ = 1`);
3. every `A > 0` is allowed, with `L₀ ≥ 1` (`A < 1` follows from `A = 1`);
4. the error carries the weight `⟨k⟩^{2s} = (1 + |k|²)^s`.

The proof assembles the effective system (Proposition 4.1), the summed couple estimate
(Proposition 3.16), the microscopic contraction (Proposition 3.26) and the comparison of the
resonant coefficients with the solution of (MS) (`lb_discrete_continuum`), as in Section 5.4:

* the rate exponents are explicit: the exponent `summedCoupleExponent d β` of the summed couple
  estimate (`lb_nonresonant_reduction_exp`), and the microscopic contraction with `c_A ≥ 1`,
  `α ≥ 1` (`microscopic_contraction_of_operatorBound_ge`), so that the truncation error
  `(1/2)^N ≤ 2 L^{-c_A ln 2} ≤ 2 L^{-1/2}` (`N = ⌊c_A ln L⌋`) does not depend on `δ`
  (`lbErr_le_rpow`);
* inside the support box `|n_i| ≤ (4N+1)⌈RL⌉` of `\hat F_{≤N}` the weight is polylogarithmic in `L`
  (`weight_le_of_mem_boxF`), which half of the power absorbs (`eventually_polylog_mul_rpow_le`);
* outside the box `\hat F_{≤N}` vanishes on the event (`dysonTrunc_eq_zero_of_not_mem_boxF`), so
  does `ρ` (`|k| > R`, `lt_sqNorm_of_not_mem_boxF`), and the weighted remainder bound
  `⟨k⟩^s |G - \hat F_{≤N}| ≤ L^{-α}` (`lb_measurable_solution_weighted`, from
  `⟨k⟩^s |v̂(k)| ≤ ‖v‖_{H^s}`) gives the weighted error `≤ L^{-2α}` (`weighted_mode_error_le`);
* the complement of the event is controlled by per-mode fourth moments of `\hat F_{≤N}`
  (`lb_L4_truncated`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal ComplexConjugate
open MeasureTheory Filter Topology Set

set_option autoImplicit false

namespace WaveTurbulence

open LabelledTree Torus

/-! ## The rate exponent -/

/-- **The rate exponent of `mainTheoremLib`**: `ν = min(ν₁/β, 1/2)/2`, where
`ν₁ = summedCoupleExponent d β = min(1, 2β)/(80(5d+2))` is the exponent with which the library
proves the summed couple estimate (Proposition 3.16). It depends only on `d` and `β`; since
`ν₁/β ≤ 1/(40(5d+2)) < 1/2`, it equals `min(1, 2β)/(160(5d+2)β)`. -/
def mainRateExponent (d : ℕ) (β : ℝ) : ℝ := min (summedCoupleExponent d β / β) (1 / 2) / 2

theorem mainRateExponent_pos (d : ℕ) {β : ℝ} (hβ : 0 < β) : 0 < mainRateExponent d β :=
  half_pos (lt_min (div_pos (summedCoupleExponent_pos d hβ) hβ) (by norm_num))

theorem mainRateExponent_le_one (d : ℕ) (β : ℝ) : mainRateExponent d β ≤ 1 := by
  have h : min (summedCoupleExponent d β / β) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  unfold mainRateExponent
  linarith

/-! ## Real analysis: the rate and the polylogarithmic weight -/

/-- **The rate, with explicit exponents**: for `A ≥ 1`, `c_A ≥ 1`, `α ≥ 1`, `Λδ ≤ 1/2` and
`N = ⌊c_A ln L⌋`, the total error `lbErr` of the large-box limit (the event and remainder errors,
the nonresonant and truncation errors, and the comparison with (MS)) is at most `C L^{-ν₀}`,
`ν₀ = min(ν₁/β, 1/2)`, with `C` independent of `L`; `(1/2)^N ≤ 2 L^{-c_A ln 2} ≤ 2 L^{-1/2}` uses
`ln 2 ≥ 1/2`. -/
theorem lbErr_le_rpow {β A cA α ν₁ Λ δ C₄ C₃ L : ℝ} (hA : 1 ≤ A) (hcA : 1 ≤ cA) (hα : 1 ≤ α)
    (hΛ : 0 ≤ Λ) (hδ : 0 ≤ δ) (hΛδ : Λ * δ ≤ 1 / 2) (hC₄ : 0 ≤ C₄) (hC₃ : 0 ≤ C₃)
    (hL : 1 ≤ L) :
    lbErr C₄ α A Λ δ ν₁ β C₃ L ⌊cA * Real.log L⌋₊ ≤
      (2 * C₄ + 1 + C₄ ^ 2 + 4 * Λ + 3 * C₃) * L ^ (-min (ν₁ / β) (1 / 2)) := by
  set ν : ℝ := min (ν₁ / β) (1 / 2) with hνdef
  set N : ℕ := ⌊cA * Real.log L⌋₊ with hN
  have hLpos : 0 < L := by linarith
  have hν1 : ν ≤ 1 / 2 := min_le_right _ _
  have hνν : ν ≤ ν₁ / β := min_le_left _ _
  have hΛδ0 : 0 ≤ Λ * δ := mul_nonneg hΛ hδ
  have t1 : L ^ (-α) ≤ L ^ (-ν) := lbAux_rpow_le hL (by linarith)
  have hLα0 : 0 ≤ L ^ (-α) := (Real.rpow_pos_of_pos hLpos _).le
  have hLα1 : L ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by linarith)
  have t2 : (L ^ (-α)) ^ 2 ≤ L ^ (-ν) := by
    calc (L ^ (-α)) ^ 2 = L ^ (-α) * L ^ (-α) := sq _
      _ ≤ L ^ (-α) * 1 := mul_le_mul_of_nonneg_left hLα1 hLα0
      _ = L ^ (-α) := mul_one _
      _ ≤ L ^ (-ν) := t1
  have t3 : √(L ^ (-A)) ≤ L ^ (-ν) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hLpos.le, show -A * (1 / 2) = -(A / 2) by ring]
    exact lbAux_rpow_le hL (by linarith)
  have hε : (L ^ (-1 / β)) ^ ν₁ ≤ L ^ (-ν) := by
    rw [← Real.rpow_mul hLpos.le, show -1 / β * ν₁ = -(ν₁ / β) by ring]
    exact lbAux_rpow_le hL hνν
  have t4 : ∑ n ∈ Finset.Icc 1 N, Λ * (Λ * δ) ^ n * (L ^ (-1 / β)) ^ ν₁ ≤
      2 * Λ * L ^ (-ν) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hs := lbAux_sum_Icc_le N hΛδ0 hΛδ
    have hε0 : 0 ≤ (L ^ (-1 / β)) ^ ν₁ := Real.rpow_nonneg (Real.rpow_nonneg hLpos.le _) _
    calc (Λ * ∑ n ∈ Finset.Icc 1 N, (Λ * δ) ^ n) * (L ^ (-1 / β)) ^ ν₁
        ≤ (Λ * 2) * L ^ (-ν) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hs hΛ) hε hε0 (by positivity)
      _ = 2 * Λ * L ^ (-ν) := by ring
  have hlog2 : ν ≤ cA * Real.log 2 := by
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at this ⊢
      linarith
    have h3 : Real.log 2 ≤ cA * Real.log 2 :=
      le_mul_of_one_le_left (Real.log_nonneg one_le_two) hcA
    linarith
  have hhalf : (1 / 2 : ℝ) ^ N ≤ 2 * L ^ (-ν) :=
    (lbAux_half_pow_floor_le hLpos).trans
      (mul_le_mul_of_nonneg_left (lbAux_rpow_le hL hlog2) (by norm_num))
  have t5 : ∑ n ∈ Finset.Icc (N + 1) (2 * N), Λ * (Λ * δ) ^ n ≤ 2 * Λ * L ^ (-ν) := by
    rw [← Finset.mul_sum]
    calc Λ * ∑ n ∈ Finset.Icc (N + 1) (2 * N), (Λ * δ) ^ n ≤ Λ * (1 / 2) ^ N :=
          mul_le_mul_of_nonneg_left (lbAux_sum_tail_le N hΛδ0 hΛδ) hΛ
      _ ≤ Λ * (2 * L ^ (-ν)) := mul_le_mul_of_nonneg_left hhalf hΛ
      _ = 2 * Λ * L ^ (-ν) := by ring
  have hinvL : 1 / L ≤ L ^ (-ν) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact lbAux_rpow_le hL (by linarith)
  have t6 : C₃ * ((1 / 2) ^ N + 1 / L) ≤ 3 * C₃ * L ^ (-ν) := by
    calc C₃ * ((1 / 2) ^ N + 1 / L) ≤ C₃ * (2 * L ^ (-ν) + L ^ (-ν)) :=
          mul_le_mul_of_nonneg_left (add_le_add hhalf hinvL) hC₃
      _ = 3 * C₃ * L ^ (-ν) := by ring
  have h2C4 : 2 * C₄ * L ^ (-α) ≤ 2 * C₄ * L ^ (-ν) :=
    mul_le_mul_of_nonneg_left t1 (by positivity)
  have hC4sq : C₄ ^ 2 * √(L ^ (-A)) ≤ C₄ ^ 2 * L ^ (-ν) :=
    mul_le_mul_of_nonneg_left t3 (sq_nonneg _)
  unfold lbErr
  calc _ ≤ (2 * C₄ * L ^ (-ν) + L ^ (-ν) + C₄ ^ 2 * L ^ (-ν)) +
        (2 * Λ * L ^ (-ν) + 2 * Λ * L ^ (-ν)) + 3 * C₃ * L ^ (-ν) :=
        add_le_add (add_le_add (add_le_add (add_le_add h2C4 t2) hC4sq) (add_le_add t4 t5)) t6
    _ = (2 * C₄ + 1 + C₄ ^ 2 + 4 * Λ + 3 * C₃) * L ^ (-ν) := by ring

/-- **The polylogarithmic weight is absorbed by half of the power**: eventually in `L`,
`(1 + K (4⌊c_A ln L⌋ + 1)²)^s · C L^{-ν} ≤ L^{-ν/2}` (`ln L ≤ L^η/η`). -/
theorem eventually_polylog_mul_rpow_le {cA s K C ν : ℝ} (hcA : 0 ≤ cA) (hs : 0 ≤ s)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hν : 0 < ν) :
    ∀ᶠ L in atTop, (1 + K * (4 * (⌊cA * Real.log L⌋₊ : ℝ) + 1) ^ 2) ^ s * (C * L ^ (-ν)) ≤
      L ^ (-(ν / 2)) := by
  set η : ℝ := ν / (4 * (s + 1)) with hη
  have hs1 : 0 < s + 1 := by linarith
  have hη0 : 0 < η := by positivity
  set B : ℝ := 1 + K * (4 * cA / η + 1) ^ 2 with hB
  have hB0 : 0 < B := by positivity
  set e : ℝ := ν / 2 - 2 * η * s with he
  have he' : e = ν / (2 * (s + 1)) := by
    rw [he, hη]
    field_simp
    ring
  have he0 : 0 < e := by rw [he']; positivity
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_rpow_atTop he0).eventually_ge_atTop (C * B ^ s)] with L hL1 hLe
  have hL0 : 0 < L := by linarith
  set N : ℕ := ⌊cA * Real.log L⌋₊
  have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hN : (N : ℝ) ≤ cA * Real.log L := Nat.floor_le (mul_nonneg hcA hlog0)
  have hlog : Real.log L ≤ L ^ η / η := Real.log_le_rpow_div hL0.le hη0
  have hLη : 1 ≤ L ^ η := Real.one_le_rpow hL1 hη0.le
  have h4N : 4 * (N : ℝ) + 1 ≤ (4 * cA / η + 1) * L ^ η := by
    have h1 : (N : ℝ) ≤ cA * (L ^ η / η) := hN.trans (mul_le_mul_of_nonneg_left hlog hcA)
    calc 4 * (N : ℝ) + 1 ≤ 4 * (cA * (L ^ η / η)) + L ^ η := by linarith
      _ = (4 * cA / η + 1) * L ^ η := by field_simp
  have hsq : (L ^ η) ^ 2 = L ^ (2 * η) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    norm_num
    ring_nf
  have hbase : 1 + K * (4 * (N : ℝ) + 1) ^ 2 ≤ B * L ^ (2 * η) := by
    have hN0 : (0 : ℝ) ≤ 4 * (N : ℝ) + 1 := by positivity
    have h1 : (4 * (N : ℝ) + 1) ^ 2 ≤ ((4 * cA / η + 1) * L ^ η) ^ 2 :=
      pow_le_pow_left₀ hN0 h4N 2
    have h2 : 1 ≤ (L ^ η) ^ 2 := one_le_pow₀ hLη
    have h3 : 0 ≤ K * (4 * cA / η + 1) ^ 2 := by positivity
    calc 1 + K * (4 * (N : ℝ) + 1) ^ 2 ≤ 1 + K * ((4 * cA / η + 1) * L ^ η) ^ 2 := by gcongr
      _ = 1 + K * (4 * cA / η + 1) ^ 2 * (L ^ η) ^ 2 := by ring
      _ ≤ (L ^ η) ^ 2 + K * (4 * cA / η + 1) ^ 2 * (L ^ η) ^ 2 := by linarith
      _ = B * L ^ (2 * η) := by rw [hB, ← hsq]; ring
  have hpow : (1 + K * (4 * (N : ℝ) + 1) ^ 2) ^ s ≤ B ^ s * L ^ (2 * η * s) := by
    calc (1 + K * (4 * (N : ℝ) + 1) ^ 2) ^ s ≤ (B * L ^ (2 * η)) ^ s :=
          Real.rpow_le_rpow (by positivity) hbase hs
      _ = B ^ s * L ^ (2 * η * s) := by
          rw [Real.mul_rpow hB0.le (Real.rpow_nonneg hL0.le _), ← Real.rpow_mul hL0.le]
  have hCL : 0 ≤ C * L ^ (-ν) := mul_nonneg hC (Real.rpow_nonneg hL0.le _)
  calc (1 + K * (4 * (N : ℝ) + 1) ^ 2) ^ s * (C * L ^ (-ν))
      ≤ B ^ s * L ^ (2 * η * s) * (C * L ^ (-ν)) := mul_le_mul_of_nonneg_right hpow hCL
    _ = (C * B ^ s) * (L ^ (2 * η * s) * L ^ (-ν)) := by ring
    _ ≤ L ^ e * (L ^ (2 * η * s) * L ^ (-ν)) :=
        mul_le_mul_of_nonneg_right hLe (by positivity)
    _ = L ^ (-(ν / 2)) := by
        rw [← Real.rpow_add hL0, ← Real.rpow_add hL0, he]
        congr 1
        ring

/-! ## The support box of the truncated Dyson series -/

/-- Inside the support box `|n_i| ≤ (4N+1)⌈RL⌉` of `\hat F_{≤N}` the weight is polylogarithmic:
`(1 + |k|²)^s ≤ (1 + d(R+1)²(4N+1)²)^s` for `L ≥ 1`. -/
theorem weight_le_of_mem_boxF {d : ℕ} {L R s : ℝ} (hL : 1 ≤ L) (hs : 0 ≤ s)
    {N : ℕ} {n : Fin d → ℤ} (hn : n ∈ boxF ⌈R * L⌉ N) :
    (1 + sqNorm (freq L n)) ^ s ≤ (1 + d * (R + 1) ^ 2 * (4 * (N : ℝ) + 1) ^ 2) ^ s := by
  have hL0 : 0 < L := by linarith
  refine Real.rpow_le_rpow (one_add_sqNorm_pos _).le ?_ hs
  have hi : ∀ i, (freq L n i) ^ 2 ≤ (R + 1) ^ 2 * (4 * (N : ℝ) + 1) ^ 2 := by
    intro i
    have hmem := Fintype.mem_piFinset.mp hn i
    rw [Finset.mem_Icc] at hmem
    have habs : |(n i : ℝ)| ≤ ((4 * N + 1 : ℕ) : ℝ) * (⌈R * L⌉ : ℝ) := by
      have h : |n i| ≤ ((4 * N + 1 : ℕ) : ℤ) * ⌈R * L⌉ := abs_le.mpr hmem
      exact_mod_cast h
    have hceil : (⌈R * L⌉ : ℝ) ≤ R * L + 1 := (Int.ceil_lt_add_one _).le
    have hN0 : (0 : ℝ) ≤ 4 * (N : ℝ) + 1 := by positivity
    have h1 : |freq L n i| ≤ (R + 1) * (4 * (N : ℝ) + 1) := by
      rw [freq, abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
      calc |(n i : ℝ)| ≤ ((4 * N + 1 : ℕ) : ℝ) * (⌈R * L⌉ : ℝ) := habs
        _ ≤ (4 * (N : ℝ) + 1) * (R * L + 1) := by
            push_cast
            exact mul_le_mul_of_nonneg_left hceil hN0
        _ ≤ (4 * (N : ℝ) + 1) * (R * L + L) := by gcongr
        _ = (R + 1) * (4 * (N : ℝ) + 1) * L := by ring
    calc (freq L n i) ^ 2 = |freq L n i| ^ 2 := (sq_abs _).symm
      _ ≤ ((R + 1) * (4 * (N : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = (R + 1) ^ 2 * (4 * (N : ℝ) + 1) ^ 2 := by ring
  have hsum : sqNorm (freq L n) ≤ d * (R + 1) ^ 2 * (4 * (N : ℝ) + 1) ^ 2 := by
    unfold sqNorm
    calc ∑ j, freq L n j ^ 2 ≤ ∑ _j : Fin d, (R + 1) ^ 2 * (4 * (N : ℝ) + 1) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ hi j
      _ = d * (R + 1) ^ 2 * (4 * (N : ℝ) + 1) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  linarith

/-- Outside the support box, `|k| > R`. -/
theorem lt_sqNorm_of_not_mem_boxF {d : ℕ} {L R : ℝ} (hL : 0 < L) (hR : 0 ≤ R) {N : ℕ}
    {n : Fin d → ℤ} (hn : n ∉ boxF ⌈R * L⌉ N) : R ^ 2 < sqNorm (freq L n) := by
  simp only [boxF, Fintype.mem_piFinset, Finset.mem_Icc, not_forall] at hn
  obtain ⟨i, hi⟩ := hn
  have hc0 : (0 : ℤ) ≤ ⌈R * L⌉ := Int.ceil_nonneg (mul_nonneg hR hL.le)
  have h4 : ⌈R * L⌉ ≤ ((4 * N + 1 : ℕ) : ℤ) * ⌈R * L⌉ :=
    le_mul_of_one_le_left hc0 (by exact_mod_cast (by omega : 1 ≤ 4 * N + 1))
  have h1 : ⌈R * L⌉ < |n i| := by
    by_contra h
    rw [not_lt] at h
    exact hi ⟨by linarith [neg_abs_le (n i)], by linarith [le_abs_self (n i)]⟩
  have h2 : R * L < |(n i : ℝ)| := by
    have hc := Int.le_ceil (R * L)
    have h1' : ((⌈R * L⌉ : ℤ) : ℝ) < |(n i : ℝ)| := by exact_mod_cast h1
    linarith
  have h3 : R < |freq L n i| := by
    rw [freq, abs_div, abs_of_pos hL, lt_div_iff₀ hL]
    exact h2
  have h5 : R ^ 2 < (freq L n i) ^ 2 := by
    rw [← sq_abs (freq L n i)]
    exact pow_lt_pow_left₀ h3 hR two_ne_zero
  calc R ^ 2 < (freq L n i) ^ 2 := h5
    _ ≤ sqNorm (freq L n) :=
        Finset.single_le_sum (f := fun j ↦ freq L n j ^ 2) (fun j _ ↦ sq_nonneg _)
          (Finset.mem_univ i)

/-- **Support of `\hat F_{≤N}`**: if the modes of the data outside `B_R` vanish, then
`\hat F_{≤N}^η(τ, n) = 0` outside the box `|n_i| ≤ (4N+1)⌈RL⌉`
(`fourierHat_signedDysonCoeff_eq_zero`). -/
theorem dysonTrunc_eq_zero_of_not_mem_boxF {d : ℕ} {L : ℝ} [Fact (0 < L)] (ε : ℝ)
    (Q : Fin 2 → Multiplier d) (fI : Fin 2 → WienerAlgebra d L) {R : ℝ} (hR : 0 ≤ R)
    (hz : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode fI η ι k = 0)
    (N : ℕ) (η : Fin 2) {τ : ℝ} (hτ : 0 ≤ τ) {n : Fin d → ℤ} (hn : n ∉ boxF ⌈R * L⌉ N) :
    dysonTrunc ε Q fI N η τ n = 0 := by
  have hL0 : 0 < L := Fact.out
  have hc0 : (0 : ℤ) ≤ ⌈R * L⌉ := Int.ceil_nonneg (mul_nonneg hR hL0.le)
  unfold dysonTrunc
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hn' : n ∉ boxF ⌈R * L⌉ j := by
    intro hmem
    apply hn
    simp only [boxF, Fintype.mem_piFinset, Finset.mem_Icc] at hmem ⊢
    intro i
    have hmono : ((4 * j + 1 : ℕ) : ℤ) * ⌈R * L⌉ ≤ ((4 * N + 1 : ℕ) : ℤ) * ⌈R * L⌉ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 4 * j + 1 ≤ 4 * N + 1)) hc0
    exact ⟨by linarith [(hmem i).1], by linarith [(hmem i).2]⟩
  have h := fourierHat_signedDysonCoeff_eq_zero ε Q fI hz j η 1 hτ hn'
  simpa only [signedDysonCoeff, WienerAlgebra.signConjugate_one] using h

/-! ## The weighted error at one mode -/

/-- **The weighted error at one mode** (probability): if the unweighted error is at most `U` and,
when `p` holds (inside the box), the weight `c²` is at most `W`, while when `p` fails (outside
the box) the target vanishes and `c|X|, c|Y| ≤ b` on `E`, then the weighted error is at most `r`
as soon as `W U ≤ r` and `b² ≤ r`. -/
theorem weighted_mode_error_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Set Ω} {X Y : Ω → ℂ} {target : ℂ} {c U W b r : ℝ} (p : Prop)
    (hc : 0 ≤ c) (hU : ‖(∫ ω, E.indicator (fun ω ↦ X ω * conj (Y ω)) ω ∂P) - target‖ ≤ U)
    (hin : p → c ^ 2 ≤ W)
    (hout : ¬ p → target = 0 ∧ (∀ ω ∈ E, c * ‖X ω‖ ≤ b) ∧ ∀ ω ∈ E, c * ‖Y ω‖ ≤ b)
    (hWU : W * U ≤ r) (hb : 0 ≤ b) (hbr : b ^ 2 ≤ r) :
    c ^ 2 * ‖(∫ ω, E.indicator (fun ω ↦ X ω * conj (Y ω)) ω ∂P) - target‖ ≤ r := by
  by_cases hp : p
  · have hW : c ^ 2 ≤ W := hin hp
    calc c ^ 2 * ‖(∫ ω, E.indicator (fun ω ↦ X ω * conj (Y ω)) ω ∂P) - target‖ ≤ W * U :=
          mul_le_mul hW hU (norm_nonneg _) ((sq_nonneg c).trans hW)
      _ ≤ r := hWU
  · obtain ⟨ht, hX, hY⟩ := hout hp
    rw [ht, sub_zero]
    have hc2 : ‖((c ^ 2 : ℝ) : ℂ)‖ = c ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg c)]
    have hpt : ∀ ω, ‖((c ^ 2 : ℝ) : ℂ) * E.indicator (fun ω ↦ X ω * conj (Y ω)) ω‖ ≤ b ^ 2 := by
      intro ω
      by_cases hω : ω ∈ E
      · rw [Set.indicator_of_mem hω, norm_mul, norm_mul, Complex.norm_conj, hc2]
        calc c ^ 2 * (‖X ω‖ * ‖Y ω‖) = (c * ‖X ω‖) * (c * ‖Y ω‖) := by ring
          _ ≤ b * b := mul_le_mul (hX ω hω) (hY ω hω) (by positivity) hb
          _ = b ^ 2 := by ring
      · rw [Set.indicator_of_notMem hω, mul_zero, norm_zero]
        positivity
    have h := norm_integral_le_of_norm_le_const (μ := P) (ae_of_all _ hpt)
    rw [integral_const_mul, norm_mul, hc2, probReal_univ, mul_one] at h
    exact h.trans hbr

/-! ## The main theorem -/

/-- **Theorem 1.1 in the library's convention** (proof as in Section 5.4): for `d ≥ 1` and every
`β > 0`, with `ν(A) = mainRateExponent d β` chosen before `s, Q, M, R`, `δ` and `Λ` chosen before
`A`, every `A > 0`, `L₀ ≥ 1`, and the weight `⟨k⟩^{2s} = (1 + |k|²)^s` on the error. -/
theorem mainTheoremLib {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β) :
    ∃ ν : ℝ → ℝ, (∀ A : ℝ, 0 < A → 0 < ν A ∧ ν A ≤ 1) ∧
    ∀ (s : ℝ) (hs : (d : ℝ) / 2 < s) (Q : Fin 2 → Multiplier d),
      (∀ η, Integrable fun p ↦ Q η p) → (∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p) →
    ∀ M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ, (∀ η η', MemW1InfW11 (M η η')) →
    ∀ R : ℝ, 0 < R → (∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) →
    ∃ δ > (0 : ℝ), ∃ Λ : ℝ,
    ∃ (ρ : Fin 2 → ℝ → (Fin d → ℝ) → ℂ) (ρx : ℝ → (Fin d → ℝ) → ℂ),
      (IsMSSolutionLib Q M δ ρ ρx ∧
        ∀ ρ' ρx', IsMSSolutionLib Q M δ ρ' ρx' → ∀ t ∈ Icc 0 δ,
          (∀ η, ρ' η t = ρ η t) ∧ ρx' t = ρx t) ∧
      ∀ A : ℝ, 0 < A → ∃ L₀ ≥ (1 : ℝ), ∀ L ≥ L₀,
      ∀ [Fact (0 < L)] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        (fIni : Ω → Fin 2 → WienerAlgebra d L),
        IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M →
        ∃ (E : Set Ω) (f : Ω → Fin 2 → ℝ → Sobolev d L s hs),
          MeasurableSet E ∧ ENNReal.ofReal (1 - L ^ (-A)) ≤ P E ∧
          (∀ ω ∈ E, IsQNLSSolution (L ^ (-1 / β)) Q (δ * L ^ (1 / β)) (fIni ω) (f ω) ∧
            ∀ g, IsQNLSSolution (L ^ (-1 / β)) Q (δ * L ^ (1 / β)) (fIni ω) g →
              ∀ η, EqOn (g η) (f ω η) (Icc 0 (δ * L ^ (1 / β)))) ∧
          ∀ t ∈ Icc 0 δ, ∀ n : Fin d → ℤ,
            (∀ η,
              Integrable (E.indicator fun ω ↦ ‖fourierHat (f ω η (L ^ (1 / β) * t)) n‖ ^ 2) P ∧
              (1 + sqNorm (freq L n)) ^ s *
                ‖((∫ ω, E.indicator (fun ω ↦ ‖fourierHat (f ω η (L ^ (1 / β) * t)) n‖ ^ 2) ω ∂P
                  : ℝ) : ℂ) - ρ η t (freq L n)‖ ≤ Λ * L ^ (-ν A)) ∧
            Integrable (E.indicator fun ω ↦ fourierHat (f ω 0 (L ^ (1 / β) * t)) n *
              conj (fourierHat (f ω 1 (L ^ (1 / β) * t)) n)) P ∧
            (1 + sqNorm (freq L n)) ^ s *
              ‖(∫ ω, E.indicator (fun ω ↦ fourierHat (f ω 0 (L ^ (1 / β) * t)) n *
                  conj (fourierHat (f ω 1 (L ^ (1 / β) * t)) n)) ω ∂P) - ρx t (freq L n)‖ ≤
                Λ * L ^ (-ν A) := by
  refine ⟨fun _ ↦ mainRateExponent d β,
    fun _ _ ↦ ⟨mainRateExponent_pos d hβ, mainRateExponent_le_one d β⟩, ?_⟩
  intro s hs Q hQint hQlip M hMB R hR hM
  have hs0 : 0 < s := lt_of_le_of_lt (by positivity) hs
  obtain ⟨BM, hMb⟩ := exists_bound_of_memW1InfW11 hMB
  -- the effective system (Proposition 4.1): `ρ`, its uniqueness, `2M_*` bounds, Lipschitz bounds
  -- and support
  obtain ⟨Ms, hMs1, hMsd, hMsx, δ₅, hδ₅, hEffSol⟩ := section5_interface Q hQlip M hMB hM
  -- the nonresonant reduction (with the exponent of Proposition 3.16), the `L⁴` bounds,
  -- Proposition 3.26 (with `c_A, α ≥ 1`) and the comparison with (MS)
  obtain ⟨Λ₂, hΛ₂, δ₂, hδ₂, hRed⟩ :=
    lb_nonresonant_reduction_exp hd hβ Q hQint hQlip M hR hMb hM
  obtain ⟨C₄, hC₄, δ₄, hδ₄, hMom⟩ := lb_L4_truncated hd hβ Q hQint hQlip M hR hMb hM
  obtain ⟨δc, hδc, hContr⟩ := microscopic_contraction_of_operatorBound_ge hd hs hβ Q hQint
    hQlip M hR hMb hM (norm_estimates_on_operator_of_normEstimate hd hs hβ Q hQint hQlip M hR
      hMb hM (normEstimateOnY hd hβ Q hQint hQlip M hR hMb hM))
  obtain ⟨δ₃, hδ₃, hCmp⟩ := lb_discrete_continuum hd Q hQlip M hR hM hMs1 hMsd hMsx
  -- `δ`: independent of `A` and `L`
  set δ : ℝ := min (min δ₅ δ₂) (min (min δ₄ δc) (min δ₃ (1 / (2 * Λ₂)))) with hδdef
  have hδ : 0 < δ :=
    lt_min (lt_min hδ₅ hδ₂) (lt_min (lt_min hδ₄ hδc) (lt_min hδ₃ (by positivity)))
  have hδ₅' : δ ≤ δ₅ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₂' : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ₄' : δ ≤ δ₄ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδc' : δ ≤ δc := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ₃' : δ ≤ δ₃ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδΛ : δ ≤ 1 / (2 * Λ₂) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hΛδ : Λ₂ * δ ≤ 1 / 2 := by
    have h2 : 0 < 2 * Λ₂ := by positivity
    calc Λ₂ * δ ≤ Λ₂ * (1 / (2 * Λ₂)) := mul_le_mul_of_nonneg_left hδΛ hΛ₂.le
      _ = 1 / 2 := by field_simp
  obtain ⟨ρ, ρx, hρ, huniq, hρb⟩ := hEffSol δ ⟨hδ, hδ₅'⟩
  obtain ⟨C₃, hC₃, hCmpL⟩ := hCmp δ hδ hδ₃' ρ ρx hρ hρb
  -- the rate: `Λ = 1`, `ν = mainRateExponent d β = ν₀/2`
  set ν₀ : ℝ := min (summedCoupleExponent d β / β) (1 / 2) with hν₀def
  have hν₀ : 0 < ν₀ := lt_min (div_pos (summedCoupleExponent_pos d hβ) hβ) (by norm_num)
  have hν₀1 : ν₀ ≤ 1 / 2 := min_le_right _ _
  have hrate : mainRateExponent d β = ν₀ / 2 := rfl
  set Cerr : ℝ := 2 * C₄ + 1 + C₄ ^ 2 + 4 * Λ₂ + 3 * C₃ with hCerr
  have hCerr0 : 0 ≤ Cerr := by positivity
  refine ⟨δ, hδ, 1, ρ, ρx, ⟨hρ, huniq⟩, fun A hA ↦ ?_⟩
  -- every `A > 0` from `A' = max A 1 ≥ 1`
  set A' : ℝ := max A 1 with hA'def
  have hA'1 : 1 ≤ A' := le_max_right _ _
  obtain ⟨cA, hcA, α, hα, hContrA⟩ := hContr A' (by linarith)
  obtain ⟨L₁, -, hContrL⟩ := hContrA δ hδ hδc'
  obtain ⟨L₂, -, hRedL⟩ := hRed δ hδ hδ₂'
  obtain ⟨L₄, -, hMomL⟩ := hMom δ hδ hδ₄'
  have hev := (contrAux_eventually_N (cA := cA) (by linarith) hβ).and
    ((eventually_polylog_mul_rpow_le (cA := cA) (K := (d : ℝ) * (R + 1) ^ 2) (by linarith)
      hs0.le (by positivity) hCerr0 hν₀).and
      (eventually_ge_atTop (max (max L₁ L₂) (max L₄ 1))))
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max L₀ 1, le_max_right _ _, fun L hL _ Ω _ P fIni hG ↦ ?_⟩
  obtain ⟨⟨hN1, hNlog⟩, hpoly, hLmax⟩ := hL₀ L ((le_max_left _ _).trans hL)
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have hL₁' : L₁ ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hLmax
  have hL₂' : L₂ ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hLmax
  have hL₄' : L₄ ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hLmax
  set N : ℕ := ⌊cA * Real.log L⌋₊ with hN
  have hN2 : (2 * N : ℝ) ≤ |Real.log (L ^ (-1 / β))| ^ 3 := by
    refine le_trans ?_ hNlog
    have h : 2 * N ≤ 2 * N * (4 * N + 1) := Nat.le_mul_of_pos_right _ (by omega)
    exact_mod_cast h
  have hLpos : 0 < L := by linarith
  have hεpos : 0 < L ^ (-1 / β) := Real.rpow_pos_of_pos hLpos _
  have hinv : (L ^ (-1 / β))⁻¹ = L ^ (1 / β) := rpow_neg_div_inv hLpos
  -- Proposition 3.26 at `(A', δ, L)` and the measurable solution
  obtain ⟨E, hE, hPE, hEω⟩ := hContrL L hL₁' P fIni hG
  obtain ⟨f, G, hfsol, hfG, hGN, hGmeas⟩ :=
    lb_measurable_solution_weighted hs (L ^ (-1 / β)) Q hR M hG hE (N := N) (α := α)
      (T := δ * (L ^ (-1 / β))⁻¹) (fun ω hω ↦ hEω ω hω)
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isGaussianInitialData hG
  have hPE' : ENNReal.ofReal (1 - L ^ (-A)) ≤ P E :=
    (ENNReal.ofReal_le_ofReal (by linarith [lbAux_rpow_le hL1 (le_max_left A 1)])).trans hPE
  have hPEc : P Eᶜ ≤ ENNReal.ofReal (L ^ (-A')) := by
    rw [prob_compl_eq_one_sub hE]
    calc 1 - P E ≤ 1 - ENNReal.ofReal (1 - L ^ (-A')) := tsub_le_tsub_left hPE 1
      _ ≤ ENNReal.ofReal (L ^ (-A')) := by
        rw [tsub_le_iff_right, add_comm]
        calc (1 : ℝ≥0∞) = ENNReal.ofReal ((1 - L ^ (-A')) + L ^ (-A')) := by simp
          _ ≤ ENNReal.ofReal (1 - L ^ (-A')) + ENNReal.ofReal (L ^ (-A')) :=
            ENNReal.ofReal_add_le
  have hherm := hermitian_of_isGaussianInitialData hG
  have hw0 : ∀ n : Fin d → ℤ, 0 ≤ (1 + sqNorm (freq L n)) ^ (s / 2) := fun n ↦
    Real.rpow_nonneg (one_add_sqNorm_pos _).le _
  have hw1 : ∀ n : Fin d → ℤ, 1 ≤ (1 + sqNorm (freq L n)) ^ (s / 2) := fun n ↦
    Real.one_le_rpow (by linarith [sqNorm_nonneg (freq L n)]) (by linarith)
  have hτ : ∀ t ∈ Icc (0 : ℝ) δ, (L ^ (-1 / β))⁻¹ * t ∈ Icc 0 (δ * (L ^ (-1 / β))⁻¹) := by
    intro t ht
    refine ⟨mul_nonneg (by positivity) ht.1, ?_⟩
    rw [mul_comm δ]
    exact mul_le_mul_of_nonneg_left ht.2 (by positivity)
  have hind : ∀ η η' : Fin 2, ∀ t ∈ Icc (0 : ℝ) δ, ∀ n : Fin d → ℤ,
      E.indicator (fun ω ↦ fourierHat (f ω η (L ^ (1 / β) * t)) n *
          conj (fourierHat (f ω η' (L ^ (1 / β) * t)) n)) =
        E.indicator (fun ω ↦ G ω η ((L ^ (-1 / β))⁻¹ * t) n *
          conj (G ω η' ((L ^ (-1 / β))⁻¹ * t) n)) := by
    intro η η' t ht n
    refine Set.indicator_congr fun ω hω ↦ ?_
    rw [← hinv]
    exact hfG ω hω η η' _ (hτ t ht) n
  -- the event, remainder and nonresonant errors: integrability and the error against
  -- `∑_{m ≤ N} ρ_{L,m}`
  have key : ∀ η η' : Fin 2, ∀ t ∈ Icc (0 : ℝ) δ, ∀ n : Fin d → ℤ,
      Integrable (E.indicator fun ω ↦ G ω η ((L ^ (-1 / β))⁻¹ * t) n *
        conj (G ω η' ((L ^ (-1 / β))⁻¹ * t) n)) P ∧
      ‖(∫ ω, E.indicator (fun ω ↦ G ω η ((L ^ (-1 / β))⁻¹ * t) n *
          conj (G ω η' ((L ^ (-1 / β))⁻¹ * t) n)) ω ∂P) -
        ∑ m ∈ Finset.range (N + 1), resonantCoeff d (L ^ (-1 / β)) L Q M m 1 η η' t n‖ ≤
        (2 * C₄ * L ^ (-α) + (L ^ (-α)) ^ 2 + C₄ ^ 2 * √(L ^ (-A'))) +
          (∑ m ∈ Finset.Icc 1 N,
              Λ₂ * (Λ₂ * δ) ^ m * (L ^ (-1 / β)) ^ summedCoupleExponent d β +
            ∑ m ∈ Finset.Icc (N + 1) (2 * N), Λ₂ * (Λ₂ * δ) ^ m) := by
    intro η η' t ht n
    obtain ⟨hX, hXB⟩ := hMomL L hL₄' N hN2 P fIni hG η t ht n
    obtain ⟨hY, hYB⟩ := hMomL L hL₄' N hN2 P fIni hG η' t ht n
    have hGr : ∀ η₀ : Fin 2, ∀ ω ∈ E, ‖G ω η₀ ((L ^ (-1 / β))⁻¹ * t) n -
        dysonTrunc (L ^ (-1 / β)) Q (fIni ω) N η₀ ((L ^ (-1 / β))⁻¹ * t) n‖ ≤ L ^ (-α) :=
      fun η₀ ω hω ↦
        (le_mul_of_one_le_left (norm_nonneg _) (hw1 n)).trans (hGN ω hω η₀ _ (hτ t ht) n)
    obtain ⟨hint, h1⟩ := lb_cov_error hE hC₄.le (Real.rpow_nonneg hLpos.le _)
      (Real.rpow_nonneg hLpos.le _) hX hY hXB hYB
      (hGmeas η _ n) (hGmeas η' _ n) (hGr η) (hGr η') hPEc
    have h2 := hRedL L hL₂' N hN1 hN2 P fIni hG η η' t ht n
    exact ⟨hint, (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h2)⟩
  -- the unweighted rate
  have hrateL : lbErr C₄ α A' Λ₂ δ (summedCoupleExponent d β) β C₃ L N ≤ Cerr * L ^ (-ν₀) :=
    lbErr_le_rpow hA'1 hcA hα hΛ₂.le hδ.le hΛδ hC₄.le hC₃.le hL1
  have hW0 : 0 ≤ (1 + d * (R + 1) ^ 2 * (4 * (N : ℝ) + 1) ^ 2) ^ s :=
    Real.rpow_nonneg (by positivity) _
  have hWU : (1 + d * (R + 1) ^ 2 * (4 * (N : ℝ) + 1) ^ 2) ^ s *
      lbErr C₄ α A' Λ₂ δ (summedCoupleExponent d β) β C₃ L N ≤
        1 * L ^ (-mainRateExponent d β) := by
    rw [one_mul, hrate]
    exact (mul_le_mul_of_nonneg_left hrateL hW0).trans hpoly
  have hbr : (L ^ (-α)) ^ 2 ≤ 1 * L ^ (-mainRateExponent d β) := by
    have hLα0 : 0 ≤ L ^ (-α) := Real.rpow_nonneg hLpos.le _
    have hLα1 : L ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
    rw [one_mul, hrate]
    calc (L ^ (-α)) ^ 2 ≤ L ^ (-α) := by nlinarith
      _ ≤ L ^ (-(ν₀ / 2)) := lbAux_rpow_le hL1 (by linarith)
  -- the weighted error at one mode, for each colour pair and target
  have final : ∀ η η' : Fin 2, ∀ t ∈ Icc (0 : ℝ) δ, ∀ n : Fin d → ℤ, ∀ target : ℂ,
      ‖∑ m ∈ Finset.range (N + 1), resonantCoeff d (L ^ (-1 / β)) L Q M m 1 η η' t n -
          target‖ ≤ C₃ * ((1 / 2) ^ N + 1 / L) →
      (R ^ 2 < sqNorm (freq L n) → target = 0) →
      (1 + sqNorm (freq L n)) ^ s *
        ‖(∫ ω, E.indicator (fun ω ↦ fourierHat (f ω η (L ^ (1 / β) * t)) n *
          conj (fourierHat (f ω η' (L ^ (1 / β) * t)) n)) ω ∂P) - target‖ ≤
        1 * L ^ (-mainRateExponent d β) := by
    intro η η' t ht n target h3 hsupp
    have hU : ‖(∫ ω, E.indicator (fun ω ↦ G ω η ((L ^ (-1 / β))⁻¹ * t) n *
          conj (G ω η' ((L ^ (-1 / β))⁻¹ * t) n)) ω ∂P) - target‖ ≤
        lbErr C₄ α A' Λ₂ δ (summedCoupleExponent d β) β C₃ L N :=
      ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        (add_le_add (key η η' t ht n).2 h3)).trans_eq rfl
    rw [hind η η' t ht n, ← one_add_sqNorm_rpow_half_sq]
    refine weighted_mode_error_le (X := fun ω ↦ G ω η ((L ^ (-1 / β))⁻¹ * t) n)
      (Y := fun ω ↦ G ω η' ((L ^ (-1 / β))⁻¹ * t) n) (n ∈ boxF ⌈R * L⌉ N) (hw0 n) hU
      (fun hn ↦ ?_) (fun hn ↦ ?_) hWU (Real.rpow_nonneg hLpos.le _) hbr
    · rw [one_add_sqNorm_rpow_half_sq]
      exact weight_le_of_mem_boxF hL1 hs0.le hn
    · have hb : ∀ η₀ : Fin 2, ∀ ω ∈ E,
          (1 + sqNorm (freq L n)) ^ (s / 2) * ‖G ω η₀ ((L ^ (-1 / β))⁻¹ * t) n‖ ≤ L ^ (-α) := by
        intro η₀ ω hω
        have h := hGN ω hω η₀ _ (hτ t ht) n
        rwa [dysonTrunc_eq_zero_of_not_mem_boxF _ Q _ hR.le (hEω ω hω).fst N η₀ (hτ t ht).1 hn,
          sub_zero] at h
      exact ⟨hsupp (lt_sqNorm_of_not_mem_boxF hLpos hR.le hn), hb η, hb η'⟩
  refine ⟨E, f, hE, hPE', fun ω hω ↦ ?_, fun t ht n ↦ ⟨fun η ↦ ⟨?_, ?_⟩, ?_, ?_⟩⟩
  · -- (i)
    rw [← hinv]
    exact hfsol ω hω
  · have h := (key η η t ht n).1
    rw [← hind η η t ht n] at h
    exact integrable_indicator_norm_sq h
  · rw [integral_indicator_norm_sq]
    exact final η η t ht n _ ((hCmpL L hL1 (L ^ (-1 / β)) hherm N t ht n).1 η)
      (fun hk ↦ ((hρb t ht).1 η).2.2 _ hk)
  · have h := (key 0 1 t ht n).1
    rw [← hind 0 1 t ht n] at h
    exact h
  · exact final 0 1 t ht n _ (hCmpL L hL1 (L ^ (-1 / β)) hherm N t ht n).2
      (fun hk ↦ (hρb t ht).2.2.2 _ hk)

end WaveTurbulence
