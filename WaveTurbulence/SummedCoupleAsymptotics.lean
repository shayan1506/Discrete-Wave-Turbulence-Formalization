/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.SummedCoupleBounds
public import WaveTurbulence.LogAsymptotics
public import Mathlib.Algebra.Order.Star.Real

/-!
# Small `ε`: the polylogarithmic conditions of the summed estimate

The smallness conditions in the proof of Proposition 3.16 (summed couple estimate) of the paper:
"since `n ≤ |ln ε|³` ... for sufficiently small `ε`".

Write `ℓ = |ln ε| + 1`, so that `n + 1 ≤ ℓ³` whenever `n ≤ |ln ε|³`. Each condition used for the
summed estimate follows from one inequality of the form `A ℓ^q ε^c ≤ 1`:

* `gainBase_spec`: the gain base `ε' = ε^{min(1,2β)}` satisfies `ε ≤ ε' ≤ 1` and `1/L ≤ √ε'` for
  every `β > 0`;
* `goodConst_le_of_small`: the good-node constant is at most `ε'^{1/4}`, for a gain base `ε'`
  with `ε ≤ ε'` and `1/L ≤ √ε'` (for `β ≥ 1/2` one may take `ε' = ε`);
* `tail_small`: `12 d n ((2n+1)(R+1))² ε ≤ 1`, so the tail phases are at most `ε^{-2}/2`;
* `series_small`: `(n+1) ln(1+ε^{-2}) S_n(ε') ≤ ε'^{θ/2}`;
* `tailH_small`: `(n+1)(2n+1)! n! ε^{2n} ≤ δ^n ε'^{θ/2}` (`ε ≤ ε' ≤ 1`);
* `nonres_closed_le`, `res_closed_eq`: the bounds of `SummedCoupleBounds` in closed form
  `c₀ c₁^n δ^n ε'^{θ/2}` and `c₀' c₁'^n δ^n`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open Finset

/-- `ln(1 + ε^{-2}) ≤ 2(|ln ε| + 1)` for `0 < ε ≤ 1`. -/
theorem log_one_add_inv_sq_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Real.log (1 + ε⁻¹ ^ 2) ≤ 2 * (|Real.log ε| + 1) := by
  have hinv : 1 ≤ ε⁻¹ := one_le_inv_iff₀.mpr ⟨hε, hε1⟩
  have hsq : 1 ≤ ε⁻¹ ^ 2 := one_le_pow₀ hinv
  have h1 : 1 + ε⁻¹ ^ 2 ≤ 2 * ε⁻¹ ^ 2 := by linarith
  have h2 : Real.log (1 + ε⁻¹ ^ 2) ≤ Real.log (2 * ε⁻¹ ^ 2) :=
    Real.log_le_log (by positivity) h1
  have h3 : Real.log (2 * ε⁻¹ ^ 2) = Real.log 2 - 2 * Real.log ε := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_inv]
    push_cast
    ring
  have hlog : Real.log ε ≤ 0 := Real.log_nonpos hε.le hε1
  have habs : |Real.log ε| = -Real.log ε := abs_of_nonpos hlog
  have h2' : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  rw [habs]
  linarith

/-- Combining two smallness conditions. -/
theorem exists_eps_and {p q : ℝ → Prop}
    (hp : ∃ ε₀ > 0, ε₀ ≤ 1 ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → p ε)
    (hq : ∃ ε₀ > 0, ε₀ ≤ 1 ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → q ε) :
    ∃ ε₀ > 0, ε₀ ≤ 1 ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → p ε ∧ q ε := by
  obtain ⟨a, ha, ha1, hpa⟩ := hp
  obtain ⟨b, hb, hb1, hqb⟩ := hq
  exact ⟨min a b, lt_min ha hb, (min_le_left _ _).trans ha1, fun ε hε hεab ↦
    ⟨hpa ε hε (hεab.trans (min_le_left _ _)), hqb ε hε (hεab.trans (min_le_right _ _))⟩⟩

theorem two_mul_add_one_le {n : ℕ} {ℓ : ℝ} (hℓ : (n : ℝ) + 1 ≤ ℓ ^ 3) :
    2 * (n : ℝ) + 1 ≤ 2 * ℓ ^ 3 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-! ### The gain base -/

/-- **The gain base.** For `L ≥ 1` and `β > 0`, put `ε = L^{-1/β}` and
`κ = min(1, 2β)`. The gain base `ε' = ε^κ` satisfies `0 < ε'`, `ε ≤ ε' ≤ 1` and `1/L ≤ √ε'`
(`1/L = ε^β ≤ ε^{κ/2}`). These are the only properties of the gain base used by the piece
estimates; for `β ≥ 1/2`, `κ = 1` and `ε' = ε`. -/
theorem gainBase_spec {L β : ℝ} (hL : 1 ≤ L) (hβ : 0 < β) :
    0 < (L ^ (-1 / β)) ^ min 1 (2 * β) ∧ L ^ (-1 / β) ≤ (L ^ (-1 / β)) ^ min 1 (2 * β) ∧
      (L ^ (-1 / β)) ^ min 1 (2 * β) ≤ 1 ∧
      1 / L ≤ Real.sqrt ((L ^ (-1 / β)) ^ min 1 (2 * β)) := by
  have hL0 : 0 < L := by linarith
  have hε : 0 < L ^ (-1 / β) := Real.rpow_pos_of_pos hL0 _
  have hε1 : L ^ (-1 / β) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hL (div_nonpos_of_nonpos_of_nonneg (by norm_num) hβ.le)
  have hκ0 : 0 < min 1 (2 * β) := lt_min one_pos (by linarith)
  have hκ1 : min 1 (2 * β) ≤ 1 := min_le_left _ _
  have hκβ : min 1 (2 * β) ≤ 2 * β := min_le_right _ _
  refine ⟨Real.rpow_pos_of_pos hε _, ?_, Real.rpow_le_one hε.le hε1 hκ0.le, ?_⟩
  · calc L ^ (-1 / β) = (L ^ (-1 / β)) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (L ^ (-1 / β)) ^ min 1 (2 * β) := Real.rpow_le_rpow_of_exponent_ge hε hε1 hκ1
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL0.le, ← Real.rpow_mul hL0.le, one_div,
      ← Real.rpow_neg_one]
    refine Real.rpow_le_rpow_of_exponent_le hL ?_
    have h2β : 0 < 2 * β := by linarith
    have hq : min 1 (2 * β) / (2 * β) ≤ 1 := (div_le_one h2β).mpr hκβ
    have heq : -1 / β * min 1 (2 * β) * (1 / 2) = -(min 1 (2 * β) / (2 * β)) := by
      field_simp
    rw [heq]
    linarith

/-- **The good-node constant for small `ε`**, with the gain base `ε'` (`ε ≤ ε'`, `1/L ≤ √ε'`):
the good-node constant is at most `ε'^{1/4}`. -/
theorem goodConst_le_of_small {L ε ε' δ R BQ : ℝ} {n P q d : ℕ} (hL : 1 ≤ L) (hε : 0 < ε)
    (hεε' : ε ≤ ε') (hLε' : 1 / L ≤ Real.sqrt ε') (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hn : 1 ≤ n)
    (hR : 0 ≤ R) (hBQ : 0 ≤ BQ) (hq : q ≤ 5 * d) {ℓ : ℝ} (hℓ1 : 1 ≤ ℓ)
    (hℓ : (n : ℝ) + 1 ≤ ℓ ^ 3)
    (hsmall : BQ ^ P * 2 ^ (P + 1) * (10 * (R + 1)) ^ (5 * d) * 7 / δ * ℓ ^ (15 * d + 3) *
      ε' ^ (1 / 4 : ℝ) ≤ 1) :
    Couple.goodConst L ε ((n : ℝ) / δ) P BQ ((2 * (n : ℤ) + 1) * ⌈R * L⌉) q ≤
      ε' ^ (1 / 4 : ℝ) := by
  have hL0 : 0 < L := by linarith
  have hε' : 0 < ε' := hε.trans_le hεε'
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hν1 : 1 ≤ (n : ℝ) / δ := (one_le_div hδ).mpr (hδ1.trans hn1)
  set Y : ℝ := 5 * (2 * n + 1) * (R + 1) with hYdef
  have hY1 : 1 ≤ Y := by nlinarith
  have hceil0 : (0 : ℝ) ≤ ⌈R * L⌉ := by exact_mod_cast Int.ceil_nonneg (by positivity)
  have hceil : (⌈R * L⌉ : ℝ) ≤ R * L + 1 := (Int.ceil_lt_add_one _).le
  have hratio0 : 0 ≤ (((4 * ((2 * (n : ℤ) + 1) * ⌈R * L⌉) + 1 : ℤ)) : ℝ) / L := by
    push_cast
    positivity
  have hratio : (((4 * ((2 * (n : ℤ) + 1) * ⌈R * L⌉) + 1 : ℤ)) : ℝ) / L ≤ Y := by
    rw [div_le_iff₀ hL0]
    push_cast
    have h1 : 4 * (2 * (n : ℝ) + 1) * ⌈R * L⌉ ≤ 4 * (2 * (n : ℝ) + 1) * (R * L + 1) := by
      gcongr
    have h2 : 0 ≤ (2 * (n : ℝ) + 1) * (R * L) := by positivity
    have h3 : (2 * (n : ℝ) + 1) * 1 ≤ (2 * (n : ℝ) + 1) * L := by gcongr
    rw [hYdef]
    nlinarith
  have hpow : ((((4 * ((2 * (n : ℤ) + 1) * ⌈R * L⌉) + 1 : ℤ)) : ℝ) / L) ^ (q - 1) ≤
      Y ^ (5 * d) :=
    (pow_le_pow_left₀ hratio0 hratio _).trans (pow_le_pow_right₀ hY1 (by omega))
  have hsqrt0 : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
  have hsqrt0' : 0 ≤ Real.sqrt ε' := Real.sqrt_nonneg ε'
  have hsqε : Real.sqrt ε ≤ Real.sqrt ε' := Real.sqrt_le_sqrt hεε'
  have hsec : 4 * Real.sqrt ((n : ℝ) / δ * ε) + (n : ℝ) / δ * Real.sqrt ε + 2 / L ≤
      7 * ((n : ℝ) / δ) * Real.sqrt ε' := by
    have hs1 : Real.sqrt ((n : ℝ) / δ) ≤ (n : ℝ) / δ :=
      (Real.sqrt_le_left (by linarith)).mpr (by nlinarith)
    have hs2 : Real.sqrt ((n : ℝ) / δ * ε) ≤ (n : ℝ) / δ * Real.sqrt ε' := by
      rw [Real.sqrt_mul (by linarith)]
      exact mul_le_mul hs1 hsqε hsqrt0 (by linarith)
    have hs2' : (n : ℝ) / δ * Real.sqrt ε ≤ (n : ℝ) / δ * Real.sqrt ε' :=
      mul_le_mul_of_nonneg_left hsqε (by linarith)
    have hs3 : 2 / L ≤ 2 * ((n : ℝ) / δ) * Real.sqrt ε' := by
      have : 2 / L = 2 * (1 / L) := by ring
      rw [this]
      nlinarith
    linarith
  have hY : Y ≤ 10 * (R + 1) * ℓ ^ 3 := by
    rw [hYdef]
    have := two_mul_add_one_le hℓ
    nlinarith
  have hYp : Y ^ (5 * d) ≤ (10 * (R + 1)) ^ (5 * d) * ℓ ^ (15 * d) := by
    calc Y ^ (5 * d) ≤ (10 * (R + 1) * ℓ ^ 3) ^ (5 * d) := pow_le_pow_left₀ (by linarith) hY _
      _ = (10 * (R + 1)) ^ (5 * d) * ℓ ^ (15 * d) := by
          rw [mul_pow, ← pow_mul]
          ring
  have hνℓ : (n : ℝ) / δ ≤ ℓ ^ 3 / δ := by
    gcongr
    linarith
  have hsqrt : Real.sqrt ε' = ε' ^ (1 / 4 : ℝ) * ε' ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hε']
    norm_num
  have hε4 : 0 ≤ ε' ^ (1 / 4 : ℝ) := by positivity
  unfold Couple.goodConst
  calc BQ ^ P * 2 ^ (P + 1) *
        ((((4 * ((2 * (n : ℤ) + 1) * ⌈R * L⌉) + 1 : ℤ)) : ℝ) / L) ^ (q - 1) *
        (4 * Real.sqrt ((n : ℝ) / δ * ε) + (n : ℝ) / δ * Real.sqrt ε + 2 / L)
      ≤ BQ ^ P * 2 ^ (P + 1) * Y ^ (5 * d) * (7 * ((n : ℝ) / δ) * Real.sqrt ε') :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity)) hsec (by positivity)
          (by positivity)
    _ ≤ BQ ^ P * 2 ^ (P + 1) * ((10 * (R + 1)) ^ (5 * d) * ℓ ^ (15 * d)) *
          (7 * (ℓ ^ 3 / δ) * Real.sqrt ε') := by gcongr
    _ = (BQ ^ P * 2 ^ (P + 1) * (10 * (R + 1)) ^ (5 * d) * 7 / δ * ℓ ^ (15 * d + 3) *
          ε' ^ (1 / 4 : ℝ)) * ε' ^ (1 / 4 : ℝ) := by
        rw [hsqrt]
        ring
    _ ≤ 1 * ε' ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right hsmall hε4
    _ = ε' ^ (1 / 4 : ℝ) := one_mul _

/-- **The tail phases for small `ε`.** -/
theorem tail_small {ε R ℓ : ℝ} {n d : ℕ} (hR : 0 ≤ R) (hε : 0 < ε) (hℓ1 : 1 ≤ ℓ)
    (hℓ : (n : ℝ) + 1 ≤ ℓ ^ 3) (hsmall : 48 * d * (R + 1) ^ 2 * ℓ ^ 9 * ε ≤ 1) :
    12 * d * n * ((2 * n + 1) * (R + 1)) ^ 2 * ε ≤ 1 := by
  have hn : (n : ℝ) ≤ ℓ ^ 3 := by linarith
  have h2 := two_mul_add_one_le hℓ
  calc 12 * (d : ℝ) * n * ((2 * n + 1) * (R + 1)) ^ 2 * ε
      ≤ 12 * d * ℓ ^ 3 * ((2 * ℓ ^ 3) * (R + 1)) ^ 2 * ε := by gcongr
    _ = 48 * d * (R + 1) ^ 2 * ℓ ^ 9 * ε := by ring
    _ ≤ 1 := hsmall

/-- **The complexity series for small `ε`.** -/
theorem series_small {ε ε' θ ℓ : ℝ} {n : ℕ} (hε' : 0 < ε') (hε'1 : ε' ≤ 1) (hθ : 0 < θ)
    (hℓ1 : 1 ≤ ℓ) (hℓ : (n : ℝ) + 1 ≤ ℓ ^ 3) (hlog : Real.log (1 + ε⁻¹ ^ 2) ≤ 2 * ℓ)
    (hsmall : 512 * ℓ ^ 19 * ε' ^ (θ / 2) ≤ 1) :
    (n + 1) * Real.log (1 + ε⁻¹ ^ 2) * Couple.complexitySeries n θ ε' ≤ ε' ^ (θ / 2) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hlog0 : 0 ≤ Real.log (1 + ε⁻¹ ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg ε⁻¹])
  have hεθ : ε' ^ θ = ε' ^ (θ / 2) * ε' ^ (θ / 2) := by
    rw [← Real.rpow_add hε']
    ring_nf
  have hεθ2 : ε' ^ θ ≤ ε' ^ (θ / 2) :=
    Real.rpow_le_rpow_of_exponent_ge hε' hε'1 (by linarith)
  have hεθ0 : 0 ≤ ε' ^ (θ / 2) := by positivity
  have h4n : 4 * (n : ℝ) + 1 ≤ 4 * ℓ ^ 3 := by linarith
  have h2n : (2 * (n : ℝ) + 2) ^ 2 ≤ 4 * ℓ ^ 6 := by
    have : 2 * (n : ℝ) + 2 ≤ 2 * ℓ ^ 3 := by linarith
    calc (2 * (n : ℝ) + 2) ^ 2 ≤ (2 * ℓ ^ 3) ^ 2 := pow_le_pow_left₀ (by linarith) this 2
      _ = 4 * ℓ ^ 6 := by ring
  set y : ℝ := (2 * (n : ℝ) + 2) ^ 2 * (4 * n + 1) * ε' ^ θ with hydef
  have hy0 : 0 ≤ y := by positivity
  have hℓ9 : ℓ ^ 9 ≤ ℓ ^ 19 := pow_le_pow_right₀ hℓ1 (by norm_num)
  have hy1 : y ≤ 1 := by
    calc y ≤ 4 * ℓ ^ 6 * (4 * ℓ ^ 3) * ε' ^ (θ / 2) := by
          rw [hydef]
          gcongr
      _ = 16 * ℓ ^ 9 * ε' ^ (θ / 2) := by ring
      _ ≤ 512 * ℓ ^ 19 * ε' ^ (θ / 2) := by
          gcongr
          norm_num
      _ ≤ 1 := hsmall
  have hterm : ∀ h ∈ Icc 1 (4 * n),
      ((2 * n + 2 : ℕ) : ℝ) ^ (2 * h) * (h + 1).factorial * ε' ^ (θ * h) ≤ (4 * n + 1) * y := by
    intro h hh
    obtain ⟨hh1, hh2⟩ := mem_Icc.mp hh
    have hf : ((h + 1).factorial : ℝ) ≤ (4 * (n : ℝ) + 1) ^ (h + 1) := by
      have h1 : (h + 1).factorial ≤ (4 * n + 1) ^ (h + 1) :=
        (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)
      exact_mod_cast h1
    have hrp : ε' ^ (θ * h) = (ε' ^ θ) ^ h := by
      rw [Real.rpow_mul hε'.le, Real.rpow_natCast]
    have hyh : y ^ h ≤ y := pow_le_of_le_one hy0 hy1 (by omega)
    calc ((2 * n + 2 : ℕ) : ℝ) ^ (2 * h) * (h + 1).factorial * ε' ^ (θ * h)
        ≤ (2 * (n : ℝ) + 2) ^ (2 * h) * (4 * (n : ℝ) + 1) ^ (h + 1) * (ε' ^ θ) ^ h := by
          rw [hrp]
          push_cast
          gcongr
      _ = (4 * n + 1) * y ^ h := by
          rw [hydef, mul_pow, mul_pow, ← pow_mul]
          ring
      _ ≤ (4 * n + 1) * y := by gcongr
  have hS : Couple.complexitySeries n θ ε' ≤ 4 * n * ((4 * n + 1) * y) := by
    calc Couple.complexitySeries n θ ε' ≤ ∑ _h ∈ Icc 1 (4 * n), (4 * (n : ℝ) + 1) * y :=
          sum_le_sum hterm
      _ = 4 * n * ((4 * n + 1) * y) := by
          rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
          push_cast
          ring
  have hS0 := Couple.complexitySeries_nonneg n θ hε'.le
  calc (n + 1) * Real.log (1 + ε⁻¹ ^ 2) * Couple.complexitySeries n θ ε'
      ≤ ℓ ^ 3 * (2 * ℓ) * (4 * n * ((4 * n + 1) * y)) := by gcongr
    _ = ℓ ^ 3 * (2 * ℓ) * (4 * n) * (4 * n + 1) * (2 * (n : ℝ) + 2) ^ 2 * (4 * n + 1) *
          ε' ^ θ := by
        rw [hydef]
        ring
    _ ≤ ℓ ^ 3 * (2 * ℓ) * (4 * ℓ ^ 3) * (4 * ℓ ^ 3) * (4 * ℓ ^ 6) * (4 * ℓ ^ 3) * ε' ^ θ := by
        gcongr
        linarith
    _ = (512 * ℓ ^ 19 * ε' ^ (θ / 2)) * ε' ^ (θ / 2) := by
        rw [hεθ]
        ring
    _ ≤ 1 * ε' ^ (θ / 2) := mul_le_mul_of_nonneg_right hsmall hεθ0
    _ = ε' ^ (θ / 2) := one_mul _

/-- **The tail term for small `ε`.** -/
theorem tailH_small {ε ε' θ δ ℓ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hε : 0 < ε) (hεε' : ε ≤ ε')
    (hε'1 : ε' ≤ 1) (hθ2 : θ / 2 ≤ 1) (hδ : 0 < δ) (hℓ1 : 1 ≤ ℓ) (hℓ : (n : ℝ) + 1 ≤ ℓ ^ 3)
    (hsmall : 32 / δ * ℓ ^ 15 * ε ≤ 1) :
    (n + 1) * (2 * n + 1).factorial * n.factorial * (ε⁻¹ ^ 2) ^ (-(n : ℝ)) ≤
      δ ^ n * ε' ^ (θ / 2) := by
  have hε1 : ε ≤ 1 := hεε'.trans hε'1
  have hε' : 0 < ε' := hε.trans_le hεε'
  have hrp : (ε⁻¹ ^ 2) ^ (-(n : ℝ)) = (ε ^ 2) ^ n := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow, inv_pow, inv_inv]
  have hN : (n + 1) * (2 * n + 1).factorial * n.factorial ≤ (2 * n + 1) ^ (5 * n) := by
    calc (n + 1) * (2 * n + 1).factorial * n.factorial
        ≤ (2 * n + 1) * (2 * n + 1) ^ (2 * n + 1) * (2 * n + 1) ^ n :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.factorial_le_pow _))
            ((Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left (by omega) n))
      _ = (2 * n + 1) ^ (3 * n + 2) := by ring
      _ ≤ (2 * n + 1) ^ (5 * n) := Nat.pow_le_pow_right (by omega) (by omega)
  have hN' : ((n : ℝ) + 1) * (2 * n + 1).factorial * n.factorial ≤
      (2 * (n : ℝ) + 1) ^ (5 * n) := by exact_mod_cast hN
  have h2 := two_mul_add_one_le hℓ
  have hb : (2 * (n : ℝ) + 1) ^ 5 * ε ≤ δ := by
    have h1 : (2 * (n : ℝ) + 1) ^ 5 ≤ 32 * ℓ ^ 15 := by
      calc (2 * (n : ℝ) + 1) ^ 5 ≤ (2 * ℓ ^ 3) ^ 5 := pow_le_pow_left₀ (by positivity) h2 5
        _ = 32 * ℓ ^ 15 := by ring
    have h3 : 32 * ℓ ^ 15 * ε ≤ δ := by
      have := mul_le_mul_of_nonneg_left hsmall hδ.le
      rw [show δ * (32 / δ * ℓ ^ 15 * ε) = 32 * ℓ ^ 15 * ε by field_simp] at this
      linarith
    calc (2 * (n : ℝ) + 1) ^ 5 * ε ≤ 32 * ℓ ^ 15 * ε := by gcongr
      _ ≤ δ := h3
  have hεn : ε ^ n ≤ ε' ^ (θ / 2) := by
    calc ε ^ n ≤ ε := pow_le_of_le_one hε.le hε1 (by omega)
      _ ≤ ε' := hεε'
      _ = ε' ^ (1 : ℝ) := (Real.rpow_one ε').symm
      _ ≤ ε' ^ (θ / 2) := Real.rpow_le_rpow_of_exponent_ge hε' hε'1 hθ2
  rw [hrp]
  calc ((n : ℝ) + 1) * (2 * n + 1).factorial * n.factorial * (ε ^ 2) ^ n
      ≤ (2 * (n : ℝ) + 1) ^ (5 * n) * (ε ^ 2) ^ n := by gcongr
    _ = ((2 * (n : ℝ) + 1) ^ 5 * ε) ^ n * ε ^ n := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
        ring
    _ ≤ δ ^ n * ε' ^ (θ / 2) := by gcongr

/-- **The nonresonant total in closed form.** -/
theorem nonres_closed_le {d n : ℕ} (hn : 1 ≤ n) {δ ε ε' θ BM BQ R Kc : ℝ} (hδ : 0 < δ)
    (hε' : 0 < ε') (hBM : 0 ≤ BM) (hBQ : 0 ≤ BQ) (hR : 0 ≤ R) (hKc : 0 ≤ Kc)
    (hS : (n + 1) * Real.log (1 + ε⁻¹ ^ 2) * Couple.complexitySeries n θ ε' ≤ ε' ^ (θ / 2))
    (hH : (n + 1) * (2 * n + 1).factorial * n.factorial * (ε⁻¹ ^ 2) ^ (-(n : ℝ)) ≤
      δ ^ n * ε' ^ (θ / 2)) :
    (n + 1) * (16 * ((40 * Real.exp 1) ^ (n + 2) *
        (Couple.cutA n δ ε BM Kc * n.factorial * (200000 : ℝ) ^ n *
            Couple.complexitySeries n θ ε' +
          (2 * n + 1).factorial * n.factorial * Couple.cutH n d ε BM BQ R))) ≤
      (16 * (40 * Real.exp 1) ^ 2 * BM * 6 / (2 * Real.pi)) *
        (40 * Real.exp 1 * Real.exp 1 * BM ^ 2 *
          (200000 * Kc + (2 * R + 3) ^ (2 * d) * (2 * BQ))) ^ n * δ ^ n * ε' ^ (θ / 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog0 : 0 ≤ Real.log (1 + ε⁻¹ ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg ε⁻¹])
  have hS0 := Couple.complexitySeries_nonneg n θ hε'.le
  have hf := factorial_mul_inv_pow_le hn hδ
  have hεθ0 : 0 ≤ ε' ^ (θ / 2) := by positivity
  have hb0 : 0 ≤ (2 * R + 3) ^ (2 * d) * (2 * BQ) := by positivity
  have ha0 : 0 ≤ 200000 * Kc := by positivity
  have ha : (200000 : ℝ) ^ n * Kc ^ n ≤
      (200000 * Kc + (2 * R + 3) ^ (2 * d) * (2 * BQ)) ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ ha0 (by linarith) n
  have hb : ((2 * R + 3) ^ (2 * d)) ^ n * (2 * BQ) ^ n ≤
      (200000 * Kc + (2 * R + 3) ^ (2 * d) * (2 * BQ)) ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hb0 (by linarith) n
  have hG0 : 0 ≤ 16 * (40 * Real.exp 1) ^ (n + 2) * Real.exp n / (2 * Real.pi) *
      BM ^ (2 * n + 1) := by positivity
  have hHn : ((n : ℝ) + 1) * (2 * n + 1).factorial * n.factorial * (ε⁻¹ ^ 2) ^ (-(n : ℝ)) *
      (n : ℝ)⁻¹ ≤ δ ^ n * ε' ^ (θ / 2) := by
    have hinv : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
    calc ((n : ℝ) + 1) * (2 * n + 1).factorial * n.factorial * (ε⁻¹ ^ 2) ^ (-(n : ℝ)) *
          (n : ℝ)⁻¹ ≤ δ ^ n * ε' ^ (θ / 2) * 1 :=
          mul_le_mul hH hinv (by positivity) (by positivity)
      _ = δ ^ n * ε' ^ (θ / 2) := mul_one _
  calc (n + 1) * (16 * ((40 * Real.exp 1) ^ (n + 2) *
        (Couple.cutA n δ ε BM Kc * n.factorial * (200000 : ℝ) ^ n *
            Couple.complexitySeries n θ ε' +
          (2 * n + 1).factorial * n.factorial * Couple.cutH n d ε BM BQ R)))
      = (16 * (40 * Real.exp 1) ^ (n + 2) * Real.exp n / (2 * Real.pi) * BM ^ (2 * n + 1)) * 4 *
            ((200000 : ℝ) ^ n * Kc ^ n) * ((n.factorial * (((n : ℝ) / δ) ^ n)⁻¹) *
            ((n + 1) * Real.log (1 + ε⁻¹ ^ 2) * Couple.complexitySeries n θ ε')) +
          (16 * (40 * Real.exp 1) ^ (n + 2) * Real.exp n / (2 * Real.pi) * BM ^ (2 * n + 1)) *
            2 * (((2 * R + 3) ^ (2 * d)) ^ n * (2 * BQ) ^ n) *
            (((n : ℝ) + 1) * (2 * n + 1).factorial * n.factorial *
              (ε⁻¹ ^ 2) ^ (-(n : ℝ)) * (n : ℝ)⁻¹) := by
        unfold Couple.cutA Couple.cutH
        ring
    _ ≤ (16 * (40 * Real.exp 1) ^ (n + 2) * Real.exp n / (2 * Real.pi) * BM ^ (2 * n + 1)) * 4 *
            ((200000 : ℝ) ^ n * Kc ^ n) * (δ ^ n * ε' ^ (θ / 2)) +
          (16 * (40 * Real.exp 1) ^ (n + 2) * Real.exp n / (2 * Real.pi) * BM ^ (2 * n + 1)) *
            2 * (((2 * R + 3) ^ (2 * d)) ^ n * (2 * BQ) ^ n) * (δ ^ n * ε' ^ (θ / 2)) := by
        gcongr
    _ ≤ (16 * (40 * Real.exp 1) ^ (n + 2) * Real.exp n / (2 * Real.pi) * BM ^ (2 * n + 1)) * 4 *
            (200000 * Kc + (2 * R + 3) ^ (2 * d) * (2 * BQ)) ^ n * (δ ^ n * ε' ^ (θ / 2)) +
          (16 * (40 * Real.exp 1) ^ (n + 2) * Real.exp n / (2 * Real.pi) * BM ^ (2 * n + 1)) *
            2 * (200000 * Kc + (2 * R + 3) ^ (2 * d) * (2 * BQ)) ^ n *
              (δ ^ n * ε' ^ (θ / 2)) := by
        gcongr
    _ = _ := by
        rw [mul_pow _ (200000 * Kc + (2 * R + 3) ^ (2 * d) * (2 * BQ)) n, ← Real.exp_one_pow]
        ring

/-- **The resonant total in closed form.** -/
theorem res_closed_eq {d n : ℕ} {Λr δ BM BQ R : ℝ} :
    Λr ^ (n + 1) * (Real.exp n / (2 * Real.pi) * BM ^ (2 * n + 1) *
        ((2 * R + 3) ^ (2 * n * d) * BQ ^ n * (Real.pi * δ ^ n))) =
      (Λr * BM / 2) * (Λr * Real.exp 1 * BM ^ 2 * (2 * R + 3) ^ (2 * d) * BQ) ^ n * δ ^ n := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [← Real.exp_one_pow, show 2 * n * d = 2 * d * n by ring, pow_mul]
  field_simp
  ring

end WaveTurbulence
