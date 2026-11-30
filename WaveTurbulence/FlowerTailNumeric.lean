/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The arithmetic of the tail bound for one order

The arithmetic of the tail bound for one order of the flower kernel sums
(`flowerIndex_tail_bound`, a step of the library's proof of Proposition 3.25), with the even moment
`q = 2P`, `P = 5d + 2`: the Markov ratio
`ε^{-q} 2^{q-1} (δ^q C₁ + δ^{2q} C₂) / (Λ(Λδ)^b L^{d+(2d+A+2)/P})^q` is at most `L^{-A-2}`
once `Λ ≥ (8R+3)^d (q+1)² Λ₂` and `Λ^q ≥ 2^{q-1} B_Q^P Λ_q (Λ₂^{-P} + Λ₂^{-3P})`.
-/

@[expose] public section

noncomputable section

open Real

namespace WaveTurbulence

theorem numAux_bernoulli_bound {R : ℝ} (hR : 0 ≤ R) {b : ℕ} (hb : 1 ≤ b) :
    8 * b * R + 3 ≤ (8 * R + 3) ^ b := by
  have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 8 * R + 2 by linarith) b
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have e1 : (1 + (8 * R + 2) : ℝ) = 8 * R + 3 := by ring
  have e2 : (b : ℝ) * (8 * R + 2) = 8 * b * R + 2 * b := by ring
  rw [e1, e2] at h
  linarith

/-- **The single-index tail arithmetic.** -/
theorem numAux_index_numeric {d P' q b : ℕ} (hP' : P' = 5 * d + 2) (hq : q = 2 * P') (hb : 1 ≤ b)
    {ε δ L R Λ₂ BQ Λq A ΛF : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hL : 1 ≤ L) (hR : 0 ≤ R)
    (hΛ₂ : 0 < Λ₂) (hBQ : 0 ≤ BQ) (hΛq : 0 ≤ Λq) (hA : 0 < A)
    (hF1 : (8 * R + 3) ^ d * ((q : ℝ) + 1) ^ 2 * Λ₂ ≤ ΛF)
    (hF2 : 2 ^ (q - 1) * BQ ^ P' * Λq * ((Λ₂ ^ P')⁻¹ + (Λ₂ ^ (3 * P'))⁻¹) ≤ ΛF ^ q) :
    ε⁻¹ ^ q * (2 ^ (q - 1) *
      (δ ^ q * (((2 * ((4 * b : ℕ) * R) + 3) * L) ^ d * ((((q : ℝ) + 1) ^ (4 * b) *
          (Λ₂ * ε ^ 2 * L ^ (2 * d) * (Λ₂ * δ) ^ (2 * b - 2))) ^ P' * BQ ^ P' *
          (Λq * L ^ d))) +
        δ ^ (2 * q) * (((2 * ((4 * b : ℕ) * R) + 3) * L) ^ d * ((((q : ℝ) + 1) ^ (4 * b) *
          (if b = 1 then 0 else Λ₂ * ε ^ 2 * L ^ (2 * d) * (Λ₂ * δ) ^ (2 * b - 4))) ^ P' *
          BQ ^ P' * (Λq * L ^ d))))) ≤
      L ^ (-A - 2) * (ΛF * (ΛF * δ) ^ b * L ^ ((d : ℝ) + (2 * d + A + 2) / (5 * d + 2))) ^ q := by
  have hL0 : 0 < L := by linarith
  have hP'1 : 1 ≤ P' := by omega
  have hq1 : 1 ≤ q := by omega
  set X := Λ₂ * δ with hX
  have hX0 : 0 < X := by positivity
  set Dp : ℝ := (8 * R + 3) ^ d * ((q : ℝ) + 1) ^ 2 with hDp
  have hDp1 : 1 ≤ Dp := by
    have h1 : (1 : ℝ) ≤ (8 * R + 3) ^ d := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ ((q : ℝ) + 1) ^ 2 :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)])
    nlinarith
  have hΛF0 : 0 < ΛF := lt_of_lt_of_le (by positivity) hF1
  -- the geometric factor
  have hgeo : ((2 * ((4 * b : ℕ) * R) + 3) * L) ^ d * ((q : ℝ) + 1) ^ (4 * b * P') ≤
      Dp ^ (b * q) * L ^ d := by
    have hc : (2 * ((4 * b : ℕ) * R) + 3 : ℝ) = 8 * b * R + 3 := by push_cast; ring
    rw [hc, mul_pow]
    have h1 : (8 * b * R + 3) ^ d ≤ ((8 * R + 3) ^ d) ^ (b * q) := by
      calc (8 * b * R + 3) ^ d ≤ ((8 * R + 3) ^ b) ^ d :=
            pow_le_pow_left₀ (by positivity) (numAux_bernoulli_bound hR hb) d
        _ = ((8 * R + 3) ^ d) ^ b := by ring
        _ ≤ ((8 * R + 3) ^ d) ^ (b * q) :=
            pow_le_pow_right₀ (one_le_pow₀ (by linarith)) (Nat.le_mul_of_pos_right _ (by omega))
    have h2 : ((q : ℝ) + 1) ^ (4 * b * P') = (((q : ℝ) + 1) ^ 2) ^ (b * q) := by
      rw [← pow_mul, hq]; ring_nf
    rw [h2, hDp, mul_pow]
    have h3 : 0 ≤ ((8 * R + 3) ^ d) ^ (b * q) := by positivity
    have h4 : 0 ≤ (((q : ℝ) + 1) ^ 2) ^ (b * q) := by positivity
    have h5 : 0 ≤ L ^ d := by positivity
    calc (8 * b * R + 3) ^ d * L ^ d * (((q : ℝ) + 1) ^ 2) ^ (b * q)
        ≤ ((8 * R + 3) ^ d) ^ (b * q) * L ^ d * (((q : ℝ) + 1) ^ 2) ^ (b * q) := by gcongr
      _ = _ := by ring
  -- the two terms
  set c : ℝ := (q : ℝ) + 1 with hc
  set G : ℝ := ((2 * ((4 * b : ℕ) * R) + 3) * L) ^ d with hG
  set W : ℝ := (Λ₂ ^ P')⁻¹ + (Λ₂ ^ (3 * P'))⁻¹ with hW
  set σ1 : ℝ := Λ₂ * ε ^ 2 * L ^ (2 * d) * (Λ₂ * δ) ^ (2 * b - 2) with hσ1
  set σ2 : ℝ := if b = 1 then 0 else Λ₂ * ε ^ 2 * L ^ (2 * d) * (Λ₂ * δ) ^ (2 * b - 4) with hσ2
  have hW0 : 0 ≤ W := by positivity
  have hG0 : 0 ≤ G := by positivity
  have hT1 : ε⁻¹ ^ q * (δ ^ q * σ1 ^ P') = (Λ₂ ^ P')⁻¹ * X ^ (b * q) * L ^ (2 * d * P') := by
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have e1 : 2 * (b' + 1) - 2 = 2 * b' := by omega
    rw [hσ1, e1, hX, hq, inv_pow]
    field_simp
    ring
  have hT2 : ε⁻¹ ^ q * (δ ^ (2 * q) * σ2 ^ P') ≤
      (Λ₂ ^ (3 * P'))⁻¹ * X ^ (b * q) * L ^ (2 * d * P') := by
    rcases Nat.lt_or_ge b 2 with hb2 | hb2
    · have hb1 : b = 1 := by omega
      rw [hσ2, ite_eq_left hb1, zero_pow (by omega), mul_zero, mul_zero]
      positivity
    · obtain ⟨b'', rfl⟩ : ∃ b'', b = b'' + 2 := ⟨b - 2, by omega⟩
      have e1 : 2 * (b'' + 2) - 4 = 2 * b'' := by omega
      rw [hσ2, ite_eq_right (by omega), e1, hX, hq, inv_pow]
      apply le_of_eq
      field_simp
      ring
  have hpow1 : (c ^ (4 * b) * σ1) ^ P' = c ^ (4 * b * P') * σ1 ^ P' := by
    rw [mul_pow, ← pow_mul]
  have hpow2 : (c ^ (4 * b) * σ2) ^ P' = c ^ (4 * b * P') * σ2 ^ P' := by
    rw [mul_pow, ← pow_mul]
  have hLHS : ε⁻¹ ^ q * (2 ^ (q - 1) *
      (δ ^ q * (G * ((c ^ (4 * b) * σ1) ^ P' * BQ ^ P' * (Λq * L ^ d))) +
        δ ^ (2 * q) * (G * ((c ^ (4 * b) * σ2) ^ P' * BQ ^ P' * (Λq * L ^ d))))) =
      2 ^ (q - 1) * BQ ^ P' * Λq * L ^ d * (G * c ^ (4 * b * P')) *
        (ε⁻¹ ^ q * (δ ^ q * σ1 ^ P') + ε⁻¹ ^ q * (δ ^ (2 * q) * σ2 ^ P')) := by
    rw [hpow1, hpow2]; ring
  have hK0 : 0 ≤ 2 ^ (q - 1) * BQ ^ P' * Λq * L ^ d := by positivity
  have hRHS : L ^ (-A - 2) * (ΛF * (ΛF * δ) ^ b * L ^ ((d : ℝ) + (2 * d + A + 2) / (5 * d + 2))) ^ q
      = ΛF ^ q * (ΛF * δ) ^ (b * q) *
        L ^ (-A - 2 + ((d : ℝ) + (2 * d + A + 2) / (5 * d + 2)) * q) := by
    rw [mul_pow, mul_pow, ← pow_mul, ← Real.rpow_natCast (L ^ _), ← Real.rpow_mul hL0.le,
      Real.rpow_add hL0]
    ring
  have hexp : ((2 * d + 2 * d * P' : ℕ) : ℝ) ≤
      -A - 2 + ((d : ℝ) + (2 * d + A + 2) / (5 * d + 2)) * q := by
    rw [hq, hP']
    push_cast
    have h5 : (5 * (d : ℝ) + 2) ≠ 0 := by positivity
    field_simp
    nlinarith
  have hLpow : L ^ d * L ^ d * L ^ (2 * d * P') ≤
      L ^ (-A - 2 + ((d : ℝ) + (2 * d + A + 2) / (5 * d + 2)) * q) := by
    rw [← pow_add, ← pow_add, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hL (le_trans (le_of_eq ?_) hexp)
    push_cast; ring
  rw [hLHS, hRHS]
  calc 2 ^ (q - 1) * BQ ^ P' * Λq * L ^ d * (G * c ^ (4 * b * P')) *
        (ε⁻¹ ^ q * (δ ^ q * σ1 ^ P') + ε⁻¹ ^ q * (δ ^ (2 * q) * σ2 ^ P'))
      ≤ 2 ^ (q - 1) * BQ ^ P' * Λq * L ^ d * (Dp ^ (b * q) * L ^ d) *
          (W * X ^ (b * q) * L ^ (2 * d * P')) := by
        have hσ2 : 0 ≤ σ2 := by rw [hσ2]; split_ifs <;> positivity
        have hbr : ε⁻¹ ^ q * (δ ^ q * σ1 ^ P') + ε⁻¹ ^ q * (δ ^ (2 * q) * σ2 ^ P') ≤
            W * X ^ (b * q) * L ^ (2 * d * P') := by
          rw [hT1, hW, add_mul, add_mul]
          exact add_le_add le_rfl hT2
        have hbr0 : 0 ≤ ε⁻¹ ^ q * (δ ^ q * σ1 ^ P') + ε⁻¹ ^ q * (δ ^ (2 * q) * σ2 ^ P') := by
          rw [hT1]; positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_left hgeo hK0) hbr hbr0 (by positivity)
    _ = (2 ^ (q - 1) * BQ ^ P' * Λq * W) * (Dp * X) ^ (b * q) *
          (L ^ d * L ^ d * L ^ (2 * d * P')) := by rw [mul_pow Dp X]; ring
    _ ≤ ΛF ^ q * (ΛF * δ) ^ (b * q) *
          L ^ (-A - 2 + ((d : ℝ) + (2 * d + A + 2) / (5 * d + 2)) * q) := by
        have hDX : Dp * X ≤ ΛF * δ := by
          rw [hX, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hF1 hδ.le
        gcongr

end WaveTurbulence
