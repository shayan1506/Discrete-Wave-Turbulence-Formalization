/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Lattice sublevel counts in one variable

The one-variable sublevel counts in the proof of Lemma 3.12 (local resolvent bounds) of the
paper: the quadratic count (3.21) and the linear count that follows it.

For `|h| ≥ 1`, the integer points `m` with `|h(m/L)² + b(m/L) + c| ≤ u` number at most
`2(L√(2u) + 1)` (`card_quadratic_sublevel_le`). For `b ≠ 0`, those with `|b(m/L) + c| ≤ u` number
at most `2uL/|b| + 1` (`card_linear_sublevel_le`).

In the quadratic case the points with `m/L + b/(2h) ≥ 0`, and those with `m/L + b/(2h) < 0`, each
form a set of diameter at most `L√(2u)`: `|y - y'|² ≤ |y² - y'²| ≤ 2u/|h|` when `y, y'` have the
same sign.
-/

@[expose] public section

namespace WaveTurbulence

open Finset

/-- A finite set of integers of diameter at most `w` has at most `w + 1` elements. -/
theorem card_le_of_diam {s : Finset ℤ} {w : ℝ} (hw : 0 ≤ w)
    (h : ∀ m ∈ s, ∀ m' ∈ s, |((m - m' : ℤ) : ℝ)| ≤ w) : (s.card : ℝ) ≤ w + 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp only [card_empty, Nat.cast_zero]
    linarith
  set a := s.min' hne
  have hsub : s ⊆ Icc a (a + ⌊w⌋) := by
    intro m hm
    rw [mem_Icc]
    refine ⟨s.min'_le m hm, ?_⟩
    have h1 := h m hm a (s.min'_mem hne)
    have h2 : ((m - a : ℤ) : ℝ) ≤ w := (le_abs_self _).trans h1
    have h3 : m - a ≤ ⌊w⌋ := Int.le_floor.mpr h2
    omega
  have hc := card_le_card hsub
  rw [Int.card_Icc] at hc
  have hfl : (0 : ℤ) ≤ ⌊w⌋ := Int.floor_nonneg.mpr hw
  have : ((a + ⌊w⌋ + 1 - a).toNat : ℝ) = ⌊w⌋ + 1 := by
    rw [show a + ⌊w⌋ + 1 - a = ⌊w⌋ + 1 by ring]
    have h0 : (((⌊w⌋ + 1).toNat : ℤ) : ℝ) = ((⌊w⌋ + 1 : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg (by omega)]
    push_cast at h0
    exact h0
  calc (s.card : ℝ) ≤ ((a + ⌊w⌋ + 1 - a).toNat : ℝ) := by exact_mod_cast hc
    _ = ⌊w⌋ + 1 := this
    _ ≤ w + 1 := by linarith [Int.floor_le w]

/-- `|y - y'|² ≤ |y² - y'²|` when `y` and `y'` have the same sign. -/
theorem sq_abs_sub_le_of_same_sign {y y' : ℝ} (h : 0 ≤ y * y') :
    |y - y'| ^ 2 ≤ |y ^ 2 - y' ^ 2| := by
  rw [sq_abs, show y ^ 2 - y' ^ 2 = (y - y') * (y + y') by ring, abs_mul]
  have h1 : |y - y'| ≤ |y + y'| := sq_le_sq.mp (by nlinarith)
  calc (y - y') ^ 2 = |y - y'| * |y - y'| := by rw [← sq, sq_abs]
    _ ≤ |y - y'| * |y + y'| := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

/-- **Quadratic sublevel count.** For `|h| ≥ 1` and `L > 0`:
`#{m ∈ s | |h(m/L)² + b(m/L) + c| ≤ u} ≤ 2(L√(2u) + 1)`. -/
theorem card_quadratic_sublevel_le (s : Finset ℤ) {h b c u L : ℝ} (hh : 1 ≤ |h|) (hL : 0 < L) :
    ((s.filter fun m : ℤ ↦ |h * ((m : ℝ) / L) ^ 2 + b * ((m : ℝ) / L) + c| ≤ u).card : ℝ) ≤
      2 * (L * Real.sqrt (2 * u) + 1) := by
  have hh0 : h ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hh
    linarith
  set y : ℤ → ℝ := fun m ↦ (m : ℝ) / L + b / (2 * h)
  set c' : ℝ := c - b ^ 2 / (4 * h)
  have hform : ∀ m : ℤ, h * ((m : ℝ) / L) ^ 2 + b * ((m : ℝ) / L) + c = h * y m ^ 2 + c' := by
    intro m
    simp only [y, c']
    field_simp
    ring
  set F := s.filter fun m : ℤ ↦ |h * ((m : ℝ) / L) ^ 2 + b * ((m : ℝ) / L) + c| ≤ u
  -- the two halves have small diameter
  have hdiam : ∀ (P : ℝ → Prop) [DecidablePred P], (∀ t t', P t → P t' → 0 ≤ t * t') →
      ∀ m ∈ F.filter (fun m ↦ P (y m)), ∀ m' ∈ F.filter (fun m ↦ P (y m)),
        |((m - m' : ℤ) : ℝ)| ≤ L * Real.sqrt (2 * u) := by
    intro P _ hP m hm m' hm'
    rw [mem_filter, mem_filter] at hm hm'
    have hq : |h| * |y m ^ 2 - y m' ^ 2| ≤ 2 * u := by
      rw [← abs_mul, mul_sub]
      have e1 := hm.1.2
      have e2 := hm'.1.2
      rw [hform] at e1 e2
      have : h * y m ^ 2 - h * y m' ^ 2 = (h * y m ^ 2 + c') - (h * y m' ^ 2 + c') := by ring
      rw [this]
      calc |(h * y m ^ 2 + c') - (h * y m' ^ 2 + c')|
          ≤ |h * y m ^ 2 + c'| + |h * y m' ^ 2 + c'| := abs_sub _ _
        _ ≤ 2 * u := by linarith
    have hq' : |y m ^ 2 - y m' ^ 2| ≤ 2 * u := by
      have h0 : 0 ≤ |y m ^ 2 - y m' ^ 2| := abs_nonneg _
      nlinarith
    have hy : |y m - y m'| ≤ Real.sqrt (2 * u) := by
      rw [← Real.sqrt_sq (abs_nonneg (y m - y m'))]
      exact Real.sqrt_le_sqrt ((sq_abs_sub_le_of_same_sign (hP _ _ hm.2 hm'.2)).trans hq')
    have hmm : ((m - m' : ℤ) : ℝ) = L * (y m - y m') := by
      simp only [y]
      push_cast
      field_simp
      ring
    rw [hmm, abs_mul, abs_of_pos hL]
    exact mul_le_mul_of_nonneg_left hy hL.le
  have hw : 0 ≤ L * Real.sqrt (2 * u) := mul_nonneg hL.le (Real.sqrt_nonneg _)
  have h1 := card_le_of_diam hw (hdiam (fun t ↦ 0 ≤ t) fun t t' ht ht' ↦ mul_nonneg ht ht')
  have h2 := card_le_of_diam hw (hdiam (fun t ↦ ¬0 ≤ t) fun t t' ht ht' ↦ by
    push Not at ht ht'
    exact (mul_pos_of_neg_of_neg ht ht').le)
  have hsplit := card_filter_add_card_filter_not (s := F) (p := fun m ↦ 0 ≤ y m)
  have : (F.card : ℝ) = (F.filter fun m ↦ 0 ≤ y m).card + (F.filter fun m ↦ ¬0 ≤ y m).card := by
    exact_mod_cast hsplit.symm
  rw [this]
  linarith

/-- **Linear sublevel count.** For `b ≠ 0`, `L > 0`, `u ≥ 0`:
`#{m ∈ s | |b(m/L) + c| ≤ u} ≤ 2uL/|b| + 1`. -/
theorem card_linear_sublevel_le (s : Finset ℤ) {b c u L : ℝ} (hb : b ≠ 0) (hL : 0 < L)
    (hu : 0 ≤ u) :
    ((s.filter fun m : ℤ ↦ |b * ((m : ℝ) / L) + c| ≤ u).card : ℝ) ≤ 2 * u * L / |b| + 1 := by
  have hb' : 0 < |b| := abs_pos.mpr hb
  refine card_le_of_diam (by positivity) fun m hm m' hm' ↦ ?_
  rw [mem_filter] at hm hm'
  have hdiff : |b| * |((m - m' : ℤ) : ℝ)| / L ≤ 2 * u := by
    have : |b| * |((m - m' : ℤ) : ℝ)| / L =
        |(b * ((m : ℝ) / L) + c) - (b * ((m' : ℝ) / L) + c)| := by
      rw [show (b * ((m : ℝ) / L) + c) - (b * ((m' : ℝ) / L) + c) = b * ((m - m' : ℤ) : ℝ) / L by
        push_cast; ring]
      rw [abs_div, abs_mul, abs_of_pos hL]
    rw [this]
    calc _ ≤ |b * ((m : ℝ) / L) + c| + |b * ((m' : ℝ) / L) + c| := abs_sub _ _
      _ ≤ 2 * u := by linarith [hm.2, hm'.2]
  rw [le_div_iff₀ hb']
  rw [div_le_iff₀ hL] at hdiff
  linarith

end WaveTurbulence
