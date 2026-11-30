/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The Bonami–Beckner two-point inequality at a real exponent

A step in the proof of Gaussian hypercontractivity (Lemma A.2 of the paper) at every real exponent
`q ≥ 2` (the paper's `p`).

* `two_le_rpow_add_rpow`: `2 ≤ x^a + y^a` for `x, y > 0`, `xy ≤ 1`, `a ≤ 0`;
* `two_add_le_one_add_rpow_add`: `2 + p(p-1)t² ≤ (1+t)^p + (1-t)^p` for `1 ≤ p ≤ 2`, `0 ≤ t ≤ 1`;
* `two_point_dual`: the `(p,2)` two-point inequality
  `c² + (p-1)d² ≤ ((|c+d|^p + |c-d|^p)/2)^{2/p}` for `1 ≤ p ≤ 2`;
* `two_point_rpow`: the `(2,q)` two-point inequality
  `(|a+ρb|^q + |a-ρb|^q)/2 ≤ (a²+b²)^{q/2}` for `q ≥ 2`, `ρ²(q-1) ≤ 1` (Hölder duality).
-/

@[expose] public section

namespace WaveTurbulence.Hyper

/-- AM–GM: `2 ≤ x^a + y^a` when `x, y > 0`, `xy ≤ 1` and `a ≤ 0`. -/
theorem two_le_rpow_add_rpow {x y a : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x * y ≤ 1)
    (ha : a ≤ 0) : 2 ≤ x ^ a + y ^ a := by
  have h1 : 1 ≤ (x * y) ^ (a / 2) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (mul_pos hx hy) hxy (by linarith)
  rw [Real.mul_rpow hx.le hy.le] at h1
  have hx2 : x ^ a = (x ^ (a / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    norm_num
  have hy2 : y ^ a = (y ^ (a / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]
    norm_num
  rw [hx2, hy2]
  nlinarith [sq_nonneg (x ^ (a / 2) - y ^ (a / 2))]

/-- `2st ≤ (1+t)^s - (1-t)^s` for `0 ≤ s ≤ 1` and `0 ≤ t ≤ 1`. -/
theorem two_mul_le_rpow_sub_rpow {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : 2 * s * t ≤ (1 + t) ^ s - (1 - t) ^ s := by
  set F : ℝ → ℝ := fun t ↦ (1 + t) ^ s - (1 - t) ^ s - 2 * s * t with hF
  have hcont : ContinuousOn F (Set.Icc 0 1) := by
    have hc := Real.continuous_rpow_const hs0
    exact ((hc.comp (continuous_const.add continuous_id)).sub
      (hc.comp (continuous_const.sub continuous_id)) |>.sub (by fun_prop)).continuousOn
  have hderiv : ∀ x ∈ interior (Set.Icc (0 : ℝ) 1), HasDerivWithinAt F
      (s * (1 + x) ^ (s - 1) + s * (1 - x) ^ (s - 1) - 2 * s) (interior (Set.Icc (0 : ℝ) 1)) x := by
    intro x hx
    rw [interior_Icc] at hx
    have h1 : HasDerivAt (fun t ↦ (1 + t) ^ s) (1 * s * (1 + x) ^ (s - 1)) x :=
      ((hasDerivAt_id x).const_add 1).rpow_const (Or.inl (by simp; linarith [hx.1]))
    have h2 : HasDerivAt (fun t ↦ (1 - t) ^ s) (-1 * s * (1 - x) ^ (s - 1)) x :=
      ((hasDerivAt_id x).const_sub 1).rpow_const (Or.inl (by simp; linarith [hx.2]))
    have h3 : HasDerivAt (fun t ↦ 2 * s * t) (2 * s * 1) x := (hasDerivAt_id x).const_mul _
    have := (h1.sub h2).sub h3
    convert this.hasDerivWithinAt using 1
    ring
  have hnonneg : ∀ x ∈ interior (Set.Icc (0 : ℝ) 1),
      0 ≤ s * (1 + x) ^ (s - 1) + s * (1 - x) ^ (s - 1) - 2 * s := by
    intro x hx
    rw [interior_Icc] at hx
    have h := two_le_rpow_add_rpow (x := 1 + x) (y := 1 - x) (a := s - 1) (by linarith [hx.1])
      (by linarith [hx.2]) (by nlinarith [hx.1]) (by linarith)
    nlinarith
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hcont hderiv hnonneg
  have h0 : F 0 = 0 := by simp [hF]
  have := hmono (Set.left_mem_Icc.mpr zero_le_one) ⟨ht0, ht1⟩ ht0
  rw [h0] at this
  simp only [hF] at this
  linarith

/-- **Key lemma**: `2 + p(p-1)t² ≤ (1+t)^p + (1-t)^p` for `1 ≤ p ≤ 2` and `0 ≤ t ≤ 1`. -/
theorem two_add_le_one_add_rpow_add {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : 2 + p * (p - 1) * t ^ 2 ≤ (1 + t) ^ p + (1 - t) ^ p := by
  set F : ℝ → ℝ := fun t ↦ (1 + t) ^ p + (1 - t) ^ p - 2 - p * (p - 1) * t ^ 2 with hF
  have hp0 : 0 ≤ p := by linarith
  have hcont : ContinuousOn F (Set.Icc 0 1) := by
    have hc := Real.continuous_rpow_const hp0
    exact ((hc.comp (continuous_const.add continuous_id)).add
      (hc.comp (continuous_const.sub continuous_id)) |>.sub continuous_const |>.sub
        (by fun_prop)).continuousOn
  have hderiv : ∀ x ∈ interior (Set.Icc (0 : ℝ) 1), HasDerivWithinAt F
      (p * ((1 + x) ^ (p - 1) - (1 - x) ^ (p - 1) - 2 * (p - 1) * x))
      (interior (Set.Icc (0 : ℝ) 1)) x := by
    intro x _
    have h1 : HasDerivAt (fun t ↦ (1 + t) ^ p) (1 * p * (1 + x) ^ (p - 1)) x :=
      ((hasDerivAt_id x).const_add 1).rpow_const (Or.inr hp1)
    have h2 : HasDerivAt (fun t ↦ (1 - t) ^ p) (-1 * p * (1 - x) ^ (p - 1)) x :=
      ((hasDerivAt_id x).const_sub 1).rpow_const (Or.inr hp1)
    have h3 : HasDerivAt (fun t ↦ p * (p - 1) * t ^ 2) (p * (p - 1) * (2 * x)) x := by
      have := (hasDerivAt_pow 2 x).const_mul (p * (p - 1))
      simpa using this
    have := ((h1.add h2).sub_const 2).sub h3
    convert this.hasDerivWithinAt using 1
    ring
  have hnonneg : ∀ x ∈ interior (Set.Icc (0 : ℝ) 1),
      0 ≤ p * ((1 + x) ^ (p - 1) - (1 - x) ^ (p - 1) - 2 * (p - 1) * x) := by
    intro x hx
    rw [interior_Icc] at hx
    have h := two_mul_le_rpow_sub_rpow (s := p - 1) (by linarith) (by linarith) hx.1.le hx.2.le
    exact mul_nonneg hp0 (by linarith)
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hcont hderiv hnonneg
  have h0 : F 0 = 0 := by simp [hF]; norm_num
  have := hmono (Set.left_mem_Icc.mpr zero_le_one) ⟨ht0, ht1⟩ ht0
  rw [h0] at this
  simp only [hF] at this
  linarith

/-- The `(p,2)` two-point inequality in the ordered case `0 ≤ d ≤ c`. -/
theorem two_point_dual_of_le {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) {c d : ℝ} (hd : 0 ≤ d)
    (hdc : d ≤ c) : c ^ 2 + (p - 1) * d ^ 2 ≤ ((|c + d| ^ p + |c - d| ^ p) / 2) ^ (2 / p) := by
  have hp0 : 0 < p := by linarith
  rcases eq_or_lt_of_le (hd.trans hdc) with hc | hc
  · have hd0 : d = 0 := le_antisymm (hc ▸ hdc) hd
    subst hd0
    rw [← hc]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
    positivity
  set t := d / c with ht
  have ht0 : 0 ≤ t := div_nonneg hd hc.le
  have ht1 : t ≤ 1 := (div_le_one hc).mpr hdc
  have hdt : d = c * t := by rw [ht]; field_simp
  have hcd1 : |c + d| ^ p = c ^ p * (1 + t) ^ p := by
    rw [hdt, show c + c * t = c * (1 + t) by ring, abs_of_nonneg (by positivity),
      Real.mul_rpow hc.le (by linarith)]
  have hcd2 : |c - d| ^ p = c ^ p * (1 - t) ^ p := by
    rw [hdt, show c - c * t = c * (1 - t) by ring, abs_of_nonneg (by nlinarith),
      Real.mul_rpow hc.le (by linarith)]
  have hK := two_add_le_one_add_rpow_add hp1 hp2 ht0 ht1
  set s := p * (p - 1) * t ^ 2 / 2 with hs
  have hp10 : 0 ≤ p - 1 := by linarith
  have hs0 : 0 ≤ s := by positivity
  have hB := one_add_mul_self_le_rpow_one_add (s := s) (by linarith) (p := 2 / p)
    ((one_le_div hp0).mpr hp2)
  have hcp : (c ^ p) ^ (2 / p) = c ^ 2 := by
    rw [← Real.rpow_mul hc.le, mul_div_cancel₀ _ hp0.ne']
    norm_num
  calc c ^ 2 + (p - 1) * d ^ 2 = c ^ 2 * (1 + 2 / p * s) := by
        rw [hdt, hs]
        field_simp
    _ ≤ c ^ 2 * (1 + s) ^ (2 / p) := by gcongr
    _ = (c ^ p * (1 + s)) ^ (2 / p) := by
        rw [Real.mul_rpow (by positivity) (by linarith), hcp]
    _ ≤ ((|c + d| ^ p + |c - d| ^ p) / 2) ^ (2 / p) := by
        refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
        rw [hcd1, hcd2, hs]
        have hcp0 : 0 ≤ c ^ p := by positivity
        nlinarith

/-- The sum `|c+d|^p + |c-d|^p` only depends on `|c|` and `|d|`. -/
theorem abs_add_rpow_add_abs_sub_rpow (p c d : ℝ) :
    |c + d| ^ p + |c - d| ^ p = |(|c| + |d|)| ^ p + |(|c| - |d|)| ^ p := by
  rcases le_total 0 c with hc | hc <;> rcases le_total 0 d with hd | hd
  · rw [abs_of_nonneg hc, abs_of_nonneg hd]
  · rw [abs_of_nonneg hc, abs_of_nonpos hd, sub_neg_eq_add, ← sub_eq_add_neg, add_comm]
  · rw [abs_of_nonpos hc, abs_of_nonneg hd, add_comm (|c + d| ^ p)]
    congr 2
    · rw [← abs_neg]; ring_nf
    · rw [← abs_neg]; ring_nf
  · rw [abs_of_nonpos hc, abs_of_nonpos hd]
    congr 2
    · rw [← abs_neg]; ring_nf
    · rw [← abs_neg]; ring_nf

/-- **The `(p,2)` two-point inequality**: `c² + (p-1)d² ≤ ((|c+d|^p + |c-d|^p)/2)^{2/p}` for
`1 ≤ p ≤ 2`. -/
theorem two_point_dual {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (c d : ℝ) :
    c ^ 2 + (p - 1) * d ^ 2 ≤ ((|c + d| ^ p + |c - d| ^ p) / 2) ^ (2 / p) := by
  rw [abs_add_rpow_add_abs_sub_rpow p c d, ← sq_abs c, ← sq_abs d]
  set C := |c|
  set D := |d|
  have hC : 0 ≤ C := abs_nonneg c
  have hD : 0 ≤ D := abs_nonneg d
  rcases le_total D C with h | h
  · exact two_point_dual_of_le hp1 hp2 hD h
  · have h' := two_point_dual_of_le hp1 hp2 hC h
    rw [add_comm D C, abs_sub_comm D C] at h'
    have hsq : C ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hC h 2
    have : C ^ 2 + (p - 1) * D ^ 2 ≤ D ^ 2 + (p - 1) * C ^ 2 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 - p) (sub_nonneg.mpr hsq)]
    exact this.trans h'

/-- **The `(2,q)` two-point inequality** at a real exponent `q ≥ 2`:
`(|a+ρb|^q + |a-ρb|^q)/2 ≤ (a²+b²)^{q/2}` for `ρ²(q-1) ≤ 1`. -/
theorem two_point_rpow {q : ℝ} (hq : 2 ≤ q) {ρ : ℝ} (hρ : ρ ^ 2 * (q - 1) ≤ 1) (a b : ℝ) :
    (|a + ρ * b| ^ q + |a - ρ * b| ^ q) / 2 ≤ (a ^ 2 + b ^ 2) ^ (q / 2) := by
  have hq1 : 0 < q - 1 := by linarith
  set h₁ := a + ρ * b
  set h₂ := a - ρ * b
  set M := (|h₁| ^ q + |h₂| ^ q) / 2 with hM
  have hM0 : 0 ≤ M := by positivity
  -- the dual exponent
  set p' := q / (q - 1) with hp'
  have hp'1 : 1 ≤ p' := by rw [hp', le_div_iff₀ hq1]; linarith
  have hp'2 : p' ≤ 2 := by rw [hp', div_le_iff₀ hq1]; linarith
  have hp'0 : 0 < p' := by linarith
  have hp'm : p' - 1 = (q - 1)⁻¹ := by rw [hp']; field_simp; ring
  -- the dual function `G = h |h|^{q-2}`
  have hG : ∀ h : ℝ, h * (h * |h| ^ (q - 2)) = |h| ^ q := by
    intro h
    rw [← mul_assoc, ← sq, ← sq_abs, ← Real.rpow_natCast, ← Real.rpow_add' (abs_nonneg h)
      (by norm_num; linarith)]
    norm_num
  have hGp : ∀ h : ℝ, |h * |h| ^ (q - 2)| ^ p' = |h| ^ q := by
    intro h
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg h) _)]
    have : |h| * |h| ^ (q - 2) = |h| ^ (q - 1) := by
      have e := Real.rpow_add' (abs_nonneg h) (show (1 : ℝ) + (q - 2) ≠ 0 by linarith)
      rw [Real.rpow_one] at e
      rw [← e]
      ring_nf
    rw [this, ← Real.rpow_mul (abs_nonneg h), hp', mul_div_cancel₀ _ hq1.ne']
  set G₁ := h₁ * |h₁| ^ (q - 2)
  set G₂ := h₂ * |h₂| ^ (q - 2)
  set C := (G₁ + G₂) / 2
  set D := (G₁ - G₂) / 2
  have hMCD : M = a * C + b * (ρ * D) := by
    have e1 := hG h₁
    have e2 := hG h₂
    rw [hM, ← e1, ← e2]
    simp only [h₁, h₂, C, D, G₁, G₂]
    ring
  have hdual := two_point_dual hp'1 hp'2 C D
  have hCD1 : C + D = G₁ := by ring
  have hCD2 : C - D = G₂ := by ring
  rw [hCD1, hCD2, hGp, hGp, ← hM] at hdual
  -- Cauchy–Schwarz and the dual inequality
  have hρD : C ^ 2 + (ρ * D) ^ 2 ≤ C ^ 2 + (p' - 1) * D ^ 2 := by
    rw [hp'm, mul_pow]
    have : ρ ^ 2 ≤ (q - 1)⁻¹ := by
      rw [← one_div, le_div_iff₀ hq1]
      exact hρ
    gcongr
  have hCS : M ^ 2 ≤ (a ^ 2 + b ^ 2) * M ^ (2 / p') := by
    rw [hMCD]
    have hl : (a * C + b * (ρ * D)) ^ 2 ≤ (a ^ 2 + b ^ 2) * (C ^ 2 + (ρ * D) ^ 2) := by
      nlinarith [sq_nonneg (a * (ρ * D) - b * C)]
    rw [← hMCD]
    rw [← hMCD] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left (hρD.trans hdual) (by positivity))
  rcases eq_or_lt_of_le hM0 with h0 | hpos
  · rw [← h0]
    positivity
  · have hsplit : M ^ (2 / q) * M ^ (2 / p') = M ^ 2 := by
      rw [← Real.rpow_add hpos, hp']
      have : 2 / q + 2 / (q / (q - 1)) = (2 : ℕ) := by field_simp; push_cast; ring
      rw [this, Real.rpow_natCast]
    have hpos' : 0 < M ^ (2 / p') := Real.rpow_pos_of_pos hpos _
    have h2q : M ^ (2 / q) ≤ a ^ 2 + b ^ 2 := by
      rw [← hsplit] at hCS
      exact le_of_mul_le_mul_right hCS hpos'
    calc M = (M ^ (2 / q)) ^ (q / 2) := by
          rw [← Real.rpow_mul hM0]
          rw [show 2 / q * (q / 2) = 1 by field_simp, Real.rpow_one]
      _ ≤ (a ^ 2 + b ^ 2) ^ (q / 2) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hM0 _) h2q (by linarith)

end WaveTurbulence.Hyper
