/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic

/-!
# Hypercontractive kernels on finite uniform spaces and tensorization

A step in the proof of Gaussian hypercontractivity (Lemma A.2 of the paper), which passes from the
discrete cube to the Gaussian measure by a central limit argument.

For a finite type `X` with the uniform average `avg`, a real kernel `w : X → X → ℝ` acts by
`kop w f x = ∑_y w x y f y`. The kernel is `p`-hypercontractive (`IsHyper w p`) if
`avg |kop w f|^{2p} ≤ (avg |f|²)^p` for all complex `f`.

* `lp_sum_le`, `minkowski_avg`: Minkowski's inequality for finite sums;
* `isHyper_of_nonneg`: for a nonnegative kernel it suffices to test nonnegative real `f`;
* `isHyper_tensor`: hypercontractivity is preserved by tensor products of kernels.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence.Hyper

open Finset
open scoped ENNReal

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- **Minkowski's inequality** for finite sums, with natural exponent `p ≥ 1`. -/
theorem lp_sum_le {p : ℕ} (hp : 1 ≤ p) (φ : X → Y → ℝ) :
    (∑ y, |∑ x, φ x y| ^ p) ^ ((p : ℝ)⁻¹) ≤ ∑ x, (∑ y, |φ x y| ^ p) ^ ((p : ℝ)⁻¹) := by
  have : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨by exact_mod_cast hp⟩
  have hp0 : 0 < ((p : ℝ≥0∞)).toReal := by
    rw [ENNReal.toReal_natCast]
    exact_mod_cast hp
  have key := norm_sum_le (univ : Finset X) (fun x ↦ WithLp.toLp (p : ℝ≥0∞) (φ x))
  rw [← WithLp.toLp_sum, PiLp.norm_eq_sum hp0] at key
  simp only [PiLp.norm_eq_sum hp0, Real.norm_eq_abs, ENNReal.toReal_natCast,
    Finset.sum_apply, Real.rpow_natCast, one_div] at key
  exact key

/-- **Minkowski's inequality**, weighted form:
`d ∑_y (∑_x c_x ψ_x(y))^p ≤ (∑_x c_x (d ∑_y ψ_x(y)^p)^{1/p})^p`. -/
theorem minkowski_avg {p : ℕ} (hp : 1 ≤ p) (c : X → ℝ) (hc : ∀ x, 0 ≤ c x) {d : ℝ}
    (hd : 0 ≤ d) (ψ : X → Y → ℝ) (hψ : ∀ x y, 0 ≤ ψ x y) :
    d * ∑ y, (∑ x, c x * ψ x y) ^ p ≤
      (∑ x, c x * (d * ∑ y, ψ x y ^ p) ^ ((p : ℝ)⁻¹)) ^ p := by
  have hp0 : p ≠ 0 := by omega
  set r : ℝ := d ^ ((p : ℝ)⁻¹) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg hd _
  have hrp : r ^ p = d := Real.rpow_inv_natCast_pow hd hp0
  have h := lp_sum_le hp (fun x y ↦ r * c x * ψ x y)
  have hL : ∑ y, |∑ x, r * c x * ψ x y| ^ p = d * ∑ y, (∑ x, c x * ψ x y) ^ p := by
    rw [mul_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    have h0 : 0 ≤ ∑ x, c x * ψ x y := sum_nonneg fun x _ ↦ mul_nonneg (hc x) (hψ x y)
    rw [show ∑ x, r * c x * ψ x y = r * ∑ x, c x * ψ x y by
      rw [mul_sum]; exact sum_congr rfl fun x _ ↦ by ring,
      abs_of_nonneg (mul_nonneg hr0 h0), mul_pow, hrp]
  have hR : ∀ x, (∑ y, |r * c x * ψ x y| ^ p) ^ ((p : ℝ)⁻¹) =
      c x * (d * ∑ y, ψ x y ^ p) ^ ((p : ℝ)⁻¹) := by
    intro x
    have hs : ∑ y, |r * c x * ψ x y| ^ p = c x ^ p * (d * ∑ y, ψ x y ^ p) := by
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg hr0 (hc x)) (hψ x y)), mul_pow, mul_pow, hrp]
      ring
    have h1 : 0 ≤ d * ∑ y, ψ x y ^ p :=
      mul_nonneg hd (sum_nonneg fun y _ ↦ pow_nonneg (hψ x y) p)
    rw [hs, Real.mul_rpow (pow_nonneg (hc x) p) h1, Real.pow_rpow_inv_natCast (hc x) hp0]
  rw [hL] at h
  simp only [hR] at h
  have hA : 0 ≤ d * ∑ y, (∑ x, c x * ψ x y) ^ p :=
    mul_nonneg hd (sum_nonneg fun y _ ↦
      pow_nonneg (sum_nonneg fun x _ ↦ mul_nonneg (hc x) (hψ x y)) p)
  calc d * ∑ y, (∑ x, c x * ψ x y) ^ p
      = ((d * ∑ y, (∑ x, c x * ψ x y) ^ p) ^ ((p : ℝ)⁻¹)) ^ p :=
        (Real.rpow_inv_natCast_pow hA hp0).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hA _) h p

/-- The uniform average. -/
def avg (f : X → ℝ) : ℝ := (Fintype.card X : ℝ)⁻¹ * ∑ x, f x

theorem avg_mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun x _ ↦ h x) (by positivity)

theorem avg_nonneg {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f :=
  mul_nonneg (by positivity) (sum_nonneg fun x _ ↦ h x)

/-- The average over a product is the iterated average. -/
theorem avg_prod (f : X × Y → ℝ) : avg f = avg fun y ↦ avg fun x ↦ f (x, y) := by
  unfold avg
  rw [Fintype.card_prod, Fintype.sum_prod_type, sum_comm, mul_sum, mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  push_cast
  rw [mul_inv]
  ring

/-- The average over a product is the iterated average (other order). -/
theorem avg_prod' (f : X × Y → ℝ) : avg f = avg fun x ↦ avg fun y ↦ f (x, y) := by
  unfold avg
  rw [Fintype.card_prod, Fintype.sum_prod_type, mul_sum, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  push_cast
  rw [mul_inv]
  ring

/-- The operator of a real kernel: `kop w f x = ∑_y w x y f y`. -/
def kop (w : X → X → ℝ) (f : X → ℂ) (x : X) : ℂ := ∑ y, (w x y : ℂ) * f y

/-- **Hypercontractivity** `avg |kop w f|^{2p} ≤ (avg |f|²)^p`. -/
def IsHyper (w : X → X → ℝ) (p : ℕ) : Prop :=
  ∀ f : X → ℂ, avg (fun x ↦ ‖kop w f x‖ ^ (2 * p)) ≤ (avg fun x ↦ ‖f x‖ ^ 2) ^ p

/-- Hypercontractivity tested on nonnegative real functions. -/
def IsHyperNonneg (w : X → X → ℝ) (p : ℕ) : Prop :=
  ∀ f : X → ℝ, (∀ x, 0 ≤ f x) →
    avg (fun x ↦ (∑ y, w x y * f y) ^ (2 * p)) ≤ (avg fun x ↦ f x ^ 2) ^ p

/-- For a nonnegative kernel, hypercontractivity on nonnegative functions suffices. -/
theorem isHyper_of_nonneg {w : X → X → ℝ} {p : ℕ} (hw : ∀ x y, 0 ≤ w x y)
    (h : IsHyperNonneg w p) : IsHyper w p := by
  intro f
  have hpt : ∀ x, ‖kop w f x‖ ≤ ∑ y, w x y * ‖f y‖ := fun x ↦
    (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun y _ ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw x y)]))
  calc avg (fun x ↦ ‖kop w f x‖ ^ (2 * p))
      ≤ avg (fun x ↦ (∑ y, w x y * ‖f y‖) ^ (2 * p)) :=
        avg_mono fun x ↦ pow_le_pow_left₀ (norm_nonneg _) (hpt x) _
    _ ≤ _ := h (fun y ↦ ‖f y‖) fun y ↦ norm_nonneg _

/-- The tensor product of two kernels. -/
def tensorK (wX : X → X → ℝ) (wY : Y → Y → ℝ) (a b : X × Y) : ℝ := wX a.1 b.1 * wY a.2 b.2

theorem kop_tensorK (wX : X → X → ℝ) (wY : Y → Y → ℝ) (f : X × Y → ℂ) (x : X) (y : Y) :
    kop (tensorK wX wY) f (x, y) =
      kop wX (fun x' ↦ kop wY (fun y' ↦ f (x', y')) y) x := by
  unfold kop tensorK
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x' _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun y' _ ↦ ?_
  push_cast
  ring

/-- **Tensorization**: hypercontractivity is preserved by tensor products. -/
theorem isHyper_tensor {wX : X → X → ℝ} {wY : Y → Y → ℝ} {p : ℕ} (hp : 1 ≤ p)
    (hX : IsHyper wX p) (hY : IsHyper wY p) : IsHyper (tensorK wX wY) p := by
  intro f
  set h : X → Y → ℂ := fun x' y ↦ kop wY (fun y' ↦ f (x', y')) y with hh
  have hp0 : p ≠ 0 := by omega
  -- step 1: apply `hX` for each `y`
  have h1 : avg (fun a : X × Y ↦ ‖kop (tensorK wX wY) f a‖ ^ (2 * p)) ≤
      avg fun y ↦ (avg fun x ↦ ‖h x y‖ ^ 2) ^ p := by
    rw [avg_prod]
    refine avg_mono fun y ↦ ?_
    simp only [kop_tensorK]
    exact hX (fun x' ↦ h x' y)
  -- step 2: Minkowski
  have h2 : (avg fun y ↦ (avg fun x ↦ ‖h x y‖ ^ 2) ^ p) ≤
      (avg fun x ↦ (avg fun y ↦ (‖h x y‖ ^ 2) ^ p) ^ ((p : ℝ)⁻¹)) ^ p := by
    have hm := minkowski_avg hp (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) (fun _ ↦ by positivity)
      (d := (Fintype.card Y : ℝ)⁻¹) (by positivity) (fun x y ↦ ‖h x y‖ ^ 2)
      (fun x y ↦ by positivity)
    unfold avg
    simp only [← mul_sum] at hm
    exact hm
  -- step 3: apply `hY` for each `x`
  have h3 : ∀ x, (avg fun y ↦ (‖h x y‖ ^ 2) ^ p) ^ ((p : ℝ)⁻¹) ≤
      avg fun y ↦ ‖f (x, y)‖ ^ 2 := by
    intro x
    have hY' := hY (fun y' ↦ f (x, y'))
    have e : (fun y ↦ (‖h x y‖ ^ 2) ^ p) = fun y ↦ ‖kop wY (fun y' ↦ f (x, y')) y‖ ^ (2 * p) := by
      funext y
      rw [← pow_mul]
    rw [e]
    have hB : 0 ≤ avg fun y ↦ ‖f (x, y)‖ ^ 2 := avg_nonneg fun y ↦ by positivity
    calc (avg fun y ↦ ‖kop wY (fun y' ↦ f (x, y')) y‖ ^ (2 * p)) ^ ((p : ℝ)⁻¹)
        ≤ ((avg fun y ↦ ‖f (x, y)‖ ^ 2) ^ p) ^ ((p : ℝ)⁻¹) :=
          Real.rpow_le_rpow (avg_nonneg fun y ↦ by positivity) hY' (by positivity)
      _ = avg fun y ↦ ‖f (x, y)‖ ^ 2 := Real.pow_rpow_inv_natCast hB hp0
  refine h1.trans (h2.trans ?_)
  rw [avg_prod' (fun a ↦ ‖f a‖ ^ 2)]
  exact pow_le_pow_left₀ (avg_nonneg fun x ↦ Real.rpow_nonneg
    (avg_nonneg fun y ↦ by positivity) _) (avg_mono h3) p

end WaveTurbulence.Hyper
