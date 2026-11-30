/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.HyperPoly
public import WaveTurbulence.HyperRpowTwoPoint

/-!
# Hypercontractivity on the discrete cube at a real exponent

A step in the proof of Gaussian hypercontractivity (Lemma A.2 of the paper) at every real exponent
`q ≥ 2` (the paper's `p`). This is the real-exponent version of `HyperTensor` and
`HyperCube`, with the same kernels `kop`, `w1`, `wn`, `tensorK` and Walsh machinery.

* `lp_sum_le_rpow`, `minkowski_avg_rpow`: Minkowski's inequality with a real exponent `≥ 1`;
* `IsHyperR w q`: `avg |kop w f|^q ≤ (avg |f|²)^{q/2}`;
* `isHyperR_tensor`: hypercontractivity is preserved by tensor products;
* `isHyperR_w1`, `isHyperR_wn`: the noise kernels for `ρ²(q-1) ≤ 1`;
* `hyper_walsh_deg_rpow`, `hyper_cube_poly_rpow`: for Walsh degree (resp. polynomial degree)
  `≤ m`, `avg |f|^q ≤ ((q-1)^m avg |f|²)^{q/2}`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence.Hyper

open Finset
open scoped ENNReal

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- `(t²)^{q/2} = t^q` for `t ≥ 0`. -/
theorem sq_rpow_half {t : ℝ} (ht : 0 ≤ t) (q : ℝ) : (t ^ 2) ^ (q / 2) = t ^ q := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht]
  congr 1
  push_cast
  ring

/-- **Minkowski's inequality** for finite sums, with real exponent `p ≥ 1`. -/
theorem lp_sum_le_rpow {p : ℝ} (hp : 1 ≤ p) (φ : X → Y → ℝ) :
    (∑ y, |∑ x, φ x y| ^ p) ^ p⁻¹ ≤ ∑ x, (∑ y, |φ x y| ^ p) ^ p⁻¹ := by
  have hp0 : 0 ≤ p := by linarith
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp⟩
  have hpr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0
  have hp0' : 0 < (ENNReal.ofReal p).toReal := by rw [hpr]; linarith
  have key := norm_sum_le (univ : Finset X) (fun x ↦ WithLp.toLp (ENNReal.ofReal p) (φ x))
  rw [← WithLp.toLp_sum, PiLp.norm_eq_sum hp0'] at key
  simp only [PiLp.norm_eq_sum hp0', Real.norm_eq_abs, hpr, Finset.sum_apply, one_div] at key
  exact key

/-- **Minkowski's inequality**, weighted form with a real exponent `p ≥ 1`:
`d ∑_y (∑_x c_x ψ_x(y))^p ≤ (∑_x c_x (d ∑_y ψ_x(y)^p)^{1/p})^p`. -/
theorem minkowski_avg_rpow {p : ℝ} (hp : 1 ≤ p) (c : X → ℝ) (hc : ∀ x, 0 ≤ c x) {d : ℝ}
    (hd : 0 ≤ d) (ψ : X → Y → ℝ) (hψ : ∀ x y, 0 ≤ ψ x y) :
    d * ∑ y, (∑ x, c x * ψ x y) ^ p ≤ (∑ x, c x * (d * ∑ y, ψ x y ^ p) ^ p⁻¹) ^ p := by
  have hp0 : p ≠ 0 := by positivity
  have hp0' : 0 ≤ p := by linarith
  set r : ℝ := d ^ p⁻¹ with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg hd _
  have hrp : r ^ p = d := Real.rpow_inv_rpow hd hp0
  have h := lp_sum_le_rpow hp (fun x y ↦ r * c x * ψ x y)
  have hL : ∑ y, |∑ x, r * c x * ψ x y| ^ p = d * ∑ y, (∑ x, c x * ψ x y) ^ p := by
    rw [mul_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    have h0 : 0 ≤ ∑ x, c x * ψ x y := sum_nonneg fun x _ ↦ mul_nonneg (hc x) (hψ x y)
    rw [show ∑ x, r * c x * ψ x y = r * ∑ x, c x * ψ x y by
      rw [mul_sum]; exact sum_congr rfl fun x _ ↦ by ring,
      abs_of_nonneg (mul_nonneg hr0 h0), Real.mul_rpow hr0 h0, hrp]
  have hR : ∀ x, (∑ y, |r * c x * ψ x y| ^ p) ^ p⁻¹ = c x * (d * ∑ y, ψ x y ^ p) ^ p⁻¹ := by
    intro x
    have hs : ∑ y, |r * c x * ψ x y| ^ p = c x ^ p * (d * ∑ y, ψ x y ^ p) := by
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg hr0 (hc x)) (hψ x y)),
        Real.mul_rpow (mul_nonneg hr0 (hc x)) (hψ x y), Real.mul_rpow hr0 (hc x), hrp]
      ring
    have h1 : 0 ≤ d * ∑ y, ψ x y ^ p :=
      mul_nonneg hd (sum_nonneg fun y _ ↦ Real.rpow_nonneg (hψ x y) p)
    rw [hs, Real.mul_rpow (Real.rpow_nonneg (hc x) p) h1, Real.rpow_rpow_inv (hc x) hp0]
  rw [hL] at h
  simp only [hR] at h
  have hA : 0 ≤ d * ∑ y, (∑ x, c x * ψ x y) ^ p :=
    mul_nonneg hd (sum_nonneg fun y _ ↦
      Real.rpow_nonneg (sum_nonneg fun x _ ↦ mul_nonneg (hc x) (hψ x y)) p)
  calc d * ∑ y, (∑ x, c x * ψ x y) ^ p
      = ((d * ∑ y, (∑ x, c x * ψ x y) ^ p) ^ p⁻¹) ^ p := (Real.rpow_inv_rpow hA hp0).symm
    _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hA _) h hp0'

/-- **Hypercontractivity at a real exponent** `avg |kop w f|^q ≤ (avg |f|²)^{q/2}`. -/
def IsHyperR (w : X → X → ℝ) (q : ℝ) : Prop :=
  ∀ f : X → ℂ, avg (fun x ↦ ‖kop w f x‖ ^ q) ≤ (avg fun x ↦ ‖f x‖ ^ 2) ^ (q / 2)

/-- Real-exponent hypercontractivity tested on nonnegative real functions. -/
def IsHyperRNonneg (w : X → X → ℝ) (q : ℝ) : Prop :=
  ∀ f : X → ℝ, (∀ x, 0 ≤ f x) →
    avg (fun x ↦ (∑ y, w x y * f y) ^ q) ≤ (avg fun x ↦ f x ^ 2) ^ (q / 2)

/-- For a nonnegative kernel, real-exponent hypercontractivity on nonnegative functions
suffices. -/
theorem isHyperR_of_nonneg {w : X → X → ℝ} {q : ℝ} (hq : 0 ≤ q) (hw : ∀ x y, 0 ≤ w x y)
    (h : IsHyperRNonneg w q) : IsHyperR w q := by
  intro f
  have hpt : ∀ x, ‖kop w f x‖ ≤ ∑ y, w x y * ‖f y‖ := fun x ↦
    (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun y _ ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw x y)]))
  calc avg (fun x ↦ ‖kop w f x‖ ^ q)
      ≤ avg (fun x ↦ (∑ y, w x y * ‖f y‖) ^ q) :=
        avg_mono fun x ↦ Real.rpow_le_rpow (norm_nonneg _) (hpt x) hq
    _ ≤ _ := h (fun y ↦ ‖f y‖) fun y ↦ norm_nonneg _

/-- **Tensorization** at a real exponent `q ≥ 2`. -/
theorem isHyperR_tensor {wX : X → X → ℝ} {wY : Y → Y → ℝ} {q : ℝ} (hq : 2 ≤ q)
    (hX : IsHyperR wX q) (hY : IsHyperR wY q) : IsHyperR (tensorK wX wY) q := by
  intro f
  set h : X → Y → ℂ := fun x' y ↦ kop wY (fun y' ↦ f (x', y')) y with hh
  set r : ℝ := q / 2 with hr
  have hr1 : 1 ≤ r := by rw [hr]; linarith
  have hr0 : r ≠ 0 := by positivity
  -- step 1: apply `hX` for each `y`
  have h1 : avg (fun a : X × Y ↦ ‖kop (tensorK wX wY) f a‖ ^ q) ≤
      avg fun y ↦ (avg fun x ↦ ‖h x y‖ ^ 2) ^ r := by
    rw [avg_prod]
    refine avg_mono fun y ↦ ?_
    simp only [kop_tensorK]
    exact hX (fun x' ↦ h x' y)
  -- step 2: Minkowski
  have h2 : (avg fun y ↦ (avg fun x ↦ ‖h x y‖ ^ 2) ^ r) ≤
      (avg fun x ↦ (avg fun y ↦ (‖h x y‖ ^ 2) ^ r) ^ r⁻¹) ^ r := by
    have hm := minkowski_avg_rpow hr1 (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹)
      (fun _ ↦ by positivity) (d := (Fintype.card Y : ℝ)⁻¹) (by positivity)
      (fun x y ↦ ‖h x y‖ ^ 2) (fun x y ↦ by positivity)
    unfold avg
    simp only [← mul_sum] at hm
    exact hm
  -- step 3: apply `hY` for each `x`
  have h3 : ∀ x, (avg fun y ↦ (‖h x y‖ ^ 2) ^ r) ^ r⁻¹ ≤ avg fun y ↦ ‖f (x, y)‖ ^ 2 := by
    intro x
    have hY' := hY (fun y' ↦ f (x, y'))
    have e : (fun y ↦ (‖h x y‖ ^ 2) ^ r) =
        fun y ↦ ‖kop wY (fun y' ↦ f (x, y')) y‖ ^ q := by
      funext y
      rw [hr, sq_rpow_half (norm_nonneg _)]
    rw [e]
    have hB : 0 ≤ avg fun y ↦ ‖f (x, y)‖ ^ 2 := avg_nonneg fun y ↦ by positivity
    calc (avg fun y ↦ ‖kop wY (fun y' ↦ f (x, y')) y‖ ^ q) ^ r⁻¹
        ≤ ((avg fun y ↦ ‖f (x, y)‖ ^ 2) ^ r) ^ r⁻¹ :=
          Real.rpow_le_rpow (avg_nonneg fun y ↦ by positivity) hY' (by positivity)
      _ = avg fun y ↦ ‖f (x, y)‖ ^ 2 := Real.rpow_rpow_inv hB hr0
  refine h1.trans (h2.trans ?_)
  rw [avg_prod' (fun a ↦ ‖f a‖ ^ 2)]
  exact Real.rpow_le_rpow (avg_nonneg fun x ↦ Real.rpow_nonneg
    (avg_nonneg fun y ↦ by positivity) _) (avg_mono h3) (by positivity)

/-- The one-bit noise kernel is hypercontractive at a real exponent `q ≥ 2`. -/
theorem isHyperR_w1 {q : ℝ} (hq : 2 ≤ q) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ^ 2 * (q - 1) ≤ 1) :
    IsHyperR (w1 ρ) q := by
  have hρ1 : ρ ≤ 1 := by nlinarith
  refine isHyperR_of_nonneg (by linarith) (fun a b ↦ ?_) fun f hf ↦ ?_
  · unfold w1
    cases a <;> cases b <;> simp <;> linarith
  · have h := two_point_rpow hq hρ ((f true + f false) / 2) ((f true - f false) / 2)
    have e1 : ∑ y, w1 ρ true y * f y = (f true + f false) / 2 + ρ * ((f true - f false) / 2) := by
      simp only [Fintype.sum_bool, w1, sgn_true, sgn_false]
      ring
    have e2 : ∑ y, w1 ρ false y * f y =
        (f true + f false) / 2 - ρ * ((f true - f false) / 2) := by
      simp only [Fintype.sum_bool, w1, sgn_true, sgn_false]
      ring
    have e3 : (avg fun x ↦ f x ^ 2) =
        ((f true + f false) / 2) ^ 2 + ((f true - f false) / 2) ^ 2 := by
      simp only [avg, Fintype.card_bool, Fintype.sum_bool]
      push_cast
      ring
    have ht := hf true
    have hfa := hf false
    have p1 : 0 ≤ (f true + f false) / 2 + ρ * ((f true - f false) / 2) := by nlinarith
    have p2 : 0 ≤ (f true + f false) / 2 - ρ * ((f true - f false) / 2) := by nlinarith
    rw [e3]
    unfold avg
    rw [Fintype.sum_bool, e1, e2, Fintype.card_bool]
    rw [abs_of_nonneg p1, abs_of_nonneg p2] at h
    push_cast
    linarith

/-- Transport of real-exponent hypercontractivity along an equivalence. -/
theorem isHyperR_equiv {X X' : Type*} [Fintype X] [Fintype X'] (e : X ≃ X') {w : X → X → ℝ}
    {w' : X' → X' → ℝ} (hw : ∀ a b, w' (e a) (e b) = w a b) {q : ℝ} (h : IsHyperR w q) :
    IsHyperR w' q := by
  intro f'
  have hk : ∀ a, kop w' f' (e a) = kop w (f' ∘ e) a := fun a ↦ by
    unfold kop
    rw [← e.sum_comp]
    exact sum_congr rfl fun b _ ↦ by rw [hw]; rfl
  have havg : ∀ g : X' → ℝ, avg g = avg (g ∘ e) := fun g ↦ by
    unfold avg
    rw [Fintype.card_congr e, ← e.sum_comp]
    rfl
  rw [havg, havg (fun x ↦ ‖f' x‖ ^ 2)]
  have := h (f' ∘ e)
  simp only [Function.comp_def, hk] at this ⊢
  exact this

/-- The noise kernel on `{±1}^n` is hypercontractive at a real exponent `q ≥ 2`. -/
theorem isHyperR_wn {q : ℝ} (hq : 2 ≤ q) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ^ 2 * (q - 1) ≤ 1)
    (n : ℕ) : IsHyperR (wn ρ n) q := by
  induction n with
  | zero =>
    intro f
    have hx : ∀ x y : Fin 0 → Bool, x = y := fun x y ↦ funext fun i ↦ i.elim0
    have hk : ∀ x, kop (wn ρ 0) f x = f x := fun x ↦ by
      unfold kop wn
      simp only [Finset.univ_eq_empty, Finset.prod_empty, Complex.ofReal_one, one_mul]
      rw [Fintype.sum_eq_single x fun y hy ↦ absurd (hx y x) hy]
    simp only [hk, avg]
    have hc : Fintype.card (Fin 0 → Bool) = 1 := by simp
    rw [hc, Fintype.sum_eq_single (fun i ↦ i.elim0) fun y hy ↦ absurd (hx y _) hy,
      Fintype.sum_eq_single (fun i ↦ i.elim0) fun y hy ↦ absurd (hx y _) hy]
    simp only [Nat.cast_one, inv_one, one_mul]
    rw [sq_rpow_half (norm_nonneg _)]
  | succ n ih =>
    have hw : ∀ a b, wn ρ (n + 1) (Fin.consEquiv (fun _ ↦ Bool) a)
        (Fin.consEquiv (fun _ ↦ Bool) b) = tensorK (w1 ρ) (wn ρ n) a b := by
      intro a b
      rw [wn, Fin.prod_univ_succ, tensorK, wn]
      simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    exact isHyperR_equiv (Fin.consEquiv fun _ ↦ Bool) hw
      (isHyperR_tensor hq (isHyperR_w1 hq hρ0 hρ) ih)

variable {n : ℕ}

/-- **Hypercontractivity on the cube for Walsh degree `≤ m`, real exponent `q ≥ 2`.** -/
theorem hyper_walsh_deg_rpow {q : ℝ} (hq : 2 ≤ q) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : ρ ^ 2 * (q - 1) ≤ 1) {m : ℕ} (f : (Fin n → Bool) → ℂ)
    (hf : ∀ S, m < S.card → coeff f S = 0) :
    (avg fun x ↦ ‖f x‖ ^ q) ≤ (((ρ ^ 2)⁻¹) ^ m * avg fun x ↦ ‖f x‖ ^ 2) ^ (q / 2) := by
  have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith
  set c : Finset (Fin n) → ℂ := fun S ↦ ((ρ : ℂ) ^ S.card)⁻¹ * coeff f S with hc
  set g : (Fin n → Bool) → ℂ := fun y ↦ ∑ S, c S * chi S y with hg
  have hfg : ∀ x, kop (wn ρ n) g x = f x := by
    intro x
    rw [hg, kop_wn_sum, eq_sum_coeff f x]
    refine sum_congr rfl fun S _ ↦ ?_
    have : (ρ : ℂ) ^ S.card ≠ 0 := pow_ne_zero _ (by exact_mod_cast hρ0.ne')
    rw [hc]
    field_simp
  have hgnorm : (avg fun x ↦ ‖g x‖ ^ 2) ≤ ((ρ ^ 2)⁻¹) ^ m * avg fun x ↦ ‖f x‖ ^ 2 := by
    rw [hg, avg_normSq_sum, avg_normSq_eq, mul_sum]
    refine sum_le_sum fun S _ ↦ ?_
    rcases le_or_gt S.card m with hS | hS
    · rw [hc, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0.le,
        mul_pow, inv_pow, ← pow_mul, show ρ ^ (S.card * 2) = (ρ ^ 2) ^ S.card by ring, ← inv_pow]
      gcongr
      · exact one_le_inv₀ (by positivity) |>.mpr hρ2
    · simp only [hc, hf S hS, mul_zero, norm_zero]
      norm_num
  have h := isHyperR_wn hq hρ0.le hρ n g
  simp only [hfg] at h
  exact h.trans (Real.rpow_le_rpow (avg_nonneg fun x ↦ by positivity) hgnorm (by linarith))

/-- **Hypercontractivity on the cube for polynomial functions of degree `≤ m`**, real exponent
`q ≥ 2`. -/
theorem hyper_cube_poly_rpow {q : ℝ} (hq : 2 ≤ q) {m : ℕ} {f : (Fin n → ℝ) → ℂ}
    (hf : f ∈ polyFns (Fin n → ℝ) m) :
    (avg fun x ↦ ‖f (cubePt x)‖ ^ q) ≤
      ((q - 1) ^ m * avg fun x ↦ ‖f (cubePt x)‖ ^ 2) ^ (q / 2) := by
  have hq1 : (0 : ℝ) < q - 1 := by linarith
  set ρ : ℝ := (Real.sqrt (q - 1))⁻¹ with hρ
  have hs : Real.sqrt (q - 1) ^ 2 = q - 1 := Real.sq_sqrt hq1.le
  have hρ0 : 0 < ρ := inv_pos.mpr (Real.sqrt_pos.mpr hq1)
  have hρ2 : ρ ^ 2 = (q - 1)⁻¹ := by rw [hρ, inv_pow, hs]
  have h := hyper_walsh_deg_rpow hq hρ0 (by rw [hρ2, inv_mul_cancel₀ hq1.ne'])
    (fun x ↦ f (cubePt x)) (walshDeg_of_mem hf)
  rwa [hρ2, inv_inv] at h

end WaveTurbulence.Hyper
