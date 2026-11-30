/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.HyperTensor
public import WaveTurbulence.HyperTwoPoint

/-!
# Hypercontractivity on the discrete cube

A step in the proof of Gaussian hypercontractivity (Lemma A.2 of the paper), which passes from the
discrete cube to the Gaussian measure by a central limit argument.

On the cube `{±1}^n` (encoded as `Fin n → Bool` with `sgn`) with the uniform measure:

* `isHyper_w1`, `isHyper_wn`: the noise kernel `∏_i (1 + ρ x_i y_i)/2` is `p`-hypercontractive
  for `ρ ≥ 0`, `ρ²(2p-1) ≤ 1`;
* Walsh characters `chi S x = ∏_{i ∈ S} x_i`, coefficients `coeff f S`, the expansion
  `f = ∑_S coeff f S · chi S`, orthogonality, Parseval, and `T_ρ chi S = ρ^{|S|} chi S`;
* `hyper_walsh_deg`: if `coeff f S = 0` for `|S| > m`, then
  `avg |f|^{2p} ≤ ((2p-1)^m avg |f|²)^p`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence.Hyper

open Finset

/-- The sign `±1` of a bit. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem sgn_true : sgn true = 1 := rfl

@[simp] theorem sgn_false : sgn false = -1 := rfl

theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp

/-- The one-bit noise kernel `(1 + ρ x y)/2`. -/
def w1 (ρ : ℝ) (a b : Bool) : ℝ := (1 + ρ * sgn a * sgn b) / 2

theorem isHyper_w1 {p : ℕ} (hp : 1 ≤ p) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ^ 2 * (2 * p - 1) ≤ 1) :
    IsHyper (w1 ρ) p := by
  have hp1 : (1 : ℝ) ≤ 2 * p - 1 := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hρ1 : ρ ≤ 1 := by nlinarith
  refine isHyper_of_nonneg (fun a b ↦ ?_) fun f hf ↦ ?_
  · unfold w1
    cases a <;> cases b <;> simp <;> linarith
  · have h := two_point hp hρ ((f true + f false) / 2) ((f true - f false) / 2)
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
    rw [e3]
    unfold avg
    rw [Fintype.sum_bool, e1, e2, Fintype.card_bool]
    push_cast
    linarith

/-- Transport of hypercontractivity along an equivalence. -/
theorem isHyper_equiv {X X' : Type*} [Fintype X] [Fintype X'] (e : X ≃ X') {w : X → X → ℝ}
    {w' : X' → X' → ℝ} (hw : ∀ a b, w' (e a) (e b) = w a b) {p : ℕ} (h : IsHyper w p) :
    IsHyper w' p := by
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

/-- The noise kernel on the cube `{±1}^n`. -/
def wn (ρ : ℝ) (n : ℕ) (x y : Fin n → Bool) : ℝ := ∏ i, w1 ρ (x i) (y i)

theorem isHyper_wn {p : ℕ} (hp : 1 ≤ p) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ^ 2 * (2 * p - 1) ≤ 1)
    (n : ℕ) : IsHyper (wn ρ n) p := by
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
    simp only [Nat.cast_one, inv_one, one_mul, ← pow_mul]
    exact le_rfl
  | succ n ih =>
    have hw : ∀ a b, wn ρ (n + 1) (Fin.consEquiv (fun _ ↦ Bool) a)
        (Fin.consEquiv (fun _ ↦ Bool) b) = tensorK (w1 ρ) (wn ρ n) a b := by
      intro a b
      rw [wn, Fin.prod_univ_succ, tensorK, wn]
      simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    exact isHyper_equiv (Fin.consEquiv fun _ ↦ Bool) hw
      (isHyper_tensor hp (isHyper_w1 hp hρ0 hρ) ih)

/-! ### Walsh characters -/

variable {n : ℕ}

/-- The Walsh character `χ_S(x) = ∏_{i ∈ S} x_i`. -/
def chi (S : Finset (Fin n)) (x : Fin n → Bool) : ℂ := ∏ i ∈ S, (sgn (x i) : ℂ)

/-- The Walsh coefficient `f̂(S) = avg (f χ_S)`. -/
def coeff (f : (Fin n → Bool) → ℂ) (S : Finset (Fin n)) : ℂ :=
  ((2 : ℂ) ^ n)⁻¹ * ∑ x, f x * chi S x

theorem card_cube : Fintype.card (Fin n → Bool) = 2 ^ n := by simp

theorem sgn_mul_self_complex (b : Bool) : (sgn b : ℂ) * sgn b = 1 := by
  rw [← Complex.ofReal_mul, sgn_mul_self, Complex.ofReal_one]

theorem sum_chi_mul (x y : Fin n → Bool) :
    ∑ S : Finset (Fin n), chi S x * chi S y = if x = y then (2 : ℂ) ^ n else 0 := by
  have h : ∀ S : Finset (Fin n), chi S x * chi S y = ∏ i ∈ S, ((sgn (x i) : ℂ) * sgn (y i)) :=
    fun S ↦ by rw [chi, chi, ← prod_mul_distrib]
  simp only [h]
  rw [← powerset_univ, ← prod_one_add]
  split_ifs with hxy
  · subst hxy
    simp only [sgn_mul_self_complex]
    rw [prod_const, card_univ, Fintype.card_fin]
    norm_num
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hc
      push Not at hc
      exact hxy (funext hc)
    refine prod_eq_zero (mem_univ i) ?_
    cases hx : x i <;> cases hy : y i <;> simp_all

/-- **Walsh expansion.** -/
theorem eq_sum_coeff (f : (Fin n → Bool) → ℂ) (x : Fin n → Bool) :
    f x = ∑ S, coeff f S * chi S x := by
  symm
  calc ∑ S, coeff f S * chi S x = ∑ y, ((2 : ℂ) ^ n)⁻¹ * f y * ∑ S, chi S y * chi S x := by
        unfold coeff
        simp_rw [mul_sum, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun y _ ↦ sum_congr rfl fun S _ ↦ by ring
    _ = f x := by
        simp_rw [sum_chi_mul]
        rw [Fintype.sum_eq_single x fun y hy ↦ by rw [ite_eq_right hy, mul_zero],
          ite_eq_left rfl]
        field_simp

theorem sum_chi_mul_chi (S T : Finset (Fin n)) :
    ∑ x, chi S x * chi T x = if S = T then (2 : ℂ) ^ n else 0 := by
  have h : ∀ x : Fin n → Bool, chi S x * chi T x =
      ∏ i, ((if i ∈ S then (sgn (x i) : ℂ) else 1) * (if i ∈ T then (sgn (x i) : ℂ) else 1)) := by
    intro x
    rw [prod_mul_distrib, prod_ite_mem, prod_ite_mem, univ_inter, univ_inter]
    rfl
  simp only [h]
  rw [← Fintype.prod_sum (fun i b ↦ (if i ∈ S then (sgn b : ℂ) else 1) *
    (if i ∈ T then (sgn b : ℂ) else 1))]
  have hfac : ∀ i : Fin n, ∑ b : Bool, (if i ∈ S then (sgn b : ℂ) else 1) *
      (if i ∈ T then (sgn b : ℂ) else 1) = if (i ∈ S ↔ i ∈ T) then 2 else 0 := by
    intro i
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT, one_add_one_eq_two]
  simp only [hfac]
  split_ifs with hST
  · subst hST
    simp
  · obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ S ↔ i ∈ T) := by
      by_contra hc
      push Not at hc
      exact hST (Finset.ext hc)
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

/-- The Walsh coefficients of a Walsh sum. -/
theorem coeff_sum (c : Finset (Fin n) → ℂ) (T : Finset (Fin n)) :
    coeff (fun x ↦ ∑ S, c S * chi S x) T = c T := by
  unfold coeff
  simp_rw [sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, sum_chi_mul_chi]
  rw [Fintype.sum_eq_single T fun S hS ↦ by rw [ite_eq_right hS, mul_zero], ite_eq_left rfl]
  field_simp

theorem conj_chi (S : Finset (Fin n)) (x : Fin n → Bool) : starRingEnd ℂ (chi S x) = chi S x := by
  unfold chi
  rw [map_prod]
  exact prod_congr rfl fun i _ ↦ Complex.conj_ofReal _

/-- **Parseval** for a Walsh sum. -/
theorem avg_normSq_sum (c : Finset (Fin n) → ℂ) :
    (avg fun x ↦ ‖∑ S, c S * chi S x‖ ^ 2) = ∑ S, ‖c S‖ ^ 2 := by
  have hz : ∀ z : ℂ, (‖z‖ ^ 2 : ℝ) = (z * starRingEnd ℂ z).re := fun z ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have key : ∑ x, (∑ S, c S * chi S x) * starRingEnd ℂ (∑ S, c S * chi S x) =
      (2 : ℂ) ^ n * ∑ S, c S * starRingEnd ℂ (c S) := by
    simp_rw [map_sum, map_mul, conj_chi, sum_mul_sum]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun S _ ↦ ?_
    rw [sum_comm]
    have : ∀ T, ∑ x, c S * chi S x * (starRingEnd ℂ (c T) * chi T x) =
        c S * starRingEnd ℂ (c T) * ∑ x, chi S x * chi T x := fun T ↦ by
      rw [mul_sum]
      exact sum_congr rfl fun x _ ↦ by ring
    simp_rw [this, sum_chi_mul_chi]
    rw [Fintype.sum_eq_single S fun T hT ↦ by rw [ite_eq_right (Ne.symm hT), mul_zero],
      ite_eq_left rfl]
    ring
  unfold avg
  simp_rw [hz]
  rw [← Complex.re_sum, key, card_cube]
  have h2 : ((2 : ℂ) ^ n) = ((2 ^ n : ℕ) : ℝ) := by push_cast; rfl
  rw [h2, Complex.re_ofReal_mul, Complex.re_sum, ← mul_assoc, inv_mul_cancel₀ (by positivity),
    one_mul]

/-- Parseval for an arbitrary function. -/
theorem avg_normSq_eq (f : (Fin n → Bool) → ℂ) :
    (avg fun x ↦ ‖f x‖ ^ 2) = ∑ S, ‖coeff f S‖ ^ 2 := by
  rw [← avg_normSq_sum]
  congr 1
  funext x
  rw [← eq_sum_coeff]

/-- `T_ρ χ_S = ρ^{|S|} χ_S`. -/
theorem kop_wn_chi (ρ : ℝ) (S : Finset (Fin n)) (x : Fin n → Bool) :
    kop (wn ρ n) (chi S) x = (ρ : ℂ) ^ S.card * chi S x := by
  unfold kop wn
  have h : ∀ y : Fin n → Bool, ((∏ i, w1 ρ (x i) (y i) : ℝ) : ℂ) * chi S y =
      ∏ i, ((w1 ρ (x i) (y i) : ℂ) * (if i ∈ S then (sgn (y i) : ℂ) else 1)) := by
    intro y
    rw [prod_mul_distrib, prod_ite_mem, univ_inter, Complex.ofReal_prod]
    rfl
  simp only [h]
  rw [← Fintype.prod_sum (fun i b ↦ (w1 ρ (x i) b : ℂ) * (if i ∈ S then (sgn b : ℂ) else 1))]
  have hfac : ∀ i : Fin n, ∑ b : Bool, (w1 ρ (x i) b : ℂ) * (if i ∈ S then (sgn b : ℂ) else 1) =
      if i ∈ S then (ρ : ℂ) * sgn (x i) else 1 := by
    intro i
    by_cases hS : i ∈ S
    · simp only [hS, ite_true, Fintype.sum_bool, w1, sgn_true, sgn_false]
      push_cast
      cases x i <;> simp <;> ring
    · simp only [hS, ite_false, Fintype.sum_bool, w1, sgn_true, sgn_false]
      push_cast
      ring
  simp only [hfac]
  rw [prod_ite_mem, univ_inter, prod_mul_distrib, prod_const]
  rfl

/-- `T_ρ` of a Walsh sum. -/
theorem kop_wn_sum (ρ : ℝ) (c : Finset (Fin n) → ℂ) (x : Fin n → Bool) :
    kop (wn ρ n) (fun y ↦ ∑ S, c S * chi S y) x = ∑ S, c S * ((ρ : ℂ) ^ S.card * chi S x) := by
  unfold kop
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [← kop_wn_chi, kop, mul_sum]
  exact sum_congr rfl fun y _ ↦ by ring

/-- **Hypercontractivity on the cube for Walsh degree `≤ m`.** -/
theorem hyper_walsh_deg {p : ℕ} (hp : 1 ≤ p) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : ρ ^ 2 * (2 * p - 1) ≤ 1) {m : ℕ} (f : (Fin n → Bool) → ℂ)
    (hf : ∀ S, m < S.card → coeff f S = 0) :
    (avg fun x ↦ ‖f x‖ ^ (2 * p)) ≤ (((ρ ^ 2)⁻¹) ^ m * avg fun x ↦ ‖f x‖ ^ 2) ^ p := by
  have hp1 : (1 : ℝ) ≤ 2 * p - 1 := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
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
  have h := isHyper_wn hp hρ0.le hρ n g
  simp only [hfg] at h
  exact h.trans (pow_le_pow_left₀ (avg_nonneg fun x ↦ by positivity) hgnorm p)

end WaveTurbulence.Hyper
