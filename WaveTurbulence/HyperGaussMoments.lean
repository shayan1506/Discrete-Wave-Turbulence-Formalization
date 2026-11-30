/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.HyperPoly
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Moments of the standard Gaussian and normalized Gaussian sums

A step in the proof of Gaussian hypercontractivity (Lemma A.2 of the paper), which passes from the
discrete cube to the Gaussian measure by a central limit argument.

* `gMom n = ∫ t^n dγ₁`: `gMom 0 = 1`, `gMom 2 = 1`, `gMom n = 0` for odd `n`;
* `map_scaledSum`: `K^{-1/2} ∑_{j<K} g_j` is standard Gaussian for i.i.d. standard `g_j`;
* `map_blockSum`: blockwise, `(K^{-1/2} ∑_j z_{ij})_i` maps `γ_{N×K}` to `γ_N`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence.Hyper

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

/-- The standard Gaussian on `ℝ`. -/
abbrev g1 : Measure ℝ := gaussianReal 0 1

/-- The moments `∫ t^n dγ₁`. -/
def gMom (n : ℕ) : ℝ := ∫ t, t ^ n ∂g1

theorem integrable_pow_g1 (n : ℕ) : Integrable (fun t : ℝ ↦ t ^ n) g1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h := (memLp_id_gaussianReal (μ := 0) (v := 1) (n : ℝ≥0)).integrable_norm_pow hn.ne'
    refine h.mono' (by fun_prop) (Filter.Eventually.of_forall fun t ↦ ?_)
    simp [norm_pow]

theorem gMom_zero : gMom 0 = 1 := by simp [gMom]

theorem gMom_two : gMom 2 = 1 := by
  have h := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id.aemeasurable] at h
  simp only [id, integral_id_gaussianReal, sub_zero, NNReal.coe_one] at h
  exact h

theorem gMom_odd {n : ℕ} (hn : Odd n) : gMom n = 0 := by
  have h : gMom n = -gMom n := by
    unfold gMom
    conv_lhs => rw [← show g1.map (fun x ↦ -x) = g1 by rw [gaussianReal_map_neg, neg_zero]]
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp only [hn.neg_pow]
    exact integral_neg _
  linarith

/-- `K^{-1/2} ∑_{j<K} g_j` is standard Gaussian. -/
theorem map_scaledSum {K : ℕ} (hK : 1 ≤ K) :
    (Measure.pi fun _ : Fin K ↦ g1).map (fun z ↦ (Real.sqrt K)⁻¹ * ∑ j, z j) = g1 := by
  have hsum : (Measure.pi fun _ : Fin K ↦ g1).map (fun z ↦ ∑ j, z j) = gaussianReal 0 K := by
    apply Measure.ext_of_charFun
    rw [charFun_map_sum_pi_eq_prod]
    funext t
    simp only [Finset.prod_apply, charFun_gaussianReal, prod_const, card_univ, Fintype.card_fin,
      ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  rw [show (fun z : Fin K → ℝ ↦ (Real.sqrt K)⁻¹ * ∑ j, z j) =
      (fun x ↦ (Real.sqrt K)⁻¹ * x) ∘ fun z ↦ ∑ j, z j from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), hsum, gaussianReal_map_const_mul, mul_zero]
  congr 1
  ext
  simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_natCast, NNReal.coe_one, inv_pow,
    Real.sq_sqrt hK0.le]
  field_simp

/-- The product Gaussian on `ℝ^{N×K}` (curried). -/
abbrev gZ (N K : ℕ) : Measure (Fin N → Fin K → ℝ) := Measure.pi fun _ ↦ Measure.pi fun _ ↦ g1

/-- The product Gaussian on `ℝ^N`. -/
abbrev gN (N : ℕ) : Measure (Fin N → ℝ) := Measure.pi fun _ ↦ g1

/-- The block sums `(K^{-1/2} ∑_j z_{ij})_i`. -/
def blockSum (N K : ℕ) : (Fin N → Fin K → ℝ) →ₗ[ℝ] (Fin N → ℝ) where
  toFun z i := (Real.sqrt K)⁻¹ * ∑ j, z i j
  map_add' z w := by
    funext i
    simp only [Pi.add_apply, sum_add_distrib, mul_add]
  map_smul' c z := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring

theorem blockSum_apply (N K : ℕ) (z : Fin N → Fin K → ℝ) (i : Fin N) :
    blockSum N K z i = (Real.sqrt K)⁻¹ * ∑ j, z i j := rfl

/-- **Block sums of i.i.d. standard Gaussians are i.i.d. standard Gaussians.** -/
theorem map_blockSum (N : ℕ) {K : ℕ} (hK : 1 ≤ K) : (gZ N K).map (blockSum N K) = gN N := by
  have h : ⇑(blockSum N K) = fun z i ↦ (fun w : Fin K → ℝ ↦ (Real.sqrt K)⁻¹ * ∑ j, w j) (z i) :=
    rfl
  have : ∀ _ : Fin N, SigmaFinite ((Measure.pi fun _ : Fin K ↦ g1).map
      (fun w ↦ (Real.sqrt K)⁻¹ * ∑ j, w j)) := fun _ ↦ by
    rw [map_scaledSum hK]
    infer_instance
  have hm := Measure.pi_map_pi (μ := fun _ : Fin N ↦ Measure.pi fun _ : Fin K ↦ g1)
    (f := fun _ w ↦ (Real.sqrt K)⁻¹ * ∑ j, w j) (fun _ ↦ by fun_prop)
  simp only [map_scaledSum hK] at hm
  rw [h]
  exact hm

end WaveTurbulence.Hyper
