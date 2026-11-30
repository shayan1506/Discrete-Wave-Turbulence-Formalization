/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.SignedIsserlis
public import WaveTurbulence.SobolevW11Char
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# A product Gaussian probability space for initial data

Building blocks for explicit Gaussian initial data as in eq. (1.6). They are used to show that
Example 1.2 satisfies the hypotheses of Theorem 1.1 (`WaveTurbulence.Paper.ExampleWitness`).

* A standard proper complex Gaussian pair on `ℝ⁴` with its standard Gaussian measure:
  `Z^η = (x_{a η} + i x_{b η})/√2` has mean zero (`witAux_integral_Z`) and second moments
  `E[(Z^η)^ι (Z^{η'})^{ι'}] = δ_{ι+ι',0} δ_{ηη'}` (`witAux_cov`).
* A lattice frequency in a ball lies in a finite box (`witAux_mem_box`).
* The sample space `Ω = (ℤ^d → ℝ⁴)` with the product of standard Gaussians (`infinitePi`); the
  coordinates at distinct lattice points are independent (`witAux_integral_eval`,
  `witAux_integral_eval_mul`).
-/

@[expose] public section

open WaveTurbulence MeasureTheory ProbabilityTheory Finset Torus
open scoped ENNReal ComplexConjugate RealInnerProductSpace

noncomputable section

set_option autoImplicit false

namespace WaveTurbulence.BumpWitness

/-! ## A standard proper complex Gaussian pair on `ℝ⁴` -/

/-- `ℝ⁴`. -/
abbrev witAux_E := EuclideanSpace ℝ (Fin 4)

/-- The standard basis of `ℝ⁴`. -/
def witAux_e (i : Fin 4) : witAux_E := EuclideanSpace.single i 1

/-- Real-part coordinates. -/
def witAux_ia : Fin 2 → Fin 4 := ![0, 2]

/-- Imaginary-part coordinates. -/
def witAux_ib : Fin 2 → Fin 4 := ![1, 3]

/-- The coordinate `x ↦ x_i`, as a complex number. -/
def witAux_coordC (i : Fin 4) : witAux_E →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (innerSL ℝ (witAux_e i))

/-- `Z^η(x) = (x_{a η} + i x_{b η}) / √2`. -/
def witAux_Z (η : Fin 2) : witAux_E →L[ℝ] ℂ :=
  ((Real.sqrt 2)⁻¹ : ℝ) •
    (witAux_coordC (witAux_ia η) + (Complex.I : ℂ) • witAux_coordC (witAux_ib η))

lemma witAux_Z_apply (η : Fin 2) (x : witAux_E) :
    witAux_Z η x = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      ((⟪witAux_e (witAux_ia η), x⟫ : ℂ) + Complex.I * ⟪witAux_e (witAux_ib η), x⟫) := by
  simp [witAux_Z, witAux_coordC, Complex.real_smul]
  ring

lemma witAux_memLp_inner (u : witAux_E) :
    MemLp (fun x ↦ ⟪u, x⟫) 2 (stdGaussian witAux_E) :=
  (IsGaussian.memLp_two_id (μ := stdGaussian witAux_E)).continuousLinearMap_comp (innerSL ℝ u)

lemma witAux_integrable_inner_mul (u v : witAux_E) :
    Integrable (fun x ↦ ⟪u, x⟫ * ⟪v, x⟫) (stdGaussian witAux_E) :=
  (witAux_memLp_inner u).integrable_mul (witAux_memLp_inner v)

lemma witAux_cov_std (u v : witAux_E) :
    ∫ x, ⟪u, x⟫ * ⟪v, x⟫ ∂(stdGaussian witAux_E) = ⟪u, v⟫ := by
  have h := covarianceBilin_apply (μ := stdGaussian witAux_E) IsGaussian.memLp_two_id u v
  have h0 : (stdGaussian witAux_E)[id] = 0 := by
    simp
  rw [covarianceBilin_stdGaussian, h0] at h
  simp only [sub_zero] at h
  rw [← h]
  exact innerSL_apply_apply ℝ u v

lemma witAux_inner_e (i j : Fin 4) : ⟪witAux_e i, witAux_e j⟫ = if i = j then 1 else 0 := by
  simp [witAux_e, EuclideanSpace.inner_single_left, PiLp.single_apply]

lemma witAux_norm_e (i : Fin 4) : ‖witAux_e i‖ = 1 := by
  simp [witAux_e]

lemma witAux_signConj_Z (ι : ℤˣ) (η : Fin 2) (x : witAux_E) :
    signConj ι (witAux_Z η x) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      ((⟪witAux_e (witAux_ia η), x⟫ : ℂ) +
        ((ι : ℤ) : ℂ) * Complex.I * ⟪witAux_e (witAux_ib η), x⟫) := by
  rcases Int.units_eq_one_or ι with rfl | rfl
  · simp [signConj, witAux_Z_apply]
  · have hne : ((-1 : ℤˣ) = 1) ↔ False := by decide
    simp only [signConj, witAux_Z_apply, hne, ite_false]
    rw [map_mul, Complex.conj_ofReal]
    congr 1
    apply Complex.ext <;> simp

/-- The second moments of `Z^η` and its conjugate, in coordinates. -/
lemma witAux_integral_cov_formula (ι ι' : ℤˣ) (η η' : Fin 2) :
    ∫ x, signConj ι (witAux_Z η x) * signConj ι' (witAux_Z η' x) ∂(stdGaussian witAux_E) =
      (1 / 2 : ℂ) * ((⟪witAux_e (witAux_ia η), witAux_e (witAux_ia η')⟫ : ℂ) -
        ((ι : ℤ) : ℂ) * ((ι' : ℤ) : ℂ) * ⟪witAux_e (witAux_ib η), witAux_e (witAux_ib η')⟫ +
        Complex.I * (((ι' : ℤ) : ℂ) * ⟪witAux_e (witAux_ia η), witAux_e (witAux_ib η')⟫ +
          ((ι : ℤ) : ℂ) * ⟪witAux_e (witAux_ib η), witAux_e (witAux_ia η')⟫)) := by
  simp only [witAux_signConj_Z]
  set σ : ℂ := ((ι : ℤ) : ℂ)
  set σ' : ℂ := ((ι' : ℤ) : ℂ)
  set a := witAux_e (witAux_ia η)
  set b := witAux_e (witAux_ib η)
  set a' := witAux_e (witAux_ia η')
  set b' := witAux_e (witAux_ib η')
  have hs2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast; ring
  have hexp : ∀ x : witAux_E,
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((⟪a, x⟫ : ℂ) + σ * Complex.I * ⟪b, x⟫) *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((⟪a', x⟫ : ℂ) + σ' * Complex.I * ⟪b', x⟫)) =
      (1 / 2 : ℂ) * (((⟪a, x⟫ * ⟪a', x⟫ : ℝ) : ℂ) - σ * σ' * ((⟪b, x⟫ * ⟪b', x⟫ : ℝ) : ℂ) +
        Complex.I * (σ' * ((⟪a, x⟫ * ⟪b', x⟫ : ℝ) : ℂ) + σ * ((⟪b, x⟫ * ⟪a', x⟫ : ℝ) : ℂ))) := by
    intro x
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc _ = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
          (((⟪a, x⟫ : ℂ) + σ * Complex.I * ⟪b, x⟫) *
            ((⟪a', x⟫ : ℂ) + σ' * Complex.I * ⟪b', x⟫)) := by
          ring
      _ = _ := by
        rw [hs2]
        push_cast
        linear_combination (1 / 2 : ℂ) * σ * σ' * (⟪b, x⟫ : ℂ) * (⟪b', x⟫ : ℂ) * hI
  simp_rw [hexp]
  have i1 := witAux_integrable_inner_mul a a'
  have i2 := witAux_integrable_inner_mul b b'
  have i3 := witAux_integrable_inner_mul a b'
  have i4 := witAux_integrable_inner_mul b a'
  rw [integral_const_mul, integral_add, integral_sub, integral_const_mul, integral_const_mul,
    integral_add, integral_const_mul, integral_const_mul]
  · simp only [integral_complex_ofReal, witAux_cov_std]
  all_goals first
    | exact i1.ofReal
    | exact (i2.ofReal).const_mul _
    | exact (i3.ofReal).const_mul _
    | exact (i4.ofReal).const_mul _
    | exact (i1.ofReal).sub ((i2.ofReal).const_mul _)
    | exact (((i3.ofReal).const_mul _).add ((i4.ofReal).const_mul _)).const_mul _

/-- `(Z^0, Z^1)` is a standard proper complex Gaussian pair:
`E[(Z^η)^ι (Z^{η'})^{ι'}] = δ_{ι+ι',0} δ_{ηη'}`. -/
lemma witAux_cov (ι ι' : ℤˣ) (η η' : Fin 2) :
    ∫ x, signConj ι (witAux_Z η x) * signConj ι' (witAux_Z η' x) ∂(stdGaussian witAux_E) =
      if ι' = -ι ∧ η = η' then 1 else 0 := by
  rw [witAux_integral_cov_formula]
  have h1 : ((-1 : ℤˣ) = 1) ↔ False := by decide
  have h2 : ((1 : ℤˣ) = -1) ↔ False := by decide
  rcases Int.units_eq_one_or ι with rfl | rfl <;>
    rcases Int.units_eq_one_or ι' with rfl | rfl <;>
    fin_cases η <;> fin_cases η' <;>
    simp [witAux_inner_e, witAux_norm_e, witAux_ia, witAux_ib, h1, h2] <;> norm_num

lemma witAux_integral_Z (η : Fin 2) : ∫ x, witAux_Z η x ∂(stdGaussian witAux_E) = 0 := by
  have h := ContinuousLinearMap.integral_comp_comm (witAux_Z η)
    (IsGaussian.integrable_id (μ := stdGaussian witAux_E))
  simpa using h

lemma witAux_continuous_signConj (ι : ℤˣ) : Continuous (signConj ι) := by
  by_cases h : ι = 1
  · have : signConj ι = id := by funext z; simp [signConj, h]
    rw [this]; exact continuous_id
  · have : signConj ι = conj := by funext z; simp [signConj, h]
    rw [this]; exact Complex.continuous_conj

lemma witAux_signConj_ofReal_mul (ι : ℤˣ) (c : ℝ) (z : ℂ) :
    signConj ι ((c : ℂ) * z) = (c : ℂ) * signConj ι z := by
  by_cases h : ι = 1 <;> simp [signConj, h]

lemma witAux_integral_signConj (ι : ℤˣ) (c : ℝ) (η : Fin 2) :
    ∫ x, signConj ι ((c : ℂ) * witAux_Z η x) ∂(stdGaussian witAux_E) = 0 := by
  simp only [witAux_signConj_ofReal_mul]
  rw [integral_const_mul]
  by_cases h : ι = 1
  · simp [signConj, h, witAux_integral_Z]
  · simp only [signConj, h, ite_false]
    rw [integral_conj, witAux_integral_Z, map_zero, mul_zero]

variable {d : ℕ} {R : ℝ}

/-! ## Finitely many lattice frequencies in a ball -/

lemma witAux_mem_box {L : ℝ} (hL : 0 < L) {r : ℝ} {n : Fin d → ℤ} (hn : ‖freq L n‖ ≤ r) :
    n ∈ Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-⌈L * r⌉) ⌈L * r⌉ := by
  have hj : ∀ j, |(n j : ℝ)| ≤ L * r := by
    intro j
    have h1 : ‖freq L n j‖ ≤ ‖freq L n‖ := norm_le_pi_norm _ j
    have h2 : ‖freq L n j‖ = |(n j : ℝ)| / L := by
      simp [freq, Real.norm_eq_abs, abs_of_pos hL]
    rw [h2, div_le_iff₀ hL] at h1
    nlinarith [mul_le_mul_of_nonneg_right hn hL.le]
  rw [Fintype.mem_piFinset]
  intro j
  rw [Finset.mem_Icc]
  constructor
  · have := hj j
    rw [abs_le] at this
    have hc := Int.le_ceil (L * r)
    have : ((-⌈L * r⌉ : ℤ) : ℝ) ≤ n j := by push_cast; linarith
    exact_mod_cast this
  · have := hj j
    rw [abs_le] at this
    have hc := Int.le_ceil (L * r)
    have : (n j : ℝ) ≤ ((⌈L * r⌉ : ℤ) : ℝ) := by linarith
    exact_mod_cast this

/-! ## The Gaussian model -/

/-- The sample space: one copy of `ℝ⁴` per lattice point. -/
abbrev witAux_Ω (d : ℕ) := (Fin d → ℤ) → witAux_E

/-- The product of standard Gaussians. -/
def witAux_P (d : ℕ) : Measure (witAux_Ω d) :=
  Measure.infinitePi fun _ ↦ stdGaussian witAux_E

instance witAux_isProbabilityMeasure_P : IsProbabilityMeasure (witAux_P d) := by
  unfold witAux_P; infer_instance

lemma witAux_integral_eval (k : Fin d → ℤ) (g : witAux_E → ℂ) (hg : Continuous g) :
    ∫ ω, g (ω k) ∂(witAux_P d) = ∫ x, g x ∂(stdGaussian witAux_E) := by
  have h : (witAux_P d).map (fun ω ↦ ω k) = stdGaussian witAux_E :=
    Measure.infinitePi_map_eval _ k
  rw [← h, integral_map (measurable_pi_apply k).aemeasurable hg.aestronglyMeasurable]

lemma witAux_integral_eval_mul {a b : Fin d → ℤ} (hab : a ≠ b) (f g : witAux_E → ℂ)
    (hf : Continuous f) (hg : Continuous g) :
    ∫ ω, f (ω a) * g (ω b) ∂(witAux_P d) =
      (∫ x, f x ∂(stdGaussian witAux_E)) * ∫ x, g x ∂(stdGaussian witAux_E) := by
  have h : (witAux_P d).map (fun ω ↦ (ω a, ω b)) =
      (stdGaussian witAux_E).prod (stdGaussian witAux_E) :=
    Measure.infinitePi_map_eval_prod hab
  have hm : AEStronglyMeasurable (fun z : witAux_E × witAux_E ↦ f z.1 * g z.2)
      ((witAux_P d).map (fun ω ↦ (ω a, ω b))) :=
    ((hf.comp continuous_fst).mul (hg.comp continuous_snd)).aestronglyMeasurable
  rw [← integral_prod_mul, ← h, integral_map (by fun_prop) hm]

end WaveTurbulence.BumpWitness
