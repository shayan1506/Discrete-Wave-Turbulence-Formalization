/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.HyperGaussian
public import WaveTurbulence.Isserlis
public import WaveTurbulence.GaussianMoments
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Hypercontractivity for polynomials in a centred real Gaussian family

A step in the proof of Gaussian hypercontractivity (Lemma A.2 of the paper): the passage from the
standard Gaussian to a centred real Gaussian family, for even exponents.

Let `X = (X_i)_{i<N}` be a centred real Gaussian family with covariance matrix `Σ`. By Isserlis'
theorem, the polynomial moments of `X` coincide with those of the multivariate Gaussian
`𝒩(0, Σ)`, which is the image of the standard Gaussian `γ_N` under `√Σ`. Hence:

* `integral_poly_eq`: `E g(X) = ∫ g d𝒩(0,Σ)` for polynomial functions `g`;
* `hyper_gaussian_family`: for `f` a complex polynomial function of degree `≤ m` and `p ≥ 1`,
  `E|f(X)|^{2p} ≤ ((2p-1)^m E|f(X)|²)^p`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence.Hyper

open MeasureTheory ProbabilityTheory Finset
open scoped MatrixOrder Matrix.Norms.L2Operator

/-! ### Continuity and growth of polynomial functions -/

theorem continuous_polyBounded_of_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {D : ℕ} {g : E → ℂ} (hg : g ∈ polyFns E D) :
    Continuous g ∧ PolyBounded g := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨k, -, L, rfl⟩ := hg
    have hc : ∀ l, Continuous fun x ↦ (L l x : ℂ) := fun l ↦
      Complex.continuous_ofReal.comp (LinearMap.continuous_of_finiteDimensional (L l))
    refine ⟨continuous_finsetProd _ fun l _ ↦ hc l, ?_⟩
    refine PolyBounded.prod univ fun l _ ↦ ?_
    exact PolyBounded.clm (Complex.ofRealCLM.comp (LinearMap.toContinuousLinearMap (L l)))
  | zero => exact ⟨continuous_const, PolyBounded.const 0⟩
  | add f g _ _ hf hg => exact ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  | smul c f _ hf => exact ⟨continuous_const.mul hf.1, hf.2.const_mul c⟩

theorem integrable_poly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {V : Ω → E} (hV : HasGaussianLaw V P) {D : ℕ}
    {g : E → ℂ} (hg : g ∈ polyFns E D) : Integrable (fun ω ↦ g (V ω)) P :=
  integrable_comp_of_polyBounded hV (continuous_polyBounded_of_mem hg).1
    (continuous_polyBounded_of_mem hg).2

/-! ### Expansion of a product of linear functionals into monomials -/

theorem mono_expand {N k : ℕ} (L : Fin k → (Fin N → ℝ) →ₗ[ℝ] ℝ) :
    (fun y ↦ ∏ l, (L l y : ℂ)) =
      ∑ ι : Fin k → Fin N, ((∏ l, L l (Pi.single (ι l) 1) : ℝ) : ℂ) •
        fun y ↦ ((∏ l, y (ι l) : ℝ) : ℂ) := by
  set a : Fin k → Fin N → ℝ := fun l i ↦ L l (Pi.single i 1) with ha
  have hL : ∀ l (y : Fin N → ℝ), (L l y : ℂ) = ∑ i, (y i : ℂ) * (a l i : ℂ) := by
    intro l y
    conv_lhs => rw [show y = ∑ i, y i • (Pi.single i 1 : Fin N → ℝ) by
      funext j; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, ha]
  funext y
  simp_rw [hL]
  rw [Fintype.prod_sum (fun l i ↦ (y i : ℂ) * (a l i : ℂ)), Finset.sum_apply]
  refine sum_congr rfl fun ι _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_prod]
  rw [prod_mul_distrib]
  ring

theorem monomial_mem {N k : ℕ} (ι : Fin k → Fin N) :
    (fun y : Fin N → ℝ ↦ ((∏ l, y (ι l) : ℝ) : ℂ)) ∈ polyFns (Fin N → ℝ) k :=
  Submodule.subset_span ⟨k, le_rfl, fun l ↦ LinearMap.proj (R := ℝ) (ι l), by
    funext y
    simp⟩

/-! ### The covariance matrix -/

variable {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Fin N → Ω → ℝ}

/-- The covariance matrix `Σ_{ab} = E[X_a X_b]`. -/
def covMat (P : Measure Ω) (X : Fin N → Ω → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun a b ↦ ∫ ω, X a ω * X b ω ∂P

theorem integrable_mul_of_gaussian (hX : HasGaussianLaw (fun ω i ↦ X i ω) P) (a b : Fin N) :
    Integrable (fun ω ↦ X a ω * X b ω) P := by
  have h := (integrable_poly hX (monomial_mem ![a, b])).re
  simpa [Fin.prod_univ_two] using h

theorem posSemidef_covMat (hX : HasGaussianLaw (fun ω i ↦ X i ω) P) :
    (covMat P X).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · ext a b
    simp only [covMat, Matrix.conjTranspose_apply, star_trivial]
    simp only [mul_comm]
  · have hint := integrable_mul_of_gaussian hX
    have : star v ⬝ᵥ (covMat P X).mulVec v = ∫ ω, (∑ a, v a * X a ω) ^ 2 ∂P := by
      have hexp : ∀ ω, (∑ a, v a * X a ω) ^ 2 =
          ∑ a, ∑ b, (v a * v b) * (X a ω * X b ω) := fun ω ↦ by
        rw [sq, sum_mul_sum]
        exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring
      simp_rw [hexp]
      rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ (hint a b).const_mul _]
      simp only [star_trivial, dotProduct, Matrix.mulVec, covMat]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [integral_finsetSum _ fun b _ ↦ (hint a b).const_mul _, mul_sum]
      refine sum_congr rfl fun b _ ↦ ?_
      rw [integral_const_mul]
      ring
    rw [this]
    exact integral_nonneg fun ω ↦ sq_nonneg _

/-! ### Moment matching -/

/-- The comparison Gaussian `𝒩(0, Σ)`. -/
abbrev cmpGauss (P : Measure Ω) (X : Fin N → Ω → ℝ) : Measure (EuclideanSpace ℝ (Fin N)) :=
  multivariateGaussian 0 (covMat P X)

theorem hasGaussianLaw_id_cmp : HasGaussianLaw (fun x : EuclideanSpace ℝ (Fin N) ↦ x)
    (cmpGauss P X) where
  isGaussian_map := by rw [Measure.map_id']; infer_instance

theorem integral_coord_cmp (i : Fin N) : ∫ x, x.ofLp i ∂(cmpGauss P X) = 0 := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
    (IsGaussian.integrable_id (μ := cmpGauss P X))
  have h0 : ∫ x, x ∂(cmpGauss P X) = 0 := integral_id_multivariateGaussian
  simp only [id] at h
  rw [h0, map_zero] at h
  exact h

theorem integral_coord_mul_cmp (hX : HasGaussianLaw (fun ω i ↦ X i ω) P) (a b : Fin N) :
    ∫ x, x.ofLp a * x.ofLp b ∂(cmpGauss P X) = covMat P X a b := by
  have hS := posSemidef_covMat hX
  have hc := covariance_eval_multivariateGaussian (μ := 0) hS a b
  have hm : ∀ i, MemLp (fun x : EuclideanSpace ℝ (Fin N) ↦ x.ofLp i) 2 (cmpGauss P X) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (IsGaussian.memLp_two_id (μ := cmpGauss P X))
  rw [covariance_eq_sub (hm a) (hm b), integral_coord_cmp, integral_coord_cmp, mul_zero,
    sub_zero] at hc
  exact hc

theorem integral_monomial_eq (hX : HasGaussianLaw (fun ω i ↦ X i ω) P)
    (hcent : ∀ i, ∫ ω, X i ω ∂P = 0) {k : ℕ} (ι : Fin k → Fin N) :
    ∫ ω, ∏ l, X (ι l) ω ∂P = ∫ x, ∏ l, x.ofLp (ι l) ∂(cmpGauss P X) := by
  set R : (Fin N → ℝ) →L[ℝ] (Fin k → ℝ) :=
    ContinuousLinearMap.pi fun l ↦ ContinuousLinearMap.proj (R := ℝ) (ι l)
  set R' : EuclideanSpace ℝ (Fin N) →L[ℝ] (Fin k → ℝ) :=
    ContinuousLinearMap.pi fun l ↦ EuclideanSpace.proj (𝕜 := ℝ) (ι l)
  have hX' : HasGaussianLaw (fun ω l ↦ X (ι l) ω) P := hX.map_fun R
  have hY' : HasGaussianLaw (fun (x : EuclideanSpace ℝ (Fin N)) l ↦ x.ofLp (ι l))
      (cmpGauss P X) := hasGaussianLaw_id_cmp.map_fun R'
  have h1 := isserlis hX' (fun l ↦ hcent (ι l)) univ
  have h2 := isserlis hY' (fun l ↦ integral_coord_cmp (ι l)) univ
  rw [h1, h2]
  refine sum_congr rfl fun pa _ ↦ prod_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | h a b =>
    change ∫ ω, X (ι a) ω * X (ι b) ω ∂P = ∫ x, x.ofLp (ι a) * x.ofLp (ι b) ∂(cmpGauss P X)
    rw [integral_coord_mul_cmp hX]
    rfl

/-- **Moment matching** for polynomial functions. -/
theorem integral_poly_eq (hX : HasGaussianLaw (fun ω i ↦ X i ω) P)
    (hcent : ∀ i, ∫ ω, X i ω ∂P = 0) {D : ℕ} {g : (Fin N → ℝ) → ℂ}
    (hg : g ∈ polyFns (Fin N → ℝ) D) :
    ∫ ω, g (fun i ↦ X i ω) ∂P = ∫ x, g x.ofLp ∂(cmpGauss P X) := by
  have hV : HasGaussianLaw (fun x : EuclideanSpace ℝ (Fin N) ↦ x.ofLp) (cmpGauss P X) :=
    hasGaussianLaw_id_cmp.map_fun (EuclideanSpace.equiv (Fin N) ℝ).toContinuousLinearMap
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨k, -, L, rfl⟩ := hg
    have e2 : ∀ y : Fin N → ℝ, ∏ l, (L l y : ℂ) = ∑ ι : Fin k → Fin N,
        ((∏ l, L l (Pi.single (ι l) 1) : ℝ) : ℂ) * ((∏ l, y (ι l) : ℝ) : ℂ) := fun y ↦ by
      have := congrFun (mono_expand L) y
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    have hmX : ∀ ι : Fin k → Fin N, Integrable (fun ω ↦ ((∏ l, X (ι l) ω : ℝ) : ℂ)) P :=
      fun ι ↦ integrable_poly hX (monomial_mem ι)
    have hmV : ∀ ι : Fin k → Fin N,
        Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ ((∏ l, x.ofLp (ι l) : ℝ) : ℂ))
          (cmpGauss P X) :=
      fun ι ↦ integrable_poly hV (monomial_mem ι)
    simp only [e2]
    rw [integral_finsetSum _ fun ι _ ↦ (hmX ι).const_mul _,
      integral_finsetSum _ fun ι _ ↦ (hmV ι).const_mul _]
    refine sum_congr rfl fun ι _ ↦ ?_
    rw [integral_const_mul, integral_const_mul, integral_complex_ofReal, integral_complex_ofReal,
      integral_monomial_eq hX hcent ι]
  | zero => simp
  | add f g hf' hg' hf hg =>
    rw [show (fun ω ↦ (f + g) (fun i ↦ X i ω)) = fun ω ↦ f (fun i ↦ X i ω) + g (fun i ↦ X i ω)
      from rfl, integral_add (integrable_poly hX hf') (integrable_poly hX hg'), hf, hg,
      ← integral_add (integrable_poly hV hf') (integrable_poly hV hg')]
    rfl
  | smul c f hf' hf =>
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul, integral_const_mul, hf]

/-- `𝒩(0, Σ)` is the image of `γ_N` under `y ↦ √Σ y`. -/
theorem cmpGauss_eq_map (P : Measure Ω) (X : Fin N → Ω → ℝ) :
    cmpGauss P X = (gN N).map fun y ↦ WithLp.toLp 2 ((CFC.sqrt (covMat P X)).mulVec y) := by
  unfold cmpGauss multivariateGaussian
  rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext y
  simp

/-- The linear map `y ↦ √Σ y` on `ℝ^N`. -/
abbrev sqrtMap (P : Measure Ω) (X : Fin N → Ω → ℝ) : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
  Matrix.mulVecLin (CFC.sqrt (covMat P X))

/-- **Gaussian hypercontractivity for polynomials in a centred real Gaussian family**:
`E|f(X)|^{2p} ≤ ((2p-1)^m E|f(X)|²)^p` for `f` of degree `≤ m`. -/
theorem hyper_gaussian_family {p m : ℕ} (hp : 1 ≤ p) (hX : HasGaussianLaw (fun ω i ↦ X i ω) P)
    (hcent : ∀ i, ∫ ω, X i ω ∂P = 0) {f : (Fin N → ℝ) → ℂ} (hf : f ∈ polyFns (Fin N → ℝ) m) :
    ∫ ω, ‖f (fun i ↦ X i ω)‖ ^ (2 * p) ∂P ≤
      ((2 * p - 1 : ℝ) ^ m * ∫ ω, ‖f (fun i ↦ X i ω)‖ ^ 2 ∂P) ^ p := by
  have hreal : ∀ {D : ℕ} {g : (Fin N → ℝ) → ℝ}, (fun y ↦ (g y : ℂ)) ∈ polyFns (Fin N → ℝ) D →
      ∫ ω, g (fun i ↦ X i ω) ∂P = ∫ x, g x.ofLp ∂(cmpGauss P X) := by
    intro D g hg
    have h := integral_poly_eq hX hcent hg
    rw [integral_complex_ofReal, integral_complex_ofReal] at h
    exact_mod_cast h
  have hfc := (continuous_polyBounded_of_mem hf).1
  rw [hreal (normPow_mem_polyFns hf p), hreal (normSq_mem_polyFns hf), cmpGauss_eq_map,
    integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop)),
    integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop))]
  exact hyper_gaussian_std hp (f := fun y ↦ f (sqrtMap P X y)) (comp_mem_polyFns _ hf)

end WaveTurbulence.Hyper
