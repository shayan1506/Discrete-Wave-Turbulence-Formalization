/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.HyperRpowCLT

/-!
# Gaussian hypercontractivity at a real exponent for any real Gaussian vector

A step in the proof of Gaussian hypercontractivity (Lemma A.2 of the paper) at every real exponent
`q ≥ 2` (the paper's `p`).

A real Gaussian vector `V` (any mean `b`, any covariance `Σ`) has the law of `b + √Σ Z` with `Z`
standard Gaussian (`IsGaussian.ext`: a Gaussian law is determined by its mean and covariance).
An affine change of variables preserves the polynomial degree, so the standard case
`hyper_gaussian_std_rpow` transfers.

* `prod_fin_mem_polyFns`, `affine_comp_mem_polyFns`: products and affine substitutions;
* `exists_map_eq_map_gN`: the law of `V` is the image of `γ_N` under an affine map;
* `hyper_gaussian_vec_rpow`: `E|f(V)|^q ≤ ((q-1)^m E|f(V)|²)^{q/2}` for `V : Ω → Fin N → ℝ`;
* `hyper_gaussian_finite_rpow`: the same for `V : Ω → ι → ℝ`, `ι` any finite type.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence.Hyper

open MeasureTheory ProbabilityTheory Finset
open scoped Matrix MatrixOrder

/-! ### Products and affine substitutions of polynomial functions -/

section Poly

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem const_mem_polyFns (m : ℕ) (c : ℂ) : (fun _ : E ↦ c) ∈ polyFns E m := by
  have h := Submodule.smul_mem (polyFns E m) c (one_mem_polyFns (E := E) m)
  convert h using 1
  funext x
  simp

/-- A product of `k` polynomial functions of degree `≤ 1` has degree `≤ k`. -/
theorem prod_fin_mem_polyFns : ∀ {k : ℕ} (g : Fin k → E → ℂ), (∀ i, g i ∈ polyFns E 1) →
    (fun x ↦ ∏ i, g i x) ∈ polyFns E k
  | 0, g, _ => by
    simpa using one_mem_polyFns (E := E) 0
  | k + 1, g, hg => by
    have e : (fun x ↦ ∏ i : Fin (k + 1), g i x) = g 0 * fun x ↦ ∏ i : Fin k, g i.succ x := by
      funext x
      simp [Fin.prod_univ_succ]
    rw [e]
    exact polyFns_mono (by omega)
      (mul_mem_polyFns (hg 0) (prod_fin_mem_polyFns _ fun i ↦ hg i.succ))

/-- **Translation** preserves the degree. -/
theorem add_const_mem_polyFns (b : E) {m : ℕ} {f : E → ℂ} (hf : f ∈ polyFns E m) :
    (fun x ↦ f (x + b)) ∈ polyFns E m := by
  have h : polyFns E m ≤ (polyFns E m).comap (LinearMap.funLeft ℂ ℂ (fun x : E ↦ x + b)) := by
    refine Submodule.span_le.mpr fun f ⟨k, hk, L, hL⟩ ↦ ?_
    subst hL
    change (fun x ↦ ∏ i, ((L i (x + b) : ℝ) : ℂ)) ∈ polyFns E m
    refine polyFns_mono hk (prod_fin_mem_polyFns _ fun i ↦ ?_)
    have e : (fun x ↦ ((L i (x + b) : ℝ) : ℂ)) =
        (fun x ↦ ((L i x : ℝ) : ℂ)) + fun _ ↦ ((L i b : ℝ) : ℂ) := by
      funext x
      simp
    rw [e]
    exact add_mem (linear_mem_polyFns le_rfl _) (const_mem_polyFns 1 _)
  exact h hf

/-- **Affine substitution** preserves the degree. -/
theorem affine_comp_mem_polyFns {E' : Type*} [AddCommGroup E'] [Module ℝ E'] (A : E' →ₗ[ℝ] E)
    (b : E) {m : ℕ} {f : E → ℂ} (hf : f ∈ polyFns E m) :
    (fun x ↦ f (b + A x)) ∈ polyFns E' m := by
  have h := comp_mem_polyFns A (add_const_mem_polyFns b hf)
  convert h using 2 with x
  rw [add_comm]

end Poly

/-! ### The law of a real Gaussian vector -/

variable {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The law of a real Gaussian vector `V` (any mean, any covariance) is the image of the standard
Gaussian `γ_N` under an affine map `y ↦ b + A y`. -/
theorem exists_map_eq_map_gN {V : Ω → Fin N → ℝ} (hV : HasGaussianLaw V P) :
    ∃ (b : Fin N → ℝ) (A : Matrix (Fin N) (Fin N) ℝ),
      P.map (fun ω ↦ WithLp.toLp 2 (V ω)) = (gN N).map fun y ↦ WithLp.toLp 2 (b + A *ᵥ y) := by
  have := hV.isProbabilityMeasure
  set W : Ω → EuclideanSpace ℝ (Fin N) := fun ω ↦ WithLp.toLp 2 (V ω) with hW
  have hWg : HasGaussianLaw W P :=
    hV.map_fun (EuclideanSpace.equiv (Fin N) ℝ).symm.toContinuousLinearMap
  have : IsGaussian (P.map W) := hWg.isGaussian_map
  have hmem : ∀ i, MemLp (fun ω ↦ V ω i) 2 P := fun i ↦
    (hV.map_fun (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i)).memLp_two
  set S : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun i j ↦ cov[fun ω ↦ V ω i, fun ω ↦ V ω j; P] with hS
  have hcov : ∀ x y : EuclideanSpace ℝ (Fin N),
      covarianceBilin (P.map W) x y = ∑ i, ∑ j, x i * y j * S i j := by
    intro x y
    have h := covarianceBilin_apply_pi (μ := P) (X := fun i ω ↦ V ω i) hmem x y
    exact h
  have hSpos : S.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
    · ext i j
      simp only [hS, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
      exact covariance_comm _ _
    · have h0 := covarianceBilin_self_nonneg (μ := P.map W) (WithLp.toLp 2 v)
      rw [hcov] at h0
      convert h0 using 1
      simp only [star_trivial, dotProduct, Matrix.mulVec, mul_sum]
      refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
      ring
  set m₀ : EuclideanSpace ℝ (Fin N) := ∫ x, x ∂(P.map W) with hm₀
  have hlaw : P.map W = multivariateGaussian m₀ S := by
    refine IsGaussian.ext ?_ ?_
    · simp only [id, integral_id_multivariateGaussian, hm₀]
    · ext x y
      rw [hcov, covarianceBilin_multivariateGaussian hSpos]
      simp only [dotProduct, Matrix.mulVec, mul_sum]
      refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
      ring
  refine ⟨m₀.ofLp, CFC.sqrt S, ?_⟩
  rw [hlaw]
  unfold multivariateGaussian
  rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1

/-- Transport of integrals along `exists_map_eq_map_gN`. -/
theorem integral_comp_eq_gN {V : Ω → Fin N → ℝ} (hV : HasGaussianLaw V P) {b : Fin N → ℝ}
    {A : Matrix (Fin N) (Fin N) ℝ}
    (hmap : P.map (fun ω ↦ WithLp.toLp 2 (V ω)) = (gN N).map fun y ↦ WithLp.toLp 2 (b + A *ᵥ y))
    {φ : (Fin N → ℝ) → ℝ} (hφ : Continuous φ) :
    ∫ ω, φ (V ω) ∂P = ∫ y, φ (b + A *ᵥ y) ∂(gN N) := by
  have hφ' : Continuous fun x : EuclideanSpace ℝ (Fin N) ↦ φ x.ofLp :=
    hφ.comp (PiLp.continuous_ofLp 2 _)
  have hW : AEMeasurable (fun ω ↦ WithLp.toLp 2 (V ω) : Ω → EuclideanSpace ℝ (Fin N)) P :=
    (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable hV.aemeasurable
  have h1 := integral_map hW hφ'.aestronglyMeasurable (f := fun x ↦ φ x.ofLp)
  have hA : AEMeasurable (fun y : Fin N → ℝ ↦ WithLp.toLp 2 (b + A *ᵥ y)) (gN N) := by
    fun_prop
  have h2 := integral_map hA hφ'.aestronglyMeasurable (f := fun x ↦ φ x.ofLp)
  rw [← hmap] at h2
  exact h1.symm.trans h2

/-- **Gaussian hypercontractivity at a real exponent** for a real Gaussian vector
`V : Ω → Fin N → ℝ` with any mean and any covariance:
`E|f(V)|^q ≤ ((q-1)^m E|f(V)|²)^{q/2}` for `f` of degree `≤ m` and `q ≥ 2`. -/
theorem hyper_gaussian_vec_rpow {V : Ω → Fin N → ℝ} (hV : HasGaussianLaw V P) {q : ℝ}
    (hq : 2 ≤ q) {m : ℕ} {f : (Fin N → ℝ) → ℂ} (hf : f ∈ polyFns (Fin N → ℝ) m) :
    ∫ ω, ‖f (V ω)‖ ^ q ∂P ≤ ((q - 1) ^ m * ∫ ω, ‖f (V ω)‖ ^ 2 ∂P) ^ (q / 2) := by
  obtain ⟨b, A, hmap⟩ := exists_map_eq_map_gN hV
  have hfc := (continuous_polyBounded_of_mem hf).1
  have hq0 : 0 ≤ q := by linarith
  rw [integral_comp_eq_gN hV hmap (φ := fun x ↦ ‖f x‖ ^ q)
      ((Real.continuous_rpow_const hq0).comp hfc.norm),
    integral_comp_eq_gN hV hmap (φ := fun x ↦ ‖f x‖ ^ 2) (hfc.norm.pow 2)]
  exact hyper_gaussian_std_rpow hq (f := fun y ↦ f (b + A *ᵥ y))
    (affine_comp_mem_polyFns (Matrix.mulVecLin A) b hf)

/-- **Gaussian hypercontractivity at a real exponent** for a real Gaussian vector indexed by any
finite type. -/
theorem hyper_gaussian_finite_rpow {ι : Type*} [Finite ι] {V : Ω → ι → ℝ}
    (hV : HasGaussianLaw V P) {q : ℝ} (hq : 2 ≤ q) {m : ℕ} {f : (ι → ℝ) → ℂ}
    (hf : f ∈ polyFns (ι → ℝ) m) :
    ∫ ω, ‖f (V ω)‖ ^ q ∂P ≤ ((q - 1) ^ m * ∫ ω, ‖f (V ω)‖ ^ 2 ∂P) ^ (q / 2) := by
  have := Fintype.ofFinite ι
  set e := Fintype.equivFin ι
  set L : (ι → ℝ) ≃L[ℝ] (Fin (Fintype.card ι) → ℝ) :=
    ContinuousLinearEquiv.piCongrLeft ℝ (fun _ ↦ ℝ) e with hL
  have hV' : HasGaussianLaw (fun ω ↦ L (V ω)) P := hV.map_fun L.toContinuousLinearMap
  have hf' : (fun x ↦ f (L.symm x)) ∈ polyFns (Fin (Fintype.card ι) → ℝ) m :=
    comp_mem_polyFns L.symm.toLinearEquiv.toLinearMap hf
  have h := hyper_gaussian_vec_rpow hV' hq hf'
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using h

/-- Integrability of `|f(V)|^q` (restated for the vector case). -/
theorem integrable_norm_rpow_vec {ι : Type*} [Finite ι] {V : Ω → ι → ℝ}
    (hV : HasGaussianLaw V P) {m : ℕ} {f : (ι → ℝ) → ℂ} (hf : f ∈ polyFns (ι → ℝ) m) {q : ℝ}
    (hq : 0 ≤ q) : Integrable (fun ω ↦ ‖f (V ω)‖ ^ q) P := by
  have := Fintype.ofFinite ι
  exact integrable_norm_rpow_poly hV hf hq

end WaveTurbulence.Hyper
