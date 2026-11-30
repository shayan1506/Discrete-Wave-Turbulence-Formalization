/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.HyperFamily
public import WaveTurbulence.HyperRpowCube
public import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Gaussian hypercontractivity at a real exponent: the central limit step

A step in the proof of Gaussian hypercontractivity (Lemma A.2 of the paper) at every real exponent
`q ≥ 2` (the paper's `p`). For a non-even `q`, `|f|^q` is not a polynomial, so the
moment comparison of `HyperCompare` does not suffice; we use the weak convergence of the block
sums `Y_i = K^{-1/2} ∑_j x_{ij}` on the cube to the standard Gaussian (Lévy's continuity theorem,
`ProbabilityMeasure.tendsto_of_tendsto_charFun`) and the lower semicontinuity of `∫ h` for
nonnegative continuous `h`.

* `hyper_cubeZ_rpow`: hypercontractivity on the cube `{±1}^{N×K}`, real exponent;
* `cubeLaw N K`: the law of `Y` on `EuclideanSpace ℝ (Fin N)`; `charFun_cubeLaw`;
* `tendsto_cubeLaw`: `cubeLaw N K → stdGaussian` weakly;
* `integral_le_of_tendsto`: `∫ h dμ₀ ≤ lim B` if `∫ h dμ_K ≤ B_K`, `h ≥ 0` continuous;
* `integrable_norm_rpow_poly`: `|f(V)|^q` is integrable for a Gaussian `V` and polynomial `f`;
* `hyper_gaussian_std_rpow`: `∫ |f|^q dγ_N ≤ ((q-1)^m ∫ |f|² dγ_N)^{q/2}` for `f` of degree
  `≤ m`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence.Hyper

open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology ENNReal RealInnerProductSpace BoundedContinuousFunction

variable {N K : ℕ}

/-- **Hypercontractivity on the cube `{±1}^{N×K}`** at a real exponent `q ≥ 2`. -/
theorem hyper_cubeZ_rpow {q : ℝ} (hq : 2 ≤ q) {m : ℕ} {F : (Fin N → Fin K → ℝ) → ℂ}
    (hF : F ∈ polyFns (Fin N → Fin K → ℝ) m) :
    (avg fun x : Fin N → Fin K → Bool ↦ ‖F (cubeZ x)‖ ^ q) ≤
      ((q - 1) ^ m * avg fun x : Fin N → Fin K → Bool ↦ ‖F (cubeZ x)‖ ^ 2) ^ (q / 2) := by
  set A : (Fin (N * K) → ℝ) →ₗ[ℝ] (Fin N → Fin K → ℝ) :=
    (LinearEquiv.curry ℝ ℝ (Fin N) (Fin K)).toLinearMap ∘ₗ
      (LinearEquiv.funCongrLeft ℝ ℝ finProdFinEquiv).toLinearMap
  set E : (Fin (N * K) → Bool) ≃ (Fin N → Fin K → Bool) :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.curry _ _ _)
  have hAE : ∀ x, A (cubePt x) = cubeZ (E x) := fun x ↦ rfl
  have havg : ∀ h : (Fin N → Fin K → Bool) → ℝ, avg h = avg (h ∘ E) := fun h ↦ by
    unfold avg
    rw [Fintype.card_congr E, ← E.sum_comp]
    rfl
  have h := hyper_cube_poly_rpow hq (comp_mem_polyFns A hF)
  rw [havg, havg (fun x ↦ ‖F (cubeZ x)‖ ^ 2)]
  exact h

/-! ### The law of the block sums -/

/-- The block sums `(K^{-1/2} ∑_j x_{ij})_i` of a cube point, in `EuclideanSpace ℝ (Fin N)`. -/
def cubePoint (N K : ℕ) (x : Fin N → Fin K → Bool) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (blockSum N K (cubeZ x))

/-- The law of the block sums under the uniform measure on the cube `{±1}^{N×K}`. -/
def cubeLaw (N K : ℕ) : Measure (EuclideanSpace ℝ (Fin N)) :=
  ((Fintype.card (Fin N → Fin K → Bool) : ℝ≥0∞)⁻¹) • ∑ x, Measure.dirac (cubePoint N K x)

instance (N K : ℕ) : IsProbabilityMeasure (cubeLaw N K) := by
  constructor
  rw [cubeLaw, Measure.smul_apply, Measure.finsetSum_apply]
  simp only [measure_univ, sum_const, card_univ, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

theorem integrable_cubeLaw {F : Type*} [NormedAddCommGroup F] (h : EuclideanSpace ℝ (Fin N) → F) :
    Integrable h (cubeLaw N K) := by
  refine Integrable.smul_measure ?_ (by simp)
  exact integrable_finsetSum_measure.2 fun x _ ↦ integrable_dirac enorm_lt_top

theorem integral_cubeLaw {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (h : EuclideanSpace ℝ (Fin N) → F) :
    ∫ y, h y ∂cubeLaw N K =
      ((Fintype.card (Fin N → Fin K → Bool) : ℝ)⁻¹) • ∑ x, h (cubePoint N K x) := by
  rw [cubeLaw, integral_smul_measure, integral_finsetSum_measure fun x _ ↦
    integrable_dirac enorm_lt_top]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  exact congrArg _ (sum_congr rfl fun x _ ↦ integral_dirac _ _)

theorem integral_cubeLaw_real (h : EuclideanSpace ℝ (Fin N) → ℝ) :
    ∫ y, h y ∂cubeLaw N K = avg fun x ↦ h (cubePoint N K x) := by
  rw [integral_cubeLaw, smul_eq_mul]
  rfl

theorem inner_cubePoint (x : Fin N → Fin K → Bool) (t : EuclideanSpace ℝ (Fin N)) :
    ⟪cubePoint N K x, t⟫ = ∑ i, ∑ j, (Real.sqrt K)⁻¹ * t i * sgn (x i j) := by
  rw [PiLp.inner_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [cubePoint, blockSum_apply, cubeZ, PiLp.toLp_apply, RCLike.inner_apply, conj_trivial,
    mul_sum]
  exact sum_congr rfl fun j _ ↦ by ring

/-- The characteristic function of `cubeLaw N K`. -/
theorem charFun_cubeLaw (t : EuclideanSpace ℝ (Fin N)) :
    charFun (cubeLaw N K) t = ∏ i, Complex.cos (((Real.sqrt K)⁻¹ * t i : ℝ) : ℂ) ^ K := by
  set a : Fin N → ℝ := fun i ↦ (Real.sqrt K)⁻¹ * t i with ha
  set φ : Fin N → Bool → ℂ := fun i b ↦ Complex.exp (((a i * sgn b : ℝ) : ℂ) * Complex.I)
    with hφ
  have hA : ∀ x, Complex.exp (((⟪cubePoint N K x, t⟫ : ℝ) : ℂ) * Complex.I) =
      ∏ i, ∏ j, φ i (x i j) := by
    intro x
    rw [inner_cubePoint]
    push_cast
    rw [sum_mul, Complex.exp_sum]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [sum_mul, Complex.exp_sum]
    refine prod_congr rfl fun j _ ↦ ?_
    simp only [hφ, ha]
    push_cast
    ring_nf
  have hB : ∑ x : Fin N → Fin K → Bool, ∏ i, ∏ j, φ i (x i j) = ∏ i, ∏ _j : Fin K, ∑ b, φ i b := by
    rw [← Fintype.prod_sum (fun i (y : Fin K → Bool) ↦ ∏ j, φ i (y j))]
    exact prod_congr rfl fun i _ ↦ (Fintype.prod_sum (fun _ (b : Bool) ↦ φ i b)).symm
  have hC : ∀ i, ∑ b, φ i b = 2 * Complex.cos (a i : ℂ) := by
    intro i
    simp only [hφ, Fintype.sum_bool, sgn_true, sgn_false, mul_one, mul_neg_one]
    rw [Complex.cos.eq_1]
    push_cast
    ring_nf
  have hcard : ((Fintype.card (Fin N → Fin K → Bool) : ℝ) : ℂ) = ∏ _i : Fin N, (2 : ℂ) ^ K := by
    simp [Fintype.card_pi]
  rw [charFun_apply, integral_cubeLaw]
  simp_rw [hA]
  rw [hB, Complex.real_smul, Complex.ofReal_inv, hcard]
  simp_rw [hC, prod_const, card_univ, Fintype.card_fin, mul_pow]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ (pow_ne_zero _ two_ne_zero)), one_mul]

/-- `cos(s/√K)^K → exp(-s²/2)`. -/
theorem tendsto_cos_pow (s : ℝ) :
    Tendsto (fun K : ℕ ↦ Complex.cos (((Real.sqrt K)⁻¹ * s : ℝ) : ℂ) ^ K) atTop
      (𝓝 (Complex.exp (-(s : ℂ) ^ 2 / 2))) := by
  refine Complex.tendsto_pow_exp_of_isLittleO_sub_add_div _ ?_
  set C : ℝ := 5 / 96 * s ^ 4 with hC
  have hC0 : 0 ≤ C := by positivity
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [eventually_ge_atTop (⌈s ^ 2⌉₊ + ⌈C / c⌉₊ + 1)] with K hK
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast le_trans (by omega) hK
  have hK0 : (0 : ℝ) < K := by linarith
  have hKs : s ^ 2 ≤ K := by
    have := Nat.le_ceil (s ^ 2)
    have : (⌈s ^ 2⌉₊ : ℝ) ≤ K := by exact_mod_cast le_trans (by omega) hK
    linarith
  have hKC : C / c ≤ K := by
    have := Nat.le_ceil (C / c)
    have : (⌈C / c⌉₊ : ℝ) ≤ K := by exact_mod_cast le_trans (by omega) hK
    linarith
  set x : ℝ := (Real.sqrt K)⁻¹ * s with hx
  have hsq : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK0.le
  have hx2 : x ^ 2 = s ^ 2 / K := by rw [hx, mul_pow, inv_pow, hsq]; ring
  have hx1 : ‖(x : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, hx2]
    rw [Real.sqrt_le_one]
    exact (div_le_one hK0).mpr hKs
  have hb := Complex.cos_bound hx1
  have hxc : (x : ℂ) ^ 2 = (s : ℂ) ^ 2 / (K : ℂ) := by
    rw [← Complex.ofReal_pow, hx2]
    push_cast
    ring
  have heq : Complex.cos (x : ℂ) - (1 + -(s : ℂ) ^ 2 / 2 / (K : ℂ)) =
      Complex.cos (x : ℂ) - (1 - (x : ℂ) ^ 2 / 2) := by
    rw [hxc]
    ring
  rw [heq]
  refine hb.trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, norm_div, norm_one, Complex.norm_natCast]
  have h4 : |x| ^ 4 = (s ^ 2 / K) ^ 2 := by
    rw [show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs, hx2]
  rw [h4]
  have : (s ^ 2 / K) ^ 2 * (5 / 96) = C / K * (1 / K) := by rw [hC]; field_simp
  rw [this]
  gcongr
  rw [div_le_iff₀ hK0]
  rw [div_le_iff₀ hc] at hKC
  linarith

/-- `cubeLaw N K` as a probability measure. -/
def cubeLawP (N K : ℕ) : ProbabilityMeasure (EuclideanSpace ℝ (Fin N)) :=
  ⟨cubeLaw N K, inferInstance⟩

/-- `stdGaussian` as a probability measure. -/
def stdGaussianP (N : ℕ) : ProbabilityMeasure (EuclideanSpace ℝ (Fin N)) :=
  ⟨stdGaussian (EuclideanSpace ℝ (Fin N)), inferInstance⟩

/-- **The block sums converge weakly to the standard Gaussian.** -/
theorem tendsto_cubeLaw (N : ℕ) : Tendsto (cubeLawP N) atTop (𝓝 (stdGaussianP N)) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  simp only [cubeLawP, stdGaussianP, ProbabilityMeasure.coe_mk]
  rw [charFun_stdGaussian]
  simp_rw [charFun_cubeLaw]
  have h : Complex.exp (-((‖t‖ ^ 2 : ℝ) : ℂ) / 2) =
      ∏ i, Complex.exp (-((t i : ℝ) : ℂ) ^ 2 / 2) := by
    rw [← Complex.exp_sum, EuclideanSpace.real_norm_sq_eq]
    push_cast
    rw [← sum_div, ← sum_neg_distrib]
  convert tendsto_finsetProd _ fun i _ ↦ tendsto_cos_pow (t i) using 1
  rw [← h]
  push_cast
  rfl

/-! ### Lower semicontinuity under weak convergence -/

/-- If `μ_K → μ₀` weakly, `h ≥ 0` is continuous and `∫ h dμ_K ≤ B_K → B₀`, then
`∫ h dμ₀ ≤ B₀`. -/
theorem integral_le_of_tendsto {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [OpensMeasurableSpace E] {μ : ℕ → ProbabilityMeasure E} {μ₀ : ProbabilityMeasure E}
    (hμ : Tendsto μ atTop (𝓝 μ₀)) {h : E → ℝ} (hc : Continuous h) (h0 : ∀ x, 0 ≤ h x)
    (hint₀ : Integrable h (μ₀ : Measure E)) (hint : ∀ K, Integrable h (μ K : Measure E))
    {B : ℕ → ℝ} {B₀ : ℝ} (hB : ∀ K, ∫ x, h x ∂(μ K : Measure E) ≤ B K)
    (hBlim : Tendsto B atTop (𝓝 B₀)) : ∫ x, h x ∂(μ₀ : Measure E) ≤ B₀ := by
  -- truncations
  set hM : ℕ → E →ᵇ ℝ := fun M ↦ BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ min (h x) M, hc.min continuous_const⟩ M (fun x y ↦ by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      have h1 : 0 ≤ min (h x) M := le_min (h0 x) (Nat.cast_nonneg M)
      have h2 : 0 ≤ min (h y) M := le_min (h0 y) (Nat.cast_nonneg M)
      have h3 : min (h x) M ≤ M := min_le_right _ _
      have h4 : min (h y) M ≤ M := min_le_right _ _
      rw [abs_le]
      constructor <;> linarith) with hhM
  have hMval : ∀ M x, hM M x = min (h x) M := fun M x ↦ rfl
  have hstep : ∀ M : ℕ, ∫ x, hM M x ∂(μ₀ : Measure E) ≤ B₀ := by
    intro M
    have hlim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ) (hM M)
    refine le_of_tendsto_of_tendsto' hlim hBlim fun K ↦ ?_
    refine le_trans (integral_mono (BoundedContinuousFunction.integrable _ _) (hint K)
      fun x ↦ ?_) (hB K)
    rw [hMval]
    exact min_le_left _ _
  have hconv : Tendsto (fun M : ℕ ↦ ∫ x, hM M x ∂(μ₀ : Measure E)) atTop
      (𝓝 (∫ x, h x ∂(μ₀ : Measure E))) := by
    refine tendsto_integral_of_dominated_convergence h (fun M ↦
      (hM M).continuous.aestronglyMeasurable) hint₀ (fun M ↦ Filter.Eventually.of_forall
        fun x ↦ ?_) (Filter.Eventually.of_forall fun x ↦ ?_)
    · rw [hMval, Real.norm_eq_abs, abs_of_nonneg (le_min (h0 x) (Nat.cast_nonneg M))]
      exact min_le_left _ _
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈h x⌉₊] with M hM'
      rw [hMval, min_eq_left]
      exact (Nat.le_ceil _).trans (by exact_mod_cast hM')
  exact le_of_tendsto' hconv hstep

/-! ### Integrability -/

/-- `|f(V)|^q` is integrable for a Gaussian vector `V`, a polynomial `f` and `q ≥ 0`. -/
theorem integrable_norm_rpow_poly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {V : Ω → E} (hV : HasGaussianLaw V P) {D : ℕ}
    {f : E → ℂ} (hf : f ∈ polyFns E D) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun ω ↦ ‖f (V ω)‖ ^ q) P := by
  have := hV.isProbabilityMeasure
  set Q : ℕ := ⌈q / 2⌉₊ with hQ
  have hqQ : q ≤ 2 * Q := by
    have := Nat.le_ceil (q / 2)
    linarith
  have hint2 : Integrable (fun ω ↦ ‖f (V ω)‖ ^ (2 * Q)) P := by
    have h := (integrable_poly hV (normPow_mem_polyFns hf Q)).re
    exact h.congr (Filter.Eventually.of_forall fun ω ↦ by
      simp only [RCLike.re_to_complex, Complex.ofReal_re])
  have hmeas : AEStronglyMeasurable (fun ω ↦ ‖f (V ω)‖ ^ q) P := by
    have hc := (continuous_polyBounded_of_mem hf).1
    exact ((hc.measurable.comp_aemeasurable hV.aemeasurable).norm.pow_const q).aestronglyMeasurable
  refine ((integrable_const (1 : ℝ)).add hint2).mono' hmeas
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  change ‖f (V ω)‖ ^ q ≤ 1 + ‖f (V ω)‖ ^ (2 * Q)
  rcases le_total ‖f (V ω)‖ 1 with h1 | h1
  · have : ‖f (V ω)‖ ^ q ≤ 1 := Real.rpow_le_one (norm_nonneg _) h1 hq
    linarith [pow_nonneg (norm_nonneg (f (V ω))) (2 * Q)]
  · have : ‖f (V ω)‖ ^ q ≤ ‖f (V ω)‖ ^ ((2 * Q : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1 (by exact_mod_cast hqQ)
    rw [Real.rpow_natCast] at this
    linarith

/-! ### Gaussian hypercontractivity at a real exponent -/

/-- **Gaussian hypercontractivity at a real exponent** for polynomial functions of the standard
Gaussian vector: `∫ |f|^q dγ_N ≤ ((q-1)^m ∫ |f|² dγ_N)^{q/2}` for `f` of degree `≤ m`. -/
theorem hyper_gaussian_std_rpow {q : ℝ} (hq : 2 ≤ q) {m : ℕ} {f : (Fin N → ℝ) → ℂ}
    (hf : f ∈ polyFns (Fin N → ℝ) m) :
    ∫ y, ‖f y‖ ^ q ∂(gN N) ≤ ((q - 1) ^ m * ∫ y, ‖f y‖ ^ 2 ∂(gN N)) ^ (q / 2) := by
  have hq0 : 0 ≤ q := by linarith
  have hfc := (continuous_polyBounded_of_mem hf).1
  -- transport `γ_N` to `stdGaussian`
  have hmap : (gN N).map (WithLp.toLp 2) = stdGaussian (EuclideanSpace ℝ (Fin N)) :=
    map_pi_eq_stdGaussian
  have htr : ∀ φ : (Fin N → ℝ) → ℝ, Continuous φ →
      ∫ y, φ y ∂(gN N) = ∫ x, φ x.ofLp ∂(stdGaussian (EuclideanSpace ℝ (Fin N))) := by
    intro φ hφ
    have hm : AEMeasurable (WithLp.toLp 2 : (Fin N → ℝ) → EuclideanSpace ℝ (Fin N)) (gN N) := by
      fun_prop
    have hφ' : Continuous fun x : EuclideanSpace ℝ (Fin N) ↦ φ x.ofLp :=
      hφ.comp (PiLp.continuous_ofLp 2 _)
    rw [← hmap, integral_map hm hφ'.aestronglyMeasurable]
  have hc1 : Continuous fun y : Fin N → ℝ ↦ ‖f y‖ ^ q :=
    (Real.continuous_rpow_const hq0).comp hfc.norm
  have hc2 : Continuous fun y : Fin N → ℝ ↦ ‖f y‖ ^ 2 := hfc.norm.pow 2
  rw [htr _ hc1, htr _ hc2]
  -- the Gaussian vector `x ↦ x.ofLp` under `stdGaussian`
  have hV : HasGaussianLaw (fun x : EuclideanSpace ℝ (Fin N) ↦ x.ofLp)
      (stdGaussian (EuclideanSpace ℝ (Fin N))) :=
    IsGaussian.hasGaussianLaw_id.map_fun (EuclideanSpace.equiv (Fin N) ℝ).toContinuousLinearMap
  -- the cube bound and the convergence of the right-hand side
  set b : ℕ → ℝ := fun K ↦ avg fun x : Fin N → Fin K → Bool ↦
    ‖f (blockSum N K (cubeZ x))‖ ^ 2 with hb
  have hblim : Tendsto b atTop (𝓝 (∫ y, ‖f y‖ ^ 2 ∂(gN N))) := by
    have h := (convProp_of_mem (normSq_mem_polyFns hf)).2
    simp_rw [avgC_ofReal, integral_complex_ofReal] at h
    have h' := (Complex.continuous_re.tendsto _).comp h
    simpa only [Function.comp_def, Complex.ofReal_re] using h'
  have hcont : Continuous fun t : ℝ ↦ ((q - 1) ^ m * t) ^ (q / 2) :=
    (Real.continuous_rpow_const (by positivity)).comp (continuous_const.mul continuous_id)
  rw [← htr _ hc2]
  refine integral_le_of_tendsto (tendsto_cubeLaw N) (h := fun x ↦ ‖f x.ofLp‖ ^ q)
    (hc1.comp (by fun_prop)) (fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (integrable_norm_rpow_poly hV hf hq0) (fun K ↦ integrable_cubeLaw _)
    (B := fun K ↦ ((q - 1) ^ m * b K) ^ (q / 2)) (fun K ↦ ?_) ((hcont.tendsto _).comp hblim)
  change ∫ x, ‖f x.ofLp‖ ^ q ∂(cubeLaw N K) ≤ _
  rw [integral_cubeLaw_real]
  exact hyper_cubeZ_rpow hq (F := fun z ↦ f (blockSum N K z)) (comp_mem_polyFns _ hf)

end WaveTurbulence.Hyper
