/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.HyperCompare
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Gaussian hypercontractivity for polynomial functions

A step in the proof of Gaussian hypercontractivity (Lemma A.2 of the paper), which passes from the
discrete cube to the Gaussian measure by a central limit argument.

* `convProp_of_mem`: for a polynomial function `g`, the cube averages of `g(Y)`,
  `Y_i = K^{-1/2} ∑_j x_{ij}`, converge to `∫ g dγ_N` (and `g` is `γ_N`-integrable);
* `hyper_cubeZ`: hypercontractivity on the cube `{±1}^{N×K}`;
* `hyper_gaussian_std`: for `f` a complex polynomial function of degree `≤ m` on `ℝ^N` and
  `p ≥ 1`, `∫ |f|^{2p} dγ_N ≤ ((2p-1)^m ∫ |f|² dγ_N)^p`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence.Hyper

open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology

variable {N K : ℕ}

/-- The complex uniform average. -/
def avgC {X : Type*} [Fintype X] (f : X → ℂ) : ℂ := (Fintype.card X : ℂ)⁻¹ * ∑ x, f x

theorem avgC_ofReal {X : Type*} [Fintype X] (f : X → ℝ) :
    avgC (fun x ↦ (f x : ℂ)) = ((avg f : ℝ) : ℂ) := by
  unfold avgC avg
  push_cast
  rfl

/-- A monomial is a product of coordinates. -/
theorem prod_eq_prod_pow_single {k : ℕ} (ι : Fin k → Fin N) (y : Fin N → ℝ) :
    ∏ l, y (ι l) = ∏ i, y i ^ (univ.filter fun l ↦ ι l = i).card := by
  rw [← Finset.prod_fiberwise univ ι (fun l ↦ y (ι l))]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [prod_congr rfl (g := fun _ ↦ y i) fun l hl ↦ by rw [(mem_filter.mp hl).2], prod_const]

theorem integrable_monomial {k : ℕ} (ι : Fin k → Fin N) :
    Integrable (fun y : Fin N → ℝ ↦ ∏ l, y (ι l)) (gN N) := by
  simp_rw [prod_eq_prod_pow_single ι]
  exact Integrable.fintype_prod (f := fun i (t : ℝ) ↦ t ^ (univ.filter fun l ↦ ι l = i).card)
    fun _ ↦ integrable_pow_g1 _

/-- The convergence statement for one function. -/
def ConvProp (N : ℕ) (g : (Fin N → ℝ) → ℂ) : Prop :=
  Integrable g (gN N) ∧
    Tendsto (fun K ↦ avgC fun x : Fin N → Fin K → Bool ↦ g (blockSum N K (cubeZ x))) atTop
      (𝓝 (∫ y, g y ∂(gN N)))

theorem convProp_monomial {k : ℕ} (ι : Fin k → Fin N) :
    ConvProp N fun y ↦ ((∏ l, y (ι l) : ℝ) : ℂ) := by
  refine ⟨(integrable_monomial ι).ofReal, ?_⟩
  change Tendsto (fun K ↦ avgC fun x : Fin N → Fin K → Bool ↦
      ((∏ l, blockSum N K (cubeZ x) (ι l) : ℝ) : ℂ)) atTop
    (𝓝 (∫ y, ((∏ l, y (ι l) : ℝ) : ℂ) ∂(gN N)))
  rw [integral_complex_ofReal]
  simp_rw [avgC_ofReal]
  exact (Complex.continuous_ofReal.tendsto _).comp (tendsto_cubeMoment ι)

theorem convProp_add {f g : (Fin N → ℝ) → ℂ} (hf : ConvProp N f) (hg : ConvProp N g) :
    ConvProp N (f + g) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  have hi : ∫ y, (f + g) y ∂(gN N) = ∫ y, f y ∂(gN N) + ∫ y, g y ∂(gN N) :=
    integral_add hf.1 hg.1
  rw [hi]
  refine (hf.2.add hg.2).congr fun K ↦ ?_
  unfold avgC
  simp only [Pi.add_apply, sum_add_distrib, mul_add]

theorem convProp_smul (c : ℂ) {f : (Fin N → ℝ) → ℂ} (hf : ConvProp N f) :
    ConvProp N (c • f) := by
  refine ⟨hf.1.smul c, ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [integral_const_mul]
  refine (hf.2.const_mul c).congr fun K ↦ ?_
  unfold avgC
  rw [mul_sum, mul_sum, mul_sum]
  exact sum_congr rfl fun x _ ↦ by ring

theorem convProp_zero : ConvProp N 0 := by
  refine ⟨integrable_zero _ _ _, ?_⟩
  simp only [Pi.zero_apply, integral_zero]
  refine tendsto_const_nhds.congr fun K ↦ ?_
  simp [avgC]

theorem convProp_sum {ι : Type*} (s : Finset ι) (f : ι → (Fin N → ℝ) → ℂ)
    (hf : ∀ i ∈ s, ConvProp N (f i)) : ConvProp N (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convProp_zero
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact convProp_add (hf a (mem_insert_self a s))
      (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

theorem convProp_mono {k : ℕ} (L : Fin k → (Fin N → ℝ) →ₗ[ℝ] ℝ) :
    ConvProp N fun y ↦ ∏ l, (L l y : ℂ) := by
  set a : Fin k → Fin N → ℝ := fun l i ↦ L l (Pi.single i 1) with ha
  have hL : ∀ l (y : Fin N → ℝ), (L l y : ℂ) = ∑ i, (y i : ℂ) * (a l i : ℂ) := by
    intro l y
    conv_lhs => rw [show y = ∑ i, y i • (Pi.single i 1 : Fin N → ℝ) by
      funext j; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, ha]
  have e : (fun y ↦ ∏ l, (L l y : ℂ)) =
      ∑ ι : Fin k → Fin N, ((∏ l, a l (ι l) : ℝ) : ℂ) •
        fun y ↦ ((∏ l, y (ι l) : ℝ) : ℂ) := by
    funext y
    simp_rw [hL]
    rw [Fintype.prod_sum (fun l i ↦ (y i : ℂ) * (a l i : ℂ)), Finset.sum_apply]
    refine sum_congr rfl fun ι _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_prod]
    rw [prod_mul_distrib]
    ring
  rw [e]
  exact convProp_sum _ _ fun ι _ ↦ convProp_smul _ (convProp_monomial ι)

/-- **Polynomial functions: convergence of cube averages to Gaussian integrals.** -/
theorem convProp_of_mem {D : ℕ} {g : (Fin N → ℝ) → ℂ} (hg : g ∈ polyFns (Fin N → ℝ) D) :
    ConvProp N g := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨k, -, L, rfl⟩ := hg
    exact convProp_mono L
  | zero => exact convProp_zero
  | add f g _ _ hf hg => exact convProp_add hf hg
  | smul c f _ hf => exact convProp_smul c hf

/-- **Hypercontractivity on the cube `{±1}^{N×K}`.** -/
theorem hyper_cubeZ {p : ℕ} (hp : 1 ≤ p) {m : ℕ} {F : (Fin N → Fin K → ℝ) → ℂ}
    (hF : F ∈ polyFns (Fin N → Fin K → ℝ) m) :
    (avg fun x : Fin N → Fin K → Bool ↦ ‖F (cubeZ x)‖ ^ (2 * p)) ≤
      ((2 * p - 1 : ℝ) ^ m * avg fun x : Fin N → Fin K → Bool ↦ ‖F (cubeZ x)‖ ^ 2) ^ p := by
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
  have h := hyper_cube_poly hp (comp_mem_polyFns A hF)
  rw [havg, havg (fun x ↦ ‖F (cubeZ x)‖ ^ 2)]
  exact h

/-- **Gaussian hypercontractivity** for polynomial functions of the standard Gaussian vector:
`∫ |f|^{2p} dγ_N ≤ ((2p-1)^m ∫ |f|² dγ_N)^p` for `f` of degree `≤ m`. -/
theorem hyper_gaussian_std {p : ℕ} (hp : 1 ≤ p) {m : ℕ} {f : (Fin N → ℝ) → ℂ}
    (hf : f ∈ polyFns (Fin N → ℝ) m) :
    ∫ y, ‖f y‖ ^ (2 * p) ∂(gN N) ≤ ((2 * p - 1 : ℝ) ^ m * ∫ y, ‖f y‖ ^ 2 ∂(gN N)) ^ p := by
  set a : ℕ → ℝ := fun K ↦ avg fun x : Fin N → Fin K → Bool ↦
    ‖f (blockSum N K (cubeZ x))‖ ^ (2 * p)
  set b : ℕ → ℝ := fun K ↦ avg fun x : Fin N → Fin K → Bool ↦
    ‖f (blockSum N K (cubeZ x))‖ ^ 2
  have hab : ∀ K, a K ≤ ((2 * p - 1 : ℝ) ^ m * b K) ^ p := fun K ↦
    hyper_cubeZ hp (F := fun z ↦ f (blockSum N K z)) (comp_mem_polyFns _ hf)
  have hreal : ∀ {D : ℕ} {g : (Fin N → ℝ) → ℝ}, (fun y ↦ (g y : ℂ)) ∈ polyFns (Fin N → ℝ) D →
      Tendsto (fun K ↦ avg fun x : Fin N → Fin K → Bool ↦ g (blockSum N K (cubeZ x))) atTop
        (𝓝 (∫ y, g y ∂(gN N))) := by
    intro D g hg
    have h := (convProp_of_mem hg).2
    simp_rw [avgC_ofReal, integral_complex_ofReal] at h
    have h' := (Complex.continuous_re.tendsto _).comp h
    simpa only [Function.comp_def, Complex.ofReal_re] using h'
  have ha : Tendsto a atTop (𝓝 (∫ y, ‖f y‖ ^ (2 * p) ∂(gN N))) :=
    hreal (normPow_mem_polyFns hf p)
  have hb : Tendsto b atTop (𝓝 (∫ y, ‖f y‖ ^ 2 ∂(gN N))) := hreal (normSq_mem_polyFns hf)
  have hc : Continuous fun t : ℝ ↦ ((2 * p - 1 : ℝ) ^ m * t) ^ p := by fun_prop
  exact le_of_tendsto_of_tendsto' ha ((hc.tendsto _).comp hb) hab

end WaveTurbulence.Hyper
