/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.SignedOperator
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Analytic properties of the signed operator `C^{η,ι}`

Supporting results about the operator of Definition 2.1:

* `norm_signedOperator_le`: `‖C^{η,ι}(t,f₁,…,f₅)‖_A ≤ |ε| ‖Q^η‖_∞ ∏_i ‖f_i‖_A` in the Wiener norm.
* `signedOperator_update_add`, `signedOperator_update_smul`: `C^{η,ι}(t,·)` is 5-linear.
* `signedOperatorCML`: `C^{η,ι}(t,·)` as a continuous multilinear map.
* `continuous_signedOperator`: `(t, f) ↦ C^{η,ι}(t, f)` is jointly continuous.

These make the Duhamel integrals of Definition 2.4 genuine (Bochner) integrals of continuous
integrands; see `TreeExpansion`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate BoundedContinuousFunction
open Filter Topology

namespace WaveTurbulence

open Torus

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]

/-- The real number `L^{d/2}`. -/
abbrev halfPow (d : ℕ) (L : ℝ) : ℝ := L ^ ((d : ℝ) / 2)

theorem halfPow_pos : 0 < halfPow d L := Real.rpow_pos_of_pos hL.out _

theorem halfPow_pow_four : halfPow d L ^ 4 = L ^ (2 * d) := by
  rw [halfPow, ← Real.rpow_natCast, ← Real.rpow_mul hL.out.le]
  norm_num
  rw [show (d : ℝ) / 2 * 4 = ((2 * d : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]

namespace WienerAlgebra

theorem norm_mFourierCoeff_eq (f : WienerAlgebra d L) (n : Fin d → ℤ) :
    ‖mFourierCoeff f n‖ = (halfPow d L)⁻¹ * ‖fourierHat f (-n)‖ := by
  rw [mFourierCoeff_eq_fourierHat, norm_mul, norm_inv, cpow_half_eq, Complex.norm_real,
    Real.norm_of_nonneg halfPow_pos.le]

/-- The Wiener norm in the paper's normalisation: `‖f‖_A = L^{-d/2} ∑_k |f̂(k)|`. -/
theorem norm_eq_tsum_fourierHat (f : WienerAlgebra d L) :
    ‖f‖ = (halfPow d L)⁻¹ * ∑' n, ‖fourierHat f n‖ := by
  rw [norm_eq_tsum, tsum_congr (norm_mFourierCoeff_eq f), tsum_mul_left]
  congr 1
  exact (Equiv.neg (Fin d → ℤ)).tsum_eq fun n ↦ ‖fourierHat f n‖

theorem tsum_norm_fourierHat (f : WienerAlgebra d L) :
    ∑' n, ‖fourierHat f n‖ = halfPow d L * ‖f‖ := by
  rw [norm_eq_tsum_fourierHat, mul_inv_cancel_left₀ halfPow_pos.ne']

/-- If `ĝ(k) = a ∑_{k₁+⋯+k₅ = k} H(k₁,…,k₅)` with `H ∈ ℓ¹`, then `‖g‖_A ≤ L^{-d/2} |a| ‖H‖_{ℓ¹}`. -/
theorem norm_le_of_fourierHat_eq_fiber (g : WienerAlgebra d L) (a : ℂ)
    {H : (Fin 5 → Fin d → ℤ) → ℂ} (hH : Summable fun p ↦ ‖H p‖)
    (hg : ∀ n, fourierHat g n = a * ∑' p : (fun p : Fin 5 → Fin d → ℤ ↦ ∑ i, p i) ⁻¹' {n}, H p) :
    ‖g‖ ≤ (halfPow d L)⁻¹ * ‖a‖ * ∑' p, ‖H p‖ := by
  obtain ⟨hs, hle⟩ := summable_norm_tsum_fiberwise (fun p : Fin 5 → Fin d → ℤ ↦ ∑ i, p i) hH
  rw [norm_eq_tsum_fourierHat, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr halfPow_pos.le)
  calc ∑' n, ‖fourierHat g n‖
      = ∑' n, ‖a‖ * ‖∑' p : (fun p : Fin 5 → Fin d → ℤ ↦ ∑ i, p i) ⁻¹' {n}, H p‖ := by
        simp only [hg, norm_mul]
    _ = ‖a‖ * ∑' n, ‖∑' p : (fun p : Fin 5 → Fin d → ℤ ↦ ∑ i, p i) ⁻¹' {n}, H p‖ :=
        tsum_mul_left
    _ ≤ ‖a‖ * ∑' p, ‖H p‖ := by gcongr

end WienerAlgebra

open WienerAlgebra

section Bounds

variable (ε : ℝ) (Q : Fin 2 → Multiplier d) (η : Fin 2) (ι : ℤˣ) (t : ℝ)

/-- The prefactor `-iιε/L^{2d}` in Definition 2.1. -/
abbrev signedOperatorPrefactor (d : ℕ) (L : ℝ) : ℂ :=
  -(Complex.I * ((ι : ℤ) : ℂ) * ε) / (L : ℂ) ^ (2 * d)

theorem norm_signedOperatorPrefactor :
    ‖signedOperatorPrefactor ε ι d L‖ = |ε| / L ^ (2 * d) := by
  rcases Int.units_eq_one_or ι with rfl | rfl <;>
    simp [signedOperatorPrefactor, Complex.norm_real, abs_of_pos hL.out]

variable (f : Fin 5 → WienerAlgebra d L)

/-- The Fourier transform of `C^{η,ι}(t,f)` as a fibre sum of the kernel. -/
theorem fourierHat_signedOperator_eq_kernel (n : Fin d → ℤ) :
    fourierHat (signedOperator ε Q η ι t f) n =
      signedOperatorPrefactor ε ι d L *
        ∑' p : (fun p : Fin 5 → Fin d → ℤ ↦ ∑ i, p i) ⁻¹' {n},
          signedOperatorKernel Q η ι t f p := by
  rw [fourierHat_signedOperator, signedOperatorCoeff]
  congr 1
  refine tsum_congr fun p ↦ ?_
  simp only [signedOperatorKernel]
  rw [show (∑ i, p.1 i) = n from p.2]

theorem tsum_norm_signedOperatorKernel_le :
    ∑' p, ‖signedOperatorKernel Q η ι t f p‖ ≤ ‖Q η‖ * ∏ i, (halfPow d L * ‖f i‖) := by
  have hprod := hasSum_prod_pi_of_nonneg 5 (fun i k ↦ ‖fourierHat (f i) k‖)
    (fun _ _ ↦ norm_nonneg _) (fun i ↦ (summable_fourierHat (f i)).norm)
  have hsum : Summable fun p ↦ ‖signedOperatorKernel Q η ι t f p‖ :=
    (summable_signedOperatorKernel Q η ι t f).norm
  calc ∑' p, ‖signedOperatorKernel Q η ι t f p‖
      ≤ ∑' p : Fin 5 → Fin d → ℤ, ‖Q η‖ * ∏ i, ‖fourierHat (f i) (p i)‖ :=
        hsum.tsum_le_tsum (fun p ↦ norm_signedOperatorSummand_le Q η ι t f _ p)
          (hprod.summable.mul_left _)
    _ = ‖Q η‖ * ∏ i, (halfPow d L * ‖f i‖) := by
        rw [tsum_mul_left, hprod.tsum_eq]
        simp only [tsum_norm_fourierHat]

/-- **Wiener-norm bound** for the signed operator:
`‖C^{η,ι}(t,f₁,…,f₅)‖_A ≤ |ε| ‖Q^η‖_∞ ∏_i ‖f_i‖_A`. -/
theorem norm_signedOperator_le :
    ‖signedOperator ε Q η ι t f‖ ≤ |ε| * ‖Q η‖ * ∏ i, ‖f i‖ := by
  have hsum : Summable fun p ↦ ‖signedOperatorKernel Q η ι t f p‖ :=
    (summable_signedOperatorKernel Q η ι t f).norm
  refine (norm_le_of_fourierHat_eq_fiber _ _ hsum
    (fourierHat_signedOperator_eq_kernel ε Q η ι t f)).trans ?_
  rw [norm_signedOperatorPrefactor]
  have hL0 : (0 : ℝ) < L ^ (2 * d) := pow_pos hL.out _
  have hh := halfPow_pos (d := d) (L := L)
  calc (halfPow d L)⁻¹ * (|ε| / L ^ (2 * d)) * ∑' p, ‖signedOperatorKernel Q η ι t f p‖
      ≤ (halfPow d L)⁻¹ * (|ε| / L ^ (2 * d)) * (‖Q η‖ * ∏ i, (halfPow d L * ‖f i‖)) := by
        gcongr
        exact tsum_norm_signedOperatorKernel_le Q η ι t f
    _ = |ε| * ‖Q η‖ * ∏ i, ‖f i‖ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          show halfPow d L ^ 5 = halfPow d L * halfPow d L ^ 4 by ring, halfPow_pow_four]
        field_simp

end Bounds

namespace WienerAlgebra

theorem fourierHat_add (u v : WienerAlgebra d L) :
    fourierHat (u + v : WienerAlgebra d L) = fourierHat u + fourierHat v := by
  funext n
  simp only [fourierHat_eq_mFourierCoeff, Pi.add_apply, ← mul_add]
  congr 1
  exact congrFun (mFourierCoeff_add u.toContinuousMap v.toContinuousMap) (-n)

theorem fourierHat_sub (u v : WienerAlgebra d L) :
    fourierHat (u - v : WienerAlgebra d L) = fourierHat u - fourierHat v := by
  funext n
  simp only [fourierHat_eq_mFourierCoeff, Pi.sub_apply, ← mul_sub]
  congr 1
  exact congrFun (mFourierCoeff_sub u.toContinuousMap v.toContinuousMap) (-n)

theorem fourierHat_smul (c : ℂ) (u : WienerAlgebra d L) :
    fourierHat (c • u : WienerAlgebra d L) = c • fourierHat u := by
  funext n
  simp only [fourierHat_eq_mFourierCoeff, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm]
  congr 1
  exact congrFun (mFourierCoeff_smul c u.toContinuousMap) (-n)

/-- `f ↦ f̂(k)` as a linear functional on `A(𝕋_L^d)`. -/
def fourierHatLM (n : Fin d → ℤ) : WienerAlgebra d L →ₗ[ℂ] ℂ where
  toFun f := fourierHat f n
  map_add' u v := congrFun (fourierHat_add u v) n
  map_smul' c u := congrFun (fourierHat_smul c u) n

@[simp]
theorem fourierHatLM_apply (n : Fin d → ℤ) (f : WienerAlgebra d L) :
    fourierHatLM n f = fourierHat f n := rfl

end WienerAlgebra

section Multilinear

variable (ε : ℝ) (Q : Fin 2 → Multiplier d) (η : Fin 2) (ι : ℤˣ) (t : ℝ)

/-- `(f₁,…,f₅) ↦ ∏_i f̂_i(k_i)` as a multilinear form. -/
def fourierProductML (p : Fin 5 → Fin d → ℤ) :
    MultilinearMap ℂ (fun _ : Fin 5 ↦ WienerAlgebra d L) ℂ :=
  (MultilinearMap.mkPiAlgebra ℂ (Fin 5) ℂ).compLinearMap fun i ↦ fourierHatLM (p i)

theorem signedOperatorKernel_eq (f : Fin 5 → WienerAlgebra d L) (p : Fin 5 → Fin d → ℤ) :
    signedOperatorKernel Q η ι t f p =
      Complex.exp (Complex.I * ((ι : ℤ) : ℂ) * t *
          resonanceFactor (freq L (∑ i, p i)) (fun i ↦ freq L (p i))) *
        signedMultiplier (Q η) ι (fun i ↦ freq L (p i)) * fourierProductML p f := by
  simp [signedOperatorKernel, signedOperatorSummand, fourierProductML]

variable [DecidableEq (Fin 5)] (f : Fin 5 → WienerAlgebra d L)

theorem signedOperatorKernel_update_add (j : Fin 5) (g h : WienerAlgebra d L)
    (p : Fin 5 → Fin d → ℤ) :
    signedOperatorKernel Q η ι t (Function.update f j (g + h)) p =
      signedOperatorKernel Q η ι t (Function.update f j g) p +
        signedOperatorKernel Q η ι t (Function.update f j h) p := by
  simp only [signedOperatorKernel_eq, MultilinearMap.map_update_add, mul_add]

theorem signedOperatorKernel_update_smul (j : Fin 5) (c : ℂ) (g : WienerAlgebra d L)
    (p : Fin 5 → Fin d → ℤ) :
    signedOperatorKernel Q η ι t (Function.update f j (c • g)) p =
      c * signedOperatorKernel Q η ι t (Function.update f j g) p := by
  simp only [signedOperatorKernel_eq, MultilinearMap.map_update_smul, smul_eq_mul]
  ring

theorem signedOperator_update_add (j : Fin 5) (g h : WienerAlgebra d L) :
    signedOperator ε Q η ι t (Function.update f j (g + h)) =
      signedOperator ε Q η ι t (Function.update f j g) +
        signedOperator ε Q η ι t (Function.update f j h) := by
  refine ext_fourierHat (funext fun n ↦ ?_)
  rw [fourierHat_add, Pi.add_apply, fourierHat_signedOperator_eq_kernel,
    fourierHat_signedOperator_eq_kernel, fourierHat_signedOperator_eq_kernel, ← mul_add]
  congr 1
  simp_rw [signedOperatorKernel_update_add]
  exact Summable.tsum_add ((summable_signedOperatorKernel Q η ι t _).subtype _)
    ((summable_signedOperatorKernel Q η ι t _).subtype _)

theorem signedOperator_update_smul (j : Fin 5) (c : ℂ) (g : WienerAlgebra d L) :
    signedOperator ε Q η ι t (Function.update f j (c • g)) =
      c • signedOperator ε Q η ι t (Function.update f j g) := by
  refine ext_fourierHat (funext fun n ↦ ?_)
  rw [fourierHat_smul, Pi.smul_apply, fourierHat_signedOperator_eq_kernel,
    fourierHat_signedOperator_eq_kernel, smul_eq_mul, mul_left_comm]
  congr 1
  simp_rw [signedOperatorKernel_update_smul]
  exact Summable.tsum_mul_left c ((summable_signedOperatorKernel Q η ι t _).subtype _)

end Multilinear

section ContinuousMultilinear

variable (ε : ℝ) (Q : Fin 2 → Multiplier d) (η : Fin 2) (ι : ℤˣ) (t : ℝ)

/-- `C^{η,ι}(t, ·)` as a multilinear map. -/
def signedOperatorML : MultilinearMap ℂ (fun _ : Fin 5 ↦ WienerAlgebra d L) (WienerAlgebra d L)
    where
  toFun f := signedOperator ε Q η ι t f
  map_update_add' f j g h := signedOperator_update_add ε Q η ι t f j g h
  map_update_smul' f j c g := signedOperator_update_smul ε Q η ι t f j c g

/-- `C^{η,ι}(t, ·)` as a continuous multilinear map, of norm at most `|ε| ‖Q^η‖_∞`. -/
def signedOperatorCML :
    ContinuousMultilinearMap ℂ (fun _ : Fin 5 ↦ WienerAlgebra d L) (WienerAlgebra d L) :=
  (signedOperatorML ε Q η ι t).mkContinuous (|ε| * ‖Q η‖)
    (norm_signedOperator_le ε Q η ι t)

@[simp]
theorem signedOperatorCML_apply (f : Fin 5 → WienerAlgebra d L) :
    signedOperatorCML ε Q η ι t f = signedOperator ε Q η ι t f := rfl

theorem norm_signedOperatorCML_le : ‖signedOperatorCML (L := L) ε Q η ι t‖ ≤ |ε| * ‖Q η‖ :=
  MultilinearMap.mkContinuous_norm_le _ (by positivity) _

end ContinuousMultilinear

section Continuity

variable (ε : ℝ) (Q : Fin 2 → Multiplier d) (η : Fin 2) (ι : ℤˣ) (f : Fin 5 → WienerAlgebra d L)

theorem continuous_signedOperatorKernel_time (p : Fin 5 → Fin d → ℤ) :
    Continuous fun t ↦ signedOperatorKernel Q η ι t f p := by
  simp only [signedOperatorKernel_eq]
  fun_prop

theorem norm_signedOperator_sub_le (t t' : ℝ) :
    ‖signedOperator ε Q η ι t f - signedOperator ε Q η ι t' f‖ ≤
      (halfPow d L)⁻¹ * ‖signedOperatorPrefactor ε ι d L‖ *
        ∑' p, ‖signedOperatorKernel Q η ι t f p - signedOperatorKernel Q η ι t' f p‖ := by
  have h₁ := summable_signedOperatorKernel Q η ι t f
  have h₂ := summable_signedOperatorKernel Q η ι t' f
  refine norm_le_of_fourierHat_eq_fiber _ _ (h₁.sub h₂).norm fun n ↦ ?_
  rw [fourierHat_sub, Pi.sub_apply, fourierHat_signedOperator_eq_kernel,
    fourierHat_signedOperator_eq_kernel, ← mul_sub]
  congr 1
  exact (Summable.tsum_sub (h₁.subtype _) (h₂.subtype _)).symm

/-- For fixed `f`, `t ↦ C^{η,ι}(t, f)` is continuous (dominated convergence on the kernel). -/
theorem continuous_signedOperator_time :
    Continuous fun t ↦ signedOperator ε Q η ι t f := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun t ↦ norm_signedOperator_sub_le ε Q η ι f t t₀) ?_
  have hbound : Summable fun p : Fin 5 → Fin d → ℤ ↦
      2 * (‖Q η‖ * ∏ i, ‖fourierHat (f i) (p i)‖) :=
    ((summable_prod_pi_of_nonneg 5 (fun i k ↦ ‖fourierHat (f i) k‖)
      (fun _ _ ↦ norm_nonneg _) (fun i ↦ (summable_fourierHat (f i)).norm)).mul_left _).mul_left 2
  have hlim := tendsto_tsum_of_dominated_convergence
    (f := fun t p ↦ ‖signedOperatorKernel Q η ι t f p - signedOperatorKernel Q η ι t₀ f p‖)
    (g := fun _ ↦ (0 : ℝ)) (𝓕 := 𝓝 t₀) hbound
    (fun p ↦ by
      have := (((continuous_signedOperatorKernel_time Q η ι f p).sub
        (continuous_const (y := signedOperatorKernel Q η ι t₀ f p))).norm).tendsto t₀
      simpa using this)
    (Eventually.of_forall fun t p ↦ by
      rw [norm_norm, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (norm_signedOperatorSummand_le Q η ι t f _ p)
        (norm_signedOperatorSummand_le Q η ι t₀ f _ p)))
  simpa using hlim.const_mul ((halfPow d L)⁻¹ * ‖signedOperatorPrefactor ε ι d L‖)

/-- `(t, f) ↦ C^{η,ι}(t, f)` is jointly continuous. -/
theorem continuous_signedOperator :
    Continuous fun x : ℝ × (Fin 5 → WienerAlgebra d L) ↦ signedOperator ε Q η ι x.1 x.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, f₀⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have key : ∀ x : ℝ × (Fin 5 → WienerAlgebra d L),
      ‖signedOperator ε Q η ι x.1 x.2 - signedOperator ε Q η ι t₀ f₀‖ ≤
        |ε| * ‖Q η‖ * 5 * max ‖x.2‖ ‖f₀‖ ^ 4 * ‖x.2 - f₀‖ +
          ‖signedOperator ε Q η ι x.1 f₀ - signedOperator ε Q η ι t₀ f₀‖ := by
    intro x
    have h := (signedOperatorCML ε Q η ι x.1).norm_image_sub_le x.2 f₀
    simp only [signedOperatorCML_apply, Fintype.card_fin, Nat.cast_ofNat] at h
    have hC := norm_signedOperatorCML_le (L := L) ε Q η ι x.1
    calc ‖signedOperator ε Q η ι x.1 x.2 - signedOperator ε Q η ι t₀ f₀‖
        = ‖(signedOperator ε Q η ι x.1 x.2 - signedOperator ε Q η ι x.1 f₀) +
            (signedOperator ε Q η ι x.1 f₀ - signedOperator ε Q η ι t₀ f₀)‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ ‖signedOperator ε Q η ι x.1 x.2 - signedOperator ε Q η ι x.1 f₀‖ +
            ‖signedOperator ε Q η ι x.1 f₀ - signedOperator ε Q η ι t₀ f₀‖ := norm_add_le _ _
      _ ≤ _ := by
          gcongr
          exact h.trans (by gcongr)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) key ?_
  have h₁ : Tendsto (fun x : ℝ × (Fin 5 → WienerAlgebra d L) ↦
      |ε| * ‖Q η‖ * 5 * max ‖x.2‖ ‖f₀‖ ^ 4 * ‖x.2 - f₀‖) (𝓝 (t₀, f₀)) (𝓝 0) := by
    have hc : Continuous fun x : ℝ × (Fin 5 → WienerAlgebra d L) ↦
        |ε| * ‖Q η‖ * 5 * max ‖x.2‖ ‖f₀‖ ^ 4 * ‖x.2 - f₀‖ := by fun_prop
    simpa using hc.tendsto (t₀, f₀)
  have h₂ : Tendsto (fun x : ℝ × (Fin 5 → WienerAlgebra d L) ↦
      ‖signedOperator ε Q η ι x.1 f₀ - signedOperator ε Q η ι t₀ f₀‖) (𝓝 (t₀, f₀)) (𝓝 0) := by
    have h := ((continuous_signedOperator_time ε Q η ι f₀).comp continuous_fst).tendsto (t₀, f₀)
    rw [tendsto_iff_norm_sub_tendsto_zero] at h
    exact h
  simpa using h₁.add h₂

theorem Continuous.signedOperator {X : Type*} [TopologicalSpace X] {τ : X → ℝ}
    {g : X → Fin 5 → WienerAlgebra d L} (hτ : Continuous τ) (hg : Continuous g) :
    Continuous fun x ↦ WaveTurbulence.signedOperator ε Q η ι (τ x) (g x) :=
  Continuous.comp
    (g := fun y : ℝ × (Fin 5 → WienerAlgebra d L) ↦ WaveTurbulence.signedOperator ε Q η ι y.1 y.2)
    (f := fun x ↦ (τ x, g x)) (continuous_signedOperator ε Q η ι) (hτ.prodMk hg)

end Continuity

end WaveTurbulence
