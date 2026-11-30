/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.Fourier
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The Wiener algebra `A(𝕋_L^d)`

`A(𝕋_L^d)` is the space of continuous functions on `𝕋_L^d` whose Fourier coefficients are
absolutely summable, normed by the `ℓ¹` norm of the (normalised) Fourier coefficients. Elements
are genuine physical-space functions: `WienerAlgebra d L` coerces to `𝕋_L^d → ℂ`.

This is the function class on which the library defines the paper's multilinear Fourier operators
(e.g. the quintic operator `C_η^ι` of Definition 2.1): their Fourier series converge absolutely,
and they map the class to itself.

## Main definitions

* `WienerAlgebra d L`: continuous functions with summable Fourier coefficients.
* `WienerAlgebra.toEll1ₗᵢ`: the linear isometric equivalence with `ℓ¹(ℤ^d)` given by the Fourier
  coefficients; in particular `WienerAlgebra d L` is a complex Banach space.
* `WienerAlgebra.conjugate`, `WienerAlgebra.conjₗᵢ`: pointwise complex conjugation, a real-linear
  isometric involution.

## Main results

* `WienerAlgebra.existsUnique_fourierHat_eq`: every summable family is the Fourier transform `f̂`
  (in the normalisation of eq. (1.1)) of exactly one element of `A(𝕋_L^d)`.
* `WienerAlgebra.fourierHat_conj`: `\hat{\bar f}(k) = \overline{f̂(-k)}`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory

namespace WaveTurbulence

namespace Torus

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]

/-- `f ↦ mFourierCoeff f n` as a continuous linear functional on `C(𝕋_L^d, ℂ)`. -/
def mFourierCoeffCLM (n : Fin d → ℤ) : C(Torus d L, ℂ) →L[ℂ] ℂ :=
  (innerSL ℂ (mFourierBasis n)).comp (ContinuousMap.toLp 2 (haarTorus d L) ℂ)

theorem mFourierCoeffCLM_apply (n : Fin d → ℤ) (f : C(Torus d L, ℂ)) :
    mFourierCoeffCLM n f = mFourierCoeff f n := by
  rw [mFourierCoeffCLM, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ← HilbertBasis.repr_apply_apply, mFourierBasis_repr, mFourierCoeff_toLp]

theorem mFourierCoeff_zero : mFourierCoeff (⇑(0 : C(Torus d L, ℂ))) = 0 := by
  ext n
  rw [← mFourierCoeffCLM_apply, map_zero, Pi.zero_apply]

theorem mFourierCoeff_add (f g : C(Torus d L, ℂ)) :
    mFourierCoeff (⇑(f + g)) = mFourierCoeff f + mFourierCoeff g := by
  ext n
  simp only [← mFourierCoeffCLM_apply, map_add, Pi.add_apply]

theorem mFourierCoeff_neg (f : C(Torus d L, ℂ)) :
    mFourierCoeff (⇑(-f)) = -mFourierCoeff f := by
  ext n
  simp only [← mFourierCoeffCLM_apply, map_neg, Pi.neg_apply]

theorem mFourierCoeff_sub (f g : C(Torus d L, ℂ)) :
    mFourierCoeff (⇑(f - g)) = mFourierCoeff f - mFourierCoeff g := by
  ext n
  simp only [← mFourierCoeffCLM_apply, map_sub, Pi.sub_apply]

theorem mFourierCoeff_smul (c : ℂ) (f : C(Torus d L, ℂ)) :
    mFourierCoeff (⇑(c • f)) = c • mFourierCoeff f := by
  ext n
  simp only [← mFourierCoeffCLM_apply, map_smul, Pi.smul_apply]

theorem mFourierCoeff_nsmul (k : ℕ) (f : C(Torus d L, ℂ)) :
    mFourierCoeff (⇑(k • f)) = k • mFourierCoeff f := by
  ext n
  simp only [← mFourierCoeffCLM_apply, map_nsmul, Pi.smul_apply]

theorem mFourierCoeff_zsmul (k : ℤ) (f : C(Torus d L, ℂ)) :
    mFourierCoeff (⇑(k • f)) = k • mFourierCoeff f := by
  ext n
  simp only [← mFourierCoeffCLM_apply, map_zsmul, Pi.smul_apply]

/-- Fourier coefficients of the complex conjugate: `c_n(\bar f) = \overline{c_{-n}(f)}`. -/
theorem mFourierCoeff_star (f : C(Torus d L, ℂ)) (n : Fin d → ℤ) :
    mFourierCoeff (⇑(star f)) n = conj (mFourierCoeff f (-n)) := by
  simp only [mFourierCoeff, ContinuousMap.star_apply, smul_eq_mul, ← integral_conj, map_mul,
    neg_neg, mFourier_neg, RCLike.star_def]

end Torus

open Torus

/-- An element `f ∈ ℓ¹` iff it is summable (for `ℂ`-valued families). -/
theorem memℓp_one_iff {ι : Type*} {c : ι → ℂ} : Memℓp c 1 ↔ Summable c := by
  rw [memℓp_gen_iff (by norm_num)]
  simp only [ENNReal.toReal_one, Real.rpow_one]
  exact summable_norm_iff

/-- The Wiener algebra `A(𝕋_L^d)`: continuous functions on `𝕋_L^d` whose Fourier coefficients are
(absolutely) summable. -/
structure WienerAlgebra (d : ℕ) (L : ℝ) [Fact (0 < L)] where
  /-- The underlying continuous function on `𝕋_L^d`. -/
  toContinuousMap : C(Torus d L, ℂ)
  /-- Its Fourier coefficients are summable. -/
  summable_mFourierCoeff : Summable (mFourierCoeff toContinuousMap)

namespace WienerAlgebra

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]

instance : FunLike (WienerAlgebra d L) (Torus d L) ℂ where
  coe f := f.toContinuousMap
  coe_injective f g h := by
    cases f; cases g
    congr
    exact DFunLike.coe_injective h

@[simp]
theorem coe_toContinuousMap (f : WienerAlgebra d L) : ⇑f.toContinuousMap = ⇑f := rfl

/-- Elements of `A(𝕋_L^d)` are continuous functions. -/
instance : ContinuousMapClass (WienerAlgebra d L) (Torus d L) ℂ where
  map_continuous f := f.toContinuousMap.continuous

theorem toContinuousMap_injective :
    Function.Injective (toContinuousMap : WienerAlgebra d L → C(Torus d L, ℂ)) := by
  intro f g h
  cases f; cases g
  congr

@[ext]
theorem ext {f g : WienerAlgebra d L} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

theorem continuous (f : WienerAlgebra d L) : Continuous f := f.toContinuousMap.continuous

instance : Zero (WienerAlgebra d L) where
  zero := ⟨0, by rw [mFourierCoeff_zero]; exact summable_zero⟩

instance : Add (WienerAlgebra d L) where
  add f g := ⟨f.toContinuousMap + g.toContinuousMap, by
    rw [mFourierCoeff_add]; exact f.summable_mFourierCoeff.add g.summable_mFourierCoeff⟩

instance : Neg (WienerAlgebra d L) where
  neg f := ⟨-f.toContinuousMap, by rw [mFourierCoeff_neg]; exact f.summable_mFourierCoeff.neg⟩

instance : Sub (WienerAlgebra d L) where
  sub f g := ⟨f.toContinuousMap - g.toContinuousMap, by
    rw [mFourierCoeff_sub]; exact f.summable_mFourierCoeff.sub g.summable_mFourierCoeff⟩

instance : SMul ℂ (WienerAlgebra d L) where
  smul c f := ⟨c • f.toContinuousMap, by
    rw [mFourierCoeff_smul]; exact f.summable_mFourierCoeff.const_smul c⟩

instance : SMul ℕ (WienerAlgebra d L) where
  smul k f := ⟨k • f.toContinuousMap, by
    rw [mFourierCoeff_nsmul]; exact f.summable_mFourierCoeff.const_smul k⟩

instance : SMul ℤ (WienerAlgebra d L) where
  smul k f := ⟨k • f.toContinuousMap, by
    rw [mFourierCoeff_zsmul]; exact f.summable_mFourierCoeff.const_smul k⟩

@[simp] theorem toContinuousMap_zero : (0 : WienerAlgebra d L).toContinuousMap = 0 := rfl
@[simp] theorem toContinuousMap_add (f g : WienerAlgebra d L) :
    (f + g).toContinuousMap = f.toContinuousMap + g.toContinuousMap := rfl
@[simp] theorem toContinuousMap_neg (f : WienerAlgebra d L) :
    (-f).toContinuousMap = -f.toContinuousMap := rfl
@[simp] theorem toContinuousMap_sub (f g : WienerAlgebra d L) :
    (f - g).toContinuousMap = f.toContinuousMap - g.toContinuousMap := rfl
@[simp] theorem toContinuousMap_smul (c : ℂ) (f : WienerAlgebra d L) :
    (c • f).toContinuousMap = c • f.toContinuousMap := rfl

@[simp] theorem coe_zero : ⇑(0 : WienerAlgebra d L) = 0 := rfl
@[simp] theorem coe_add (f g : WienerAlgebra d L) : ⇑(f + g) = ⇑f + ⇑g := rfl
@[simp] theorem coe_neg (f : WienerAlgebra d L) : ⇑(-f) = -⇑f := rfl
@[simp] theorem coe_sub (f g : WienerAlgebra d L) : ⇑(f - g) = ⇑f - ⇑g := rfl
@[simp] theorem coe_smul (c : ℂ) (f : WienerAlgebra d L) : ⇑(c • f) = c • ⇑f := rfl

instance : AddCommGroup (WienerAlgebra d L) :=
  toContinuousMap_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `toContinuousMap` as an additive homomorphism. -/
def toContinuousMapAddHom : WienerAlgebra d L →+ C(Torus d L, ℂ) where
  toFun := toContinuousMap
  map_zero' := rfl
  map_add' _ _ := rfl

instance : Module ℂ (WienerAlgebra d L) :=
  toContinuousMap_injective.module ℂ toContinuousMapAddHom fun _ _ ↦ rfl

/-- The Fourier coefficients of `f`, as an element of `ℓ¹(ℤ^d)`. -/
def toEll1 (f : WienerAlgebra d L) : lp (fun _ : Fin d → ℤ ↦ ℂ) 1 :=
  ⟨mFourierCoeff f, memℓp_one_iff.mpr f.summable_mFourierCoeff⟩

@[simp]
theorem toEll1_apply (f : WienerAlgebra d L) (n : Fin d → ℤ) :
    toEll1 f n = mFourierCoeff f n := rfl

/-- The Fourier coefficients, as a linear map into `ℓ¹(ℤ^d)`. -/
def toEll1ₗ : WienerAlgebra d L →ₗ[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 1 where
  toFun := toEll1
  map_add' f g := lp.ext (mFourierCoeff_add f.toContinuousMap g.toContinuousMap)
  map_smul' c f := lp.ext (mFourierCoeff_smul c f.toContinuousMap)

theorem toEll1_injective : Function.Injective (toEll1 : WienerAlgebra d L → _) := by
  intro f g h
  exact toContinuousMap_injective
    (eq_of_mFourierCoeff_eq (congrArg (fun c : lp (fun _ : Fin d → ℤ ↦ ℂ) 1 ↦ ⇑c) h))

/-- The function with prescribed summable Fourier coefficients `c`, namely the uniformly
convergent series `∑ c n • mFourier n`. -/
def ofEll1 (c : lp (fun _ : Fin d → ℤ ↦ ℂ) 1) : WienerAlgebra d L where
  toContinuousMap := ∑' n, c n • mFourier n
  summable_mFourierCoeff := by
    have hc : Summable (⇑c) := memℓp_one_iff.mp c.2
    rw [funext (mFourierCoeff_of_hasSum (summable_smul_mFourier hc).hasSum)]
    exact hc

@[simp]
theorem toEll1_ofEll1 (c : lp (fun _ : Fin d → ℤ ↦ ℂ) 1) :
    toEll1 (ofEll1 (d := d) (L := L) c) = c :=
  lp.ext (funext (mFourierCoeff_of_hasSum
    (summable_smul_mFourier (memℓp_one_iff.mp c.2)).hasSum))

@[simp]
theorem ofEll1_toEll1 (f : WienerAlgebra d L) : ofEll1 (toEll1 f) = f :=
  toEll1_injective (toEll1_ofEll1 _)

/-- The Wiener norm: the `ℓ¹` norm of the normalised Fourier coefficients. -/
instance : NormedAddCommGroup (WienerAlgebra d L) :=
  NormedAddCommGroup.induced (WienerAlgebra d L) (lp (fun _ : Fin d → ℤ ↦ ℂ) 1) toEll1ₗ
    toEll1_injective

theorem norm_toEll1 (f : WienerAlgebra d L) : ‖toEll1 f‖ = ‖f‖ := rfl

theorem norm_eq_tsum (f : WienerAlgebra d L) : ‖f‖ = ∑' n, ‖mFourierCoeff f n‖ := by
  rw [← norm_toEll1, lp.norm_eq_tsum_rpow (by norm_num)]
  simp

instance : NormedSpace ℂ (WienerAlgebra d L) where
  norm_smul_le c f := by
    rw [← norm_toEll1, ← norm_toEll1, ← norm_smul]
    exact le_of_eq (congrArg norm (toEll1ₗ.map_smul c f))

/-- The Fourier coefficients give a linear isometric equivalence `A(𝕋_L^d) ≃ ℓ¹(ℤ^d)`. -/
def toEll1ₗᵢ : WienerAlgebra d L ≃ₗᵢ[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 1 where
  __ := toEll1ₗ
  invFun := ofEll1
  left_inv := ofEll1_toEll1
  right_inv := toEll1_ofEll1
  norm_map' _ := rfl

instance : CompleteSpace (WienerAlgebra d L) :=
  (toEll1ₗᵢ (d := d) (L := L)).toIsometryEquiv.completeSpace

theorem summable_fourierHat (f : WienerAlgebra d L) : Summable (fourierHat f) :=
  (summable_fourierHat_iff _).mpr f.summable_mFourierCoeff

/-- Elements of `A(𝕋_L^d)` are determined by their Fourier transform `f̂`. -/
theorem ext_fourierHat {f g : WienerAlgebra d L} (h : fourierHat f = fourierHat g) : f = g :=
  toContinuousMap_injective (eq_of_fourierHat_eq h)

/-- **Characterisation theorem** for `A(𝕋_L^d)` with the Fourier transform of eq. (1.1): every
summable family `c` on `ℤ_L^d` is the Fourier transform `f̂` of exactly one `f ∈ A(𝕋_L^d)`. -/
theorem existsUnique_fourierHat_eq {c : (Fin d → ℤ) → ℂ} (hc : Summable c) :
    ∃! f : WienerAlgebra d L, fourierHat f = c := by
  have hc' : Summable fun n : Fin d → ℤ ↦ ((L : ℂ) ^ ((d : ℂ) / 2))⁻¹ * c (-n) :=
    ((Equiv.neg (Fin d → ℤ)).summable_iff.mpr hc).mul_left _
  obtain ⟨g, hg, -⟩ := existsUnique_mFourierCoeff_eq (L := L) hc'
  refine ⟨⟨g, hg ▸ hc'⟩, ?_, fun f hf ↦ ext_fourierHat ?_⟩
  · ext n
    change fourierHat g n = c n
    simp only [fourierHat_eq_mFourierCoeff, hg, neg_neg, mul_inv_cancel_left₀ cpow_half_ne_zero]
  · rw [hf]
    ext n
    change c n = fourierHat g n
    simp only [fourierHat_eq_mFourierCoeff, hg, neg_neg, mul_inv_cancel_left₀ cpow_half_ne_zero]

/-! ### Complex conjugation -/

/-- Pointwise complex conjugation on `A(𝕋_L^d)`. -/
def conjugate (f : WienerAlgebra d L) : WienerAlgebra d L where
  toContinuousMap := star f.toContinuousMap
  summable_mFourierCoeff := by
    rw [funext (mFourierCoeff_star f.toContinuousMap)]
    exact ((Equiv.neg (Fin d → ℤ)).summable_iff.mpr f.summable_mFourierCoeff).map
      (starRingEnd ℂ) Complex.continuous_conj

@[simp]
theorem conjugate_apply (f : WienerAlgebra d L) (x : Torus d L) :
    conjugate f x = starRingEnd ℂ (f x) := rfl

@[simp]
theorem conjugate_conjugate (f : WienerAlgebra d L) : conjugate (conjugate f) = f := by
  ext x
  simp

theorem norm_conjugate (f : WienerAlgebra d L) : ‖conjugate f‖ = ‖f‖ := by
  rw [norm_eq_tsum, norm_eq_tsum]
  change ∑' n, ‖mFourierCoeff (⇑(star f.toContinuousMap)) n‖ = _
  simp only [mFourierCoeff_star, Complex.norm_conj]
  exact (Equiv.neg (Fin d → ℤ)).tsum_eq fun n ↦ ‖mFourierCoeff f n‖

/-- Complex conjugation as a real-linear isometric involution of `A(𝕋_L^d)`. -/
def conjₗᵢ : WienerAlgebra d L ≃ₗᵢ[ℝ] WienerAlgebra d L where
  toFun := conjugate
  invFun := conjugate
  map_add' f g := by ext x; simp
  map_smul' r f := by
    ext x
    change starRingEnd ℂ ((r : ℂ) * f x) = (r : ℂ) * starRingEnd ℂ (f x)
    rw [map_mul, Complex.conj_ofReal]
  left_inv := conjugate_conjugate
  right_inv := conjugate_conjugate
  norm_map' := norm_conjugate

@[simp]
theorem conjₗᵢ_apply (f : WienerAlgebra d L) : conjₗᵢ f = conjugate f := rfl

/-- Fourier transform of a complex conjugate: `\hat{\bar f}(k) = \overline{f̂(-k)}`. -/
theorem fourierHat_conj (f : WienerAlgebra d L) (n : Fin d → ℤ) :
    fourierHat (conjugate f) n = starRingEnd ℂ (fourierHat f (-n)) :=
  Torus.fourierHat_conj f.toContinuousMap n

end WienerAlgebra

end WaveTurbulence
