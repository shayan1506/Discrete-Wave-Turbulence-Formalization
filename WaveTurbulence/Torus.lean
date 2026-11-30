/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The periodic torus `𝕋_L^d = (ℝ/2πLℤ)^d` and multivariate Fourier series

This file sets up the spatial domain of the library's convention, `𝕋_L^d = (ℝ/2πLℤ)^d`: with the
frequency lattice `ℤ_L^d = L^{-1}ℤ^d` and the exponentials `e^{ik·x}`, the period of each
coordinate is `2πL`. Concretely `𝕋_L^d` is `Fin d → AddCircle (2πL)`. The paper works on
`(ℝ/Lℤ)^d` with the lattice `(2π/L)ℤ^d`; its box of size `L` is the library's box of size
`L/(2π)`.

Two measures on the torus are relevant here:

* `volume`, Mathlib's product of the standard measures on `AddCircle (2πL)`, i.e. Lebesgue
  measure on a fundamental domain `[0,2πL)^d` (total mass `(2πL)^d`);
* `haarTorus`, the product of the normalised Haar measures `AddCircle.haarAddCircle`; this is a
  probability measure, and the Hilbert-space theory of Fourier series is developed for it.

We prove `volume = (2πL)^d • haarTorus`. The spatial measure `dx` of the library's convention
(`(2π)^{-d}` times Lebesgue measure, of total mass `L^d`) is `L^d • haarTorus`; it is introduced
in `WaveTurbulence.Fourier`.

The Fourier theory mirrors `Mathlib.Analysis.Fourier.AddCircleMulti`, which only treats the
period `1` (`UnitAddTorus`). The main new result is the characterisation theorem
`existsUnique_mFourierCoeff_eq`: every summable family of coefficients is the coefficient family
of exactly one continuous function.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate ENNReal Real
open Set Algebra Submodule MeasureTheory AddCircle

namespace WaveTurbulence

/-- The spatial domain `𝕋_L^d = [0, 2πL]^d` of the library's convention, with `2πL`-periodic
boundary conditions in every spatial variable, realised as `(ℝ/2πLℤ)^d = Fin d → AddCircle (2πL)`:
functions on this type are the periodic functions on the box. -/
abbrev Torus (d : ℕ) (L : ℝ) := Fin d → AddCircle (2 * π * L)

namespace Torus

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]

instance fact_two_pi_mul_pos : Fact (0 < 2 * π * L) := ⟨by have := hL.out; positivity⟩

/-- The product of the normalised Haar measures on `𝕋_L^d`; a probability measure. -/
abbrev haarTorus (d : ℕ) (L : ℝ) [Fact (0 < L)] : Measure (Torus d L) :=
  Measure.pi fun _ : Fin d => AddCircle.haarAddCircle

/-- Lebesgue measure on `𝕋_L^d` is `(2πL)^d` times the normalised Haar measure. -/
theorem volume_eq_smul_haarTorus :
    (volume : Measure (Torus d L)) = ENNReal.ofReal ((2 * π * L) ^ d) • haarTorus d L := by
  rw [MeasureTheory.volume_pi]
  refine Measure.pi_eq (μ := fun _ : Fin d => (volume : Measure (AddCircle (2 * π * L))))
    fun s _ ↦ ?_
  simp only [Measure.smul_apply, Measure.pi_pi, smul_eq_mul,
    AddCircle.volume_eq_smul_haarAddCircle, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow (fact_two_pi_mul_pos (L := L)).out.le]

section Monomials

variable (n : Fin d → ℤ)

/-- Exponential monomials on `𝕋_L^d`, indexed by the dual lattice `Fin d → ℤ`:
`mFourier n x = ∏ j, exp (i n_j x_j / L) = e^{i k·x}` with `k = n/L` (each factor is
`fourier (n_j)` on `AddCircle (2πL)`). -/
def mFourier : C(Torus d L, ℂ) where
  toFun x := ∏ i, fourier (n i) (x i)
  continuous_toFun := by fun_prop

variable {n} {x : Torus d L}

omit hL in
lemma mFourier_neg : mFourier (L := L) (-n) x = conj (mFourier n x) := by
  simp only [mFourier, Pi.neg_apply, fourier_neg, ContinuousMap.coe_mk, map_prod]

omit hL in
lemma mFourier_add {m : Fin d → ℤ} :
    mFourier (L := L) (m + n) x = mFourier m x * mFourier n x := by
  simp only [mFourier, Pi.add_apply, fourier_add, ContinuousMap.coe_mk,
    ← Finset.prod_mul_distrib]

omit hL in
lemma mFourier_zero : mFourier (L := L) (d := d) (0 : Fin d → ℤ) = 1 := by
  ext x
  simp only [mFourier, Pi.zero_apply, fourier_zero, Finset.prod_const_one,
    ContinuousMap.coe_mk, ContinuousMap.one_apply]

lemma mFourier_norm : ‖mFourier (L := L) n‖ = 1 := by
  apply le_antisymm
  · refine (ContinuousMap.norm_le _ zero_le_one).mpr fun i ↦ ?_
    simp only [mFourier, fourier_apply, ContinuousMap.coe_mk, norm_prod,
      Circle.norm_coe, Finset.prod_const_one, le_rfl]
  · refine (le_of_eq ?_).trans ((mFourier n).norm_coe_le_norm fun _ ↦ 0)
    simp only [mFourier, ContinuousMap.coe_mk, fourier_eval_zero,
      Finset.prod_const_one, CStarRing.norm_one]

omit hL in
lemma mFourier_single [DecidableEq (Fin d)] (z : Torus d L) (i : Fin d) :
    mFourier (Pi.single i 1) z = fourier 1 (z i) := by
  simp_rw [mFourier, ContinuousMap.coe_mk]
  have := Finset.prod_mul_prod_compl {i}
    (fun j ↦ fourier ((Pi.single i (1 : ℤ) : Fin d → ℤ) j) (z j))
  rw [Finset.prod_singleton, Finset.prod_congr rfl (fun j hj ↦ ?_)] at this
  · rw [← this, Finset.prod_const_one, mul_one, Pi.single_eq_same]
  · rw [Finset.mem_compl, Finset.mem_singleton] at hj
    simp only [Pi.single_eq_of_ne hj, fourier_zero]

end Monomials

section Algebra

/-- The star subalgebra of `C(𝕋_L^d, ℂ)` generated by `mFourier n` for `n ∈ ℤ^d`. -/
def mFourierSubalgebra (d : ℕ) (L : ℝ) : StarSubalgebra ℂ C(Torus d L, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (range mFourier)
  star_mem' := by
    change Algebra.adjoin ℂ (range (mFourier (L := L))) ≤
      star (Algebra.adjoin ℂ (range (mFourier (L := L))))
    refine adjoin_le ?_
    rintro _ ⟨n, rfl⟩
    refine subset_adjoin ⟨-n, ?_⟩
    ext1 x
    simp only [mFourier_neg, starRingEnd_apply, ContinuousMap.star_apply]

omit hL in
theorem mFourierSubalgebra_coe :
    (mFourierSubalgebra d L).toSubalgebra.toSubmodule = span ℂ (range (mFourier (L := L))) := by
  apply adjoin_eq_span_of_subset
  refine .trans (fun x ↦ Submonoid.closure_induction (fun _ ↦ id) ⟨0, ?_⟩ ?_) subset_span
  · ext z
    simp only [mFourier, Pi.zero_apply, fourier_zero, Finset.prod_const, one_pow,
      ContinuousMap.coe_mk, ContinuousMap.one_apply]
  · rintro _ _ _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
    refine ⟨m + n, ?_⟩
    ext z
    simp only [mFourier, Pi.add_apply, fourier_apply, fourier_add', Finset.prod_mul_distrib,
      ContinuousMap.coe_mk, ContinuousMap.mul_apply]

set_option backward.isDefEq.respectTransparency.types false in
theorem mFourierSubalgebra_separatesPoints :
    (mFourierSubalgebra d L).SeparatesPoints := by
  classical
  intro x y hxy
  rw [Ne, funext_iff, not_forall] at hxy
  obtain ⟨i, hi⟩ := hxy
  refine ⟨_, ⟨mFourier (Pi.single i 1), subset_adjoin ⟨Pi.single i 1, rfl⟩, rfl⟩, ?_⟩
  dsimp only
  rw [mFourier_single, mFourier_single, fourier_one, fourier_one, Ne, Subtype.coe_inj]
  contrapose hi
  exact AddCircle.injective_toCircle (fact_two_pi_mul_pos (L := L)).out.ne' hi

theorem mFourierSubalgebra_closure_eq_top : (mFourierSubalgebra d L).topologicalClosure = ⊤ :=
  ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
    mFourierSubalgebra_separatesPoints

/-- The linear span of the monomials `mFourier n` is dense in `C(𝕋_L^d, ℂ)`. -/
theorem span_mFourier_closure_eq_top :
    (span ℂ (range (mFourier (L := L) (d := d)))).topologicalClosure = ⊤ := by
  rw [← mFourierSubalgebra_coe]
  exact congr_arg (Subalgebra.toSubmodule <| StarSubalgebra.toSubalgebra ·)
    mFourierSubalgebra_closure_eq_top

end Algebra

section Lp

/-- The monomials `mFourier n`, as elements of the `Lp` space (for the normalised Haar measure)
of functions on `𝕋_L^d`. -/
abbrev mFourierLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : Fin d → ℤ) : Lp ℂ p (haarTorus d L) :=
  ContinuousMap.toLp (E := ℂ) p (haarTorus d L) ℂ (mFourier n)

theorem coeFn_mFourierLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : Fin d → ℤ) :
    mFourierLp (d := d) (L := L) p n =ᵐ[haarTorus d L] mFourier n :=
  ContinuousMap.coeFn_toLp (haarTorus d L) (mFourier n)

theorem span_mFourierLp_closure_eq_top {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    (span ℂ (range (mFourierLp (d := d) (L := L) p))).topologicalClosure = ⊤ := by
  simpa only [map_span, ContinuousLinearMap.coe_coe, ← range_comp, Function.comp_def] using
    (ContinuousMap.toLp_denseRange ℂ (haarTorus d L) ℂ hp).topologicalClosure_map_submodule
      span_mFourier_closure_eq_top

/-- The monomials `mFourierLp 2 n` are an orthonormal set in `L²(𝕋_L^d)`. -/
theorem orthonormal_mFourier : Orthonormal ℂ (mFourierLp (d := d) (L := L) 2) := by
  rw [orthonormal_iff_ite]
  intro m n
  simp only [ContinuousMap.inner_toLp, ← mFourier_neg, ← mFourier_add]
  split_ifs with h
  · simpa only [h, add_neg_cancel, mFourier_zero, probReal_univ, one_smul] using!
      integral_const (α := Torus d L) (μ := haarTorus d L) (1 : ℂ)
  rw [mFourier, ContinuousMap.coe_mk, MeasureTheory.integral_fintype_prod_eq_prod]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simpa only [eq_false_intro hi, ite_false, ContinuousMap.inner_toLp, ← fourier_neg,
    ← fourier_add] using! (orthonormal_iff_ite.mp (orthonormal_fourier (T := 2 * π * L))) (m i)
    (n i)

end Lp

section fourierCoeff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The `n`-th (normalised) Fourier coefficient of a function `𝕋_L^d → E`, defined as the integral
of `mFourier (-n) t • f t` against the normalised Haar measure. This is the multivariate analogue
of Mathlib's `fourierCoeff`; the `L^{-d/2}`-normalised Fourier transform of eq. (1.1) is defined
with the spatial measure `dx` in `WaveTurbulence.Fourier`, and related to this one there. -/
def mFourierCoeff (f : Torus d L → E) (n : Fin d → ℤ) : E :=
  ∫ t, mFourier (-n) t • f t ∂haarTorus d L

end fourierCoeff

section FourierL2

local notation "L²(" α ")" => Lp ℂ 2 (haarTorus d L : Measure α)

/-- `mFourierBasis` is a `(Fin d → ℤ)`-indexed Hilbert basis for `L²(𝕋_L^d)`. -/
def mFourierBasis : HilbertBasis (Fin d → ℤ) ℂ L²(Torus d L) :=
  HilbertBasis.mk orthonormal_mFourier (span_mFourierLp_closure_eq_top (by simp)).ge

@[simp]
theorem coe_mFourierBasis : ⇑(mFourierBasis (d := d) (L := L)) = mFourierLp 2 :=
  HilbertBasis.coe_mk _ _

theorem mFourierBasis_repr (f : L²(Torus d L)) (i : Fin d → ℤ) :
    mFourierBasis.repr f i = mFourierCoeff f i := by
  trans ∫ t, conj (mFourierLp 2 i t) * f t ∂haarTorus d L
  · rw [mFourierBasis.repr_apply_apply f i, MeasureTheory.L2.inner_def, coe_mFourierBasis]
    simp only [RCLike.inner_apply, mul_comm]
  · apply integral_congr_ae
    filter_upwards [coeFn_mFourierLp 2 i] with _ ht
    rw [ht, ← mFourier_neg, smul_eq_mul]

/-- The Fourier series of an `L²` function `f` sums to `f` in the `L²` norm. -/
theorem hasSum_mFourier_series_L2 (f : L²(Torus d L)) :
    HasSum (fun i ↦ mFourierCoeff f i • mFourierLp 2 i) f := by
  simpa [← coe_mFourierBasis, mFourierBasis_repr] using mFourierBasis.hasSum_repr f

end FourierL2

section Convergence

variable (f : C(Torus d L, ℂ))

theorem mFourierCoeff_toLp (n : Fin d → ℤ) :
    mFourierCoeff (f.toLp 2 (haarTorus d L) ℂ) n = mFourierCoeff f n :=
  integral_congr_ae (ae_eq_rfl.mul <| f.coeFn_toAEEqFun _)

variable {f}

/-- If the Fourier coefficients of a continuous `f` are summable, its Fourier series converges
uniformly to `f`. -/
theorem hasSum_mFourier_series_of_summable (h : Summable (mFourierCoeff f)) :
    HasSum (fun i ↦ mFourierCoeff f i • mFourier i) f := by
  have sum_L2 := hasSum_mFourier_series_L2 (ContinuousMap.toLp 2 (haarTorus d L) ℂ f)
  simp only [mFourierCoeff_toLp] at sum_L2
  refine ContinuousMap.hasSum_of_hasSum_Lp (.of_norm ?_) sum_L2
  simpa only [norm_smul, mFourier_norm, mul_one] using h.norm

end Convergence

section Characterization

/-- A continuous function on `𝕋_L^d` is determined by its Fourier coefficients. -/
theorem eq_of_mFourierCoeff_eq {f g : C(Torus d L, ℂ)} (h : mFourierCoeff f = mFourierCoeff g) :
    f = g := by
  refine ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) (haarTorus d L) ?_
  refine mFourierBasis.repr.injective (lp.ext (funext fun n ↦ ?_))
  simp only [mFourierBasis_repr, mFourierCoeff_toLp, h]

/-- For a summable family `c` of coefficients, the series `∑ c n • mFourier n` converges in
`C(𝕋_L^d, ℂ)` (i.e. uniformly). -/
theorem summable_smul_mFourier {c : (Fin d → ℤ) → ℂ} (hc : Summable c) :
    Summable fun n ↦ c n • mFourier (L := L) n :=
  .of_norm <| by simpa only [norm_smul, mFourier_norm, mul_one] using hc.norm

/-- If a series `∑ c n • mFourier n` converges uniformly to `f`, then the Fourier coefficients
of `f` are the `c n`. -/
theorem mFourierCoeff_of_hasSum {c : (Fin d → ℤ) → ℂ} {f : C(Torus d L, ℂ)}
    (hf : HasSum (fun n ↦ c n • mFourier n) f) (n : Fin d → ℤ) :
    mFourierCoeff f n = c n := by
  classical
  have hL2 : HasSum (fun m ↦ c m • mFourierLp (d := d) (L := L) 2 m)
      (ContinuousMap.toLp 2 (haarTorus d L) ℂ f) := by
    simpa only [map_smul] using hf.mapL (ContinuousMap.toLp 2 (haarTorus d L) ℂ)
  have h := hL2.mapL (innerSL ℂ (mFourierLp (d := d) (L := L) 2 n))
  simp only [map_smul, innerSL_apply_apply, smul_eq_mul,
    orthonormal_iff_ite.mp orthonormal_mFourier n, mul_ite, mul_one, mul_zero] at h
  have h' : HasSum (fun m ↦ if n = m then c m else 0) (c n) := by
    convert hasSum_ite_eq' n (c n) using 2 with m
    split_ifs with hm
    · rw [hm]
    · rfl
  rw [← mFourierCoeff_toLp, ← mFourierBasis_repr, HilbertBasis.repr_apply_apply,
    coe_mFourierBasis]
  exact h.unique h'

/-- **Characterisation theorem.** Every summable family `c` of coefficients is the family of
Fourier coefficients of exactly one continuous function on `𝕋_L^d`. -/
theorem existsUnique_mFourierCoeff_eq {c : (Fin d → ℤ) → ℂ} (hc : Summable c) :
    ∃! f : C(Torus d L, ℂ), mFourierCoeff f = c :=
  ⟨∑' n, c n • mFourier n,
    funext (mFourierCoeff_of_hasSum (summable_smul_mFourier hc).hasSum),
    fun _ hg ↦ eq_of_mFourierCoeff_eq
      (hg.trans (funext (mFourierCoeff_of_hasSum (summable_smul_mFourier hc).hasSum)).symm)⟩

end Characterization

end Torus

end WaveTurbulence
