/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.SimplexIntegral
public import WaveTurbulence.OrderSimplex
public import WaveTurbulence.CoupleTimeVolume
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Corollary 3.4: the contour representation

For a couple `C` with `n = n(C) ≥ 1`, `δ > 0` and `t ≥ 0` (eqs. (3.4) and (3.5)),
`∫_{I_C(t)} ∏_𝔫 e^{iι_𝔫ε^{-1}Ω_𝔫t_𝔫} dt_𝔫 = (e^{nt/δ}/2π) ∑_{<' ∈ 𝕄(𝒩(C))} ∫_ℝ
  e^{-iξt}/(nδ^{-1} - iξ) ∏_𝔫 1/(nδ^{-1} - i(ξ + ε^{-1}ω_𝔫(<'))) dξ`,
with `ω_𝔫(<') = ∑_{𝔫 ≤' 𝔫'} ι_{𝔫'}Ω_{𝔫'}` (`contour_representation`).

The proof follows the paper.
- Up to a null set, `I_C(t)` is the disjoint union of the ordered simplices of the compatible
  total orders (`orderPolytope_ae_eq`; eq. (3.6)).
- Each simplex is relabelled to the standard one.
- Lemma 3.3 (the resolvent identity) is applied to each simplex.

The paper states the corollary for `t ∈ [0,δ]`; it holds for every `t ≥ 0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Complex
open scoped Real

namespace WaveTurbulence

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem integral_sortedRegion (e : Fin (Fintype.card ι) ≃ ι) (a : ι → ℝ) (t : ℝ) :
    ∫ x in sortedRegion e t, ∏ v, Complex.exp (I * a v * x v) =
      ∫ y in stdSorted (Fintype.card ι) t, ∏ i, Complex.exp (I * a (e i) * y i) := by
  have hmp := volume_measurePreserving_piCongrLeft (fun _ : ι ↦ ℝ) e
  rw [← hmp.setIntegral_preimage_emb
    (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) e).measurableEmbedding, preimage_sortedRegion]
  refine setIntegral_congr_fun (measurableSet_stdSorted _ _) fun y _ ↦ ?_
  rw [← Equiv.prod_comp e]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have happ : (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) e) y (e i) = y i :=
    Equiv.piCongrLeft_apply_apply (fun _ : ι ↦ ℝ) e y i
  rw [happ]

omit [DecidableEq ι] in
theorem integrableOn_sortedRegion (e : Fin (Fintype.card ι) ≃ ι) (a : ι → ℝ) (t : ℝ) :
    IntegrableOn (fun x : ι → ℝ ↦ ∏ v, Complex.exp (I * a v * x v)) (sortedRegion e t) := by
  have hsub : sortedRegion e t ⊆ Set.pi univ fun _ : ι ↦ Icc 0 t :=
    fun x hx v _ ↦ Ioo_subset_Icc_self (hx.1 v)
  have hfin : volume (sortedRegion e t) < ⊤ := by
    refine (measure_mono hsub).trans_lt ?_
    rw [volume_pi_pi]
    exact ENNReal.prod_lt_top fun _ _ ↦ measure_Icc_lt_top
  refine Measure.integrableOn_of_bounded (M := 1) hfin.ne
    (by fun_prop : Continuous fun x : ι → ℝ ↦ ∏ v, Complex.exp (I * a v * x v)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_prod]
  exact (Finset.prod_eq_one fun v _ ↦ norm_exp_I_mul _ _).le

/-- The integral over an order polytope is the sum over compatible enumerations of the
integrals over the standard ordered simplex. -/
theorem integral_orderPolytope (r : ι → ι → Prop) [DecidableRel r] (a : ι → ℝ) (t : ℝ) :
    ∫ x in orderPolytope r t, ∏ v, Complex.exp (I * a v * x v) =
      ∑ e ∈ linExt r, ∫ y in stdSorted (Fintype.card ι) t,
        ∏ i, Complex.exp (I * a (e i) * y i) := by
  rw [setIntegral_congr_set (orderPolytope_ae_eq r t),
    integral_biUnion_finset _ (fun e _ ↦ measurableSet_sortedRegion e t)
      (fun e _ e' _ hne ↦ disjoint_sortedRegion hne t)
      (fun e _ ↦ integrableOn_sortedRegion e a t)]
  exact Finset.sum_congr rfl fun e _ ↦ integral_sortedRegion e a t

/-- The open standard simplex and the paper's simplex `{0 ≤ t₁ < ⋯ < t_n ≤ t}` agree up to a null
set. -/
theorem integral_stdSorted_eq_closed (n : ℕ) (f : (Fin n → ℝ) → ℂ) (t : ℝ) :
    ∫ y in stdSorted n t, f y =
      ∫ y in {x : Fin n → ℝ | (∀ i, x i ∈ Icc 0 t) ∧ StrictMono x}, f y := by
  refine setIntegral_congr_set (ae_eq_set.mpr ⟨?_, ?_⟩)
  · rw [sdiff_eq_empty.mpr]
    · exact measure_empty
    · rintro x ⟨hx, hmono⟩
      exact ⟨fun i ↦ Ioo_subset_Icc_self (hx i), hmono⟩
  · refine measure_mono_null (fun x hx ↦ ?_) (volume_boundary_null (ι := Fin n) t)
    obtain ⟨⟨hx, hmono⟩, hnot⟩ := hx
    by_contra hc
    simp only [mem_ofPred_eq, not_exists, not_or] at hc
    exact hnot ⟨fun i ↦ ⟨lt_of_le_of_ne (hx i).1 (Ne.symm (hc i).1),
      lt_of_le_of_ne (hx i).2 (hc i).2⟩, hmono⟩

/-- **Contour representation on an order polytope.** -/
theorem integral_orderPolytope_resolvent (r : ι → ι → Prop) [DecidableRel r]
    (hn : 1 ≤ Fintype.card ι) (a : ι → ℝ) {ν : ℝ} (hν : 0 < ν) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in orderPolytope r t, ∏ v, Complex.exp (I * a v * x v) =
      ((Real.exp (ν * t) / (2 * π) : ℝ) : ℂ) * ∑ e ∈ linExt r,
        ∫ ξ : ℝ, Complex.exp (-I * ξ * t) / ((ν : ℂ) - I * ξ) *
          ∏ v, 1 / ((ν : ℂ) - I * (ξ + ∑ v', if e.symm v ≤ e.symm v' then a v' else 0)) := by
  rw [integral_orderPolytope, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [integral_stdSorted_eq_closed, resolvent_identity hn (fun i ↦ a (e i)) hν ht]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  simp only
  congr 1
  rw [← Equiv.prod_comp e]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  congr 3
  rw [← Equiv.sum_comp e]
  simp

end General

namespace Couple

variable (C : Couple) {d : ℕ}

/-- The ordered tail phase `ω_𝔫(<') = ∑_{𝔫 ≤' 𝔫'} ι_{𝔫'} Ω_{𝔫'}` of eq. (3.5), for the compatible
total order with enumeration `e`. -/
def tailPhase (L : ℝ) (κ : C.Decoration d) (e : Fin (Fintype.card C.Node) ≃ C.Node)
    (v : C.Node) : ℝ :=
  ∑ v', if e.symm v ≤ e.symm v' then ((C.nodeSign v' : ℤ) : ℝ) * C.nodeResonance L κ v' else 0

/-- **Corollary 3.4** (contour representation), eq. (3.4), for every `t ≥ 0`. -/
theorem contour_representation (hn : 1 ≤ Fintype.card C.Node) {δ : ℝ} (hδ : 0 < δ) {t : ℝ}
    (ht : 0 ≤ t) (ε L : ℝ) (κ : C.Decoration d) :
    ∫ τ in C.timeDomain t, ∏ v : C.Node,
        Complex.exp (I * ((C.nodeSign v : ℤ) : ℂ) * (ε⁻¹ : ℂ) * (C.nodeResonance L κ v : ℂ) * τ v) =
      ((Real.exp (Fintype.card C.Node * t / δ) / (2 * π) : ℝ) : ℂ) *
        ∑ e ∈ C.compatibleOrders, ∫ ξ : ℝ,
          Complex.exp (-I * ξ * t) / (((Fintype.card C.Node / δ : ℝ) : ℂ) - I * ξ) *
            ∏ v, 1 / (((Fintype.card C.Node / δ : ℝ) : ℂ) -
              I * (ξ + (ε⁻¹ : ℝ) * C.tailPhase L κ e v)) := by
  set a : C.Node → ℝ := fun v ↦ ((C.nodeSign v : ℤ) : ℝ) * ε⁻¹ * C.nodeResonance L κ v with ha
  have hint : ∀ τ : C.Node → ℝ, ∏ v : C.Node,
      Complex.exp (I * ((C.nodeSign v : ℤ) : ℂ) * (ε⁻¹ : ℂ) * (C.nodeResonance L κ v : ℂ) * τ v) =
      ∏ v, Complex.exp (I * a v * τ v) := fun τ ↦ by
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [ha]
    push_cast
    ring_nf
  simp_rw [hint]
  have hν : (0 : ℝ) < Fintype.card C.Node / δ := div_pos (by exact_mod_cast hn) hδ
  rw [C.timeDomain_eq_orderPolytope, integral_orderPolytope_resolvent C.nodeLE hn a hν ht,
    show Fintype.card C.Node / δ * t = Fintype.card C.Node * t / δ by ring]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ integral_congr_ae
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  simp only
  congr 1
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  congr 3
  congr 1
  rw [← Complex.ofReal_mul]
  congr 1
  rw [tailPhase, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v' _ ↦ ?_
  split_ifs
  · rw [ha]
    ring
  · simp

end Couple

end WaveTurbulence
