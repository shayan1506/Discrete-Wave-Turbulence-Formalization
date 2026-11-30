/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.Perm

/-!
# Volumes of ordered simplices and order polytopes

Let `ι` be a finite set with `n` elements and `r` a relation on `ι`. A *compatible
enumeration* (`linExt r`) is a bijection `e : Fin n ≃ ι` such that `r a b` implies
`e⁻¹ a ≤ e⁻¹ b`. These are the compatible total orders `𝕄(𝒮)` of Definition 3.1, each given by
its enumeration `f_{<'}`.

The main result is `volume_orderPolytope`: for `t ≥ 0`, the order polytope
`{x ∈ [0,t]^ι | r a b → x_a ≤ x_b}` has volume `|𝕄| tⁿ/n!`. The proof:
* almost every point of `(0,t)^ι` has distinct coordinates;
* such a point lies in exactly one sorted region `{x_{e(0)} < ⋯ < x_{e(n-1)}}`;
* all `n!` sorted regions have the same volume, so each has volume `tⁿ/n!`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace WaveTurbulence

variable {ι : Type*} [Fintype ι]

/-! ### Sorted regions -/

/-- The sorted region `{x ∈ (0,t)^ι | x_{e(0)} < x_{e(1)} < ⋯}` of an enumeration `e`. -/
def sortedRegion (e : Fin (Fintype.card ι) ≃ ι) (t : ℝ) : Set (ι → ℝ) :=
  {x | (∀ i, x i ∈ Ioo 0 t) ∧ StrictMono (x ∘ e)}

/-- The standard sorted region `{y ∈ (0,t)^n | y₀ < y₁ < ⋯}`. -/
def stdSorted (n : ℕ) (t : ℝ) : Set (Fin n → ℝ) := {y | (∀ i, y i ∈ Ioo 0 t) ∧ StrictMono y}

theorem measurableSet_stdSorted (n : ℕ) (t : ℝ) : MeasurableSet (stdSorted n t) := by
  have h : stdSorted n t = (⋂ i, (fun x : Fin n → ℝ ↦ x i) ⁻¹' Ioo 0 t) ∩
      ⋂ i, ⋂ j, ⋂ (_ : i < j), {x : Fin n → ℝ | x i < x j} := by
    ext x
    simp [stdSorted, StrictMono]
  rw [h]
  exact (MeasurableSet.iInter fun i ↦ measurableSet_Ioo.preimage (measurable_pi_apply i)).inter
    (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _))

theorem measurableSet_sortedRegion (e : Fin (Fintype.card ι) ≃ ι) (t : ℝ) :
    MeasurableSet (sortedRegion e t) := by
  have h : sortedRegion e t = (⋂ i, (fun x : ι → ℝ ↦ x i) ⁻¹' Ioo 0 t) ∩
      ⋂ i, ⋂ j, ⋂ (_ : i < j), {x : ι → ℝ | x (e i) < x (e j)} := by
    ext x
    simp [sortedRegion, StrictMono]
  rw [h]
  exact (MeasurableSet.iInter fun i ↦ measurableSet_Ioo.preimage (measurable_pi_apply i)).inter
    (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _))

theorem preimage_sortedRegion (e : Fin (Fintype.card ι) ≃ ι) (t : ℝ) :
    (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) e) ⁻¹' sortedRegion e t =
      stdSorted (Fintype.card ι) t := by
  ext y
  simp only [mem_preimage, sortedRegion, stdSorted, mem_ofPred_eq]
  have happ : ∀ i, (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) e) y (e i) = y i := fun i ↦
    Equiv.piCongrLeft_apply_apply (fun _ : ι ↦ ℝ) e y i
  have hcomp : (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) e) y ∘ e = y := funext happ
  rw [hcomp]
  refine and_congr_left' ⟨fun h i ↦ happ i ▸ h (e i), fun h a ↦ ?_⟩
  obtain ⟨i, rfl⟩ := e.surjective a
  rw [happ]
  exact h i

/-- All sorted regions have the volume of the standard one. -/
theorem volume_sortedRegion (e : Fin (Fintype.card ι) ≃ ι) (t : ℝ) :
    volume (sortedRegion e t) = volume (stdSorted (Fintype.card ι) t) := by
  have hmp := volume_measurePreserving_piCongrLeft (fun _ : ι ↦ ℝ) e
  rw [← preimage_sortedRegion e t,
    hmp.measure_preimage (measurableSet_sortedRegion e t).nullMeasurableSet]

theorem eq_of_strictMono_comp {x : ι → ℝ} {e e' : Fin (Fintype.card ι) ≃ ι}
    (h : StrictMono (x ∘ e)) (h' : StrictMono (x ∘ e')) : e = e' := by
  have hσ : StrictMono (e.trans e'.symm) := by
    intro i j hij
    have hx : (x ∘ e') ((e.trans e'.symm) i) < (x ∘ e') ((e.trans e'.symm) j) := by
      simpa [Function.comp_def] using h hij
    exact h'.lt_iff_lt.mp hx
  have hid := hσ.eq_id
  ext i
  have := congrFun hid i
  simp only [Equiv.coe_trans, Function.comp_apply, id_eq] at this
  calc e i = e' (e'.symm (e i)) := (e'.apply_symm_apply _).symm
    _ = e' i := by rw [this]

theorem disjoint_sortedRegion {e e' : Fin (Fintype.card ι) ≃ ι} (hne : e ≠ e') (t : ℝ) :
    Disjoint (sortedRegion e t) (sortedRegion e' t) :=
  Set.disjoint_left.mpr fun _ hx hx' ↦ hne (eq_of_strictMono_comp hx.2 hx'.2)

/-- A point of `(0,t)^ι` with distinct coordinates lies in some sorted region. -/
theorem exists_mem_sortedRegion {x : ι → ℝ} (hx : Function.Injective x) {t : ℝ}
    (hxt : ∀ i, x i ∈ Ioo 0 t) : ∃ e, x ∈ sortedRegion e t := by
  set q := Fintype.equivFin ι
  set σ := Tuple.sort (x ∘ q.symm)
  refine ⟨(σ : Fin (Fintype.card ι) ≃ Fin (Fintype.card ι)).trans q.symm, hxt, ?_⟩
  have hmono : Monotone (x ∘ ((σ : Fin (Fintype.card ι) ≃ Fin (Fintype.card ι)).trans q.symm)) :=
    Tuple.monotone_sort (x ∘ q.symm)
  exact hmono.strictMono_of_injective (hx.comp (Equiv.injective _))

/-- Almost every point of `ℝ^ι` has distinct coordinates. -/
theorem ae_injective : ∀ᵐ x ∂(volume : Measure (ι → ℝ)), Function.Injective x := by
  classical
  have hnull : ∀ a b : ι, a ≠ b → volume {x : ι → ℝ | x a = x b} = 0 := by
    intro a b hab
    let S : Submodule ℝ (ι → ℝ) :=
      LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) a -
        LinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) b)
    have hS : {x : ι → ℝ | x a = x b} = (S : Set (ι → ℝ)) := by
      ext x
      simp [S, sub_eq_zero]
    have hne : S ≠ ⊤ := by
      intro htop
      have : (Pi.single a (1 : ℝ) : ι → ℝ) ∈ S := htop ▸ Submodule.mem_top
      simp [S, hab.symm] at this
    rw [hS]
    exact Measure.addHaar_submodule volume S hne
  have hcover : {x : ι → ℝ | ¬Function.Injective x} ⊆
      ⋃ a, ⋃ b, ⋃ (_ : a ≠ b), {x : ι → ℝ | x a = x b} := by
    intro x hx
    simp only [Function.Injective, not_forall] at hx
    obtain ⟨a, b, hxab, hab⟩ := hx
    exact mem_iUnion₂.mpr ⟨a, b, mem_iUnion.mpr ⟨hab, hxab⟩⟩
  rw [ae_iff]
  refine measure_mono_null hcover ?_
  refine (measure_iUnion_null fun a ↦ measure_iUnion_null fun b ↦ measure_iUnion_null fun hab ↦ ?_)
  exact hnull a b hab

/-! ### The volume of the standard sorted region -/

theorem volume_cube (t : ℝ) :
    volume (Set.pi univ fun _ : ι ↦ Ioo (0 : ℝ) t) = ENNReal.ofReal t ^ Fintype.card ι := by
  rw [volume_pi_pi]
  simp [Real.volume_Ioo, Finset.prod_const]

/-- **The standard simplex**: `|{0 < y₀ < ⋯ < y_{n-1} < t}| = tⁿ/n!`. -/
theorem volume_stdSorted (n : ℕ) (t : ℝ) :
    volume (stdSorted n t) * n.factorial = ENNReal.ofReal t ^ n := by
  classical
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  -- the cube is, up to a null set, the disjoint union of the `n!` sorted regions
  have hU : (Set.pi univ fun _ : Fin n ↦ Ioo (0 : ℝ) t) =ᵐ[volume]
      ⋃ e : Fin (Fintype.card (Fin n)) ≃ Fin n, sortedRegion e t := by
    refine (ae_eq_set.mpr ⟨?_, ?_⟩)
    · refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp ae_injective)
      obtain ⟨hcube, hnot⟩ := hx
      intro hinj
      obtain ⟨e, he⟩ := exists_mem_sortedRegion hinj fun i ↦ hcube i (mem_univ i)
      exact hnot (mem_iUnion.mpr ⟨e, he⟩)
    · rw [sdiff_eq_empty.mpr]
      · exact measure_empty
      · intro x hx
        obtain ⟨e, he⟩ := mem_iUnion.mp hx
        exact fun i _ ↦ he.1 i
  have hvol := measure_congr hU
  rw [volume_cube, measure_iUnion (fun e e' hne ↦ disjoint_sortedRegion hne t)
    (fun e ↦ measurableSet_sortedRegion e t), tsum_fintype] at hvol
  simp_rw [volume_sortedRegion] at hvol
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_equiv (finCongr hcard)] at hvol
  simp only [Fintype.card_fin, nsmul_eq_mul] at hvol
  have hidx : ∀ m, m = n → volume (stdSorted m t) * (n.factorial : ENNReal) =
      volume (stdSorted n t) * n.factorial := by
    rintro m rfl
    rfl
  rw [← hidx _ hcard, hvol, mul_comm]

/-! ### Order polytopes -/

variable [DecidableEq ι]

/-- The compatible enumerations `𝕄(ι, r)`: bijections `e : Fin n ≃ ι` with
`r a b → e⁻¹ a ≤ e⁻¹ b`. -/
def linExt (r : ι → ι → Prop) [DecidableRel r] : Finset (Fin (Fintype.card ι) ≃ ι) :=
  Finset.univ.filter fun e ↦ ∀ a b, r a b → e.symm a ≤ e.symm b

/-- The order polytope `{x ∈ [0,t]^ι | r a b → x_a ≤ x_b}`. -/
def orderPolytope (r : ι → ι → Prop) (t : ℝ) : Set (ι → ℝ) :=
  {x | (∀ i, x i ∈ Icc 0 t) ∧ ∀ a b, r a b → x a ≤ x b}

omit [DecidableEq ι] in
/-- The boundary `{x | ∃ i, x_i ∈ {0, t}}` is a null set. -/
theorem volume_boundary_null (t : ℝ) : volume {x : ι → ℝ | ∃ i, x i = 0 ∨ x i = t} = 0 := by
  have : {x : ι → ℝ | ∃ i, x i = 0 ∨ x i = t} =
      ⋃ i, ({x : ι → ℝ | x i = 0} ∪ {x | x i = t}) := by
    ext x
    simp
  rw [this, measure_iUnion_null_iff]
  intro i
  refine measure_union_null ?_ ?_ <;> rw [volume_pi] <;> exact Measure.pi_hyperplane _ i _

/-- Up to a null set, the order polytope is the disjoint union of the sorted regions of the
compatible enumerations. -/
theorem orderPolytope_ae_eq (r : ι → ι → Prop) [DecidableRel r] (t : ℝ) :
    orderPolytope r t =ᵐ[volume] ⋃ e ∈ linExt r, sortedRegion e t := by
  have hbd := volume_boundary_null (ι := ι) t
  refine ae_eq_set.mpr ⟨?_, ?_⟩
  · refine measure_mono_null (fun x hx ↦ ?_)
      (measure_union_null (ae_iff.mp ae_injective) hbd)
    obtain ⟨⟨hIcc, hr⟩, hnot⟩ := hx
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_not] at hc
    obtain ⟨hinj, hb⟩ := hc
    have hIoo : ∀ i, x i ∈ Ioo 0 t := fun i ↦
      ⟨lt_of_le_of_ne (hIcc i).1 (Ne.symm (hb i).1), lt_of_le_of_ne (hIcc i).2 (hb i).2⟩
    obtain ⟨e, he⟩ := exists_mem_sortedRegion hinj hIoo
    refine hnot (mem_iUnion₂.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, he⟩)
    intro a b hab
    rcases eq_or_ne a b with rfl | hne
    · exact le_rfl
    · have hlt : x a < x b := lt_of_le_of_ne (hr a b hab) (fun h ↦ hne (hinj h))
      have : (x ∘ e) (e.symm a) < (x ∘ e) (e.symm b) := by simpa using hlt
      exact (he.2.lt_iff_lt.mp this).le
  · rw [sdiff_eq_empty.mpr]
    · exact measure_empty
    · intro x hx
      obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp hx
      refine ⟨fun i ↦ Ioo_subset_Icc_self (hxe.1 i), fun a b hab ↦ ?_⟩
      have hle := (Finset.mem_filter.mp he).2 a b hab
      have := hxe.2.monotone hle
      simpa using this

/-- **Volume of an order polytope**: `|{x ∈ [0,t]^ι | r a b → x_a ≤ x_b}| · n! = |𝕄| tⁿ`. -/
theorem volume_orderPolytope (r : ι → ι → Prop) [DecidableRel r] (t : ℝ) :
    volume (orderPolytope r t) * (Fintype.card ι).factorial =
      (linExt r).card * ENNReal.ofReal t ^ Fintype.card ι := by
  have hU := orderPolytope_ae_eq r t
  rw [measure_congr hU, measure_biUnion_finset (fun e _ e' _ hne ↦ disjoint_sortedRegion hne t)
    (fun e _ ↦ measurableSet_sortedRegion e t)]
  simp_rw [volume_sortedRegion]
  rw [Finset.sum_const, nsmul_eq_mul, mul_assoc, volume_stdSorted]

end WaveTurbulence
