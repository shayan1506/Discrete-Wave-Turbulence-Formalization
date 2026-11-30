/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.ResolventIdentity

/-!
# Lemma 3.3: the resolvent identity

For `n ≥ 1`, `α ∈ ℝⁿ`, `ν > 0` and `t ≥ 0`,
`∫_{0 ≤ t₁ < ⋯ < t_n ≤ t} ∏_i e^{iα_i t_i} dt =
  (e^{νt}/2π) ∫_ℝ e^{-iξt}(ν - iξ)⁻¹ ∏_{i=1}^n (ν - i(ξ + ∑_{j=i}^n α_j))⁻¹ dξ`.

`integral_simplexSet_eq_simplexRec` identifies the simplex integral with the recursion
`simplexRec`, by Fubini: the largest time is integrated out. `resolvent_simplexRec` then gives
the lemma.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Complex
open scoped Real

namespace WaveTurbulence

/-- The half-open ordered simplex `{0 ≤ t₁ < ⋯ < t_n < t}`. -/
def simplexSet (n : ℕ) (t : ℝ) : Set (Fin n → ℝ) := {x | (∀ i, x i ∈ Ico 0 t) ∧ StrictMono x}

theorem measurableSet_simplexSet (n : ℕ) (t : ℝ) : MeasurableSet (simplexSet n t) := by
  have h : simplexSet n t = (⋂ i, (fun x : Fin n → ℝ ↦ x i) ⁻¹' Ico 0 t) ∩
      ⋂ i, ⋂ j, ⋂ (_ : i < j), {x : Fin n → ℝ | x i < x j} := by
    ext x
    simp [simplexSet, StrictMono]
  rw [h]
  exact (MeasurableSet.iInter fun i ↦ measurableSet_Ico.preimage (measurable_pi_apply i)).inter
    (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _))

/-- The region `{(u, y) | 0 ≤ u < t, y ∈ simplexSet n u}`. -/
def simplexPairSet (n : ℕ) (t : ℝ) : Set (ℝ × (Fin n → ℝ)) :=
  {p | p.1 ∈ Ico 0 t ∧ p.2 ∈ simplexSet n p.1}

theorem measurableSet_simplexPairSet (n : ℕ) (t : ℝ) : MeasurableSet (simplexPairSet n t) := by
  have h : simplexPairSet n t = ((fun p : ℝ × (Fin n → ℝ) ↦ p.1) ⁻¹' Ico 0 t) ∩
      ((⋂ i, {p : ℝ × (Fin n → ℝ) | 0 ≤ p.2 i} ∩ {p | p.2 i < p.1}) ∩
        ⋂ i, ⋂ j, ⋂ (_ : i < j), {p : ℝ × (Fin n → ℝ) | p.2 i < p.2 j}) := by
    ext p
    simp only [simplexPairSet, simplexSet, mem_ofPred_eq, mem_Ico, StrictMono, mem_inter_iff,
      mem_preimage, mem_iInter]
  rw [h]
  refine (measurableSet_Ico.preimage measurable_fst).inter
    ((MeasurableSet.iInter fun i ↦ ?_).inter
      (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_))
  · exact (measurableSet_le measurable_const ((measurable_pi_apply i).comp measurable_snd)).inter
      (measurableSet_lt ((measurable_pi_apply i).comp measurable_snd) measurable_fst)
  · exact measurableSet_lt ((measurable_pi_apply _).comp measurable_snd)
      ((measurable_pi_apply _).comp measurable_snd)

theorem piFinSuccAbove_last_apply {n : ℕ} (x : Fin (n + 1) → ℝ) :
    MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) (Fin.last n) x =
      (x (Fin.last n), fun j ↦ x j.castSucc) := by
  ext j
  · rfl
  · simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
    rfl

theorem preimage_simplexPairSet (n : ℕ) (t : ℝ) :
    MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) (Fin.last n) ⁻¹' simplexPairSet n t =
      simplexSet (n + 1) t := by
  ext x
  simp only [mem_preimage, piFinSuccAbove_last_apply, simplexPairSet, simplexSet, mem_ofPred_eq,
    mem_Ico]
  constructor
  · rintro ⟨⟨h0, ht⟩, hy, hmono⟩
    refine ⟨fun i ↦ ?_, fun a b hab ↦ ?_⟩
    · induction i using Fin.lastCases with
      | last => exact ⟨h0, ht⟩
      | cast j => exact ⟨(hy j).1, (hy j).2.trans ht⟩
    · induction b using Fin.lastCases with
      | last =>
        induction a using Fin.lastCases with
        | last => exact absurd hab (lt_irrefl _)
        | cast i => exact (hy i).2
      | cast j =>
        induction a using Fin.lastCases with
        | last => exact absurd hab (not_lt.mpr (Fin.le_last _))
        | cast i => exact hmono (Fin.castSucc_lt_castSucc_iff.mp hab)
  · rintro ⟨hx, hmono⟩
    refine ⟨hx (Fin.last n), fun j ↦ ⟨(hx j.castSucc).1, hmono (Fin.castSucc_lt_last j)⟩,
      fun i j hij ↦ hmono (Fin.castSucc_lt_castSucc_iff.mpr hij)⟩

theorem volume_simplexPairSet_lt_top (n : ℕ) (t : ℝ) :
    volume (simplexPairSet n t) < ⊤ := by
  have hsub : simplexPairSet n t ⊆ Icc 0 t ×ˢ Set.pi univ fun _ : Fin n ↦ Icc 0 t := by
    rintro ⟨u, y⟩ ⟨hu, hy⟩
    exact ⟨Ico_subset_Icc_self hu, fun i _ ↦ ⟨(hy.1 i).1, ((hy.1 i).2.trans hu.2).le⟩⟩
  refine (measure_mono hsub).trans_lt ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, volume_pi_pi]
  exact ENNReal.mul_lt_top measure_Icc_lt_top
    (ENNReal.prod_lt_top fun _ _ ↦ measure_Icc_lt_top)

/-- The phase product `∏_i e^{iα_i x_i}`. -/
def phaseProd {n : ℕ} (α : Fin n → ℝ) (x : Fin n → ℝ) : ℂ :=
  ∏ i, Complex.exp (I * α i * x i)

theorem norm_phaseProd {n : ℕ} (α : Fin n → ℝ) (x : Fin n → ℝ) : ‖phaseProd α x‖ = 1 := by
  rw [phaseProd, norm_prod]
  exact Finset.prod_eq_one fun i _ ↦ norm_exp_I_mul _ _

theorem continuous_phaseProd {n : ℕ} (α : Fin n → ℝ) : Continuous (phaseProd α) := by
  unfold phaseProd
  fun_prop

/-- **The simplex integral is the recursion**: for `t ≥ 0`,
`∫_{0 ≤ t₁ < ⋯ < t_n < t} ∏ e^{iα_j t_j} dt = F_n(α)(t)`. -/
theorem integral_simplexSet_eq_simplexRec : ∀ (n : ℕ) (α : Fin n → ℝ) {t : ℝ}, 0 ≤ t →
    ∫ x in simplexSet n t, phaseProd α x = simplexRec n α t
  | 0, α, t, _ => by
    have huniv : simplexSet 0 t = univ := by
      ext x
      simp [simplexSet, StrictMono]
    rw [huniv, Measure.restrict_univ]
    simp [phaseProd, simplexRec, measureReal_def, volume_pi]
  | n + 1, α, t, ht => by
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
    set g : ℝ × (Fin n → ℝ) → ℂ := fun p ↦
      Complex.exp (I * α (Fin.last n) * p.1) * phaseProd (Fin.init α) p.2 with hg
    have hge : ∀ x, phaseProd α x = g (e x) := fun x ↦ by
      rw [hg, piFinSuccAbove_last_apply, phaseProd, Fin.prod_univ_castSucc, mul_comm]
      rfl
    simp_rw [hge]
    rw [← preimage_simplexPairSet, hmp.setIntegral_preimage_emb e.measurableEmbedding]
    -- Fubini
    have hgc : Continuous g := by
      rw [hg]
      exact (by fun_prop : Continuous fun p : ℝ × (Fin n → ℝ) ↦
        Complex.exp (I * α (Fin.last n) * p.1)).mul
          ((continuous_phaseProd _).comp continuous_snd)
    have hint : Integrable ((simplexPairSet n t).indicator g) (volume.prod volume) := by
      rw [integrable_indicator_iff (measurableSet_simplexPairSet n t)]
      refine Measure.integrableOn_of_bounded (M := 1)
        (volume_simplexPairSet_lt_top n t).ne hgc.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ ?_)
      rw [hg, norm_mul, norm_exp_I_mul, norm_phaseProd, one_mul]
    rw [← integral_indicator (measurableSet_simplexPairSet n t), integral_prod _ hint]
    have hinner : ∀ u : ℝ, ∫ y, (simplexPairSet n t).indicator g (u, y) =
        (Ico 0 t).indicator (fun u ↦ Complex.exp (I * α (Fin.last n) * u) *
          simplexRec n (Fin.init α) u) u := by
      intro u
      by_cases hu : u ∈ Ico 0 t
      · rw [indicator_of_mem hu]
        have hy : ∀ y, (simplexPairSet n t).indicator g (u, y) =
            (simplexSet n u).indicator (fun y ↦ g (u, y)) y := fun y ↦ by
          by_cases hyu : y ∈ simplexSet n u
          · rw [indicator_of_mem (show (u, y) ∈ simplexPairSet n t from ⟨hu, hyu⟩),
              indicator_of_mem hyu]
          · rw [indicator_of_notMem (fun h ↦ hyu h.2), indicator_of_notMem hyu]
        simp_rw [hy]
        rw [integral_indicator (measurableSet_simplexSet n u), hg]
        simp only
        rw [MeasureTheory.integral_const_mul,
          integral_simplexSet_eq_simplexRec n (Fin.init α) hu.1]
      · rw [indicator_of_notMem hu]
        refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        exact indicator_of_notMem (fun h ↦ hu h.1) _
    simp_rw [hinner]
    rw [integral_indicator measurableSet_Ico, simplexRec,
      intervalIntegral.integral_of_le ht, integral_Ico_eq_integral_Ioc]

/-- The paper's simplex `{0 ≤ t₁ < ⋯ < t_n ≤ t}` agrees with `simplexSet n t` up to a null set. -/
theorem integral_closedSimplex_eq (n : ℕ) (α : Fin n → ℝ) (t : ℝ) :
    ∫ x in {x : Fin n → ℝ | (∀ i, x i ∈ Icc 0 t) ∧ StrictMono x}, phaseProd α x =
      ∫ x in simplexSet n t, phaseProd α x := by
  refine setIntegral_congr_set (ae_eq_set.mpr ⟨?_, ?_⟩)
  · refine measure_mono_null (t := ⋃ i, {x : Fin n → ℝ | x i = t}) ?_
      (measure_iUnion_null fun i ↦ by
        rw [volume_pi]; exact Measure.pi_hyperplane _ i _)
    rintro x ⟨⟨hx, hmono⟩, hnot⟩
    by_contra hc
    simp only [mem_iUnion, mem_ofPred_eq, not_exists] at hc
    exact hnot ⟨fun i ↦ ⟨(hx i).1, lt_of_le_of_ne (hx i).2 (hc i)⟩, hmono⟩
  · rw [sdiff_eq_empty.mpr]
    · exact measure_empty
    · rintro x ⟨hx, hmono⟩
      exact ⟨fun i ↦ Ico_subset_Icc_self (hx i), hmono⟩

/-- **Lemma 3.3** (resolvent identity). For `n ≥ 1`, `α ∈ ℝⁿ`, `ν > 0` and `t ≥ 0`,
`∫_{0 ≤ t₁ < ⋯ < t_n ≤ t} ∏_{i=1}^n e^{iα_i t_i} dt_i =
  (e^{νt}/2π) ∫_ℝ e^{-iξt}/(ν - iξ) ∏_{i=1}^n 1/(ν - i(ξ + ∑_{j=i}^n α_j)) dξ`. -/
theorem resolvent_identity {n : ℕ} (hn : 1 ≤ n) (α : Fin n → ℝ) {ν : ℝ} (hν : 0 < ν) {t : ℝ}
    (ht : 0 ≤ t) :
    ∫ x in {x : Fin n → ℝ | (∀ i, x i ∈ Icc 0 t) ∧ StrictMono x},
        ∏ i, Complex.exp (I * α i * x i) =
      ((Real.exp (ν * t) / (2 * π) : ℝ) : ℂ) *
        ∫ ξ : ℝ, Complex.exp (-I * ξ * t) / ((ν : ℂ) - I * ξ) *
          ∏ i, 1 / ((ν : ℂ) - I * (ξ + ∑ j, if i ≤ j then α j else 0)) := by
  have h := integral_closedSimplex_eq n α t
  simp only [phaseProd] at h
  rw [h]
  have h2 := integral_simplexSet_eq_simplexRec n α ht
  simp only [phaseProd] at h2
  rw [h2, resolvent_simplexRec hn α hν ht]
  simp only [tailSum, div_eq_mul_inv, one_mul]

end WaveTurbulence
