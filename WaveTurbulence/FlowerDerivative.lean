/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.FlowerCouples
public import WaveTurbulence.FlowerFourier
public import WaveTurbulence.SobolevW11
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# The time derivative `d/dt 𝒴(ε⁻¹t, ε⁻¹t_𝔣)` of the flower kernel sums, and continuity

The time derivatives of the flower kernel sums enter the library's proof of Proposition 3.25
(through `FlowerCoupleDerivative.lean`); the paper does not need them.

* `hasDerivAt_flowerKernelSum_macro`. Per tree: if `P(𝔣) = r_T`, `I_T(t, t_𝔣)` is constant for
  `t ≥ t_𝔣`. Otherwise rescale `I_T(ε⁻¹t, ε⁻¹t_𝔣) = ε⁻¹ I_T(t, t_𝔣)` (factor `ε^{-(n(T)-1)}`),
  slice at the root time `u ∈ [t_𝔣, t]` (Fubini;
  `I_T(t,t_𝔣) ≅ {(u, τ) | u ∈ [t_𝔣,t], τ ∈ I'_T(u,t_𝔣)}`), and apply the FTC.
  `u ↦ ∫_{I'_T(u,t_𝔣)}` is continuous by dominated convergence (the boundary hyperplanes
  `{t_𝔫 = u}` are null). The decoration series is differentiated with
  `hasDerivAt_tsum_of_isPreconnected` on `(t_𝔣, t + 1)`, dominated by `∏_{𝔩≠𝔣}|μ|`.
* `continuous_flowerKernelSum_macro`, `continuous_sum_flowerTree_derivKernel`: continuity in `t`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree Finset MeasureTheory Torus WienerAlgebra Filter Topology
open scoped Pointwise

/-! ### Integrals over regions truncated by `[0,u]^Z`: continuity and bounds -/

theorem derivAux_ae_ne {Z : Type*} [Fintype Z] (u₀ : ℝ) :
    ∀ᵐ σ : Z → ℝ, ∀ v, σ v ≠ u₀ := by
  rw [ae_all_iff]
  intro v
  have h : volume {σ : Z → ℝ | σ v = u₀} = 0 := by
    rw [volume_pi]
    exact Measure.pi_hyperplane (fun _ : Z ↦ (volume : Measure ℝ)) v u₀
  rw [ae_iff]
  simpa using h

/-- `u ↦ ∫_{D(u)} g` is continuous when `D(u) ⊆ [0,u]^Z` and `D(u)`, `D(u')` agree on
`[0,u]^Z ∩ [0,u']^Z`. -/
theorem derivAux_continuous_setIntegral {Z : Type*} [Fintype Z] (D : ℝ → Set (Z → ℝ))
    (hDm : ∀ u, MeasurableSet (D u))
    (h1 : ∀ u σ, σ ∈ D u → ∀ v, σ v ∈ Set.Icc 0 u)
    (h2 : ∀ u u' σ, (∀ v, σ v ∈ Set.Icc 0 u) → (∀ v, σ v ∈ Set.Icc 0 u') → σ ∈ D u →
      σ ∈ D u')
    {g : (Z → ℝ) → ℂ} (hg : Continuous g) (hg1 : ∀ σ, ‖g σ‖ ≤ 1) :
    Continuous fun u ↦ ∫ σ in D u, g σ := by
  have e : (fun u ↦ ∫ σ in D u, g σ) = fun u ↦ ∫ σ, (D u).indicator g σ := by
    funext u
    rw [integral_indicator (hDm u)]
  rw [e, continuous_iff_continuousAt]
  intro u₀
  set B : Set (Z → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc 0 (u₀ + 1) with hB
  refine continuousAt_of_dominated (bound := B.indicator fun _ ↦ (1 : ℝ)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun u ↦ hg.aestronglyMeasurable.indicator (hDm u)
  · filter_upwards [Iio_mem_nhds (lt_add_one u₀)] with u hu
    refine Eventually.of_forall fun σ ↦ ?_
    by_cases hσ : σ ∈ D u
    · have hσB : σ ∈ B := fun v _ ↦ ⟨(h1 u σ hσ v).1, (h1 u σ hσ v).2.trans hu.le⟩
      rw [Set.indicator_of_mem hσ, Set.indicator_of_mem hσB]
      exact hg1 σ
    · rw [Set.indicator_of_notMem hσ, norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) σ
  · rw [integrable_indicator_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)]
    exact integrableOn_const (volume_pi_Icc_lt_top Z (u₀ + 1)).ne
  · filter_upwards [derivAux_ae_ne (Z := Z) u₀] with σ hσ
    by_cases hbox : ∀ v, σ v ∈ Set.Icc 0 u₀
    · have hlt : ∀ v, σ v < u₀ := fun v ↦ lt_of_le_of_ne (hbox v).2 (hσ v)
      have hev : ∀ᶠ u in 𝓝 u₀, ∀ v, σ v ∈ Set.Icc 0 u := by
        rw [eventually_all]
        intro v
        filter_upwards [Ioi_mem_nhds (hlt v)] with u hu
        exact ⟨(hbox v).1, hu.le⟩
      have hEq : (fun u ↦ (D u).indicator g σ) =ᶠ[𝓝 u₀] fun _ ↦ (D u₀).indicator g σ := by
        filter_upwards [hev] with u hu
        by_cases hσ0 : σ ∈ D u₀
        · rw [Set.indicator_of_mem hσ0, Set.indicator_of_mem (h2 _ _ _ hbox hu hσ0)]
        · rw [Set.indicator_of_notMem hσ0,
            Set.indicator_of_notMem fun h ↦ hσ0 (h2 _ _ _ hu hbox h)]
      exact continuousAt_const.congr hEq.symm
    · push Not at hbox
      obtain ⟨v, hv⟩ := hbox
      have hev : ∀ᶠ u in 𝓝 u₀, σ v ∉ Set.Icc 0 u := by
        by_cases h0 : 0 ≤ σ v
        · have hgt : u₀ < σ v := by
            rcases lt_or_ge u₀ (σ v) with h | h
            · exact h
            · exact absurd ⟨h0, h⟩ hv
          filter_upwards [Iio_mem_nhds hgt] with u hu
          exact fun h ↦ (not_le.mpr hu) h.2
        · exact Eventually.of_forall fun u h ↦ h0 h.1
      have hEq : (fun u ↦ (D u).indicator g σ) =ᶠ[𝓝 u₀] fun _ ↦ (D u₀).indicator g σ := by
        filter_upwards [hev] with u hu
        rw [Set.indicator_of_notMem fun h ↦ hv (h1 _ _ h v),
          Set.indicator_of_notMem fun h ↦ hu (h1 _ _ h v)]
      exact continuousAt_const.congr hEq.symm

/-- `‖∫_D g‖ ≤ |[0,R]^Z|` for `D ⊆ [0,R]^Z` and `‖g‖ ≤ 1`. -/
theorem derivAux_norm_setIntegral_le {Z : Type*} [Fintype Z] {D : Set (Z → ℝ)} {R : ℝ}
    (hD : ∀ σ ∈ D, ∀ v, σ v ∈ Set.Icc 0 R) {g : (Z → ℝ) → ℂ} (hg : ∀ σ, ‖g σ‖ ≤ 1) :
    ‖∫ σ in D, g σ‖ ≤ volume.real (Set.pi Set.univ fun _ : Z ↦ Set.Icc (0 : ℝ) R) := by
  have hsub : D ⊆ Set.pi Set.univ fun _ : Z ↦ Set.Icc (0 : ℝ) R := fun σ hσ v _ ↦ hD σ hσ v
  have hbox := volume_pi_Icc_lt_top Z R
  refine (norm_setIntegral_le_of_norm_le_const ((measure_mono hsub).trans_lt hbox)
    fun τ _ ↦ hg τ).trans ?_
  rw [one_mul]
  exact measureReal_mono hsub hbox.ne

/-! ### The differentiated region `I'_T(t, s)` -/

namespace LabelledTree

theorem derivAux_isClosed_rootPinnedTimeDomain (T : LabelledTree) (P : ↥T.nodeSet) (t s : ℝ) :
    IsClosed (T.rootPinnedTimeDomain P t s) := by
  have : T.rootPinnedTimeDomain P t s =
      (⋂ v, (fun τ : {v : ↥T.nodeSet // v ≠ P ∧ v.1 ≠ []} → ℝ ↦ τ v) ⁻¹' Set.Icc 0 t) ∩
        ((⋂ v, ⋂ w, ⋂ (_ : (w : {v : ↥T.nodeSet // v ≠ P ∧ v.1 ≠ []}).1.1 <+:
            (v : {v : ↥T.nodeSet // v ≠ P ∧ v.1 ≠ []}).1.1), {τ | τ v ≤ τ w}) ∩
          ((⋂ v, ⋂ (_ : (v : {v : ↥T.nodeSet // v ≠ P ∧ v.1 ≠ []}).1.1 <+: P.1),
              {τ | s ≤ τ v}) ∩
            ⋂ v, ⋂ (_ : P.1 <+: (v : {v : ↥T.nodeSet // v ≠ P ∧ v.1 ≠ []}).1.1),
              {τ | τ v ≤ s})) := by
    ext τ
    simp [rootPinnedTimeDomain]
  rw [this]
  exact (isClosed_iInter fun v ↦ isClosed_Icc.preimage (continuous_apply v)).inter
    ((isClosed_iInter fun v ↦ isClosed_iInter fun w ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_apply v) (continuous_apply w)).inter
      ((isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦
        isClosed_le continuous_const (continuous_apply v)).inter
        (isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦
          isClosed_le (continuous_apply v) continuous_const)))

/-- `u ↦ ∫_{I'_T(u,s)} g` is continuous. -/
theorem derivAux_continuous_rootPinnedIntegral (T : LabelledTree) (P : ↥T.nodeSet) (s : ℝ)
    {g : ({v : ↥T.nodeSet // v ≠ P ∧ v.1 ≠ []} → ℝ) → ℂ} (hg : Continuous g)
    (hg1 : ∀ σ, ‖g σ‖ ≤ 1) :
    Continuous fun u ↦ ∫ σ in T.rootPinnedTimeDomain P u s, g σ :=
  derivAux_continuous_setIntegral (fun u ↦ T.rootPinnedTimeDomain P u s)
    (fun u ↦ (derivAux_isClosed_rootPinnedTimeDomain T P u s).measurableSet)
    (fun _ _ hσ ↦ hσ.1) (fun _ _ _ _ h' hσ ↦ ⟨h', hσ.2⟩) hg hg1

/-- `u ↦ ∫_{I_T(u,s)} g` is continuous. -/
theorem derivAux_continuous_pinnedIntegral (T : LabelledTree) (P : ↥T.nodeSet) (s : ℝ)
    {g : ({v : ↥T.nodeSet // v ≠ P} → ℝ) → ℂ} (hg : Continuous g)
    (hg1 : ∀ σ, ‖g σ‖ ≤ 1) :
    Continuous fun u ↦ ∫ σ in T.pinnedTimeDomain P u s, g σ :=
  derivAux_continuous_setIntegral (fun u ↦ T.pinnedTimeDomain P u s)
    (fun u ↦ (isClosed_pinnedTimeDomain T P u s).measurableSet)
    (fun _ _ hσ ↦ hσ.1) (fun _ _ _ _ h' hσ ↦ ⟨h', hσ.2⟩) hg hg1

theorem derivAux_card_ne_nodeSet (T : LabelledTree) (ñ : ↥T.nodeSet) :
    Fintype.card {v : ↥T.nodeSet // v ≠ ñ} = T.numNodes - 1 := by
  classical
  rw [Fintype.card_subtype, filter_ne' univ ñ, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_coe, card_nodeSet]

theorem derivAux_smul_pinnedTimeDomain (T : LabelledTree) (ñ : ↥T.nodeSet) {c : ℝ} (hc : 0 < c)
    (t s : ℝ) : c • T.pinnedTimeDomain ñ t s = T.pinnedTimeDomain ñ (c * t) (c * s) := by
  ext τ
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨τ', ⟨h1, h2, h3, h4⟩, rfl⟩
    refine ⟨fun v ↦ ?_, fun v w hvw ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · obtain ⟨a, b⟩ := h1 v
      simp only [Pi.smul_apply, smul_eq_mul]
      exact ⟨mul_nonneg hc.le a, mul_le_mul_of_nonneg_left b hc.le⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (h2 v w hvw) hc.le
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (h3 v hv) hc.le
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (h4 v hv) hc.le
  · rintro ⟨h1, h2, h3, h4⟩
    have hc' : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
    refine ⟨c⁻¹ • τ, ⟨fun v ↦ ?_, fun v w hvw ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_⟩,
      by simp [smul_smul, hc.ne']⟩
    · obtain ⟨a, b⟩ := h1 v
      simp only [Pi.smul_apply, smul_eq_mul]
      refine ⟨mul_nonneg hc' a, ?_⟩
      rw [inv_mul_le_iff₀ hc]
      exact b
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (h2 v w hvw) hc'
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [le_inv_mul_iff₀ hc]
      exact h3 v hv
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [inv_mul_le_iff₀ hc]
      exact h4 v hv

/-- Rescaling the pinned node times: `∫_{I_T(ct, cs)} F = c^{n(T)-1} ∫_{I_T(t,s)} F(c ·)`. -/
theorem derivAux_setIntegral_pinnedTimeDomain_mul (T : LabelledTree) (ñ : ↥T.nodeSet) {c : ℝ}
    (hc : 0 < c) (t s : ℝ) (F : ({v : ↥T.nodeSet // v ≠ ñ} → ℝ) → ℂ) :
    ∫ τ in T.pinnedTimeDomain ñ (c * t) (c * s), F τ =
      ((c ^ (T.numNodes - 1) : ℝ) : ℂ) * ∫ τ in T.pinnedTimeDomain ñ t s, F (c • τ) := by
  rw [Measure.setIntegral_comp_smul_of_pos volume F _ hc, derivAux_smul_pinnedTimeDomain T ñ hc,
    Module.finrank_fintype_fun_eq_card, derivAux_card_ne_nodeSet, Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul, mul_inv_cancel₀ (pow_ne_zero _ hc.ne'), Complex.ofReal_one, one_mul]

end LabelledTree

/-! ### Slicing `I_T(t,s)` at the root -/

namespace LabelledTree

section Slice

variable (T : LabelledTree) (ñ : ↥T.nodeSet) (h0 : [] ∈ T.nodeSet) (hñ : ñ.1 ≠ [])

/-- The root `r_T` as a node `≠ ñ`. -/
def derivAux_rootX : {v : ↥T.nodeSet // v ≠ ñ} :=
  ⟨⟨[], h0⟩, fun h ↦ hñ (congrArg Subtype.val h).symm⟩

theorem derivAux_eq_rootX {v : {v : ↥T.nodeSet // v ≠ ñ}} (hv : v.1.1 = []) :
    v = derivAux_rootX T ñ h0 hñ :=
  Subtype.ext (Subtype.ext hv)

/-- `𝒩(T) ∖ {ñ} ≃ Option (𝒩(T) ∖ {r_T, ñ})`, the root being `none`. -/
def derivAux_rootEquiv :
    Option {v : ↥T.nodeSet // v ≠ ñ ∧ v.1 ≠ []} ≃ {v : ↥T.nodeSet // v ≠ ñ} where
  toFun o := o.elim (derivAux_rootX T ñ h0 hñ) fun y ↦ ⟨y.1, y.2.1⟩
  invFun x := if h : x.1.1 = [] then none else some ⟨x.1, x.2, h⟩
  left_inv o := by
    rcases o with _ | y
    · simp [derivAux_rootX]
    · simp [y.2.2]
  right_inv x := by
    by_cases h : x.1.1 = []
    · simp only [h, ↓reduceDIte, Option.elim_none]
      exact (derivAux_eq_rootX T ñ h0 hñ h).symm
    · simp [h]

/-- The splitting `(t_𝔫)_{𝔫 ≠ ñ} ↦ (t_{r_T}, (t_𝔫)_{𝔫 ≠ ñ, r_T})`. -/
def derivAux_rootSplit : ({v : ↥T.nodeSet // v ≠ ñ} → ℝ) ≃ᵐ
    ℝ × ({v : ↥T.nodeSet // v ≠ ñ ∧ v.1 ≠ []} → ℝ) :=
  ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (derivAux_rootEquiv T ñ h0 hñ).symm).trans
    (MeasurableEquiv.piOptionEquivProd fun _ ↦ ℝ)).trans MeasurableEquiv.prodComm

theorem derivAux_measurePreserving_rootSplit :
    MeasurePreserving (derivAux_rootSplit T ñ h0 hñ) volume volume := by
  refine ((volume_measurePreserving_piCongrLeft _ _).trans
    (measurePreserving_piOptionEquivProd_real _)).trans ?_
  rw [Measure.volume_eq_prod]
  exact Measure.measurePreserving_swap

theorem derivAux_rootSplit_symm_root (z : ℝ × ({v : ↥T.nodeSet // v ≠ ñ ∧ v.1 ≠ []} → ℝ)) :
    (derivAux_rootSplit T ñ h0 hñ).symm z (derivAux_rootX T ñ h0 hñ) = z.1 := by
  have h : (derivAux_rootEquiv T ñ h0 hñ).symm (derivAux_rootX T ñ h0 hñ) = none := by
    rw [Equiv.symm_apply_eq]
    rfl
  simp [derivAux_rootSplit, MeasurableEquiv.piCongrLeft, MeasurableEquiv.piOptionEquivProd,
    MeasurableEquiv.prodComm, h]
  rfl

theorem derivAux_rootSplit_symm_incl (z : ℝ × ({v : ↥T.nodeSet // v ≠ ñ ∧ v.1 ≠ []} → ℝ))
    (y : {v : ↥T.nodeSet // v ≠ ñ ∧ v.1 ≠ []}) :
    (derivAux_rootSplit T ñ h0 hñ).symm z ⟨y.1, y.2.1⟩ = z.2 y := by
  have h : (derivAux_rootEquiv T ñ h0 hñ).symm ⟨y.1, y.2.1⟩ = some y := by
    rw [Equiv.symm_apply_eq]
    rfl
  simp [derivAux_rootSplit, MeasurableEquiv.piCongrLeft, MeasurableEquiv.piOptionEquivProd,
    MeasurableEquiv.prodComm, h]
  rfl

theorem derivAux_mem_pinned_iff {t s : ℝ} (hs : 0 ≤ s) (σ : {v : ↥T.nodeSet // v ≠ ñ} → ℝ) :
    σ ∈ T.pinnedTimeDomain ñ t s ↔ σ (derivAux_rootX T ñ h0 hñ) ∈ Set.Icc s t ∧
      (fun y : {v : ↥T.nodeSet // v ≠ ñ ∧ v.1 ≠ []} ↦ σ ⟨y.1, y.2.1⟩) ∈
        T.rootPinnedTimeDomain ñ (σ (derivAux_rootX T ñ h0 hñ)) s := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h3 _ List.nil_prefix, (h1 _).2⟩,
      fun y ↦ ⟨(h1 _).1, h2 _ _ List.nil_prefix⟩,
      fun v w hvw ↦ h2 _ _ hvw, fun v hv ↦ h3 _ hv, fun v hv ↦ h4 _ hv⟩
  · rintro ⟨⟨hs1, hs2⟩, g1, g2, g3, g4⟩
    refine ⟨fun v ↦ ?_, fun v w hvw ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · by_cases hv : v.1.1 = []
      · rw [derivAux_eq_rootX T ñ h0 hñ hv]
        exact ⟨hs.trans hs1, hs2⟩
      · obtain ⟨a, b⟩ := g1 ⟨v.1, v.2, hv⟩
        exact ⟨a, b.trans hs2⟩
    · by_cases hv : v.1.1 = []
      · have hw : w.1.1 = [] := by
          rw [hv] at hvw
          exact List.prefix_nil.mp hvw
        rw [derivAux_eq_rootX T ñ h0 hñ hv, derivAux_eq_rootX T ñ h0 hñ hw]
      · by_cases hw : w.1.1 = []
        · rw [derivAux_eq_rootX T ñ h0 hñ hw]
          exact (g1 ⟨v.1, v.2, hv⟩).2
        · exact g2 ⟨v.1, v.2, hv⟩ ⟨w.1, w.2, hw⟩ hvw
    · by_cases hv' : v.1.1 = []
      · rw [derivAux_eq_rootX T ñ h0 hñ hv']
        exact hs1
      · exact g3 ⟨v.1, v.2, hv'⟩ hv
    · by_cases hv' : v.1.1 = []
      · rw [hv'] at hv
        exact absurd (List.prefix_nil.mp hv) hñ
      · exact g4 ⟨v.1, v.2, hv'⟩ hv

/-- **Slicing at the root** (Fubini): for `0 ≤ s` and `ñ ≠ r_T`,
`∫_{I_T(t,s)} H(t_{r_T}) G = ∫_{[s,t]} H(u) ∫_{I'_T(u,s)} G du`. -/
theorem derivAux_integral_pinned_slice {t s : ℝ} (hs : 0 ≤ s) {H : ℝ → ℂ} (hH : Continuous H)
    {G : ({v : ↥T.nodeSet // v ≠ ñ ∧ v.1 ≠ []} → ℝ) → ℂ} (hG : Continuous G) :
    (∫ σ in T.pinnedTimeDomain ñ t s,
        H (σ (derivAux_rootX T ñ h0 hñ)) * G fun y ↦ σ ⟨y.1, y.2.1⟩) =
      ∫ u in Set.Icc s t, H u * ∫ τ in T.rootPinnedTimeDomain ñ u s, G τ := by
  set F := (T.pinnedTimeDomain ñ t s).indicator fun σ ↦
    H (σ (derivAux_rootX T ñ h0 hñ)) * G fun y ↦ σ ⟨y.1, y.2.1⟩ with hF
  have hint : Integrable F := by
    rw [hF, integrable_indicator_iff (isClosed_pinnedTimeDomain T ñ t s).measurableSet]
    refine ContinuousOn.integrableOn_compact ?_ (Continuous.continuousOn ?_)
    · exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
        (isClosed_pinnedTimeDomain T ñ t s) (pinnedTimeDomain_subset_box T ñ t s)
    · exact (hH.comp (continuous_apply _)).mul
        (hG.comp (continuous_pi fun y ↦ continuous_apply _))
  have hΦ := derivAux_measurePreserving_rootSplit T ñ h0 hñ
  have hpt : ∀ z : ℝ × ({v : ↥T.nodeSet // v ≠ ñ ∧ v.1 ≠ []} → ℝ),
      F ((derivAux_rootSplit T ñ h0 hñ).symm z) =
        (Set.Icc s t).indicator H z.1 * (T.rootPinnedTimeDomain ñ z.1 s).indicator G z.2 := by
    intro z
    have h1 := derivAux_rootSplit_symm_root T ñ h0 hñ z
    have h2 : (fun y : {v : ↥T.nodeSet // v ≠ ñ ∧ v.1 ≠ []} ↦
        (derivAux_rootSplit T ñ h0 hñ).symm z ⟨y.1, y.2.1⟩) = z.2 :=
      funext (derivAux_rootSplit_symm_incl T ñ h0 hñ z)
    rw [hF]
    by_cases hmem : (derivAux_rootSplit T ñ h0 hñ).symm z ∈ T.pinnedTimeDomain ñ t s
    · rw [Set.indicator_of_mem hmem]
      rw [derivAux_mem_pinned_iff T ñ h0 hñ hs, h1, h2] at hmem
      rw [Set.indicator_of_mem hmem.1, Set.indicator_of_mem hmem.2, h1, h2]
    · rw [Set.indicator_of_notMem hmem]
      rw [derivAux_mem_pinned_iff T ñ h0 hñ hs, h1, h2, not_and_or] at hmem
      rcases hmem with h | h
      · rw [Set.indicator_of_notMem h, zero_mul]
      · rw [Set.indicator_of_notMem h, mul_zero]
  have hint' : Integrable (fun z ↦ F ((derivAux_rootSplit T ñ h0 hñ).symm z))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hΦ.symm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _) |>.mpr hint
  have hpin : ∀ u : ℝ, ∫ τ, (T.rootPinnedTimeDomain ñ u s).indicator G τ =
      ∫ τ in T.rootPinnedTimeDomain ñ u s, G τ :=
    fun u ↦ integral_indicator (derivAux_isClosed_rootPinnedTimeDomain T ñ u s).measurableSet
  have hind : ∀ u : ℝ, ∫ τ, F ((derivAux_rootSplit T ñ h0 hñ).symm (u, τ)) =
      (Set.Icc s t).indicator (fun u ↦ H u * ∫ τ in T.rootPinnedTimeDomain ñ u s, G τ) u := by
    intro u
    simp only [hpt, integral_const_mul, hpin]
    by_cases hu : u ∈ Set.Icc s t
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, zero_mul]
  have h1 : ∫ σ, F σ = ∫ z, F ((derivAux_rootSplit T ñ h0 hñ).symm z) := by
    rw [← hΦ.symm.integral_comp' F]
  rw [← integral_indicator (isClosed_pinnedTimeDomain T ñ t s).measurableSet, ← hF, h1,
    Measure.volume_eq_prod, integral_prod _ hint']
  simp_rw [hind]
  rw [integral_indicator measurableSet_Icc]

theorem derivAux_prod_split {M : Type*} [CommMonoid M] (f : {v : ↥T.nodeSet // v ≠ ñ} → M) :
    ∏ w, f w = f (derivAux_rootX T ñ h0 hñ) *
      ∏ y : {v : ↥T.nodeSet // v ≠ ñ ∧ v.1 ≠ []}, f ⟨y.1, y.2.1⟩ := by
  rw [← (derivAux_rootEquiv T ñ h0 hñ).prod_comp, Fintype.prod_option]
  rfl

include h0 hñ in
/-- Rescaling and slicing: for `ε > 0`, `0 ≤ s ≤ t`,
`∫_{I_T(ε⁻¹t, ε⁻¹s)} ∏_{𝔫≠ñ} e^{iι_𝔫Ω_𝔫 t_𝔫} = ε^{-(n(T)-1)} ∫_s^t e^{iε⁻¹ι_rΩ_r u}
  ∫_{I'_T(u,s)} ∏_{𝔫≠ñ,r} e^{iε⁻¹ι_𝔫Ω_𝔫 t_𝔫} du`. -/
theorem derivAux_pinnedPhase_eq {d : ℕ} (L : ℝ) (κ : Decoration d T) {ε t s : ℝ} (hε : 0 < ε)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    (∫ τ in T.pinnedTimeDomain ñ (ε⁻¹ * t) (ε⁻¹ * s),
        ∏ w : {v : ↥T.nodeSet // v ≠ ñ}, nodePhase L T κ w.1.1 (τ w)) =
      ((ε⁻¹ ^ (T.numNodes - 1) : ℝ) : ℂ) * ∫ u in s..t, nodePhase L T κ [] (ε⁻¹ * u) *
        ∫ τ in T.rootPinnedTimeDomain ñ u s,
          ∏ w : {v : ↥T.nodeSet // v ≠ ñ ∧ v.1 ≠ []}, nodePhase L T κ w.1.1 (ε⁻¹ * τ w) := by
  rw [derivAux_setIntegral_pinnedTimeDomain_mul T ñ (inv_pos.mpr hε)]
  congr 1
  have e : (fun τ : {v : ↥T.nodeSet // v ≠ ñ} → ℝ ↦
      ∏ w : {v : ↥T.nodeSet // v ≠ ñ}, nodePhase L T κ w.1.1 ((ε⁻¹ • τ) w)) =
      fun τ ↦ nodePhase L T κ [] (ε⁻¹ * τ (derivAux_rootX T ñ h0 hñ)) *
        ∏ y : {v : ↥T.nodeSet // v ≠ ñ ∧ v.1 ≠ []},
          nodePhase L T κ y.1.1 (ε⁻¹ * τ ⟨y.1, y.2.1⟩) := by
    funext τ
    rw [derivAux_prod_split T ñ h0 hñ]
    rfl
  have hslice := derivAux_integral_pinned_slice T ñ h0 hñ (t := t) hs
    (H := fun u ↦ nodePhase L T κ [] (ε⁻¹ * u))
    (G := fun τ ↦ ∏ y : {v : ↥T.nodeSet // v ≠ ñ ∧ v.1 ≠ []},
      nodePhase L T κ y.1.1 (ε⁻¹ * τ y))
    ((continuous_nodePhase (L := L) T κ []).comp (continuous_const.mul continuous_id))
    (continuous_finsetProd _ fun y _ ↦
      (continuous_nodePhase (L := L) T κ _).comp (continuous_const.mul (continuous_apply y)))
  beta_reduce at hslice
  rw [e, hslice, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hst]

theorem derivAux_norm_prod_nodePhase_le {d : ℕ} (L : ℝ) (κ : Decoration d T) {Z : Type*}
    [Fintype Z] (p : Z → List (Fin 5)) (x : Z → ℝ) :
    ‖∏ w : Z, nodePhase L T κ (p w) (x w)‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun w _ ↦ (norm_nodePhase _ _ _ _).le

include h0 hñ in
/-- **The root-time derivative of the pinned integral** (FTC), for `0 ≤ s < t`, `ñ ≠ r_T`. -/
theorem derivAux_hasDerivAt_pinnedPhase {d : ℕ} (L : ℝ) (κ : Decoration d T) {ε t s : ℝ}
    (hε : 0 < ε) (hs : 0 ≤ s) (hst : s < t) :
    HasDerivAt (fun t' ↦ ∫ τ in T.pinnedTimeDomain ñ (ε⁻¹ * t') (ε⁻¹ * s),
        ∏ w : {v : ↥T.nodeSet // v ≠ ñ}, nodePhase L T κ w.1.1 (τ w))
      (((ε⁻¹ ^ (T.numNodes - 1) : ℝ) : ℂ) * (nodePhase L T κ [] (ε⁻¹ * t) *
        ∫ τ in T.rootPinnedTimeDomain ñ t s,
          ∏ w : {v : ↥T.nodeSet // v ≠ ñ ∧ v.1 ≠ []}, nodePhase L T κ w.1.1 (ε⁻¹ * τ w))) t := by
  have hK : Continuous fun u ↦ ∫ τ in T.rootPinnedTimeDomain ñ u s,
      ∏ w : {v : ↥T.nodeSet // v ≠ ñ ∧ v.1 ≠ []}, nodePhase L T κ w.1.1 (ε⁻¹ * τ w) :=
    derivAux_continuous_rootPinnedIntegral T ñ s
      (continuous_finsetProd _ fun w _ ↦
        (continuous_nodePhase (L := L) T κ _).comp (continuous_const.mul (continuous_apply w)))
      fun τ ↦ derivAux_norm_prod_nodePhase_le T L κ _ _
  have hh : Continuous fun u ↦ nodePhase L T κ [] (ε⁻¹ * u) *
      ∫ τ in T.rootPinnedTimeDomain ñ u s,
        ∏ w : {v : ↥T.nodeSet // v ≠ ñ ∧ v.1 ≠ []}, nodePhase L T κ w.1.1 (ε⁻¹ * τ w) :=
    ((continuous_nodePhase (L := L) T κ []).comp (continuous_const.mul continuous_id)).mul hK
  refine (((hh.integral_hasStrictDerivAt s t).hasDerivAt).const_mul
    ((ε⁻¹ ^ (T.numNodes - 1) : ℝ) : ℂ)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hst] with t' ht'
  exact derivAux_pinnedPhase_eq T ñ h0 hñ L κ hε hs ht'.le

end Slice

/-- If `ñ = r_T`, `I_T(t,s)` does not depend on `t ≥ s`. -/
theorem derivAux_pinnedTimeDomain_eq_of_nil (T : LabelledTree) (ñ : ↥T.nodeSet) (hñ : ñ.1 = [])
    {t s : ℝ} (hst : s ≤ t) : T.pinnedTimeDomain ñ t s = T.pinnedTimeDomain ñ s s := by
  ext σ
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨fun v ↦ ⟨(h1 v).1, h4 v (by rw [hñ]; exact List.nil_prefix)⟩, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨fun v ↦ ⟨(h1 v).1, (h1 v).2.trans hst⟩, h2, h3, h4⟩

end LabelledTree

/-! ### Flower trees: the derivative of `𝒢_T(ε⁻¹t, ε⁻¹t_𝔣)` in `t` -/

section TreeDeriv

variable {d : ℕ} {L : ℝ} [Fact (0 < L)]
variable (ε : ℝ) (Q : Fin 2 → Multiplier d) (fIni : Fin 2 → WienerAlgebra d L)

namespace FlowerTree

variable {N n : ℕ} {ι : ℤˣ} {η : Fin 2}

/-- If `P(𝔣) = r_T`, `𝒢_T(t, s)` does not depend on `t ≥ s`. -/
theorem derivAux_kernel_eq_of_root (F : FlowerTree N n ι η) (hn : 1 ≤ n)
    (hroot : F.flowerParent hn = F.rootNode hn) {t s : ℝ} (hst : s ≤ t) (k k𝔣 : Fin d → ℤ) :
    F.kernel ε Q fIni hn t s k k𝔣 = F.kernel ε Q fIni hn s s k k𝔣 := by
  unfold FlowerTree.kernel
  rw [derivAux_pinnedTimeDomain_eq_of_nil _ _ (congrArg Subtype.val hroot) hst]

/-- The derivative of one flower-tree kernel, `d/dt 𝒢_T(ε⁻¹t, ε⁻¹s) = 𝒢'_T(t, s)`. -/
theorem derivAux_hasDerivAt_kernel (hε : 0 < ε) (F : FlowerTree N n ι η) (hn : 1 ≤ n) {t s : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (k k𝔣 : Fin d → ℤ) :
    HasDerivAt (fun t' ↦ F.kernel ε Q fIni hn (ε⁻¹ * t') (ε⁻¹ * s) k k𝔣)
      (F.derivKernel ε Q fIni hn t s k k𝔣) t := by
  by_cases hroot : F.flowerParent hn = F.rootNode hn
  · rw [FlowerTree.derivKernel, ite_eq_left hroot]
    refine (hasDerivAt_const t
      (F.kernel ε Q fIni hn (ε⁻¹ * s) (ε⁻¹ * s) k k𝔣)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hst] with t' ht'
    exact F.derivAux_kernel_eq_of_root ε Q fIni hn hroot
      (mul_le_mul_of_nonneg_left ht'.le (inv_nonneg.mpr hε.le)) k k𝔣
  have hñ : (F.flowerParent hn).1 ≠ [] := fun h ↦ hroot (Subtype.ext h)
  have h0 := F.nil_mem_nodeSet_toTree hn
  have hc : (0 : ℝ) < ε⁻¹ := inv_pos.mpr hε
  rw [FlowerTree.derivKernel, ite_eq_right hroot]
  set g : F.Decorations d k k𝔣 → ℝ → ℂ := fun κ t' ↦
    nodePhase L F.toTree κ.1.1 (F.flowerParent hn).1 (ε⁻¹ * s) *
      (∏ w ∈ F.toTree.nodeSet, nodeWeight L Q F.toTree w κ.1.1) *
      (∫ τ in F.toTree.pinnedTimeDomain (F.flowerParent hn) (ε⁻¹ * t') (ε⁻¹ * s),
        ∏ w : {w : ↥F.toTree.nodeSet // w ≠ F.flowerParent hn},
          nodePhase L F.toTree κ.1.1 w.1.1 (τ w)) *
      ∏ l : {l : ↥F.toTree.leafSet // l ≠ F.flowerLeaf},
        initialMode fIni (F.toTree.colourAt l.1.1) (F.toTree.signAt l.1.1) (κ.1.1 l.1) with hg
  set g' : F.Decorations d k k𝔣 → ℝ → ℂ := fun κ y ↦
    nodePhase L F.toTree κ.1.1 (F.flowerParent hn).1 (ε⁻¹ * s) *
      (∏ w ∈ F.toTree.nodeSet, nodeWeight L Q F.toTree w κ.1.1) *
      (((ε⁻¹ ^ (F.toTree.numNodes - 1) : ℝ) : ℂ) * (nodePhase L F.toTree κ.1.1 [] (ε⁻¹ * y) *
        ∫ τ in F.toTree.rootPinnedTimeDomain (F.flowerParent hn) y s,
          ∏ w : {w : ↥F.toTree.nodeSet // w ≠ F.flowerParent hn ∧ w.1 ≠ []},
            nodePhase L F.toTree κ.1.1 w.1.1 (ε⁻¹ * τ w))) *
      ∏ l : {l : ↥F.toTree.leafSet // l ≠ F.flowerLeaf},
        initialMode fIni (F.toTree.colourAt l.1.1) (F.toTree.signAt l.1.1) (κ.1.1 l.1) with hg'
  set Wn : ℝ := ∏ w ∈ F.toTree.nodeSet, ‖Q (F.toTree.colourAt w)‖ with hWn
  set V : ℝ := volume.real (Set.pi Set.univ
    fun _ : {w : ↥F.toTree.nodeSet // w ≠ F.flowerParent hn ∧ w.1 ≠ []} ↦
      Set.Icc (0 : ℝ) (t + 1)) with hV
  set V₀ : ℝ := volume.real (Set.pi Set.univ
    fun _ : {w : ↥F.toTree.nodeSet // w ≠ F.flowerParent hn} ↦ Set.Icc (0 : ℝ) (ε⁻¹ * t))
    with hV₀
  have hW : ∀ κ : F.Decorations d k k𝔣,
      ‖∏ w ∈ F.toTree.nodeSet, nodeWeight L Q F.toTree w κ.1.1‖ ≤ Wn := fun κ ↦ by
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun w _ ↦ norm_nodeWeight_le Q _ _ _
  have hJ : ∀ κ : F.Decorations d k k𝔣, ∀ y ∈ Set.Ioo s (t + 1), HasDerivAt (g κ) (g' κ y) y :=
    fun κ y hy ↦ ((LabelledTree.derivAux_hasDerivAt_pinnedPhase F.toTree (F.flowerParent hn) h0 hñ
      L κ.1.1 hε hs hy.1).const_mul _).mul_const _
  have hbound : ∀ κ : F.Decorations d k k𝔣, ∀ y ∈ Set.Ioo s (t + 1),
      ‖g' κ y‖ ≤ Wn * (ε⁻¹ ^ (F.toTree.numNodes - 1) * V) *
        ‖∏ l : {l : ↥F.toTree.leafSet // l ≠ F.flowerLeaf},
          initialMode fIni (F.toTree.colourAt l.1.1) (F.toTree.signAt l.1.1) (κ.1.1 l.1)‖ := by
    intro κ y hy
    simp only [hg', norm_mul, norm_nodePhase, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (pow_pos hc _)]
    gcongr
    · exact hW κ
    · exact derivAux_norm_setIntegral_le (fun σ hσ v ↦ ⟨(hσ.1 v).1, (hσ.1 v).2.trans hy.2.le⟩)
        fun τ ↦ LabelledTree.derivAux_norm_prod_nodePhase_le F.toTree L κ.1.1 _ _
  have hu : Summable fun κ : F.Decorations d k k𝔣 ↦
      Wn * (ε⁻¹ ^ (F.toTree.numNodes - 1) * V) *
        ‖∏ l : {l : ↥F.toTree.leafSet // l ≠ F.flowerLeaf},
          initialMode fIni (F.toTree.colourAt l.1.1) (F.toTree.signAt l.1.1) (κ.1.1 l.1)‖ :=
    (F.summable_norm_prod_initialMode fIni k k𝔣).mul_left _
  have hsum0 : Summable fun κ ↦ g κ t := by
    refine Summable.of_norm_bounded ((F.summable_norm_prod_initialMode fIni k k𝔣).mul_left
      (Wn * V₀)) fun κ ↦ ?_
    simp only [hg, norm_mul, norm_nodePhase, one_mul]
    gcongr
    · exact hW κ
    · exact F.toTree.norm_pinnedIntegral_le _ _ _ fun τ ↦
        LabelledTree.derivAux_norm_prod_nodePhase_le F.toTree L κ.1.1 _ _
  have hd := (hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hJ hbound
    ⟨hst, lt_add_one t⟩ hsum0 ⟨hst, lt_add_one t⟩).const_mul
    ((-(Complex.I * ε)) ^ F.toTree.numNodes / (L : ℂ) ^ (d * (2 * F.toTree.numNodes - 1)) *
      (∏ w ∈ F.toTree.nodeSet, ((F.toTree.signAt w : ℤ) : ℂ)))
  convert hd using 1
  · rfl
  have hgb : ∀ κ : F.Decorations d k k𝔣, g' κ t = ((ε⁻¹ ^ (F.toTree.numNodes - 1) : ℝ) : ℂ) *
      ((∏ w ∈ F.toTree.nodeSet, nodeWeight L Q F.toTree w κ.1.1) *
        nodePhase L F.toTree κ.1.1 (F.flowerParent hn).1 (ε⁻¹ * s) *
        nodePhase L F.toTree κ.1.1 [] (ε⁻¹ * t) *
        (∫ τ in F.toTree.rootPinnedTimeDomain (F.flowerParent hn) t s,
          ∏ w : {w : ↥F.toTree.nodeSet // w ≠ F.flowerParent hn ∧ w.1 ≠ []},
            nodePhase L F.toTree κ.1.1 w.1.1 (ε⁻¹ * τ w)) *
        ∏ l : {l : ↥F.toTree.leafSet // l ≠ F.flowerLeaf},
          initialMode fIni (F.toTree.colourAt l.1.1) (F.toTree.signAt l.1.1) (κ.1.1 l.1)) :=
    fun κ ↦ by simp only [hg']; ring
  rw [tsum_congr hgb, tsum_mul_left, ← mul_assoc]
  congr 1
  have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  obtain ⟨p, hp⟩ : ∃ p, F.toTree.numNodes = p + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (lt_of_lt_of_le hn F.le_numNodes)).symm⟩
  rw [hp, Nat.add_sub_cancel]
  push_cast
  have key : (ε : ℂ) ^ p * ((ε : ℂ)⁻¹) ^ p = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hε0, one_pow]
  linear_combination (-((ε : ℂ) * (-Complex.I) ^ (p + 1) / (L : ℂ) ^ (d * (2 * (p + 1) - 1)) *
    ∏ w ∈ F.toTree.nodeSet, ((F.toTree.signAt w : ℤ) : ℂ))) * key

/-- `t ↦ 𝒢_T(t, s, k, k_𝔣)` is continuous (microscopic times). -/
theorem derivAux_continuous_kernel (F : FlowerTree N n ι η) (hn : 1 ≤ n) (s : ℝ)
    (k k𝔣 : Fin d → ℤ) : Continuous fun t ↦ F.kernel ε Q fIni hn t s k k𝔣 := by
  set g : F.Decorations d k k𝔣 → ℝ → ℂ := fun κ t ↦
    nodePhase L F.toTree κ.1.1 (F.flowerParent hn).1 s *
      (∏ w ∈ F.toTree.nodeSet, nodeWeight L Q F.toTree w κ.1.1) *
      (∫ τ in F.toTree.pinnedTimeDomain (F.flowerParent hn) t s,
        ∏ w : {w : ↥F.toTree.nodeSet // w ≠ F.flowerParent hn},
          nodePhase L F.toTree κ.1.1 w.1.1 (τ w)) *
      ∏ l : {l : ↥F.toTree.leafSet // l ≠ F.flowerLeaf},
        initialMode fIni (F.toTree.colourAt l.1.1) (F.toTree.signAt l.1.1) (κ.1.1 l.1) with hg
  set Wn : ℝ := ∏ w ∈ F.toTree.nodeSet, ‖Q (F.toTree.colourAt w)‖ with hWn
  have hgc : ∀ κ, Continuous (g κ) := fun κ ↦
    (continuous_const.mul (LabelledTree.derivAux_continuous_pinnedIntegral F.toTree _ s
      (continuous_finsetProd _ fun w _ ↦
        (continuous_nodePhase (L := L) F.toTree κ.1.1 _).comp (continuous_apply w))
      fun τ ↦ LabelledTree.derivAux_norm_prod_nodePhase_le F.toTree L κ.1.1 _ _)).mul
      continuous_const
  have hOn : ∀ R, ContinuousOn (fun t ↦ ∑' κ, g κ t) (Set.Iio R) := by
    intro R
    refine continuousOn_tsum (fun κ ↦ (hgc κ).continuousOn)
      ((F.summable_norm_prod_initialMode fIni k k𝔣).mul_left (Wn * volume.real (Set.pi Set.univ
        fun _ : {w : ↥F.toTree.nodeSet // w ≠ F.flowerParent hn} ↦ Set.Icc (0 : ℝ) R)))
      fun κ t ht ↦ ?_
    simp only [hg, norm_mul, norm_nodePhase, one_mul]
    gcongr
    · rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun w _ ↦ norm_nodeWeight_le Q _ _ _
    · exact derivAux_norm_setIntegral_le
        (fun σ hσ v ↦ ⟨(hσ.1 v).1, (hσ.1 v).2.trans (le_of_lt (Set.mem_Iio.mp ht))⟩)
        fun τ ↦ LabelledTree.derivAux_norm_prod_nodePhase_le F.toTree L κ.1.1 _ _
  have hc : Continuous fun t ↦ ∑' κ, g κ t := continuous_iff_continuousAt.2 fun t₀ ↦
    (hOn (t₀ + 1)).continuousAt (Iio_mem_nhds (lt_add_one t₀))
  exact continuous_const.mul hc

/-- `t ↦ 𝒢'_T(t, s, k, k_𝔣)` (`FlowerTree.derivKernel`, macroscopic times) is continuous. -/
theorem derivAux_continuous_derivKernel (F : FlowerTree N n ι η) (hn : 1 ≤ n) (s : ℝ)
    (k k𝔣 : Fin d → ℤ) : Continuous fun t ↦ F.derivKernel ε Q fIni hn t s k k𝔣 := by
  by_cases hroot : F.flowerParent hn = F.rootNode hn
  · simp only [FlowerTree.derivKernel, ite_eq_left hroot]
    exact continuous_const
  simp only [FlowerTree.derivKernel, ite_eq_right hroot]
  set g : F.Decorations d k k𝔣 → ℝ → ℂ := fun κ t ↦
    (∏ w ∈ F.toTree.nodeSet, nodeWeight L Q F.toTree w κ.1.1) *
      nodePhase L F.toTree κ.1.1 (F.flowerParent hn).1 (ε⁻¹ * s) *
      nodePhase L F.toTree κ.1.1 [] (ε⁻¹ * t) *
      (∫ τ in F.toTree.rootPinnedTimeDomain (F.flowerParent hn) t s,
        ∏ w : {w : ↥F.toTree.nodeSet // w ≠ F.flowerParent hn ∧ w.1 ≠ []},
          nodePhase L F.toTree κ.1.1 w.1.1 (ε⁻¹ * τ w)) *
      ∏ l : {l : ↥F.toTree.leafSet // l ≠ F.flowerLeaf},
        initialMode fIni (F.toTree.colourAt l.1.1) (F.toTree.signAt l.1.1) (κ.1.1 l.1) with hg
  set Wn : ℝ := ∏ w ∈ F.toTree.nodeSet, ‖Q (F.toTree.colourAt w)‖ with hWn
  have hgc : ∀ κ, Continuous (g κ) := fun κ ↦
    ((continuous_const.mul ((continuous_nodePhase (L := L) F.toTree κ.1.1 []).comp
      (continuous_const.mul continuous_id))).mul
      (LabelledTree.derivAux_continuous_rootPinnedIntegral F.toTree _ s
        (continuous_finsetProd _ fun w _ ↦ (continuous_nodePhase (L := L) F.toTree κ.1.1 _).comp
          (continuous_const.mul (continuous_apply w)))
        fun τ ↦ LabelledTree.derivAux_norm_prod_nodePhase_le F.toTree L κ.1.1 _ _)).mul
      continuous_const
  have hOn : ∀ R, ContinuousOn (fun t ↦ ∑' κ, g κ t) (Set.Iio R) := by
    intro R
    refine continuousOn_tsum (fun κ ↦ (hgc κ).continuousOn)
      ((F.summable_norm_prod_initialMode fIni k k𝔣).mul_left (Wn * volume.real (Set.pi Set.univ
        fun _ : {w : ↥F.toTree.nodeSet // w ≠ F.flowerParent hn ∧ w.1 ≠ []} ↦
          Set.Icc (0 : ℝ) R)))
      fun κ t ht ↦ ?_
    simp only [hg, norm_mul, norm_nodePhase, mul_one]
    gcongr
    · rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun w _ ↦ norm_nodeWeight_le Q _ _ _
    · exact derivAux_norm_setIntegral_le
        (fun σ hσ v ↦ ⟨(hσ.1 v).1, (hσ.1 v).2.trans (le_of_lt (Set.mem_Iio.mp ht))⟩)
        fun τ ↦ LabelledTree.derivAux_norm_prod_nodePhase_le F.toTree L κ.1.1 _ _
  have hc : Continuous fun t ↦ ∑' κ, g κ t := continuous_iff_continuousAt.2 fun t₀ ↦
    (hOn (t₀ + 1)).continuousAt (Iio_mem_nhds (lt_add_one t₀))
  exact continuous_const.mul hc

end FlowerTree

/-! ### The derivative of the flower kernel sums -/

/-- **The time derivative of the flower kernel sums**: for `0 ≤ t_𝔣 < t`,
`t ↦ 𝒴_{m,n}^{η,ι,η_𝔣,ι_𝔣}(ε^{-1}t, ε^{-1}t_𝔣, k, k_𝔣)` is differentiable, with derivative the
termwise sum of `d/dt 𝒢_T`. So the `deriv` in `flower_couple_derivative_decomposition` is a true
derivative. -/
theorem hasDerivAt_flowerKernelSum_macro (hε : 0 < ε) (N : ℕ) {m : ℕ} (hm : 1 ≤ m) (n : ℕ)
    (η : Fin 2) (ι : ℤˣ) (η𝔣 : Fin 2) (ι𝔣 : ℤˣ) {t s : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (k k𝔣 : Fin d → ℤ) :
    HasDerivAt (fun t' ↦ flowerKernelSum ε Q fIni N m n hm η ι η𝔣 ι𝔣 (ε⁻¹ * t') (ε⁻¹ * s) k k𝔣)
      (∑ F ∈ flowerTreesLeavesSC N m n ι η ι𝔣 η𝔣, F.derivKernel ε Q fIni hm t s k k𝔣) t := by
  unfold flowerKernelSum
  exact HasDerivAt.fun_sum fun F _ ↦ F.derivAux_hasDerivAt_kernel ε Q fIni hε hm hs hst k k𝔣

/-! ### Continuity -/

/-- `t ↦ 𝒴_{m,n}^{η,ι,η_𝔣,ι_𝔣}(ε^{-1}t, ε^{-1}t_𝔣, k, k_𝔣)` is continuous on `ℝ`. -/
theorem continuous_flowerKernelSum_macro (N : ℕ) {m : ℕ} (hm : 1 ≤ m) (n : ℕ)
    (η : Fin 2) (ι : ℤˣ) (η𝔣 : Fin 2) (ι𝔣 : ℤˣ) (s : ℝ) (k k𝔣 : Fin d → ℤ) :
    Continuous fun t ↦ flowerKernelSum ε Q fIni N m n hm η ι η𝔣 ι𝔣 (ε⁻¹ * t) (ε⁻¹ * s) k k𝔣 := by
  unfold flowerKernelSum
  exact continuous_finsetSum _ fun F _ ↦
    (F.derivAux_continuous_kernel ε Q fIni hm _ k k𝔣).comp (continuous_const.mul continuous_id)

/-- `t ↦ ∑_T 𝒢'_T(t, t_𝔣, k, k_𝔣)` is continuous on `ℝ`. -/
theorem continuous_sum_flowerTree_derivKernel (N : ℕ) {m : ℕ} (hm : 1 ≤ m) (n : ℕ)
    (η : Fin 2) (ι : ℤˣ) (η𝔣 : Fin 2) (ι𝔣 : ℤˣ) (s : ℝ) (k k𝔣 : Fin d → ℤ) :
    Continuous fun t ↦
      ∑ F ∈ flowerTreesLeavesSC N m n ι η ι𝔣 η𝔣, F.derivKernel ε Q fIni hm t s k k𝔣 :=
  continuous_finsetSum _ fun F _ ↦ F.derivAux_continuous_derivKernel ε Q fIni hm s k k𝔣

end TreeDeriv

end WaveTurbulence
