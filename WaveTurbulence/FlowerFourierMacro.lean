/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.FlowerExpansion
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Eq. (3.55) from Propositions 3.20 and 3.21: the Fourier representation of `𝓛^m`

Eq. (3.55) (the flower kernel macroscopic expansion), which follows from Propositions 3.20 and
3.21, and its microscopic-time form, which the library's proof of Proposition 3.25 uses.

* `FlowerTree.intervalIntegrable_kernel`: `s ↦ 𝒢_T(t,s,k,k_𝔣)` is interval integrable (measurable
  pinned integrals, dominated decoration series);
* `hasSum_fourierHat_signedFlowerIterate_of_flowerTerm`: the microscopic-time expansion of
  `\widehat{𝓛^m(v)^{η,ι}}(t,k)` over `k_𝔣, ι_𝔣, η_𝔣, n`;
* `fourierHat_signedFlowerIterate_macro_of_flowerTerm`: the macroscopic form, eq. (3.55), by
  `t ↦ ε⁻¹t`, `s ↦ ε⁻¹s`.

Both assume the identity of Proposition 3.21 as the explicit hypothesis `hFlowerTerm`. These are
conditional internal lemmas; the unconditional forms in `FlowerFourier.lean` supply the proved
Proposition 3.21.

Exchanging the finite sum over flower trees with the time integral needs the interval integrability
of `s ↦ 𝒢_T(t, s, k, k_𝔣)`; it is proved here (the kernel is strongly measurable and bounded).
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree Finset MeasureTheory Torus WienerAlgebra

variable {d : ℕ} {L : ℝ} [Fact (0 < L)]
variable (ε : ℝ) (Q : Fin 2 → Multiplier d) (fIni : Fin 2 → WienerAlgebra d L)

/-! ### The pinned time integral as a function of the pinned time -/

namespace LabelledTree

/-- The graph `{(s, τ) | τ ∈ I_T(t, s)}` of the pinned time regions is closed. -/
theorem isClosed_setOf_mem_pinnedTimeDomain (T : LabelledTree) (ñ : ↥T.nodeSet) (t : ℝ) :
    IsClosed {p : ℝ × ({v : ↥T.nodeSet // v ≠ ñ} → ℝ) | p.2 ∈ T.pinnedTimeDomain ñ t p.1} := by
  have e : {p : ℝ × ({v : ↥T.nodeSet // v ≠ ñ} → ℝ) | p.2 ∈ T.pinnedTimeDomain ñ t p.1} =
      (⋂ v, {p | 0 ≤ p.2 v} ∩ {p | p.2 v ≤ t}) ∩
        ((⋂ v, ⋂ w, ⋂ (_ : w.1.1 <+: v.1.1), {p | p.2 v ≤ p.2 w}) ∩
        ((⋂ v, ⋂ (_ : v.1.1 <+: ñ.1), {p | p.1 ≤ p.2 v}) ∩
        (⋂ v, ⋂ (_ : ñ.1 <+: v.1.1), {p | p.2 v ≤ p.1}))) := by
    ext p
    simp [pinnedTimeDomain, forall_and]
  rw [e]
  have hc : ∀ v : {v : ↥T.nodeSet // v ≠ ñ},
      Continuous fun p : ℝ × ({v : ↥T.nodeSet // v ≠ ñ} → ℝ) ↦ p.2 v :=
    fun v ↦ (continuous_apply v).comp continuous_snd
  exact (isClosed_iInter fun v ↦ (isClosed_le continuous_const (hc v)).inter
    (isClosed_le (hc v) continuous_const)).inter ((isClosed_iInter fun v ↦ isClosed_iInter fun w ↦
    isClosed_iInter fun _ ↦ isClosed_le (hc v) (hc w)).inter ((isClosed_iInter fun v ↦
    isClosed_iInter fun _ ↦ isClosed_le continuous_fst (hc v)).inter (isClosed_iInter fun v ↦
    isClosed_iInter fun _ ↦ isClosed_le (hc v) continuous_fst)))

theorem measurableSet_pinnedTimeDomain (T : LabelledTree) (ñ : ↥T.nodeSet) (t s : ℝ) :
    MeasurableSet (T.pinnedTimeDomain ñ t s) :=
  (T.isClosed_setOf_mem_pinnedTimeDomain ñ t).measurableSet.preimage measurable_prodMk_left

theorem pinnedTimeDomain_subset (T : LabelledTree) (ñ : ↥T.nodeSet) (t s : ℝ) :
    T.pinnedTimeDomain ñ t s ⊆ Set.pi Set.univ fun _ ↦ Set.Icc 0 t :=
  fun _ hτ v _ ↦ hτ.1 v

theorem volume_pi_Icc_lt_top (X : Type*) [Fintype X] (t : ℝ) :
    volume (Set.pi Set.univ fun _ : X ↦ Set.Icc (0 : ℝ) t) < ⊤ := by
  rw [volume_pi_pi]
  exact ENNReal.prod_lt_top fun _ _ ↦ measure_Icc_lt_top

/-- `s ↦ ∫_{I_T(t,s)} g` is strongly measurable for continuous `g`. -/
theorem stronglyMeasurable_pinnedIntegral (T : LabelledTree) (ñ : ↥T.nodeSet) (t : ℝ)
    {g : ({v : ↥T.nodeSet // v ≠ ñ} → ℝ) → ℂ} (hg : Continuous g) :
    StronglyMeasurable fun s ↦ ∫ τ in T.pinnedTimeDomain ñ t s, g τ := by
  have hS := (T.isClosed_setOf_mem_pinnedTimeDomain ñ t).measurableSet
  have h : StronglyMeasurable
      (Function.uncurry fun s τ ↦ (T.pinnedTimeDomain ñ t s).indicator g τ) := by
    have e : (Function.uncurry fun s τ ↦ (T.pinnedTimeDomain ñ t s).indicator g τ) =
        {p : ℝ × ({v : ↥T.nodeSet // v ≠ ñ} → ℝ) | p.2 ∈ T.pinnedTimeDomain ñ t p.1}.indicator
          fun p ↦ g p.2 := by
      funext p
      rfl
    rw [e]
    exact (hg.comp continuous_snd).stronglyMeasurable.indicator hS
  have e : (fun s ↦ ∫ τ in T.pinnedTimeDomain ñ t s, g τ) =
      fun s ↦ ∫ τ, (T.pinnedTimeDomain ñ t s).indicator g τ := by
    funext s
    rw [integral_indicator (T.measurableSet_pinnedTimeDomain ñ t s)]
  rw [e]
  exact h.integral_prod_right

/-- `‖∫_{I_T(t,s)} g‖ ≤ |[0,t]^{n(T)-1}|` for `‖g‖ ≤ 1`. -/
theorem norm_pinnedIntegral_le (T : LabelledTree) (ñ : ↥T.nodeSet) (t s : ℝ)
    {g : ({v : ↥T.nodeSet // v ≠ ñ} → ℝ) → ℂ} (hg : ∀ τ, ‖g τ‖ ≤ 1) :
    ‖∫ τ in T.pinnedTimeDomain ñ t s, g τ‖ ≤
      volume.real (Set.pi Set.univ fun _ : {v : ↥T.nodeSet // v ≠ ñ} ↦ Set.Icc (0 : ℝ) t) := by
  have hbox := volume_pi_Icc_lt_top {v : ↥T.nodeSet // v ≠ ñ} t
  refine (norm_setIntegral_le_of_norm_le_const
    ((measure_mono (T.pinnedTimeDomain_subset ñ t s)).trans_lt hbox) fun τ _ ↦ hg τ).trans ?_
  rw [one_mul]
  exact measureReal_mono (T.pinnedTimeDomain_subset ñ t s) hbox.ne

end LabelledTree

/-! ### Measurability of a uniformly dominated series of functions -/

/-- A series `∑_x f_x(s)` of strongly measurable functions with `‖f_x(s)‖ ≤ b_x`, `∑ b_x < ∞`, is
strongly measurable. -/
theorem stronglyMeasurable_tsum_of_norm_le {X : Type*} [Countable X] {f : X → ℝ → ℂ}
    (hf : ∀ x, StronglyMeasurable (f x)) {b : X → ℝ} (hb : Summable b)
    (hfb : ∀ x s, ‖f x s‖ ≤ b x) : StronglyMeasurable fun s ↦ ∑' x, f x s := by
  refine (measurable_of_tendsto_metrizable' (Filter.atTop : Filter (Finset X))
    (f := fun S s ↦ ∑ x ∈ S, f x s) (fun S ↦ ?_) ?_).stronglyMeasurable
  · exact Finset.measurable_sum S fun x _ ↦ (hf x).measurable
  · rw [tendsto_pi_nhds]
    intro s
    exact (Summable.of_norm_bounded hb fun x ↦ hfb x s).hasSum

/-! ### Interval integrability of the kernel `𝒢_T(t, ·, k, k_𝔣)` -/

namespace FlowerTree

variable {N n : ℕ} {ι : ℤˣ} {η : Fin 2}

/-- `κ ↦ ∏_{𝔩 ≠ 𝔣} |μ_{κ(𝔩)}^{η_𝔩,ι_𝔩}|` is summable over `𝒟_{k,k_𝔣}(T)`. -/
theorem summable_norm_prod_initialMode (F : FlowerTree N n ι η) (k k𝔣 : Fin d → ℤ) :
    Summable fun κ : F.Decorations d k k𝔣 ↦ ‖∏ l : {l : ↥F.toTree.leafSet // l ≠ F.flowerLeaf},
      initialMode fIni (F.toTree.colourAt l.1.1) (F.toTree.signAt l.1.1) (κ.1.1 l.1)‖ := by
  have hs := summable_prod_fintype (ι := {l : ↥F.toTree.leafSet // l ≠ F.flowerLeaf})
    (fun l k ↦ ‖initialMode fIni (F.toTree.colourAt l.1.1) (F.toTree.signAt l.1.1) k‖)
    (fun _ _ ↦ norm_nonneg _) fun l ↦ summable_initialMode fIni _ _
  have hinj : Function.Injective fun κ : F.Decorations d k k𝔣 ↦
      fun l : {l : ↥F.toTree.leafSet // l ≠ F.flowerLeaf} ↦ κ.1.1 l.1 := by
    intro κ₁ κ₂ h
    apply Subtype.ext
    apply Subtype.ext
    funext l
    by_cases hl : l = F.flowerLeaf
    · subst hl
      rw [κ₁.2, κ₂.2]
    · exact congrFun h ⟨l, hl⟩
  refine (hs.comp_injective hinj).congr fun κ ↦ ?_
  simp [norm_prod]

/-- `s ↦ 𝒢_T(t, s, k, k_𝔣)` is interval integrable (it is strongly measurable and bounded). -/
theorem intervalIntegrable_kernel (F : FlowerTree N n ι η) (hn : 1 ≤ n) (t : ℝ)
    (k k𝔣 : Fin d → ℤ) (a b : ℝ) :
    IntervalIntegrable (fun s ↦ F.kernel ε Q fIni hn t s k k𝔣) volume a b := by
  set C₀ : ℂ := (-(Complex.I * ε)) ^ F.toTree.numNodes /
      (L : ℂ) ^ (d * (2 * F.toTree.numNodes - 1)) *
      ∏ w ∈ F.toTree.nodeSet, ((F.toTree.signAt w : ℤ) : ℂ) with hC₀
  set f : F.Decorations d k k𝔣 → ℝ → ℂ := fun κ s ↦
      nodePhase L F.toTree κ.1.1 (F.flowerParent hn).1 s *
        (∏ w ∈ F.toTree.nodeSet, nodeWeight L Q F.toTree w κ.1.1) *
        (∫ τ in F.toTree.pinnedTimeDomain (F.flowerParent hn) t s,
          ∏ w : {w : ↥F.toTree.nodeSet // w ≠ F.flowerParent hn},
            nodePhase L F.toTree κ.1.1 w.1.1 (τ w)) *
        ∏ l : {l : ↥F.toTree.leafSet // l ≠ F.flowerLeaf},
          initialMode fIni (F.toTree.colourAt l.1.1) (F.toTree.signAt l.1.1) (κ.1.1 l.1) with hf
  set V : ℝ := volume.real (Set.pi Set.univ
    fun _ : {w : ↥F.toTree.nodeSet // w ≠ F.flowerParent hn} ↦ Set.Icc (0 : ℝ) t) with hV
  set W : ℝ := ∏ w ∈ F.toTree.nodeSet, ‖Q (F.toTree.colourAt w)‖ with hW
  set B : F.Decorations d k k𝔣 → ℝ := fun κ ↦ W * V *
    ‖∏ l : {l : ↥F.toTree.leafSet // l ≠ F.flowerLeaf},
      initialMode fIni (F.toTree.colourAt l.1.1) (F.toTree.signAt l.1.1) (κ.1.1 l.1)‖ with hB
  have hK : ∀ s, F.kernel ε Q fIni hn t s k k𝔣 = C₀ * ∑' κ, f κ s := fun s ↦ rfl
  have hfm : ∀ κ, StronglyMeasurable (f κ) := fun κ ↦
    (((continuous_nodePhase _ _ _).stronglyMeasurable.mul stronglyMeasurable_const).mul
      (F.toTree.stronglyMeasurable_pinnedIntegral _ t (continuous_finsetProd _ fun w _ ↦
        (continuous_nodePhase _ _ _).comp (continuous_apply w)))).mul stronglyMeasurable_const
  have hfb : ∀ κ s, ‖f κ s‖ ≤ B κ := by
    intro κ s
    simp only [hf, hB, norm_mul, norm_nodePhase, one_mul]
    gcongr
    · rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun w _ ↦ norm_nodeWeight_le Q _ _ _
    · refine F.toTree.norm_pinnedIntegral_le _ t s fun τ ↦ ?_
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun w _ ↦ (norm_nodePhase _ _ _ _).le
  have hBs : Summable B := (F.summable_norm_prod_initialMode fIni k k𝔣).mul_left _
  have hm : StronglyMeasurable fun s ↦ F.kernel ε Q fIni hn t s k k𝔣 := by
    simp only [hK]
    exact stronglyMeasurable_const.mul (stronglyMeasurable_tsum_of_norm_le hfm hBs hfb)
  have hbd : ∀ s, ‖F.kernel ε Q fIni hn t s k k𝔣‖ ≤ ‖C₀‖ * ∑' κ, B κ := by
    intro s
    rw [hK, norm_mul]
    exact mul_le_mul_of_nonneg_left (tsum_of_norm_bounded hBs.hasSum fun κ ↦ hfb κ s)
      (norm_nonneg _)
  rw [intervalIntegrable_iff]
  exact Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hm.aestronglyMeasurable
    (ae_of_all _ hbd)

end FlowerTree

/-! ### Eq. (3.55) conditional on Proposition 3.21 -/

/-- **Eq. (3.55), microscopic time**, conditional on Proposition 3.21 (`hFlowerTerm`, the statement
of `hasSum_fourierHat_flowerTerm` for the given `ε, Q, fIni`):
`\widehat{𝓛^m(v)^{η,ι}}(t,k) = L^{-d} ∑_{k_𝔣} ∑_{ι_𝔣,η_𝔣} ∑_{n} ∫_0^t \hat{v^{η_𝔣,ι_𝔣}}(s,k_𝔣)
𝒴_{m,n}^{η,ι,η_𝔣,ι_𝔣}(t,s,k,k_𝔣) ds`, `m ≥ 1`, the series converging. -/
theorem hasSum_fourierHat_signedFlowerIterate_of_flowerTerm
    (hFlowerTerm : ∀ {N n : ℕ} {ι : ℤˣ} {η : Fin 2} (hn : 1 ≤ n) (F : FlowerTree N n ι η) {tEnd : ℝ}
      {v : ℝ → Fin 2 → WienerAlgebra d L} (_hv : ContinuousOn v (Set.Icc 0 tEnd)) {t : ℝ}
      (_ht : t ∈ Set.Icc 0 tEnd) (k : Fin d → ℤ),
      HasSum (fun k𝔣 : Fin d → ℤ ↦ ((L : ℂ) ^ d)⁻¹ * ∫ s in (0 : ℝ)..t,
          fourierHat (signConjugate F.flowerSign (v s F.flowerColour)) k𝔣 *
            F.kernel ε Q fIni hn t s k k𝔣)
        (fourierHat (flowerTerm ε Q fIni v F t) k))
    (N : ℕ) {m : ℕ} (hm : 1 ≤ m) (η : Fin 2) (ι : ℤˣ)
    {tEnd : ℝ} {v : ℝ → Fin 2 → WienerAlgebra d L} (hv : ContinuousOn v (Set.Icc 0 tEnd))
    {t : ℝ} (ht : t ∈ Set.Icc 0 tEnd) (k : Fin d → ℤ) :
    HasSum (fun k𝔣 : Fin d → ℤ ↦ ∑ ι𝔣 : ℤˣ, ∑ η𝔣 : Fin 2,
        ∑ n ∈ Finset.Icc (4 * m) (4 * m * (4 * N + 1)), ((L : ℂ) ^ d)⁻¹ * ∫ s in (0 : ℝ)..t,
          fourierHat (signConjugate ι𝔣 (v s η𝔣)) k𝔣 *
            flowerKernelSum ε Q fIni N m n hm η ι η𝔣 ι𝔣 t s k k𝔣)
      (fourierHat (signedFlowerIterate ε Q fIni N m v η ι t) k) := by
  have hsub : Set.uIcc 0 t ⊆ Set.Icc 0 tEnd := by
    rw [Set.uIcc_of_le ht.1]
    exact Set.Icc_subset_Icc le_rfl ht.2
  have ha : ∀ (ι𝔣 : ℤˣ) (η𝔣 : Fin 2) (k𝔣 : Fin d → ℤ),
      ContinuousOn (fun s ↦ fourierHat (signConjugate ι𝔣 (v s η𝔣)) k𝔣) (Set.uIcc 0 t) :=
    fun ι𝔣 η𝔣 k𝔣 ↦ ((fourierHatCLM k𝔣).continuous.comp_continuousOn
      ((continuous_signConjugate ι𝔣).comp_continuousOn
        ((continuous_apply η𝔣).comp_continuousOn hv))).mono hsub
  have key : ∀ k𝔣 : Fin d → ℤ, (∑ ι𝔣 : ℤˣ, ∑ η𝔣 : Fin 2,
        ∑ n ∈ Finset.Icc (4 * m) (4 * m * (4 * N + 1)), ((L : ℂ) ^ d)⁻¹ * ∫ s in (0 : ℝ)..t,
          fourierHat (signConjugate ι𝔣 (v s η𝔣)) k𝔣 *
            flowerKernelSum ε Q fIni N m n hm η ι η𝔣 ι𝔣 t s k k𝔣) =
      ∑ F : FlowerTree N m ι η, ((L : ℂ) ^ d)⁻¹ * ∫ s in (0 : ℝ)..t,
          fourierHat (signConjugate F.flowerSign (v s F.flowerColour)) k𝔣 *
            F.kernel ε Q fIni hm t s k k𝔣 := by
    intro k𝔣
    rw [sum_flowerTrees_eq N m ι η]
    refine Finset.sum_congr rfl fun ι𝔣 _ ↦ Finset.sum_congr rfl fun η𝔣 _ ↦
      Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Finset.mul_sum]
    congr 1
    simp only [flowerKernelSum, Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum fun F _ ↦
      (F.intervalIntegrable_kernel ε Q fIni hm t k k𝔣 0 t).continuousOn_mul (ha ι𝔣 η𝔣 k𝔣)]
    refine Finset.sum_congr rfl fun F hF ↦ ?_
    simp only [flowerTreesLeavesSC, Finset.mem_filter] at hF
    rw [hF.2.1, hF.2.2]
  rw [signedFlowerIterate_eq_sum ε Q fIni N m η ι hv ht, fourierHat_sum]
  convert hasSum_sum fun F _ ↦ hFlowerTerm hm F hv ht k using 1
  exact funext key

/-- **Eq. (3.55)**, conditional on Proposition 3.21 (`hFlowerTerm`). -/
theorem fourierHat_signedFlowerIterate_macro_of_flowerTerm
    (hFlowerTerm : ∀ {N n : ℕ} {ι : ℤˣ} {η : Fin 2} (hn : 1 ≤ n) (F : FlowerTree N n ι η) {tEnd : ℝ}
      {v : ℝ → Fin 2 → WienerAlgebra d L} (_hv : ContinuousOn v (Set.Icc 0 tEnd)) {t : ℝ}
      (_ht : t ∈ Set.Icc 0 tEnd) (k : Fin d → ℤ),
      HasSum (fun k𝔣 : Fin d → ℤ ↦ ((L : ℂ) ^ d)⁻¹ * ∫ s in (0 : ℝ)..t,
          fourierHat (signConjugate F.flowerSign (v s F.flowerColour)) k𝔣 *
            F.kernel ε Q fIni hn t s k k𝔣)
        (fourierHat (flowerTerm ε Q fIni v F t) k))
    (hε : 0 < ε) (N : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (η : Fin 2) (ι : ℤˣ) {tEnd : ℝ} {v : ℝ → Fin 2 → WienerAlgebra d L}
    (hv : ContinuousOn v (Set.Icc 0 tEnd)) {t : ℝ} (ht : 0 ≤ t) (htEnd : ε⁻¹ * t ≤ tEnd)
    (k : Fin d → ℤ) :
    fourierHat (signedFlowerIterate ε Q fIni N m v η ι (ε⁻¹ * t)) k =
      ∑' k𝔣 : Fin d → ℤ, ∑ ι𝔣 : ℤˣ, ∑ η𝔣 : Fin 2, ∑ n ∈ Icc (4 * m) (4 * m * (4 * N + 1)),
        ((ε : ℂ) * (L : ℂ) ^ d)⁻¹ * ∫ s in (0 : ℝ)..t,
          fourierHat (signConjugate ι𝔣 (v (ε⁻¹ * s) η𝔣)) k𝔣 *
            flowerKernelSum ε Q fIni N m n hm η ι η𝔣 ι𝔣 (ε⁻¹ * t) (ε⁻¹ * s) k k𝔣 := by
  have hεt : ε⁻¹ * t ∈ Set.Icc 0 tEnd := ⟨mul_nonneg (inv_nonneg.mpr hε.le) ht, htEnd⟩
  have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  rw [← (hasSum_fourierHat_signedFlowerIterate_of_flowerTerm ε Q fIni hFlowerTerm N hm η ι hv hεt
    k).tsum_eq]
  congr 1
  funext k𝔣
  refine Finset.sum_congr rfl fun ι𝔣 _ ↦ Finset.sum_congr rfl fun η𝔣 _ ↦
    Finset.sum_congr rfl fun n _ ↦ ?_
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := t)
    (fun s ↦ fourierHat (signConjugate ι𝔣 (v s η𝔣)) k𝔣 *
      flowerKernelSum ε Q fIni N m n hm η ι η𝔣 ι𝔣 (ε⁻¹ * t) s k k𝔣) (inv_ne_zero hε.ne')
  simp only [mul_zero, inv_inv] at h
  rw [h, Complex.real_smul, mul_comm (ε : ℂ), mul_inv, mul_assoc, inv_mul_cancel_left₀ hε0]

end WaveTurbulence
