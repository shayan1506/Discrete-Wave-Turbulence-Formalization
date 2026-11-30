/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.TreeVertices
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The time domains `I_T(t)` and their recursive structure

The time domain of Proposition 2.7,
`I_T(t) = {(t_𝔫)_{𝔫 ∈ 𝒩(T)} ∈ [0,t]^n | t_𝔫 ≤ t_{𝔫'} if 𝔫 ≤ 𝔫'}`, and its decomposition at the root
used in the proof of that proposition: `t_{r_T} ∈ [0,t]` and `(t_𝔫)_{𝔫 ∈ 𝒩(Tᵢ)} ∈ I_{Tᵢ}(t_{r_T})`
for every child `Tᵢ`.

With vertices as positions, `𝔫 ≤ 𝔫'` iff the position of `𝔫'` is a prefix of that of `𝔫`. The time
variables are `τ : 𝒩(T) → ℝ` with Lebesgue measure. The main result `timeIntegral_node` is the
decomposition of `∫_{I_T(t)} ∏_𝔫 g_𝔫(t_𝔫) dt` at the root (Fubini).

We first prove `integral_pi_sigma_prod`, a Fubini theorem for functions on `(Σ i, κ i) → ℝ` that
factor over the blocks.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace WaveTurbulence

/-- `(Σ i : Fin (m+1), κ i) ≃ κ 0 ⊕ Σ i : Fin m, κ i.succ`. -/
def sigmaFinSuccEquiv {m : ℕ} (κ : Fin (m + 1) → Type*) :
    (Σ i, κ i) ≃ κ 0 ⊕ Σ i : Fin m, κ i.succ where
  toFun x := Fin.cases (motive := fun i ↦ κ i → κ 0 ⊕ Σ i : Fin m, κ i.succ)
    (fun a ↦ .inl a) (fun i a ↦ .inr ⟨i, a⟩) x.1 x.2
  invFun := Sum.elim (fun a ↦ ⟨0, a⟩) (fun y ↦ ⟨y.1.succ, y.2⟩)
  left_inv := by
    rintro ⟨i, a⟩
    cases i using Fin.cases <;> rfl
  right_inv := by rintro (a | ⟨i, a⟩) <;> rfl

/-- **Fubini over blocks.** `∫_{(Σ i, κ i) → ℝ} ∏_i F_i(x|_{κ i}) dx = ∏_i ∫_{κ i → ℝ} F_i`. -/
theorem integral_pi_sigma_prod : ∀ {m : ℕ} {κ : Fin m → Type*} [∀ i, Fintype (κ i)]
    (F : (i : Fin m) → (κ i → ℝ) → ℂ),
    ∫ x : (Σ i, κ i) → ℝ, ∏ i, F i (fun j ↦ x ⟨i, j⟩) = ∏ i, ∫ y : κ i → ℝ, F i y
  | 0, κ, _, F => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have : IsEmpty (Σ i : Fin 0, κ i) := ⟨fun x ↦ x.1.elim0⟩
    rw [integral_const, MeasureTheory.volume_pi, Measure.pi_of_empty]
    simp
  | m + 1, κ, _, F => by
    let e := sigmaFinSuccEquiv κ
    let φ := MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e
    have hφ : MeasurePreserving φ volume volume := volume_measurePreserving_piCongrLeft _ e
    let ψ := MeasurableEquiv.sumPiEquivProdPi (fun _ : κ 0 ⊕ Σ i : Fin m, κ i.succ ↦ ℝ)
    have hψ : MeasurePreserving ψ volume volume := volume_measurePreserving_sumPiEquivProdPi _
    have h1 := hφ.integral_comp' (fun y ↦ ∏ i, F i (fun j ↦ φ.symm y ⟨i, j⟩))
    have h2 := hψ.integral_comp' (fun z ↦ ∏ i, F i (fun j ↦ φ.symm (ψ.symm z) ⟨i, j⟩))
    simp only [MeasurableEquiv.symm_apply_apply] at h1 h2
    rw [h1, h2]
    have key : ∀ z : (κ 0 → ℝ) × ((Σ i : Fin m, κ i.succ) → ℝ),
        ∏ i, F i (fun j ↦ φ.symm (ψ.symm z) ⟨i, j⟩) =
          F 0 z.1 * ∏ i : Fin m, F i.succ (fun j ↦ z.2 ⟨i, j⟩) := by
      intro z
      rw [Fin.prod_univ_succ]
      rfl
    simp_rw [key]
    rw [Measure.volume_eq_prod, integral_prod_mul (f := F 0)
      (g := fun b : (Σ i : Fin m, κ i.succ) → ℝ ↦ ∏ i : Fin m, F i.succ (fun j ↦ b ⟨i, j⟩)),
      Fin.prod_univ_succ, integral_pi_sigma_prod (fun i : Fin m ↦ F i.succ)]

/-- `(Option X → ℝ) ≃ᵐ (X → ℝ) × ℝ` preserves Lebesgue measure. -/
theorem measurePreserving_piOptionEquivProd_real (X : Type*) [Fintype X] :
    MeasurePreserving (MeasurableEquiv.piOptionEquivProd (fun _ : Option X ↦ ℝ)) volume
      (volume.prod volume) := by
  have h := Measure.pi_map_piOptionEquivProd (fun _ : Option X ↦ (volume : Measure ℝ))
  refine (MeasurePreserving.symm _ ⟨(MeasurableEquiv.piOptionEquivProd _).symm.measurable, ?_⟩)
  rw [MeasureTheory.volume_pi, MeasureTheory.volume_pi]
  exact h

namespace LabelledTree

/-- The time domain `I_T(t) = {(t_𝔫) ∈ [0,t]^{𝒩(T)} | t_𝔫 ≤ t_{𝔫'} if 𝔫 ≤ 𝔫'}`. -/
def timeDomain (T : LabelledTree) (t : ℝ) : Set (↥T.nodeSet → ℝ) :=
  {τ | (∀ v, τ v ∈ Icc 0 t) ∧ ∀ v w : ↥T.nodeSet, w.1 <+: v.1 → τ v ≤ τ w}

/-- The time integral `∫_{I_T(t)} ∏_{𝔫 ∈ 𝒩(T)} g_𝔫(t_𝔫) dt`. -/
def timeIntegral (T : LabelledTree) (g : List (Fin 5) → ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ τ in T.timeDomain t, ∏ v : ↥T.nodeSet, g v.1 (τ v)

theorem isClosed_timeDomain (T : LabelledTree) (t : ℝ) : IsClosed (T.timeDomain t) := by
  have : T.timeDomain t = (⋂ v, (fun τ : ↥T.nodeSet → ℝ ↦ τ v) ⁻¹' Icc 0 t) ∩
      ⋂ v, ⋂ w, ⋂ (_ : (w : ↥T.nodeSet).1 <+: (v : ↥T.nodeSet).1),
        {τ : ↥T.nodeSet → ℝ | τ v ≤ τ w} := by
    ext τ
    simp [timeDomain]
  rw [this]
  exact (isClosed_iInter fun v ↦ isClosed_Icc.preimage (continuous_apply v)).inter
    (isClosed_iInter fun v ↦ isClosed_iInter fun w ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_apply v) (continuous_apply w))

theorem measurableSet_timeDomain (T : LabelledTree) (t : ℝ) : MeasurableSet (T.timeDomain t) :=
  (isClosed_timeDomain T t).measurableSet

theorem timeDomain_subset (T : LabelledTree) (t : ℝ) :
    T.timeDomain t ⊆ Set.pi univ fun _ ↦ Icc 0 t :=
  fun _ hτ v _ ↦ hτ.1 v

theorem volume_timeDomain_lt_top (T : LabelledTree) (t : ℝ) : volume (T.timeDomain t) < ⊤ := by
  refine (measure_mono (timeDomain_subset T t)).trans_lt ?_
  rw [volume_pi_pi]
  exact ENNReal.prod_lt_top fun _ _ ↦ measure_Icc_lt_top

theorem integrable_indicator_timeDomain (T : LabelledTree) (t : ℝ) {g : List (Fin 5) → ℝ → ℂ}
    (hg : ∀ v, Continuous (g v)) (hb : ∀ v s, ‖g v s‖ ≤ 1) :
    Integrable ((T.timeDomain t).indicator fun τ ↦ ∏ v : ↥T.nodeSet, g v.1 (τ v)) := by
  rw [integrable_indicator_iff (measurableSet_timeDomain T t)]
  refine IntegrableOn.of_bound (volume_timeDomain_lt_top T t)
    (continuous_finsetProd _ fun v _ ↦ (hg v.1).comp (continuous_apply v)).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun τ ↦ ?_)
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun v _ ↦ hb _ _

/-! ### Decomposition at the root of `•(T₀,…,T₄)` -/

section Node

variable {ι : ℤˣ} {η : Fin 2} {T₀ T₁ T₂ T₃ T₄ : LabelledTree}

local notation "𝐓" => node ι η T₀ T₁ T₂ T₃ T₄

theorem nil_mem_nodeSet_node : [] ∈ 𝐓.nodeSet := by
  rw [nodeSet_node]
  exact Finset.mem_insert_self _ _

theorem cons_mem_nodeSet_node {i : Fin 5} {q : List (Fin 5)} :
    i :: q ∈ 𝐓.nodeSet ↔ q ∈ (𝐓.child i).nodeSet :=
  ⟨fun h ↦ (mem_nodeSet_cons.mp h).2,
    fun h ↦ mem_nodeSet_cons.mpr ⟨⟨ι, η, T₀, T₁, T₂, T₃, T₄, rfl⟩, h⟩⟩

/-- The root of `𝐓`. -/
def nodeRoot : ↥𝐓.nodeSet := ⟨[], nil_mem_nodeSet_node⟩

/-- The node of `𝐓` corresponding to a node of the `i`-th child. -/
def nodeIncl (i : Fin 5) (v : ↥(𝐓.child i).nodeSet) : ↥𝐓.nodeSet :=
  ⟨i :: v.1, cons_mem_nodeSet_node.mpr v.2⟩

theorem tail_mem_nodeSet_node {p : List (Fin 5)} (hp : p ∈ 𝐓.nodeSet) (h : p ≠ []) :
    p.tail ∈ (𝐓.child (p.head h)).nodeSet := by
  have h' := hp
  rw [← List.cons_head_tail h] at h'
  exact cons_mem_nodeSet_node.mp h'

/-- `𝒩(•(T₀,…,T₄)) = {root} ⊔ ⨆ᵢ 𝒩(Tᵢ)`. -/
def nodeEquiv : ↥𝐓.nodeSet ≃ Option (Σ i : Fin 5, ↥(𝐓.child i).nodeSet) where
  toFun v := if h : v.1 = [] then none
    else some ⟨v.1.head h, ⟨v.1.tail, tail_mem_nodeSet_node v.2 h⟩⟩
  invFun o := o.elim nodeRoot fun x ↦ nodeIncl x.1 x.2
  left_inv v := by
    by_cases h : v.1 = []
    · simp only [h, dite_true, Option.elim_none]
      exact Subtype.ext h.symm
    · simp only [h, dite_false, Option.elim_some]
      exact Subtype.ext (List.cons_head_tail h)
  right_inv o := by
    rcases o with _ | ⟨i, q, hq⟩
    · simp [nodeRoot]
    · rfl

@[simp] theorem nodeEquiv_symm_none : nodeEquiv.symm none = (nodeRoot : ↥𝐓.nodeSet) := rfl

@[simp] theorem nodeEquiv_symm_some (x : Σ i : Fin 5, ↥(𝐓.child i).nodeSet) :
    nodeEquiv.symm (some x) = nodeIncl x.1 x.2 := rfl

/-- The time variables of `𝐓` are the root time and the time variables of the children. -/
def timeEquiv : (↥𝐓.nodeSet → ℝ) ≃ᵐ ℝ × ((Σ i : Fin 5, ↥(𝐓.child i).nodeSet) → ℝ) :=
  ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) nodeEquiv).trans
    (MeasurableEquiv.piOptionEquivProd fun _ ↦ ℝ)).trans MeasurableEquiv.prodComm

theorem measurePreserving_timeEquiv :
    MeasurePreserving (timeEquiv (ι := ι) (η := η) (T₀ := T₀) (T₁ := T₁) (T₂ := T₂) (T₃ := T₃)
      (T₄ := T₄)) volume volume := by
  refine ((volume_measurePreserving_piCongrLeft _ nodeEquiv).trans
    (measurePreserving_piOptionEquivProd_real _)).trans ?_
  rw [Measure.volume_eq_prod]
  exact Measure.measurePreserving_swap

theorem timeEquiv_symm_root (z : ℝ × ((Σ i : Fin 5, ↥(𝐓.child i).nodeSet) → ℝ)) :
    timeEquiv.symm z nodeRoot = z.1 := rfl

theorem timeEquiv_symm_incl (z : ℝ × ((Σ i : Fin 5, ↥(𝐓.child i).nodeSet) → ℝ)) (i : Fin 5)
    (v : ↥(𝐓.child i).nodeSet) : timeEquiv.symm z (nodeIncl i v) = z.2 ⟨i, v⟩ := rfl

theorem prod_nodeSet_node (f : ↥𝐓.nodeSet → ℂ) :
    ∏ v, f v = f nodeRoot * ∏ i : Fin 5, ∏ v : ↥(𝐓.child i).nodeSet, f (nodeIncl i v) := by
  rw [← nodeEquiv.symm.prod_comp, Fintype.prod_option, Fintype.prod_sigma]
  rfl

/-- **Decomposition of `I_T(t)`** at the root, as in the proof of Proposition 2.7. -/
theorem mem_timeDomain_node_iff (t : ℝ) (τ : ↥𝐓.nodeSet → ℝ) :
    τ ∈ 𝐓.timeDomain t ↔ τ nodeRoot ∈ Icc 0 t ∧
      ∀ i, (fun v ↦ τ (nodeIncl i v)) ∈ (𝐓.child i).timeDomain (τ nodeRoot) := by
  constructor
  · rintro ⟨h0, hle⟩
    refine ⟨h0 _, fun i ↦ ⟨fun v ↦ ⟨(h0 _).1, ?_⟩, fun v w hwv ↦ ?_⟩⟩
    · exact hle (nodeIncl i v) nodeRoot (List.nil_prefix)
    · exact hle (nodeIncl i v) (nodeIncl i w) ((List.prefix_cons_inj i).mpr hwv)
  · rintro ⟨h0, hi⟩
    have hv : ∀ v, τ v ∈ Icc 0 (τ nodeRoot) := by
      rintro ⟨v, hvmem⟩
      cases v with
      | nil => exact ⟨h0.1, le_rfl⟩
      | cons i q => exact (hi i).1 ⟨q, cons_mem_nodeSet_node.mp hvmem⟩
    refine ⟨fun v ↦ ⟨(hv v).1, (hv v).2.trans h0.2⟩, ?_⟩
    rintro ⟨v, hvmem⟩ ⟨w, hwmem⟩ hwv
    simp only at hwv
    cases w with
    | nil => exact (hv ⟨v, hvmem⟩).2
    | cons j q' =>
      cases v with
      | nil => exact absurd hwv (by simp)
      | cons i q =>
        obtain ⟨rfl, hq⟩ := List.cons_prefix_cons.mp hwv
        exact (hi j).2 ⟨q, cons_mem_nodeSet_node.mp hvmem⟩ ⟨q', cons_mem_nodeSet_node.mp hwmem⟩ hq

/-- **The time integral at the root** (proof of Proposition 2.7): for `t ≥ 0`,
`∫_{I_T(t)} ∏_𝔫 g_𝔫(t_𝔫) dt = ∫_0^t g_{r}(s) ∏_i (∫_{I_{Tᵢ}(s)} ∏_{𝔫 ∈ 𝒩(Tᵢ)} g_𝔫(t_𝔫) dt) ds`. -/
theorem timeIntegral_node {t : ℝ} (ht : 0 ≤ t) {g : List (Fin 5) → ℝ → ℂ}
    (hg : ∀ v, Continuous (g v)) (hb : ∀ v s, ‖g v s‖ ≤ 1) :
    𝐓.timeIntegral g t =
      ∫ s in (0 : ℝ)..t, g [] s * ∏ i : Fin 5, (𝐓.child i).timeIntegral (fun v ↦ g (i :: v)) s := by
  set F := (𝐓.timeDomain t).indicator fun τ ↦ ∏ v : ↥𝐓.nodeSet, g v.1 (τ v) with hF
  have hint := integrable_indicator_timeDomain 𝐓 t hg hb
  have hΦ := measurePreserving_timeEquiv (ι := ι) (η := η) (T₀ := T₀) (T₁ := T₁) (T₂ := T₂)
    (T₃ := T₃) (T₄ := T₄)
  -- pointwise form of the integrand after the change of variables
  have hpt : ∀ z : ℝ × ((Σ i : Fin 5, ↥(𝐓.child i).nodeSet) → ℝ), F (timeEquiv.symm z) =
      (Icc 0 t).indicator (g []) z.1 * ∏ i : Fin 5,
        ((𝐓.child i).timeDomain z.1).indicator
          (fun σ ↦ ∏ v : ↥(𝐓.child i).nodeSet, g (i :: v.1) (σ v)) (fun v ↦ z.2 ⟨i, v⟩) := by
    intro z
    rw [hF]
    by_cases hmem : timeEquiv.symm z ∈ 𝐓.timeDomain t
    · rw [indicator_of_mem hmem]
      rw [mem_timeDomain_node_iff] at hmem
      obtain ⟨h0, hi⟩ := hmem
      rw [timeEquiv_symm_root] at h0 hi
      rw [indicator_of_mem h0, prod_nodeSet_node]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [indicator_of_mem (show (fun v ↦ z.2 ⟨i, v⟩) ∈ _ from hi i)]
      rfl
    · rw [indicator_of_notMem hmem]
      rw [mem_timeDomain_node_iff, timeEquiv_symm_root, not_and_or] at hmem
      rcases hmem with h0 | hi
      · rw [indicator_of_notMem h0, zero_mul]
      · simp only [not_forall] at hi
        obtain ⟨i, hi⟩ := hi
        rw [Finset.prod_eq_zero (Finset.mem_univ i)
          (indicator_of_notMem (show (fun v ↦ z.2 ⟨i, v⟩) ∉ _ from hi) _), mul_zero]
  -- change of variables and Fubini
  have h1 : ∫ τ, F τ = ∫ z, F (timeEquiv.symm z) := by
    rw [← hΦ.symm.integral_comp' F]
  rw [timeIntegral, ← integral_indicator (measurableSet_timeDomain 𝐓 t), ← hF, h1]
  have hint' : Integrable (fun z ↦ F (timeEquiv.symm z)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hΦ.symm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _) |>.mpr hint
  rw [Measure.volume_eq_prod, integral_prod _ hint']
  simp_rw [hpt]
  simp only [integral_const_mul]
  have hinner : ∀ s : ℝ, ∫ σ : (Σ i : Fin 5, ↥(𝐓.child i).nodeSet) → ℝ, ∏ i : Fin 5,
      ((𝐓.child i).timeDomain s).indicator
        (fun σ ↦ ∏ v : ↥(𝐓.child i).nodeSet, g (i :: v.1) (σ v)) (fun v ↦ σ ⟨i, v⟩) =
      ∏ i : Fin 5, (𝐓.child i).timeIntegral (fun v ↦ g (i :: v)) s := by
    intro s
    rw [integral_pi_sigma_prod (κ := fun i ↦ ↥(𝐓.child i).nodeSet)
      (fun i ↦ ((𝐓.child i).timeDomain s).indicator
        (fun σ ↦ ∏ v : ↥(𝐓.child i).nodeSet, g (i :: v.1) (σ v)))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [integral_indicator (measurableSet_timeDomain _ s)]
    rfl
  simp_rw [hinner]
  have hind : ∀ s : ℝ, (Icc 0 t).indicator (g []) s *
      ∏ i : Fin 5, (𝐓.child i).timeIntegral (fun v ↦ g (i :: v)) s =
      (Icc 0 t).indicator (fun s ↦ g [] s *
        ∏ i : Fin 5, (𝐓.child i).timeIntegral (fun v ↦ g (i :: v)) s) s := by
    intro s
    by_cases hs : s ∈ Icc 0 t
    · rw [indicator_of_mem hs, indicator_of_mem hs]
    · rw [indicator_of_notMem hs, indicator_of_notMem hs, zero_mul]
  simp_rw [hind]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ht]

theorem timeIntegral_node_of_neg {s : ℝ} (hs : s < 0) (g : List (Fin 5) → ℝ → ℂ) :
    𝐓.timeIntegral g s = 0 := by
  have : 𝐓.timeDomain s = ∅ := by
    ext τ
    simp only [mem_empty_iff_false, iff_false]
    intro hτ
    have := hτ.1 nodeRoot
    exact absurd (this.1.trans this.2) (not_le.mpr hs)
  rw [timeIntegral, this, Measure.restrict_empty, integral_zero_measure]

end Node

@[simp]
theorem timeIntegral_leaf (ι : ℤˣ) (η : Fin 2) (g : List (Fin 5) → ℝ → ℂ) (s : ℝ) :
    (leaf ι η).timeIntegral g s = 1 := by
  have hdom : (leaf ι η).timeDomain s = univ := by
    ext τ
    simp only [timeDomain, mem_ofPred_eq, mem_univ, iff_true]
    exact ⟨fun v ↦ absurd v.2 (by simp [nodeSet]), fun v ↦ absurd v.2 (by simp [nodeSet])⟩
  have hE : IsEmpty ↥(leaf ι η).nodeSet := ⟨fun v ↦ absurd v.2 (by simp [nodeSet])⟩
  rw [timeIntegral, hdom, Measure.restrict_univ]
  simp only [Finset.univ_eq_empty, Finset.prod_empty]
  rw [integral_const, MeasureTheory.volume_pi, Measure.pi_of_empty]
  simp

/-- `s ↦ ∫_{I_T(s)} ∏ g_𝔫(t_𝔫) dt` is continuous. -/
theorem continuous_timeIntegral (T : LabelledTree) {g : List (Fin 5) → ℝ → ℂ}
    (hg : ∀ v, Continuous (g v)) (hb : ∀ v s, ‖g v s‖ ≤ 1) : Continuous (T.timeIntegral g) := by
  induction T generalizing g with
  | leaf ι η =>
    have : (leaf ι η).timeIntegral g = fun _ ↦ 1 := funext (timeIntegral_leaf ι η g)
    rw [this]
    exact continuous_const
  | node ι η T₀ T₁ T₂ T₃ T₄ h₀ h₁ h₂ h₃ h₄ =>
    have hc : ∀ i : Fin 5, Continuous (((node ι η T₀ T₁ T₂ T₃ T₄).child i).timeIntegral
        (fun v ↦ g (i :: v))) := by
      intro i
      match i with
      | 0 => exact h₀ (fun v ↦ hg _) (fun v ↦ hb _)
      | 1 => exact h₁ (fun v ↦ hg _) (fun v ↦ hb _)
      | 2 => exact h₂ (fun v ↦ hg _) (fun v ↦ hb _)
      | 3 => exact h₃ (fun v ↦ hg _) (fun v ↦ hb _)
      | 4 => exact h₄ (fun v ↦ hg _) (fun v ↦ hb _)
    set h : ℝ → ℂ := fun s ↦ g [] s * ∏ i : Fin 5,
      ((node ι η T₀ T₁ T₂ T₃ T₄).child i).timeIntegral (fun v ↦ g (i :: v)) s with hh
    have hhc : Continuous h := (hg []).mul (continuous_finsetProd _ fun i _ ↦ hc i)
    have heq : (node ι η T₀ T₁ T₂ T₃ T₄).timeIntegral g =
        fun s ↦ ∫ s' in (0 : ℝ)..max s 0, h s' := by
      funext s
      rcases le_or_gt 0 s with hs | hs
      · rw [max_eq_left hs, timeIntegral_node hs hg hb]
      · rw [max_eq_right hs.le, intervalIntegral.integral_same, timeIntegral_node_of_neg hs]
    rw [heq]
    exact (continuous_iff_continuousAt.mpr fun s ↦
      (hhc.integral_hasStrictDerivAt 0 s).hasDerivAt.continuousAt).comp
        (continuous_id.max continuous_const)

theorem norm_timeIntegral_le (T : LabelledTree) {g : List (Fin 5) → ℝ → ℂ}
    (hb : ∀ v s, ‖g v s‖ ≤ 1) (s : ℝ) : ‖T.timeIntegral g s‖ ≤ volume.real (T.timeDomain s) := by
  rw [timeIntegral, ← one_mul (volume.real (T.timeDomain s))]
  refine norm_setIntegral_le_of_norm_le_const (volume_timeDomain_lt_top T s) fun τ _ ↦ ?_
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun v _ ↦ hb _ _

theorem timeDomain_mono (T : LabelledTree) {s t : ℝ} (hst : s ≤ t) :
    T.timeDomain s ⊆ T.timeDomain t :=
  fun _ hτ ↦ ⟨fun v ↦ ⟨(hτ.1 v).1, (hτ.1 v).2.trans hst⟩, hτ.2⟩

theorem volume_real_timeDomain_mono (T : LabelledTree) {s t : ℝ} (hst : s ≤ t) :
    volume.real (T.timeDomain s) ≤ volume.real (T.timeDomain t) :=
  measureReal_mono (timeDomain_mono T hst) (volume_timeDomain_lt_top T t).ne

end LabelledTree

end WaveTurbulence
