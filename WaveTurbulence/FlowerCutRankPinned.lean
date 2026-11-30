/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.ContourRepresentation
public import WaveTurbulence.FlowerCouples
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Pinned simplex decompositions and the pinned resolvent formula

The time integrals of the library's proof of Proposition 3.24 (flower-kernel estimate). For a
tree with a pinned node `ñ` (the parent `P(𝔣)` of the flower), the pinned time region
`I_T(t, t_𝔣)` of Section 3.4 is, up to a null set, the disjoint union over the compatible total
orders `ρ` of the products of a lower simplex on `[0, t_𝔣]` (the integrated nodes before `ñ`) and
an upper simplex on `[t_𝔣, t]` (those after `ñ`): the pinned analogue of eq. (3.6). The resolvent
identity (Lemma 3.3) on each of the two blocks gives the pinned analogue of Corollary 3.4; an
empty block contributes the factor `1`. The paper's proof of Proposition 3.24 splits the time
integral of a flower couple in the same way, into the times smaller and larger than `t_𝔣`. For the
time derivatives of the flower kernels the root is pinned at `t` as well: the blocks are `𝒩^{<_ρ}`
and `𝒩^{>_ρ} ∖ {r_T}`, and the tails `ω^{pin}` lose the root term.

## Generic level (`PinnedSimplex`)

A finite type `ι` with a relation `r` (`r v w` means `t_v ≤ t_w`), a pinned node `ñ` with time
`s = t_ñ`, and a predicate `P` of integrated nodes. `PinHyp r ñ P`: `ñ` is not integrated, and
every other non-integrated node is a maximum of `r` (for `I_T(t,t_ñ)` there is none; for
`I'_T(t,t_𝔣)` it is the root `r_T`, pinned at `t`). Compatible total orders `ρ ∈ 𝕄` are the
enumerations `e ∈ linExt r` (0-based).
* `region r ñ P t s`: the pinned region; it is `LabelledTree.pinnedTimeDomain` resp.
  `LabelledTree.rootPinnedTimeDomain` by `rfl`.
* `piece ñ P e t s`: the `ρ`-piece, lower block increasing in `(0,s)`, upper block in `(s,t)`.
* `lowerBlock`, `upperBlock` (`𝒩^{<_ρ}`, `𝒩^{>_ρ}`), `segPhase` (`ω^ρ_𝔫`), `flowerPhase`
  (`ω^ρ_𝔣`), `blockFactor` (one resolvent factor; `1` for an empty block), `orderedTerm`
  (the `ρ`-summand with `ν^≶_ρ = n^≶_ρ/δ`).
* `region_ae_eq`: the region is a.e. the disjoint union of the pieces (`disjoint_piece`,
  `measurableSet_piece`); `integral_region_eq_sum`.
* `integral_piece_eq_mul`: each piece integral is (lower simplex) × (upper simplex);
  `integral_piece_resolvent`: it equals `e^{iω^ρ_𝔣 s} F^>(t - s) F^<(s)`.
* `orderedTerm_eq_integral_piece`: the ordered summand (dampings `n^≶_ρ/δ`) is the integral over
  the `ρ`-piece; `orderedTerm_mul`: phases `ε^{-1}ι_𝔫Ω_𝔫` give tails `ε^{-1}ω^ρ_𝔫`;
  `card_lowerBlock_add_card_upperBlock`.

## Tree and couple level

* `LabelledTree.pinnedTimeDomain_eq_region`, `LabelledTree.rootPinnedTimeDomain_eq_region`,
  `LabelledTree.pinHyp_pinned`, `LabelledTree.pinHyp_rootPinned`: `I_T(t, t_ñ)` and `I'_T(t, t_𝔣)`
  are generic pinned regions.
* `FlowerCouple.integral_pinnedTimeDomain_eq_mul`,
  `FlowerCouple.integral_rootPinnedTimeDomain_eq_mul`: Fubini on
  `I_C(t, t_𝔣) = I_{T₀}(t, t_𝔣) × I_{T₁}(t, t_𝔣)` and on `I'_C(t, t_𝔣)` for product integrands.

All statements hold for `0 ≤ t_𝔣 ≤ t` and `δ > 0`. The half-closed simplices
`{0 ≤ t_{ρ(1)} < ⋯ ≤ t}` of eq. (3.6) and the open ones used here agree up to null sets.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Complex
open scoped Real

namespace WaveTurbulence

namespace PinnedSimplex

variable {ι : Type*} [Fintype ι]

/-! ### Blocks of a total order -/

section Blocks

variable (ñ : ι) (P : ι → Prop) [DecidablePred P] (e : Fin (Fintype.card ι) ≃ ι)

/-- The lower block `𝒩^{<_ρ} = {ρ(1), …, ρ(h_ρ - 1)}`: the integrated nodes before `ñ` in the
order `e`. -/
def lowerBlock : Finset ι := Finset.univ.filter fun v ↦ P v ∧ e.symm v < e.symm ñ

/-- The upper block `𝒩^{>_ρ} = {ρ(h_ρ + 1), …, ρ(n)}`: the integrated nodes after `ñ` in the
order `e`. -/
def upperBlock : Finset ι := Finset.univ.filter fun v ↦ P v ∧ e.symm ñ < e.symm v

/-- The tail `∑_{μ ∈ B, v ≤_ρ μ} a_μ` of `a` inside a block `B`. -/
def tailIn (B : Finset ι) (a : ι → ℝ) (v : ι) : ℝ :=
  ∑ μ ∈ B, if e.symm v ≤ e.symm μ then a μ else 0

/-- The segmented phases `ω^ρ_𝔫`: tails inside the lower block for `𝔫 ∈ 𝒩^{<_ρ}`, inside the
upper block for `𝔫 ∈ 𝒩^{>_ρ}`. -/
def segPhase (a : ι → ℝ) (v : ι) : ℝ :=
  if e.symm v < e.symm ñ then tailIn e (lowerBlock ñ P e) a v else tailIn e (upperBlock ñ P e) a v

/-- The shift phase `ω^ρ_𝔣 = ∑_{𝔫 ∈ 𝒩^{>_ρ}} ι_𝔫 Ω_𝔫`. -/
def flowerPhase (a : ι → ℝ) : ℝ := ∑ μ ∈ upperBlock ñ P e, a μ

end Blocks

/-- The factor contributed by one time block `B` with damping `ν`, length `t` and tails `ω`:
`(e^{νt}/2π) ∫_ℝ e^{-iξt}/(ν - iξ) ∏_{𝔫 ∈ B} 1/(ν - i(ξ + ω_𝔫)) dξ`, and `1` for an empty block
(the convention for empty blocks of the proof of Proposition 3.24). -/
def blockFactor (ν t : ℝ) (B : Finset ι) (ω : ι → ℝ) : ℂ :=
  if B.Nonempty then
    ((Real.exp (ν * t) / (2 * π) : ℝ) : ℂ) *
      ∫ ξ : ℝ, Complex.exp (-I * ξ * t) / ((ν : ℂ) - I * ξ) *
        ∏ v ∈ B, 1 / ((ν : ℂ) - I * (ξ + ω v))
  else 1

/-! ### Increasing enumeration of a block -/

/-- The increasing enumeration of a finset `B` along the order `e`. -/
def blockEnum (e : Fin (Fintype.card ι) ≃ ι) (B : Finset ι) : Fin B.card → ι :=
  fun i ↦ e ((B.map e.symm.toEmbedding).orderEmbOfFin (Finset.card_map _) i)

theorem strictMono_blockEnum (e : Fin (Fintype.card ι) ≃ ι) (B : Finset ι) :
    StrictMono (e.symm ∘ blockEnum e B) := by
  intro i j hij
  simp only [Function.comp_apply, blockEnum, Equiv.symm_apply_apply]
  exact ((B.map e.symm.toEmbedding).orderEmbOfFin (Finset.card_map _)).strictMono hij

theorem mem_iff_blockEnum (e : Fin (Fintype.card ι) ≃ ι) (B : Finset ι) (v : ι) :
    v ∈ B ↔ ∃ i, blockEnum e B i = v := by
  have hr := Finset.range_orderEmbOfFin (B.map e.symm.toEmbedding) (Finset.card_map _)
  constructor
  · intro hv
    have : e.symm v ∈ Set.range ((B.map e.symm.toEmbedding).orderEmbOfFin (Finset.card_map _)) := by
      rw [hr]
      simpa using hv
    obtain ⟨i, hi⟩ := this
    exact ⟨i, by simp [blockEnum, hi]⟩
  · rintro ⟨i, rfl⟩
    have := Finset.orderEmbOfFin_mem (B.map e.symm.toEmbedding) (Finset.card_map _) i
    simp only [Finset.mem_map_equiv, Equiv.symm_symm] at this
    exact this

omit [Fintype ι] in
/-- A finset enumerated by an injective `g` is the image of `g`. -/
theorem pinAux_eq_map {k : ℕ} (g : Fin k → ι) (hg : Function.Injective g) (B : Finset ι)
    (hB : ∀ v, v ∈ B ↔ ∃ i, g i = v) : B = Finset.univ.map ⟨g, hg⟩ := by
  ext v
  simp [hB]

/-- **One time block.** For an increasing enumeration `g` of `B` along `e`, `ν > 0` (if `B ≠ ∅`)
and `t ≥ 0`, the integral of `∏ e^{i a_{g(i)} y_i}` over the simplex
`{0 < y₀ < ⋯ < y_{k-1} < t}` is the block factor with the tails inside `B`
(Lemma 3.3; `1` for an empty block). -/
theorem integral_stdSorted_eq_blockFactor {k : ℕ} (e : Fin (Fintype.card ι) ≃ ι)
    (g : Fin k → ι) (hg : StrictMono (e.symm ∘ g)) (B : Finset ι)
    (hB : ∀ v, v ∈ B ↔ ∃ i, g i = v) (a : ι → ℝ) {ν t : ℝ} (hν : B.Nonempty → 0 < ν)
    (ht : 0 ≤ t) {ω : ι → ℝ} (hω : ∀ v ∈ B, ω v = tailIn e B a v) :
    ∫ y in stdSorted k t, ∏ i, Complex.exp (I * a (g i) * y i) = blockFactor ν t B ω := by
  have hinj : Function.Injective g := fun i j hij ↦ hg.injective (by simp [hij])
  have hBg := pinAux_eq_map g hinj B hB
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hB0 : ¬ B.Nonempty := by
      rintro ⟨v, hv⟩
      obtain ⟨i, _⟩ := (hB v).1 hv
      exact i.elim0
    have huniv : stdSorted 0 t = univ := by
      ext y
      simp only [stdSorted, mem_ofPred_eq, mem_univ, iff_true]
      exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    simp only [blockFactor, hB0, ↓reduceIte]
    rw [huniv, Measure.restrict_univ]
    simp [measureReal_def, volume_pi]
  · have hne : B.Nonempty := ⟨g ⟨0, hk⟩, (hB _).2 ⟨_, rfl⟩⟩
    rw [integral_stdSorted_eq_closed, resolvent_identity hk (fun i ↦ a (g i)) (hν hne) ht]
    simp only [blockFactor, hne, ↓reduceIte]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    simp only
    congr 1
    rw [hBg, Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Function.Embedding.coeFn_mk]
    rw [hω _ (hBg ▸ Finset.mem_map_of_mem _ (Finset.mem_univ i)), tailIn, hBg, Finset.sum_map]
    have hle : ∀ j, (e.symm (g i) ≤ e.symm (g j)) ↔ i ≤ j := fun j ↦ hg.le_iff_le
    simp only [Function.Embedding.coeFn_mk, hle]

/-- **Translation of the upper simplex** `s_𝔫 = t_𝔫 - t_𝔣`: the integral over
`{s < z₀ < ⋯ < z_{k-1} < t}` is `e^{i s ∑_j α_j}` times the integral over the standard simplex of
length `t - s`. -/
theorem integral_shiftSorted (k : ℕ) (α : Fin k → ℝ) (s t : ℝ) :
    ∫ z in {z : Fin k → ℝ | (∀ j, z j ∈ Ioo s t) ∧ StrictMono z},
        ∏ j, Complex.exp (I * α j * z j) =
      Complex.exp (I * (∑ j, α j : ℝ) * s) *
        ∫ y in stdSorted k (t - s), ∏ j, Complex.exp (I * α j * y j) := by
  set c : Fin k → ℝ := fun _ ↦ s
  have hmp : MeasurePreserving (fun y : Fin k → ℝ ↦ y + c) volume volume :=
    measurePreserving_add_right volume c
  have hemb : MeasurableEmbedding (fun y : Fin k → ℝ ↦ y + c) :=
    (MeasurableEquiv.addRight c).measurableEmbedding
  have hpre : (fun y : Fin k → ℝ ↦ y + c) ⁻¹'
      {z : Fin k → ℝ | (∀ j, z j ∈ Ioo s t) ∧ StrictMono z} = stdSorted k (t - s) := by
    ext y
    simp only [mem_preimage, mem_ofPred_eq, stdSorted, Pi.add_apply, mem_Ioo, c]
    refine and_congr (forall_congr' fun j ↦ ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩) ?_
    constructor
    · intro h i j hij
      have := h hij
      simp only [Pi.add_apply] at this
      linarith
    · intro h i j hij
      simp only [Pi.add_apply]
      linarith [h hij]
  rw [← hmp.setIntegral_preimage_emb hemb, hpre, ← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_stdSorted k (t - s)) fun y _ ↦ ?_
  simp only [Pi.add_apply, c]
  rw [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, Complex.exp_sum,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-! ### The pinned region and its ordered pieces -/

section Region

variable (r : ι → ι → Prop) (ñ : ι) (P : ι → Prop) [DecidablePred P]

/-- The pinned region: the integrated nodes are those with `P` (for `I_T(t,t_ñ)` of Section 3.4,
all `𝔫 ≠ ñ`; for `I'_T(t,t_𝔣)`, all `𝔫 ∉ {r_T, ñ}`). Times lie in `[0,t]`, are
compatible with `r` (`r v w` means `t_v ≤ t_w`), ancestors of `ñ` have times `≥ s = t_ñ` and
descendants of `ñ` have times `≤ s`. -/
def region (t s : ℝ) : Set ({v // P v} → ℝ) :=
  {τ | (∀ v, τ v ∈ Icc 0 t) ∧ (∀ v w : {v // P v}, r v w → τ v ≤ τ w) ∧
    (∀ v : {v // P v}, r ñ v → s ≤ τ v) ∧ (∀ v : {v // P v}, r v ñ → τ v ≤ s)}

/-- The `ρ`-piece of the pinned region, for the total order with enumeration `e`: the nodes of
`𝒩^{<_ρ}` increase in `(0, s)`, those of `𝒩^{>_ρ}` increase in `(s, t)` (the "ρ-simplex" split
into the lower simplex on `[0,t_𝔣]` and the upper simplex on `[t_𝔣,t]`). -/
def piece (e : Fin (Fintype.card ι) ≃ ι) (t s : ℝ) : Set ({v // P v} → ℝ) :=
  {τ | (∀ v : {v // P v}, e.symm v < e.symm ñ → τ v ∈ Ioo 0 s) ∧
    (∀ v : {v // P v}, e.symm ñ < e.symm v → τ v ∈ Ioo s t) ∧
    ∀ v w : {v // P v}, e.symm v < e.symm w → τ v < τ w}

omit [DecidablePred P] in
theorem measurableSet_piece (e : Fin (Fintype.card ι) ≃ ι) (t s : ℝ) :
    MeasurableSet (piece ñ P e t s) := by
  have h : piece ñ P e t s =
      (⋂ v : {v // P v}, ⋂ (_ : e.symm v < e.symm ñ), (fun τ : {v // P v} → ℝ ↦ τ v) ⁻¹' Ioo 0 s) ∩
        ((⋂ v : {v // P v}, ⋂ (_ : e.symm ñ < e.symm v),
          (fun τ : {v // P v} → ℝ ↦ τ v) ⁻¹' Ioo s t) ∩
        ⋂ v : {v // P v}, ⋂ w : {v // P v}, ⋂ (_ : e.symm v < e.symm w),
          {τ : {v // P v} → ℝ | τ v < τ w}) := by
    ext τ
    simp [piece]
  rw [h]
  refine (MeasurableSet.iInter fun v ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_Ioo.preimage (measurable_pi_apply v)).inter
      ((MeasurableSet.iInter fun v ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_Ioo.preimage (measurable_pi_apply v)).inter
      (MeasurableSet.iInter fun v ↦ MeasurableSet.iInter fun w ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_lt (measurable_pi_apply v) (measurable_pi_apply w)))

variable [DecidableEq ι]

/-- The extension `τ̂` of the integrated times: `s` at `ñ`, `t + 1` at the other non-integrated
nodes (the pinned top `r_T` in the doubly pinned case). -/
def pinAux_ext (s t : ℝ) (τ : {v // P v} → ℝ) : ι → ℝ :=
  fun v ↦ if h : P v then τ ⟨v, h⟩ else if v = ñ then s else t + 1

variable {ñ P}

omit [Fintype ι] in
theorem pinAux_ext_of_P {s t : ℝ} {τ : {v // P v} → ℝ} {v : ι} (hv : P v) :
    pinAux_ext ñ P s t τ v = τ ⟨v, hv⟩ := by
  simp [pinAux_ext, hv]

omit [Fintype ι] in
theorem pinAux_ext_pin {s t : ℝ} {τ : {v // P v} → ℝ} (hñ : ¬ P ñ) :
    pinAux_ext ñ P s t τ ñ = s := by
  simp [pinAux_ext, hñ]

omit [Fintype ι] in
theorem pinAux_ext_top {s t : ℝ} {τ : {v // P v} → ℝ} {v : ι} (hv : ¬ P v) (hv' : v ≠ ñ) :
    pinAux_ext ñ P s t τ v = t + 1 := by
  simp [pinAux_ext, hv, hv']

omit [Fintype ι] [DecidableEq ι] [DecidablePred P] in
theorem pinAux_cases (v : ι) : P v ∨ v = ñ ∨ (¬ P v ∧ v ≠ ñ) := by tauto

omit [Fintype ι] [DecidableEq ι] [DecidablePred P] in
theorem pinAux_ne_of_P (hñ : ¬ P ñ) (v : {v // P v}) : (v : ι) ≠ ñ :=
  fun h ↦ hñ (h ▸ v.2)

omit [DecidableEq ι] in
theorem pinAux_exists_strictMono {x : ι → ℝ} (hx : Function.Injective x) :
    ∃ e : Fin (Fintype.card ι) ≃ ι, StrictMono (x ∘ e) := by
  set q := Fintype.equivFin ι
  set σ := Tuple.sort (x ∘ q.symm)
  refine ⟨(σ : Fin (Fintype.card ι) ≃ Fin (Fintype.card ι)).trans q.symm, ?_⟩
  have hmono : Monotone (x ∘ ((σ : Fin (Fintype.card ι) ≃ Fin (Fintype.card ι)).trans q.symm)) :=
    Tuple.monotone_sort (x ∘ q.symm)
  exact hmono.strictMono_of_injective (hx.comp (Equiv.injective _))

omit [DecidableEq ι] in
theorem pinAux_null (κ : Type*) [Fintype κ] (s t : ℝ) :
    volume ({τ : κ → ℝ | ¬ Function.Injective τ} ∪ {τ | ∃ v, τ v = s} ∪
      {τ | ∃ v, τ v = 0 ∨ τ v = t}) = 0 := by
  refine measure_union_null (measure_union_null (ae_iff.mp ae_injective) ?_)
    (volume_boundary_null t)
  have : {τ : κ → ℝ | ∃ v, τ v = s} = ⋃ v, {τ : κ → ℝ | τ v = s} := by
    ext τ
    simp
  rw [this, measure_iUnion_null_iff]
  intro v
  rw [volume_pi]
  exact Measure.pi_hyperplane _ v _

/-- The hypotheses on the non-integrated nodes: `ñ` is not integrated, and every other
non-integrated node is a maximum of `r` (the pinned root `r_T`). -/
def PinHyp (r : ι → ι → Prop) (ñ : ι) (P : ι → Prop) : Prop :=
  ¬ P ñ ∧ ∀ x, ¬ P x → x ≠ ñ → (∀ v, r v x) ∧ ∀ w, r x w → w = x

variable {r}

omit [Fintype ι] in
theorem pinAux_ext_le_of_mem_region (hP : PinHyp r ñ P) {s t : ℝ} (hst : s ≤ t)
    {τ : {v // P v} → ℝ} (hτ : τ ∈ region r ñ P t s) {a b : ι} (hab : r a b) :
    pinAux_ext ñ P s t τ a ≤ pinAux_ext ñ P s t τ b := by
  obtain ⟨hñ, htop⟩ := hP
  obtain ⟨hI, h1, h2, h3⟩ := hτ
  rcases pinAux_cases (ñ := ñ) (P := P) a with ha | rfl | ⟨ha, ha'⟩
  · rcases pinAux_cases (ñ := ñ) (P := P) b with hb | rfl | ⟨hb, hb'⟩
    · rw [pinAux_ext_of_P ha, pinAux_ext_of_P hb]
      exact h1 ⟨a, ha⟩ ⟨b, hb⟩ hab
    · rw [pinAux_ext_of_P ha, pinAux_ext_pin hñ]
      exact h3 ⟨a, ha⟩ hab
    · rw [pinAux_ext_of_P ha, pinAux_ext_top hb hb']
      linarith [(hI ⟨a, ha⟩).2]
  · rcases pinAux_cases (ñ := a) (P := P) b with hb | rfl | ⟨hb, hb'⟩
    · rw [pinAux_ext_of_P hb, pinAux_ext_pin hñ]
      exact h2 ⟨b, hb⟩ hab
    · exact le_rfl
    · rw [pinAux_ext_pin hñ, pinAux_ext_top hb hb']
      linarith
  · rw [(htop a ha ha').2 b hab]

omit [Fintype ι] in
theorem pinAux_ext_injective (hP : PinHyp r ñ P) {s t : ℝ} (hst : s ≤ t)
    {τ : {v // P v} → ℝ} (hinj : Function.Injective τ) (hns : ∀ v, τ v ≠ s)
    (hle : ∀ v, τ v ≤ t) : Function.Injective (pinAux_ext ñ P s t τ) := by
  obtain ⟨hñ, htop⟩ := hP
  intro a b hab
  rcases pinAux_cases (ñ := ñ) (P := P) a with ha | ha | ⟨ha, ha'⟩ <;>
    rcases pinAux_cases (ñ := ñ) (P := P) b with hb | hb | ⟨hb, hb'⟩
  · rw [pinAux_ext_of_P ha, pinAux_ext_of_P hb] at hab
    exact congrArg Subtype.val (hinj hab)
  · rw [hb, pinAux_ext_of_P ha, pinAux_ext_pin hñ] at hab
    exact absurd hab (hns _)
  · rw [pinAux_ext_of_P ha, pinAux_ext_top hb hb'] at hab
    linarith [hle ⟨a, ha⟩]
  · rw [ha, pinAux_ext_of_P hb, pinAux_ext_pin hñ] at hab
    exact absurd hab.symm (hns _)
  · rw [ha, hb]
  · rw [ha, pinAux_ext_pin hñ, pinAux_ext_top hb hb'] at hab
    linarith
  · rw [pinAux_ext_of_P hb, pinAux_ext_top ha ha'] at hab
    linarith [hle ⟨b, hb⟩]
  · rw [hb, pinAux_ext_pin hñ, pinAux_ext_top ha ha'] at hab
    linarith
  · exact ((htop a ha ha').2 b ((htop b hb hb').1 a)).symm

omit [DecidablePred P] in
theorem piece_subset_region (hP : PinHyp r ñ P) [DecidableRel r]
    {e : Fin (Fintype.card ι) ≃ ι} (he : e ∈ linExt r) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    piece ñ P e t s ⊆ region r ñ P t s := by
  rintro τ ⟨h1, h2, h3⟩
  have hlin := (Finset.mem_filter.mp he).2
  have hne : ∀ v : {v // P v}, e.symm v ≠ e.symm ñ := fun v h ↦
    pinAux_ne_of_P hP.1 v (e.symm.injective h)
  refine ⟨fun v ↦ ?_, fun v w hvw ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · rcases (hne v).lt_or_gt with h | h
    · exact ⟨(h1 v h).1.le, (h1 v h).2.le.trans hst⟩
    · exact ⟨hs.trans (h2 v h).1.le, (h2 v h).2.le⟩
  · rcases (hlin _ _ hvw).lt_or_eq with h | h
    · exact (h3 v w h).le
    · rw [Subtype.ext (e.symm.injective h)]
  · exact (h2 v ((hlin _ _ hv).lt_of_ne (hne v).symm)).1.le
  · exact (h1 v ((hlin _ _ hv).lt_of_ne (hne v))).2.le

theorem pinAux_strictMono_of_mem_piece (hP : PinHyp r ñ P) [DecidableRel r]
    {e : Fin (Fintype.card ι) ≃ ι} (he : e ∈ linExt r) {s t : ℝ} (hst : s ≤ t)
    {τ : {v // P v} → ℝ} (hτ : τ ∈ piece ñ P e t s) :
    StrictMono (pinAux_ext ñ P s t τ ∘ e) := by
  obtain ⟨h1, h2, h3⟩ := hτ
  have hlin := (Finset.mem_filter.mp he).2
  obtain ⟨hñ, htop⟩ := hP
  have hne : ∀ v : {v // P v}, e.symm v ≠ e.symm ñ := fun v h ↦
    pinAux_ne_of_P hñ v (e.symm.injective h)
  have hlt_t : ∀ v : {v // P v}, τ v < t := fun v ↦ by
    rcases (hne v).lt_or_gt with h | h
    · exact (h1 v h).2.trans_le hst
    · exact (h2 v h).2
  intro i j hij
  simp only [Function.comp_apply]
  set a := e i with ha_def
  set b := e j with hb_def
  have hab : e.symm a < e.symm b := by simpa [ha_def, hb_def] using hij
  rcases pinAux_cases (ñ := ñ) (P := P) a with ha | ha | ⟨ha, ha'⟩
  · rcases pinAux_cases (ñ := ñ) (P := P) b with hb | hb | ⟨hb, hb'⟩
    · rw [pinAux_ext_of_P ha, pinAux_ext_of_P hb]
      exact h3 ⟨a, ha⟩ ⟨b, hb⟩ hab
    · rw [hb] at hab ⊢
      rw [pinAux_ext_of_P ha, pinAux_ext_pin hñ]
      exact (h1 ⟨a, ha⟩ hab).2
    · rw [pinAux_ext_of_P ha, pinAux_ext_top hb hb']
      linarith [hlt_t ⟨a, ha⟩]
  · rw [ha] at hab ⊢
    rcases pinAux_cases (ñ := ñ) (P := P) b with hb | hb | ⟨hb, hb'⟩
    · rw [pinAux_ext_of_P hb, pinAux_ext_pin hñ]
      exact (h2 ⟨b, hb⟩ hab).1
    · rw [hb] at hab
      exact absurd hab (lt_irrefl _)
    · rw [pinAux_ext_pin hñ, pinAux_ext_top hb hb']
      linarith
  · exact absurd (hlin _ _ ((htop a ha ha').1 b)) (not_le.mpr hab)

set_option linter.unusedDecidableInType false in
theorem disjoint_piece (hP : PinHyp r ñ P) [DecidableRel r]
    {e e' : Fin (Fintype.card ι) ≃ ι} (he : e ∈ linExt r) (he' : e' ∈ linExt r) (hne : e ≠ e')
    {s t : ℝ} (hst : s ≤ t) :
    Disjoint (piece ñ P e t s) (piece ñ P e' t s) :=
  Set.disjoint_left.mpr fun _ hτ hτ' ↦ hne (eq_of_strictMono_comp
    (pinAux_strictMono_of_mem_piece hP he hst hτ) (pinAux_strictMono_of_mem_piece hP he' hst hτ'))

/-- **The pinned simplex decomposition** (the pinned analogue of eq. (3.6)): up to a null set,
the pinned region is the disjoint union, over the compatible total orders `ρ ∈ 𝕄`, of the
`ρ`-pieces. -/
theorem region_ae_eq (hP : PinHyp r ñ P) [DecidableRel r] {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) :
    region r ñ P t s =ᵐ[volume] ⋃ e ∈ linExt r, piece ñ P e t s := by
  refine ae_eq_set.mpr ⟨?_, ?_⟩
  · refine measure_mono_null (fun τ hτ ↦ ?_) (pinAux_null {v // P v} s t)
    obtain ⟨hreg, hnot⟩ := hτ
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_not] at hc
    obtain ⟨⟨hinj, hns⟩, hb⟩ := hc
    have hle : ∀ v, τ v ≤ t := fun v ↦ (hreg.1 v).2
    have hxinj := pinAux_ext_injective hP hst hinj hns hle
    obtain ⟨e, he⟩ := pinAux_exists_strictMono hxinj
    set x := pinAux_ext ñ P s t τ with hx
    have hlt : ∀ a b : ι, e.symm a < e.symm b → x a < x b := fun a b h ↦ by
      simpa using he h
    have hlt' : ∀ a b : ι, x a < x b → e.symm a < e.symm b := fun a b h ↦ by
      have : (x ∘ e) (e.symm a) < (x ∘ e) (e.symm b) := by simpa using h
      exact he.lt_iff_lt.mp this
    have hlin : e ∈ linExt r := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b hab ↦ ?_⟩
      rcases eq_or_ne a b with rfl | hne
      · exact le_rfl
      · exact (hlt' a b (lt_of_le_of_ne (pinAux_ext_le_of_mem_region hP hst hreg hab)
          (fun h ↦ hne (hxinj h)))).le
    refine hnot (mem_iUnion₂.mpr ⟨e, hlin, fun v hv ↦ ⟨?_, ?_⟩, fun v hv ↦ ⟨?_, ?_⟩,
      fun v w hvw ↦ ?_⟩)
    · exact lt_of_le_of_ne (hreg.1 v).1 (Ne.symm (hb v).1)
    · have := hlt _ _ hv
      rwa [hx, pinAux_ext_of_P v.2, pinAux_ext_pin hP.1] at this
    · have := hlt _ _ hv
      rwa [hx, pinAux_ext_of_P v.2, pinAux_ext_pin hP.1] at this
    · exact lt_of_le_of_ne (hreg.1 v).2 (hb v).2
    · have := hlt _ _ hvw
      rwa [hx, pinAux_ext_of_P v.2, pinAux_ext_of_P w.2] at this
  · rw [sdiff_eq_empty.mpr]
    · exact measure_empty
    · intro τ hτ
      obtain ⟨e, he, hτe⟩ := mem_iUnion₂.mp hτ
      exact piece_subset_region hP he hs hst hτe

/-- **Integral over the pinned region as a sum over the compatible orders.** -/
theorem integral_region_eq_sum (hP : PinHyp r ñ P) [DecidableRel r] {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (f : ({v // P v} → ℝ) → ℂ) (hf : IntegrableOn f (region r ñ P t s)) :
    ∫ τ in region r ñ P t s, f τ = ∑ e ∈ linExt r, ∫ τ in piece ñ P e t s, f τ := by
  rw [setIntegral_congr_set (region_ae_eq hP hs hst),
    integral_biUnion_finset _ (fun e _ ↦ measurableSet_piece ñ P e t s)
      (fun e he e' he' hne ↦ disjoint_piece hP he he' hne hst)
      (fun e he ↦ hf.mono_set (piece_subset_region hP he hs hst))]

omit [DecidableEq ι] in
theorem integrableOn_region_phase (a : ι → ℝ) (t s : ℝ) :
    IntegrableOn (fun τ : {v // P v} → ℝ ↦ ∏ v : {v // P v}, Complex.exp (I * a v * τ v))
      (region r ñ P t s) := by
  have hsub : region r ñ P t s ⊆ Set.pi univ fun _ : {v // P v} ↦ Icc 0 t :=
    fun τ hτ v _ ↦ hτ.1 v
  have hfin : volume (region r ñ P t s) < ⊤ := by
    refine (measure_mono hsub).trans_lt ?_
    rw [volume_pi_pi]
    exact ENNReal.prod_lt_top fun _ _ ↦ measure_Icc_lt_top
  refine Measure.integrableOn_of_bounded (M := 1) hfin.ne
    (by fun_prop : Continuous fun τ : {v // P v} → ℝ ↦
      ∏ v : {v // P v}, Complex.exp (I * a v * τ v)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun τ ↦ ?_)
  rw [norm_prod]
  exact (Finset.prod_eq_one fun v _ ↦ norm_exp_I_mul _ _).le

end Region

/-! ### Each piece is a product of a lower and an upper simplex -/

section Product

variable {ñ : ι} {P : ι → Prop} [DecidablePred P]

theorem pinAux_mem_lower (e : Fin (Fintype.card ι) ≃ ι) (i : Fin (lowerBlock ñ P e).card) :
    P (blockEnum e (lowerBlock ñ P e) i) ∧
      e.symm (blockEnum e (lowerBlock ñ P e) i) < e.symm ñ := by
  have := (mem_iff_blockEnum e (lowerBlock ñ P e) _).2 ⟨i, rfl⟩
  simpa [lowerBlock] using this

theorem pinAux_mem_upper (e : Fin (Fintype.card ι) ≃ ι) (j : Fin (upperBlock ñ P e).card) :
    P (blockEnum e (upperBlock ñ P e) j) ∧
      e.symm ñ < e.symm (blockEnum e (upperBlock ñ P e) j) := by
  have := (mem_iff_blockEnum e (upperBlock ñ P e) _).2 ⟨j, rfl⟩
  simpa [upperBlock] using this

/-- The integrated nodes as `𝒩^{<_ρ} ⊔ 𝒩^{>_ρ}`, each block enumerated increasingly. -/
def pinAux_blockMap (e : Fin (Fintype.card ι) ≃ ι) :
    Fin (lowerBlock ñ P e).card ⊕ Fin (upperBlock ñ P e).card → {v // P v} :=
  Sum.elim (fun i ↦ ⟨blockEnum e _ i, (pinAux_mem_lower e i).1⟩)
    (fun j ↦ ⟨blockEnum e _ j, (pinAux_mem_upper e j).1⟩)

theorem pinAux_blockMap_bijective (hñ : ¬ P ñ) (e : Fin (Fintype.card ι) ≃ ι) :
    Function.Bijective (pinAux_blockMap (ñ := ñ) (P := P) e) := by
  constructor
  · rintro (i | j) (i' | j') h <;>
      simp only [pinAux_blockMap, Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at h
    · exact congrArg Sum.inl ((strictMono_blockEnum e _).injective (by simp [h]))
    · exact absurd ((pinAux_mem_lower e i).2.trans (pinAux_mem_upper e j').2)
        (by rw [h]; exact lt_irrefl _)
    · exact absurd ((pinAux_mem_lower e i').2.trans (pinAux_mem_upper e j).2)
        (by rw [h]; exact lt_irrefl _)
    · exact congrArg Sum.inr ((strictMono_blockEnum e _).injective (by simp [h]))
  · rintro ⟨v, hv⟩
    have hne : e.symm v ≠ e.symm ñ := fun h ↦ hñ (e.symm.injective h ▸ hv)
    rcases hne.lt_or_gt with h | h
    · obtain ⟨i, hi⟩ := (mem_iff_blockEnum e (lowerBlock ñ P e) v).1 (by simp [lowerBlock, hv, h])
      exact ⟨Sum.inl i, by simp [pinAux_blockMap, hi]⟩
    · obtain ⟨j, hj⟩ := (mem_iff_blockEnum e (upperBlock ñ P e) v).1 (by simp [upperBlock, hv, h])
      exact ⟨Sum.inr j, by simp [pinAux_blockMap, hj]⟩

/-- The bijection `Fin |𝒩^{<_ρ}| ⊔ Fin |𝒩^{>_ρ}| ≃ {integrated nodes}`. -/
def pinAux_blockEquiv (hñ : ¬ P ñ) (e : Fin (Fintype.card ι) ≃ ι) :
    Fin (lowerBlock ñ P e).card ⊕ Fin (upperBlock ñ P e).card ≃ {v // P v} :=
  Equiv.ofBijective _ (pinAux_blockMap_bijective hñ e)

/-- **The piece integral factorizes** into the lower simplex `{0 < y₀ < ⋯ < s}` and the upper
simplex `{s < z₀ < ⋯ < t}`. -/
theorem integral_piece_eq_mul (hñ : ¬ P ñ) (e : Fin (Fintype.card ι) ≃ ι) (a : ι → ℝ)
    (s t : ℝ) :
    ∫ τ in piece ñ P e t s, ∏ v : {v // P v}, Complex.exp (I * a v * τ v) =
      (∫ y in stdSorted (lowerBlock ñ P e).card s,
          ∏ i, Complex.exp (I * a (blockEnum e (lowerBlock ñ P e) i) * y i)) *
        ∫ z in {z : Fin (upperBlock ñ P e).card → ℝ | (∀ j, z j ∈ Ioo s t) ∧ StrictMono z},
          ∏ j, Complex.exp (I * a (blockEnum e (upperBlock ñ P e) j) * z j) := by
  set φ := pinAux_blockEquiv hñ e with hφ
  set gl := blockEnum e (lowerBlock ñ P e)
  set gu := blockEnum e (upperBlock ñ P e)
  set Φ : (Fin (lowerBlock ñ P e).card → ℝ) × (Fin (upperBlock ñ P e).card → ℝ) ≃ᵐ
      ({v // P v} → ℝ) :=
    (MeasurableEquiv.sumPiEquivProdPi
      (fun _ : Fin (lowerBlock ñ P e).card ⊕ Fin (upperBlock ñ P e).card ↦ ℝ)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : {v // P v} ↦ ℝ) φ) with hΦ
  have hmp : MeasurePreserving Φ volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) φ).comp
      (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ ↦ ℝ))
  have hval_l : ∀ p i, Φ p (φ (Sum.inl i)) = p.1 i := fun p i ↦
    Equiv.piCongrLeft_sumInl (fun _ ↦ ℝ) φ p.1 p.2 i
  have hval_r : ∀ p j, Φ p (φ (Sum.inr j)) = p.2 j := fun p j ↦
    Equiv.piCongrLeft_sumInr (fun _ ↦ ℝ) φ p.1 p.2 j
  have hcoe_l : ∀ i, ((φ (Sum.inl i) : {v // P v}) : ι) = gl i := fun i ↦ rfl
  have hcoe_r : ∀ j, ((φ (Sum.inr j) : {v // P v}) : ι) = gu j := fun j ↦ rfl
  have hlo : ∀ i, e.symm (gl i) < e.symm ñ := fun i ↦ (pinAux_mem_lower e i).2
  have hup : ∀ j, e.symm ñ < e.symm (gu j) := fun j ↦ (pinAux_mem_upper e j).2
  have hml := strictMono_blockEnum e (lowerBlock ñ P e)
  have hmu := strictMono_blockEnum e (upperBlock ñ P e)
  have hpre : Φ ⁻¹' piece ñ P e t s = stdSorted (lowerBlock ñ P e).card s ×ˢ
      {z : Fin (upperBlock ñ P e).card → ℝ | (∀ j, z j ∈ Ioo s t) ∧ StrictMono z} := by
    ext p
    simp only [mem_preimage, mem_prod, mem_ofPred_eq, stdSorted, piece]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨fun i ↦ ?_, fun i i' hii' ↦ ?_⟩, fun j ↦ ?_, fun j j' hjj' ↦ ?_⟩
      · have := h1 (φ (Sum.inl i)) (by rw [hcoe_l]; exact hlo i)
        rwa [hval_l] at this
      · have := h3 (φ (Sum.inl i)) (φ (Sum.inl i')) (by rw [hcoe_l, hcoe_l]; exact hml hii')
        rwa [hval_l, hval_l] at this
      · have := h2 (φ (Sum.inr j)) (by rw [hcoe_r]; exact hup j)
        rwa [hval_r] at this
      · have := h3 (φ (Sum.inr j)) (φ (Sum.inr j')) (by rw [hcoe_r, hcoe_r]; exact hmu hjj')
        rwa [hval_r, hval_r] at this
    · rintro ⟨⟨hy, hymono⟩, hz, hzmono⟩
      refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_, fun v w hvw ↦ ?_⟩
      · obtain ⟨x, rfl⟩ := φ.surjective v
        rcases x with i | j
        · rw [hval_l]
          exact hy i
        · rw [hcoe_r] at hv
          exact absurd (hv.trans (hup j)) (lt_irrefl _)
      · obtain ⟨x, rfl⟩ := φ.surjective v
        rcases x with i | j
        · rw [hcoe_l] at hv
          exact absurd (hv.trans (hlo i)) (lt_irrefl _)
        · rw [hval_r]
          exact hz j
      · obtain ⟨x, rfl⟩ := φ.surjective v
        obtain ⟨x', rfl⟩ := φ.surjective w
        rcases x with i | j <;> rcases x' with i' | j'
        · rw [hval_l, hval_l]
          rw [hcoe_l, hcoe_l] at hvw
          exact hymono (hml.lt_iff_lt.mp hvw)
        · rw [hval_l, hval_r]
          exact (hy i).2.trans (hz j').1
        · rw [hcoe_r, hcoe_l] at hvw
          exact absurd (((hlo i').trans (hup j)).trans hvw) (lt_irrefl _)
        · rw [hval_r, hval_r]
          rw [hcoe_r, hcoe_r] at hvw
          exact hzmono (hmu.lt_iff_lt.mp hvw)
  have hF : ∀ p : (Fin (lowerBlock ñ P e).card → ℝ) × (Fin (upperBlock ñ P e).card → ℝ),
      ∏ v : {v // P v}, Complex.exp (I * a v * Φ p v) =
        (∏ i, Complex.exp (I * a (gl i) * p.1 i)) *
          ∏ j, Complex.exp (I * a (gu j) * p.2 j) := by
    intro p
    rw [← φ.prod_comp, Fintype.prod_sum_type]
    simp only [hval_l, hval_r, hcoe_l, hcoe_r]
  rw [← hmp.setIntegral_preimage_emb Φ.measurableEmbedding, hpre,
    integral_congr_ae (Filter.Eventually.of_forall hF), Measure.volume_eq_prod]
  exact setIntegral_prod_mul (fun y : Fin (lowerBlock ñ P e).card → ℝ ↦
      ∏ i, Complex.exp (I * a (gl i) * y i))
    (fun z : Fin (upperBlock ñ P e).card → ℝ ↦ ∏ j, Complex.exp (I * a (gu j) * z j)) _ _

end Product

/-! ### The pinned resolvent formula -/

section Resolvent

variable {ñ : ι} {P : ι → Prop} [DecidablePred P]

theorem flowerPhase_eq_sum (e : Fin (Fintype.card ι) ≃ ι) (a : ι → ℝ) :
    flowerPhase ñ P e a = ∑ j, a (blockEnum e (upperBlock ñ P e) j) := by
  have h := pinAux_eq_map (blockEnum e (upperBlock ñ P e))
    (strictMono_blockEnum e _).injective.of_comp (upperBlock ñ P e) (mem_iff_blockEnum e _)
  rw [flowerPhase]
  conv_lhs => rw [h]
  rw [Finset.sum_map]
  rfl

theorem segPhase_of_mem_lowerBlock (e : Fin (Fintype.card ι) ≃ ι) (a : ι → ℝ) {v : ι}
    (hv : v ∈ lowerBlock ñ P e) : segPhase ñ P e a v = tailIn e (lowerBlock ñ P e) a v := by
  simp only [segPhase, (Finset.mem_filter.mp hv).2.2, ↓reduceIte]

theorem segPhase_of_mem_upperBlock (e : Fin (Fintype.card ι) ≃ ι) (a : ι → ℝ) {v : ι}
    (hv : v ∈ upperBlock ñ P e) : segPhase ñ P e a v = tailIn e (upperBlock ñ P e) a v := by
  simp only [segPhase, not_lt.mpr (Finset.mem_filter.mp hv).2.2.le, ↓reduceIte]

/-- **The pinned resolvent formula for one order** (Lemma 3.3 on the two blocks, summand `ρ`):
for `0 ≤ s ≤ t` and dampings `ν^< , ν^> > 0` on nonempty blocks, the integral of
`∏_{𝔫} e^{i a_𝔫 t_𝔫}` over the `ρ`-piece is
`e^{i ω^ρ_𝔣 s} · F^>(t - s) · F^<(s)`, where `F^≶` are the block factors with the segmented
phases (`1` for an empty block). The upper factor comes from `s_𝔫 = t_𝔫 - s`. -/
theorem integral_piece_resolvent (hñ : ¬ P ñ) (e : Fin (Fintype.card ι) ≃ ι) (a : ι → ℝ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {νlo νhi : ℝ}
    (hlo : (lowerBlock ñ P e).Nonempty → 0 < νlo) (hhi : (upperBlock ñ P e).Nonempty → 0 < νhi) :
    ∫ τ in piece ñ P e t s, ∏ v : {v // P v}, Complex.exp (I * a v * τ v) =
      Complex.exp (I * flowerPhase ñ P e a * s) *
        blockFactor νhi (t - s) (upperBlock ñ P e) (segPhase ñ P e a) *
        blockFactor νlo s (lowerBlock ñ P e) (segPhase ñ P e a) := by
  rw [integral_piece_eq_mul hñ, integral_shiftSorted,
    integral_stdSorted_eq_blockFactor e _ (strictMono_blockEnum e _) _ (mem_iff_blockEnum e _) a
      hlo hs (fun v hv ↦ segPhase_of_mem_lowerBlock e a hv),
    integral_stdSorted_eq_blockFactor e _ (strictMono_blockEnum e _) _ (mem_iff_blockEnum e _) a
      hhi (sub_nonneg.mpr hst) (fun v hv ↦ segPhase_of_mem_upperBlock e a hv),
    flowerPhase_eq_sum]
  ring

variable {r : ι → ι → Prop} [DecidableEq ι]

end Resolvent

/-! ### The ordered summand and scaling -/

section Ordered

variable (ñ : ι) (P : ι → Prop) [DecidablePred P]

/-- The `ρ`-summand of the pinned resolvent formula, with the dampings `ν^≶_ρ = δ^{-1} n^≶_ρ`:
`e^{i ω^ρ_𝔣 s} F^>_ρ(t - s) F^<_ρ(s)`. -/
def orderedTerm (δ t s : ℝ) (e : Fin (Fintype.card ι) ≃ ι) (a : ι → ℝ) : ℂ :=
  Complex.exp (I * flowerPhase ñ P e a * s) *
    blockFactor ((upperBlock ñ P e).card / δ) (t - s) (upperBlock ñ P e) (segPhase ñ P e a) *
    blockFactor ((lowerBlock ñ P e).card / δ) s (lowerBlock ñ P e) (segPhase ñ P e a)

variable {ñ P}

/-- The ordered summand is the integral over the `ρ`-piece. -/
theorem orderedTerm_eq_integral_piece (hñ : ¬ P ñ) (e : Fin (Fintype.card ι) ≃ ι) (a : ι → ℝ)
    {δ s t : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) (hst : s ≤ t) :
    orderedTerm ñ P δ t s e a =
      ∫ τ in piece ñ P e t s, ∏ v : {v // P v}, Complex.exp (I * a v * τ v) :=
  (integral_piece_resolvent hñ e a hs hst
    (fun h ↦ div_pos (by exact_mod_cast Finset.card_pos.mpr h) hδ)
    (fun h ↦ div_pos (by exact_mod_cast Finset.card_pos.mpr h) hδ)).symm

theorem tailIn_mul (e : Fin (Fintype.card ι) ≃ ι) (B : Finset ι) (c : ℝ) (b : ι → ℝ) (v : ι) :
    tailIn e B (fun w ↦ c * b w) v = c * tailIn e B b v := by
  simp only [tailIn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  split_ifs <;> simp

theorem segPhase_mul (e : Fin (Fintype.card ι) ≃ ι) (c : ℝ) (b : ι → ℝ) (v : ι) :
    segPhase ñ P e (fun w ↦ c * b w) v = c * segPhase ñ P e b v := by
  unfold segPhase
  split_ifs <;> exact tailIn_mul _ _ _ _ _

theorem flowerPhase_mul (e : Fin (Fintype.card ι) ≃ ι) (c : ℝ) (b : ι → ℝ) :
    flowerPhase ñ P e (fun w ↦ c * b w) = c * flowerPhase ñ P e b := by
  simp only [flowerPhase, Finset.mul_sum]

/-- With phases `a_𝔫 = ε^{-1} ι_𝔫 Ω_𝔫`, the tails of the ordered summand are `ε^{-1} ω^ρ_𝔫`
and the shift phase is `ε^{-1} ω^ρ_𝔣` (as the tails `ε^{-1} ω_𝔫(<')` in the proof of
Corollary 3.4). -/
theorem orderedTerm_mul (δ t s : ℝ) (e : Fin (Fintype.card ι) ≃ ι) (c : ℝ) (b : ι → ℝ) :
    orderedTerm ñ P δ t s e (fun w ↦ c * b w) =
      Complex.exp (I * (c * flowerPhase ñ P e b : ℝ) * s) *
        blockFactor ((upperBlock ñ P e).card / δ) (t - s) (upperBlock ñ P e)
          (fun v ↦ c * segPhase ñ P e b v) *
        blockFactor ((lowerBlock ñ P e).card / δ) s (lowerBlock ñ P e)
          (fun v ↦ c * segPhase ñ P e b v) := by
  have h : segPhase ñ P e (fun w ↦ c * b w) = fun v ↦ c * segPhase ñ P e b v :=
    funext (segPhase_mul e c b)
  rw [orderedTerm, flowerPhase_mul, h]

/-- `n^<_ρ + n^>_ρ` is the number of integrated nodes. -/
theorem card_lowerBlock_add_card_upperBlock (hñ : ¬ P ñ) (e : Fin (Fintype.card ι) ≃ ι) :
    (lowerBlock ñ P e).card + (upperBlock ñ P e).card = Fintype.card {v // P v} := by
  simpa using Fintype.card_congr (pinAux_blockEquiv hñ e)

end Ordered

end PinnedSimplex

/-! ## Tree level: `I_T(t, t_ñ)` and `I'_T(t, t_𝔣)` -/

namespace LabelledTree

open PinnedSimplex

variable (T : LabelledTree) (ñ : ↥T.nodeSet)

/-- `I_T(t, t_ñ)` (Section 3.4) is the generic pinned region with integrated nodes `𝔫 ≠ ñ`. -/
theorem pinnedTimeDomain_eq_region (t s : ℝ) :
    T.pinnedTimeDomain ñ t s = region T.nodeLE ñ (· ≠ ñ) t s := rfl

/-- `I'_T(t, t_𝔣)` (the time domain of the derivative kernel) is the generic pinned region with
integrated nodes `𝔫 ∉ {r_T, ñ}` (the root `r_T` is the position `[]`). -/
theorem rootPinnedTimeDomain_eq_region (t s : ℝ) :
    T.rootPinnedTimeDomain ñ t s = region T.nodeLE ñ (fun v ↦ v ≠ ñ ∧ v.1 ≠ []) t s := rfl

theorem pinHyp_pinned : PinHyp T.nodeLE ñ (· ≠ ñ) :=
  ⟨fun h ↦ h rfl, fun _ hx hxñ ↦ absurd hxñ hx⟩

/-- In `I'_T(t, t_𝔣)` the only non-integrated node besides `ñ` is the root, the maximum of the
parentality order. -/
theorem pinHyp_rootPinned : PinHyp T.nodeLE ñ (fun v ↦ v ≠ ñ ∧ v.1 ≠ []) := by
  refine ⟨fun h ↦ h.1 rfl, fun x hx hxñ ↦ ?_⟩
  have hx0 : x.1 = [] := by
    by_contra h
    exact hx ⟨hxñ, h⟩
  refine ⟨fun v ↦ ?_, fun w hw ↦ ?_⟩
  · change x.1 <+: v.1
    rw [hx0]
    exact List.nil_prefix
  · have h : w.1 <+: x.1 := hw
    rw [hx0, List.prefix_nil] at h
    exact Subtype.ext (h.trans hx0.symm)

end LabelledTree

/-! ## Couple level: `I_C(t, t_𝔣) = I_{T₀} × I_{T₁}` and `I'_C(t, t_𝔣)` -/

namespace PinnedSimplex

/-- Fubini on a disjoint union of index sets: the integral over `{τ | τ|_{κ₀} ∈ S₀, τ|_{κ₁} ∈ S₁}`
of a product is the product of the integrals. -/
theorem pinAux_integral_sum_mul {κ₀ κ₁ : Type*} [Fintype κ₀] [Fintype κ₁] (S₀ : Set (κ₀ → ℝ))
    (S₁ : Set (κ₁ → ℝ)) (f₀ : (κ₀ → ℝ) → ℂ) (f₁ : (κ₁ → ℝ) → ℂ) :
    ∫ τ in {τ : κ₀ ⊕ κ₁ → ℝ | (fun v ↦ τ (Sum.inl v)) ∈ S₀ ∧ (fun v ↦ τ (Sum.inr v)) ∈ S₁},
        f₀ (fun v ↦ τ (Sum.inl v)) * f₁ (fun v ↦ τ (Sum.inr v)) =
      (∫ x in S₀, f₀ x) * ∫ y in S₁, f₁ y := by
  have hmp := volume_measurePreserving_sumPiEquivProdPi (fun _ : κ₀ ⊕ κ₁ ↦ ℝ)
  have h := hmp.setIntegral_preimage_emb
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : κ₀ ⊕ κ₁ ↦ ℝ)).measurableEmbedding
    (fun p ↦ f₀ p.1 * f₁ p.2) (S₀ ×ˢ S₁)
  rw [Measure.volume_eq_prod, setIntegral_prod_mul] at h
  exact h

end PinnedSimplex

namespace FlowerCouple

open PinnedSimplex

variable {N m₁ m₂ : ℕ} {η η' : Fin 2} {ι : ℤˣ} (C : FlowerCouple N m₁ m₂ η η' ι)

/-- `∫_{I_C(t,t_𝔣)} = ∫_{I_{T₀}(t,t_𝔣)} · ∫_{I_{T₁}(t,t_𝔣)}` for product integrands. -/
theorem integral_pinnedTimeDomain_eq_mul (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (a : C.toCouple.Node → ℝ) (t s : ℝ) :
    ∫ τ in C.pinnedTimeDomain hm₁ hm₂ t s, ∏ v : C.PinnedNode hm₁ hm₂,
        Complex.exp (Complex.I * a (C.pinnedNodeVal v) * τ v) =
      (∫ τ in C.T₀.toTree.pinnedTimeDomain (C.T₀.flowerParent hm₁) t s,
          ∏ v : {v : ↥C.T₀.toTree.nodeSet // v ≠ C.T₀.flowerParent hm₁},
            Complex.exp (Complex.I * a (Sum.inl v.1) * τ v)) *
        ∫ τ in C.T₁.toTree.pinnedTimeDomain (C.T₁.flowerParent hm₂) t s,
          ∏ v : {v : ↥C.T₁.toTree.nodeSet // v ≠ C.T₁.flowerParent hm₂},
            Complex.exp (Complex.I * a (Sum.inr v.1) * τ v) := by
  rw [← pinAux_integral_sum_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  exact Fintype.prod_sum_type _

/-- `∫_{I'_C(t,t_𝔣)} = ∫_{I'_{T₀}(t,t_𝔣)} · ∫_{I'_{T₁}(t,t_𝔣)}` for product integrands. -/
theorem integral_rootPinnedTimeDomain_eq_mul (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (a : C.toCouple.Node → ℝ) (t s : ℝ) :
    ∫ τ in C.rootPinnedTimeDomain hm₁ hm₂ t s, ∏ v : C.RootPinnedNode hm₁ hm₂,
        Complex.exp (Complex.I * a (C.rootPinnedNodeVal v) * τ v) =
      (∫ τ in C.T₀.toTree.rootPinnedTimeDomain (C.T₀.flowerParent hm₁) t s,
          ∏ v : {v : ↥C.T₀.toTree.nodeSet // v ≠ C.T₀.flowerParent hm₁ ∧ v.1 ≠ []},
            Complex.exp (Complex.I * a (Sum.inl v.1) * τ v)) *
        ∫ τ in C.T₁.toTree.rootPinnedTimeDomain (C.T₁.flowerParent hm₂) t s,
          ∏ v : {v : ↥C.T₁.toTree.nodeSet // v ≠ C.T₁.flowerParent hm₂ ∧ v.1 ≠ []},
            Complex.exp (Complex.I * a (Sum.inr v.1) * τ v) := by
  rw [← pinAux_integral_sum_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  exact Fintype.prod_sum_type _

end FlowerCouple

end WaveTurbulence
