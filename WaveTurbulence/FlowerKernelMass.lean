/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.FlowerCutRankCount
public import WaveTurbulence.FlowerOrderedMask
public import WaveTurbulence.FlowerCutRankXi
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The decoration sum of the four-block masses

A step of the library's proof of Proposition 3.24 (flower-kernel estimate), and of the same bound
for the time derivatives of the flower kernels: the decomposition into decoration classes (as in
eq. (3.17)), the per-class bound and the contour integrals (the analogues of eqs. (3.65), (3.66)
and (3.68)).

Generic setting: a couple `C`, a compatible enumeration `e`, a block mask `blk` and dampings
`ν_a`. The block `a` is `maskBlock C blk a = {𝔫 : blk 𝔫 = some a}`.

* `Couple.prod_eq_prod_maskBlock`: a product of factors that are `1` at the pinned nodes is the
  product over the four blocks.
* `Couple.prod_blockMass_le_lintegral`: Tonelli for the block masses (`(2π)^{-1} ≤ 1` is dropped,
  empty blocks contribute `1`).
* `Couple.sum_famPiece_prod_blockMass_le`: one class `b` (labelling `λ`): the contour gain
  `lintegral_sum_blocks_le_eps` applied to the weighted class bound `famPiece_flower_class_bound`,
  with one retained resolvent per nonempty block (`prod_block_le_retain`).
* `Couple.sum_prod_blockMass_le`: the sum over a set `D` of decorations of the flower fibre is at
  most `X₄ L^{2nd} Λ₂^n W · flowerWeight(ε'^{(θ/4)h})`, `X₄ = xiGainConst 4`, `θ = 1/(40P)`, in
  the gain base `ε'` (`ε ≤ ε' ≤ 1`, `1/L ≤ √ε'`; in the application `ε' = ε^{min(1,2β)}`).

The complexity `h = 0` needs no separate time-domain treatment: the block split of
`FlowerCutRankXi.lean` works with `γ = 0` (cutoff `|ξ_a| = ν_a`), and all classes carry the weight
`ε^{(θ/4)h}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Complex Finset
open scoped Real NNReal

namespace WaveTurbulence

namespace Couple

open FlowerMajorant

variable (C : Couple) {d : ℕ}

/-- The block `a` of a mask: `{𝔫 : blk 𝔫 = some a}`. -/
def maskBlock (blk : C.Node → Option (Fin 4)) (a : Fin 4) : Finset C.Node :=
  univ.filter fun w ↦ blk w = some a

variable {C}

theorem mem_maskBlock {blk : C.Node → Option (Fin 4)} {a : Fin 4} {w : C.Node} :
    w ∈ C.maskBlock blk a ↔ blk w = some a := by
  simp [maskBlock]

/-- A product of factors equal to `1` at the pinned nodes is the product over the four blocks. -/
theorem prod_eq_prod_maskBlock (blk : C.Node → Option (Fin 4)) {M : Type*} [CommMonoid M]
    (g : C.Node → M) (hg : ∀ w, blk w = none → g w = 1) :
    ∏ w, g w = ∏ a : Fin 4, ∏ w ∈ C.maskBlock blk a, g w := by
  classical
  rw [← Finset.prod_fiberwise univ blk g, Fintype.prod_option]
  have h1 : ∏ i ∈ univ.filter (fun w ↦ blk w = none), g i = 1 :=
    prod_eq_one fun w hw ↦ hg w (mem_filter.mp hw).2
  rw [h1, one_mul]
  rfl

/-- The weight as a product over the blocks: `W = ∏_a ν_a^{-|block a|}`. -/
theorem famWeight_eq_prod_maskBlock (blk : C.Node → Option (Fin 4)) (ν : Fin 4 → ℝ) :
    C.famWeight blk ν = ∏ a : Fin 4, (ν a ^ (C.maskBlock blk a).card)⁻¹ :=
  famWeight_eq_prod_blocks blk ν

/-- The number of nodes in blocks: `∑_a |block a| + #pinned = n`. -/
theorem sum_card_maskBlock_add (blk : C.Node → Option (Fin 4)) :
    ∑ a : Fin 4, (C.maskBlock blk a).card + (univ.filter fun w ↦ blk w = none).card =
      Fintype.card C.Node := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset C.Node))
    (t := (univ : Finset (Option (Fin 4)))) (f := blk) (fun _ _ ↦ mem_univ _)
  rw [Fintype.sum_option] at h
  rw [card_univ] at h
  rw [h, add_comm]
  rfl

/-- The number of pinned nodes, along an enumeration. -/
theorem card_filter_none_comp (e : Fin (Fintype.card C.Node) ≃ C.Node)
    (blk : C.Node → Option (Fin 4)) :
    (univ.filter fun a : Fin (Fintype.card C.Node) ↦ blk (e a) = none).card =
      (univ.filter fun w ↦ blk w = none).card := by
  refine card_nbij' e e.symm (fun a ha ↦ ?_) (fun w hw ↦ ?_) (fun a _ ↦ e.symm_apply_apply a)
    (fun w _ ↦ e.apply_symm_apply w)
  · simpa using ha
  · simpa using hw

/-! ### Tonelli for the block masses -/

variable (C) in
/-- The nonempty blocks of a mask. -/
abbrev NeBlock (blk : C.Node → Option (Fin 4)) := {a : Fin 4 // (C.maskBlock blk a).Nonempty}

variable (C) in
/-- The block factor without its outer resolvent:
`∏_{𝔫 ∈ block a} |Q_𝔫(κ)| / |ν_a - i(x + ε^{-1} ω_𝔫(κ))|` (a product of factors of the form of
eq. (3.13), over one block). -/
def blockF (e : Fin (Fintype.card C.Node) ≃ C.Node) (blk : C.Node → Option (Fin 4)) (L ε : ℝ)
    (ν : Fin 4 → ℝ) (Q : Fin 2 → Multiplier d) (a : Fin 4) (κ : C.Decoration d) (x : ℝ) : ℝ :=
  ∏ v ∈ C.maskBlock blk a, ‖C.nodeWeight L Q κ v‖ /
    ‖((ν a : ℝ) : ℂ) - Complex.I * ((x + ε⁻¹ * C.maskPhase L blk κ e v : ℝ) : ℂ)‖

theorem blockF_nonneg (e : Fin (Fintype.card C.Node) ≃ C.Node) (blk : C.Node → Option (Fin 4))
    (L ε : ℝ) (ν : Fin 4 → ℝ) (Q : Fin 2 → Multiplier d) (a : Fin 4) (κ : C.Decoration d)
    (x : ℝ) : 0 ≤ C.blockF e blk L ε ν Q a κ x :=
  prod_nonneg fun _ _ ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)

theorem kerAux_measurable_blockIntegrand {α : Type*} (ν : ℝ) (S : Finset α) (q c : α → ℝ) :
    Measurable fun x : ℝ ↦ ENNReal.ofReal (‖((ν : ℝ) : ℂ) - Complex.I * ((x : ℝ) : ℂ)‖⁻¹ *
      ∏ v ∈ S, q v / ‖((ν : ℝ) : ℂ) - Complex.I * ((x + c v : ℝ) : ℂ)‖) := by
  fun_prop

/-- `∑_{b ∈ s} ∫⁻ f_b ≤ ∫⁻ ∑_{b ∈ s} f_b` (no measurability needed). -/
theorem kerAux_sum_lintegral_le {α β : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset β) (f : β → α → ENNReal) :
    ∑ b ∈ s, ∫⁻ x, f b x ∂μ ≤ ∫⁻ x, ∑ b ∈ s, f b x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [sum_insert hb]
    calc ∫⁻ x, f b x ∂μ + ∑ b ∈ s, ∫⁻ x, f b x ∂μ
        ≤ ∫⁻ x, f b x ∂μ + ∫⁻ x, ∑ b ∈ s, f b x ∂μ := add_le_add le_rfl ih
      _ ≤ ∫⁻ x, (f b x + ∑ b ∈ s, f b x) ∂μ := le_lintegral_add _ _
      _ = ∫⁻ x, ∑ b' ∈ insert b s, f b' x ∂μ := by
          congr 1
          funext x
          rw [sum_insert hb]

variable {e : Fin (Fintype.card C.Node) ≃ C.Node} {blk : C.Node → Option (Fin 4)}

/-- **Tonelli for the block masses**: `∏_a m_a(κ) ≤ ∫_{ℝ^ι} ∏_a |ν_a - iξ_a|^{-1} f_a(κ,ξ_a) dξ`
over the nonempty blocks `ι` (the factor `(2π)^{-1}` of each nonempty block is dropped, an empty
block contributes `1`). -/
theorem prod_blockMass_le_lintegral (L ε : ℝ) (ν : Fin 4 → ℝ) (Q : Fin 2 → Multiplier d)
    (κ : C.Decoration d) :
    ∏ a : Fin 4, blockMass (ν a) (C.maskBlock blk a) (fun w ↦ ε⁻¹ * C.maskPhase L blk κ e w)
        (fun w ↦ ‖C.nodeWeight L Q κ w‖) ≤
      ∫⁻ ξ : C.NeBlock blk → ℝ, ENNReal.ofReal
        ((∏ a, ‖((ν a.1 : ℝ) : ℂ) - Complex.I * ((ξ a : ℝ) : ℂ)‖⁻¹) *
          ∏ a, C.blockF e blk L ε ν Q a.1 κ (ξ a)) := by
  classical
  set bm : Fin 4 → ENNReal := fun a ↦ blockMass (ν a) (C.maskBlock blk a)
    (fun w ↦ ε⁻¹ * C.maskPhase L blk κ e w) (fun w ↦ ‖C.nodeWeight L Q κ w‖) with hbm
  set g : C.NeBlock blk → ℝ → ENNReal := fun a x ↦ ENNReal.ofReal
    (‖((ν a.1 : ℝ) : ℂ) - Complex.I * ((x : ℝ) : ℂ)‖⁻¹ * C.blockF e blk L ε ν Q a.1 κ x) with hg
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun a ↦ (C.maskBlock blk a).Nonempty) bm]
  have h1 : ∏ a : {a // ¬(C.maskBlock blk a).Nonempty}, bm a = 1 :=
    prod_eq_one fun a _ ↦ by simp only [hbm, blockMass, ite_eq_right a.2]
  rw [h1, mul_one]
  have h2 : ∀ a : C.NeBlock blk, bm a.1 ≤ ∫⁻ x, g a x := by
    intro a
    simp only [hbm, hg, blockMass, ite_eq_left a.2]
    have hπ : ENNReal.ofReal (2 * π)⁻¹ ≤ 1 := by
      rw [ENNReal.ofReal_le_one]
      exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
    calc ENNReal.ofReal (2 * π)⁻¹ * ∫⁻ ξ, ENNReal.ofReal (blockIntegrand (ν a.1)
          (C.maskBlock blk a.1) (fun w ↦ ε⁻¹ * C.maskPhase L blk κ e w)
          (fun w ↦ ‖C.nodeWeight L Q κ w‖) ξ)
        ≤ 1 * ∫⁻ ξ, ENNReal.ofReal (blockIntegrand (ν a.1)
          (C.maskBlock blk a.1) (fun w ↦ ε⁻¹ * C.maskPhase L blk κ e w)
          (fun w ↦ ‖C.nodeWeight L Q κ w‖) ξ) := mul_le_mul_left hπ _
      _ = _ := by rw [one_mul]; rfl
  have hmeas : ∀ a, Measurable (g a) := fun a ↦
    kerAux_measurable_blockIntegrand (ν a.1) (C.maskBlock blk a.1)
      (fun w ↦ ‖C.nodeWeight L Q κ w‖) (fun w ↦ ε⁻¹ * C.maskPhase L blk κ e w)
  calc ∏ a : C.NeBlock blk, bm a.1 ≤ ∏ a : C.NeBlock blk, ∫⁻ x, g a x :=
        prod_le_prod fun a _ ↦ h2 a
    _ = ∫⁻ ξ : C.NeBlock blk → ℝ, ∏ a, g a (ξ a) :=
        (FlowerXi.xiAux_lintegral_fintype_prod g hmeas).symm
    _ = _ := by
        refine lintegral_congr fun ξ ↦ ?_
        simp only [hg]
        rw [← ENNReal.ofReal_prod_of_nonneg fun a _ ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
          (C.blockF_nonneg e blk L ε ν Q a.1 κ (ξ a)), prod_mul_distrib]

/-! ### One decoration class -/

/-- The product of the masked factors along the blocks: for `ξ ∈ ℝ^ι` (nonempty blocks) and its
extension `ξ̃` by `0` to all four blocks, `∏_{a ∈ ι} f_a(κ, ξ_a) = ∏_𝔫 maskFactor(ξ̃)(κ)(𝔫)`. -/
theorem prod_blockF_eq_prod_maskFactor (L ε : ℝ) (ν : Fin 4 → ℝ) (Q : Fin 2 → Multiplier d)
    (κ : C.Decoration d) (ξ : C.NeBlock blk → ℝ) :
    ∏ a : C.NeBlock blk, C.blockF e blk L ε ν Q a.1 κ (ξ a) =
      ∏ w, C.maskFactor e blk L ε ν
        (fun b ↦ if h : (C.maskBlock blk b).Nonempty then ξ ⟨b, h⟩ else 0) Q (C.vtxWave κ) w := by
  classical
  set ξ' : Fin 4 → ℝ := fun b ↦ if h : (C.maskBlock blk b).Nonempty then ξ ⟨b, h⟩ else 0
    with hξ'
  rw [C.prod_eq_prod_maskBlock blk _ fun w hw ↦ maskFactor_of_none hw _]
  have hb : ∀ b : Fin 4, ∏ w ∈ C.maskBlock blk b, C.maskFactor e blk L ε ν ξ' Q (C.vtxWave κ) w =
      C.blockF e blk L ε ν Q b κ (ξ' b) := by
    intro b
    refine prod_congr rfl fun w hw ↦ ?_
    rw [maskFactor_vtxWave (mem_maskBlock.mp hw)]
  simp only [hb]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun b ↦ (C.maskBlock blk b).Nonempty)]
  have h1 : ∏ b : {b // ¬(C.maskBlock blk b).Nonempty}, C.blockF e blk L ε ν Q b.1 κ (ξ' b.1) =
      1 := by
    refine prod_eq_one fun b _ ↦ ?_
    rw [blockF, Finset.not_nonempty_iff_eq_empty.mp b.2, prod_empty]
  rw [h1, mul_one]
  refine prod_congr rfl fun b _ ↦ ?_
  simp only [hξ', dite_eq_left b.2]

/-- The retained-resolvent weights summed over a class: for every decoration,
`∏_{a ∈ ι} (∏_{𝔫 ∈ block a} |Q_𝔫|) ν_a^{-(s_a - 1)} ≤ max(B_Q,1)^n W ∏_{a ∈ ι} ν_a`. -/
theorem prod_retainWeight_le {L : ℝ} {ν : Fin 4 → ℝ}
    (hν : ∀ a, (C.maskBlock blk a).Nonempty → 0 < ν a) {Q : Fin 2 → Multiplier d} {BQ : ℝ}
    (hBQ : ∀ η, ‖Q η‖ ≤ BQ) (κ : C.Decoration d) :
    ∏ a : C.NeBlock blk, (∏ v ∈ C.maskBlock blk a.1, ‖C.nodeWeight L Q κ v‖) *
        (ν a.1 ^ ((C.maskBlock blk a.1).card - 1))⁻¹ ≤
      max BQ 1 ^ Fintype.card C.Node * C.famWeight blk ν * ∏ a : C.NeBlock blk, ν a.1 := by
  classical
  have hterm : ∀ a : C.NeBlock blk, (∏ v ∈ C.maskBlock blk a.1, ‖C.nodeWeight L Q κ v‖) *
      (ν a.1 ^ ((C.maskBlock blk a.1).card - 1))⁻¹ =
      (∏ v ∈ C.maskBlock blk a.1, ‖C.nodeWeight L Q κ v‖) *
        (ν a.1 ^ (C.maskBlock blk a.1).card)⁻¹ * ν a.1 := by
    intro a
    have hpos := hν a.1 a.2
    have hc : (C.maskBlock blk a.1).card = (C.maskBlock blk a.1).card - 1 + 1 := by
      have := a.2.card_pos
      omega
    conv_rhs => rw [hc, pow_succ]
    field_simp
  simp only [hterm, prod_mul_distrib]
  -- the weight
  have hW : ∏ a : C.NeBlock blk, (ν a.1 ^ (C.maskBlock blk a.1).card)⁻¹ = C.famWeight blk ν := by
    rw [famWeight_eq_prod_maskBlock,
      ← Fintype.prod_subtype_mul_prod_subtype (fun b ↦ (C.maskBlock blk b).Nonempty)]
    have h1 : ∏ b : {b // ¬(C.maskBlock blk b).Nonempty},
        (ν b.1 ^ (C.maskBlock blk b.1).card)⁻¹ = 1 := by
      refine prod_eq_one fun b _ ↦ ?_
      rw [Finset.not_nonempty_iff_eq_empty.mp b.2, card_empty, pow_zero, inv_one]
    rw [h1, mul_one]
  -- the coefficients
  have hQ : ∏ a : C.NeBlock blk, ∏ v ∈ C.maskBlock blk a.1, ‖C.nodeWeight L Q κ v‖ ≤
      max BQ 1 ^ Fintype.card C.Node := by
    set g : C.Node → ℝ := fun w ↦ if blk w = none then 1 else ‖C.nodeWeight L Q κ w‖ with hg
    have h1 : ∏ a : C.NeBlock blk, ∏ v ∈ C.maskBlock blk a.1, ‖C.nodeWeight L Q κ v‖ =
        ∏ w, g w := by
      rw [C.prod_eq_prod_maskBlock blk g fun w hw ↦ by simp [hg, hw],
        ← Fintype.prod_subtype_mul_prod_subtype (fun b ↦ (C.maskBlock blk b).Nonempty)]
      have h2 : ∏ b : {b // ¬(C.maskBlock blk b).Nonempty}, ∏ w ∈ C.maskBlock blk b.1, g w = 1 :=
        prod_eq_one fun b _ ↦ by rw [Finset.not_nonempty_iff_eq_empty.mp b.2, prod_empty]
      rw [h2, mul_one]
      refine prod_congr rfl fun a _ ↦ prod_congr rfl fun w hw ↦ ?_
      have : blk w ≠ none := by rw [mem_maskBlock.mp hw]; simp
      simp [hg, this]
    rw [h1, ← card_univ, ← prod_const]
    refine prod_le_prod₀ (fun w _ ↦ by simp only [hg]; split_ifs <;> positivity) fun w _ ↦ ?_
    simp only [hg]
    split_ifs
    · exact le_max_right _ _
    · rcases w with v | v
      · exact (norm_signedMultiplier_le _ _ _).trans ((hBQ _).trans (le_max_left _ _))
      · exact (norm_signedMultiplier_le _ _ _).trans ((hBQ _).trans (le_max_left _ _))
  rw [hW]
  have hν0 : 0 ≤ ∏ a : C.NeBlock blk, ν a.1 := prod_nonneg fun a _ ↦ (hν a.1 a.2).le
  have hW0 : 0 ≤ C.famWeight blk ν := by
    rw [← hW]
    exact prod_nonneg fun a _ ↦ inv_nonneg.mpr (pow_nonneg (hν a.1 a.2).le _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQ hW0) hν0

/-- **One decoration class** (the analogue of eq. (3.68) for one class): for the class `b` of a
labelling `λ` (flower momentum fixed, Gaussian leaves in `B_R`),
`∑_{κ ∈ b} ∏_a m_a(κ) ≤ X₄ (L^{2nd} Λ₂^n W) ε^{(θ/4) h}`, `θ = 1/(40P)`, `h = g + (r-1)₊`.
The central bound is the class bound `famPiece_flower_class_bound` (with the frequencies of the
empty blocks set to `0`); the tail bound keeps one resolvent of every nonempty block
(`prod_block_le_retain`), with weights summing to at most
`L^{2nd} (2R+3)^{2nd} max(B_Q,1)^n W ∏ ν_a`
(`famDecos_mass_le`, `prod_retainWeight_le`). -/
theorem sum_famPiece_prod_blockMass_le (he : e ∈ C.compatibleOrders) (hd : 0 < d)
    {L ε ε' : ℝ} (hL : 1 ≤ L) (hε : 0 < ε) (hεε' : ε ≤ ε') (hε'1 : ε' ≤ 1)
    (hLε' : 1 / L ≤ Real.sqrt ε') {P : ℕ}
    (hP : 5 * d + 1 ≤ P) {Q : Fin 2 → Multiplier d} {BQ : ℝ} (hBQ : ∀ η, ‖Q η‖ ≤ BQ)
    {K : Fin 2 → ℝ≥0} (hK : ∀ η, LipschitzWith (K η) fun p ↦ Q η p)
    (hQint : ∀ η, Integrable fun p ↦ Q η p) {R : ℝ} (hR : 0 ≤ R)
    (hn : 1 ≤ Fintype.card C.Node) {q : ℕ}
    (hpin : (univ.filter fun a : Fin (Fintype.card C.Node) ↦ blk (e a) = none).card ≤ q)
    {ν : Fin 4 → ℝ} (hν : ∀ a, (C.maskBlock blk a).Nonempty → 0 < ν a) {Ctr : ℝ}
    (hCtr : ∀ w, blk w ≠ none → C.neutralConst d P Q BQ K w ≤ Ctr)
    (hgood : ∀ w b, blk w = some b → ∀ q' ≤ 5 * d,
      goodConst L ε (ν b) P BQ ((2 * Fintype.card C.Node + 1) * ⌈R * L⌉) q' ≤ ε' ^ (1 / 4 : ℝ))
    {Λ₂ : ℝ} (hΛ₂ : FlowerCutRank.flowerClassConst d q R Ctr BQ ≤ Λ₂)
    (hΛ₂' : (2 * R + 3) ^ (2 * d) * max BQ 1 ≤ Λ₂)
    (k : Fin d → ℤ) (p₀ : C.PosLeaf) (k₀ : Fin d → ℤ) (lab : C.Node → Bool) :
    ∑ κ ∈ C.famPiece e blk L ε R k p₀ k₀ lab, ∏ a : Fin 4, blockMass (ν a) (C.maskBlock blk a)
        (fun w ↦ ε⁻¹ * C.maskPhase L blk κ.1 e w) (fun w ↦ ‖C.nodeWeight L Q κ.1 w‖) ≤
      ENNReal.ofReal (FlowerXi.xiGainConst 4 *
        (L ^ (2 * Fintype.card C.Node * d) * Λ₂ ^ Fintype.card C.Node * C.famWeight blk ν) *
        ε' ^ (1 / (40 * (P : ℝ)) / 4 * (C.flowerComplexity e blk lab : ℝ))) := by
  classical
  have hν' : ∀ w b, blk w = some b → 0 < ν b := fun w b hw ↦ hν b ⟨w, mem_maskBlock.mpr hw⟩
  have hε' : 0 < ε' := hε.trans_le hεε'
  have hL0 : 0 < L := by linarith
  have hW0 : 0 ≤ C.famWeight blk ν := (famWeight_pos hν').le
  have hΛ₂0 : 0 ≤ Λ₂ := le_trans (by positivity) hΛ₂'
  have hB0 : 0 ≤ L ^ (2 * Fintype.card C.Node * d) * Λ₂ ^ Fintype.card C.Node *
      C.famWeight blk ν := by positivity
  have hγ : 0 ≤ 1 / (40 * (P : ℝ)) / 4 * (C.flowerComplexity e blk lab : ℝ) := by positivity
  -- Tonelli, then the sum under the integral
  have hstep1 : ∑ κ ∈ C.famPiece e blk L ε R k p₀ k₀ lab, ∏ a : Fin 4, blockMass (ν a)
        (C.maskBlock blk a) (fun w ↦ ε⁻¹ * C.maskPhase L blk κ.1 e w)
        (fun w ↦ ‖C.nodeWeight L Q κ.1 w‖) ≤
      ∫⁻ ξ : C.NeBlock blk → ℝ, ∑ κ ∈ C.famPiece e blk L ε R k p₀ k₀ lab, ENNReal.ofReal
        ((∏ a, ‖((ν a.1 : ℝ) : ℂ) - Complex.I * ((ξ a : ℝ) : ℂ)‖⁻¹) *
          ∏ a, C.blockF e blk L ε ν Q a.1 κ.1 (ξ a)) :=
    (sum_le_sum fun κ _ ↦ C.prod_blockMass_le_lintegral L ε ν Q κ.1).trans
      (kerAux_sum_lintegral_le _ _ _)
  refine hstep1.trans ?_
  -- the central bound: the class bound `famPiece_flower_class_bound`
  have hcentral : ∀ ξ : C.NeBlock blk → ℝ, ∑ κ ∈ C.famPiece e blk L ε R k p₀ k₀ lab,
      ∏ a, C.blockF e blk L ε ν Q a.1 κ.1 (ξ a) ≤
        L ^ (2 * Fintype.card C.Node * d) * Λ₂ ^ Fintype.card C.Node * C.famWeight blk ν *
          ε' ^ (4 * (1 / (40 * (P : ℝ)) / 4 * (C.flowerComplexity e blk lab : ℝ))) := by
    intro ξ
    have hcl := famPiece_flower_class_bound
      (ξ := fun b ↦ if h : (C.maskBlock blk b).Nonempty then ξ ⟨b, h⟩ else 0) he hd hL hε hεε'
      hε'1 hLε' hP hBQ hK hQint hR hn hpin hν' hCtr hgood k p₀ k₀ lab
    have hrw : ∑ κ ∈ C.famPiece e blk L ε R k p₀ k₀ lab,
        ∏ a, C.blockF e blk L ε ν Q a.1 κ.1 (ξ a) =
        ∑ κ ∈ C.famPiece e blk L ε R k p₀ k₀ lab, ∏ w, C.maskFactor e blk L ε ν
          (fun b ↦ if h : (C.maskBlock blk b).Nonempty then ξ ⟨b, h⟩ else 0) Q
          (C.vtxWave κ.1) w :=
      sum_congr rfl fun κ _ ↦ prod_blockF_eq_prod_maskFactor L ε ν Q κ.1 ξ
    rw [hrw]
    rw [inv_mul_le_iff₀ (by positivity)] at hcl
    refine hcl.trans ?_
    have h4 : 1 / (40 * (P : ℝ)) * (C.flowerComplexity e blk lab : ℝ) =
        4 * (1 / (40 * (P : ℝ)) / 4 * (C.flowerComplexity e blk lab : ℝ)) := by ring
    rw [h4]
    have hΛ1 : 0 ≤ FlowerCutRank.flowerClassConst d q R Ctr BQ :=
      zero_le_one.trans (FlowerCutRank.one_le_flowerClassConst hR Ctr BQ)
    have hΛ : FlowerCutRank.flowerClassConst d q R Ctr BQ ^ Fintype.card C.Node ≤
        Λ₂ ^ Fintype.card C.Node := pow_le_pow_left₀ hΛ1 hΛ₂ _
    calc L ^ (2 * Fintype.card C.Node * d) *
          (FlowerCutRank.flowerClassConst d q R Ctr BQ ^ Fintype.card C.Node *
            C.famWeight blk ν * ε' ^ (4 * (1 / (40 * (P : ℝ)) / 4 *
              (C.flowerComplexity e blk lab : ℝ))))
        ≤ L ^ (2 * Fintype.card C.Node * d) * (Λ₂ ^ Fintype.card C.Node *
            C.famWeight blk ν * ε' ^ (4 * (1 / (40 * (P : ℝ)) / 4 *
              (C.flowerComplexity e blk lab : ℝ)))) := by gcongr
      _ = _ := by ring
  -- the retained resolvents
  have hretain : ∀ a : C.NeBlock blk, ∀ κ ∈ C.famPiece e blk L ε R k p₀ k₀ lab, ∀ x : ℝ,
      C.blockF e blk L ε ν Q a.1 κ.1 x ≤
        (∏ v ∈ C.maskBlock blk a.1, ‖C.nodeWeight L Q κ.1 v‖) *
          (ν a.1 ^ ((C.maskBlock blk a.1).card - 1))⁻¹ *
        ‖((ν a.1 : ℝ) : ℂ) - Complex.I *
          ((x + ε⁻¹ * C.maskPhase L blk κ.1 e a.2.choose : ℝ) : ℂ)‖⁻¹ := fun a κ _ x ↦
    FlowerXi.prod_block_le_retain a.2.choose_spec (hν a.1 a.2)
      (fun v ↦ ‖C.nodeWeight L Q κ.1 v‖) (fun _ _ ↦ norm_nonneg _)
      (fun v ↦ ε⁻¹ * C.maskPhase L blk κ.1 e v) x
  -- the retained weights
  have hwsum : ∑ κ ∈ C.famPiece e blk L ε R k p₀ k₀ lab, ∏ a : C.NeBlock blk,
      (∏ v ∈ C.maskBlock blk a.1, ‖C.nodeWeight L Q κ.1 v‖) *
        (ν a.1 ^ ((C.maskBlock blk a.1).card - 1))⁻¹ ≤
      L ^ (2 * Fintype.card C.Node * d) * Λ₂ ^ Fintype.card C.Node * C.famWeight blk ν *
        ∏ a : C.NeBlock blk, ν a.1 := by
    have hν0 : 0 ≤ ∏ a : C.NeBlock blk, ν a.1 := prod_nonneg fun a _ ↦ (hν a.1 a.2).le
    have hcardS : ((C.famPiece e blk L ε R k p₀ k₀ lab).card : ℝ) ≤
        L ^ (2 * Fintype.card C.Node * d) * (2 * R + 3) ^ (2 * Fintype.card C.Node * d) := by
      have h1 : (C.famPiece e blk L ε R k p₀ k₀ lab).card ≤ (C.famDecos L R k p₀ k₀).card := by
        unfold famPiece
        exact card_filter_le _ _
      have h2 := C.famDecos_mass_le hL hR k p₀ k₀
      rw [inv_mul_le_iff₀ (by positivity)] at h2
      exact (Nat.cast_le.mpr h1).trans h2
    calc ∑ κ ∈ C.famPiece e blk L ε R k p₀ k₀ lab, ∏ a : C.NeBlock blk,
          (∏ v ∈ C.maskBlock blk a.1, ‖C.nodeWeight L Q κ.1 v‖) *
            (ν a.1 ^ ((C.maskBlock blk a.1).card - 1))⁻¹
        ≤ ∑ _κ ∈ C.famPiece e blk L ε R k p₀ k₀ lab,
          max BQ 1 ^ Fintype.card C.Node * C.famWeight blk ν * ∏ a : C.NeBlock blk, ν a.1 :=
          sum_le_sum fun κ _ ↦ C.prod_retainWeight_le hν hBQ κ.1
      _ = ((C.famPiece e blk L ε R k p₀ k₀ lab).card : ℝ) *
          (max BQ 1 ^ Fintype.card C.Node * C.famWeight blk ν * ∏ a : C.NeBlock blk, ν a.1) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (L ^ (2 * Fintype.card C.Node * d) * (2 * R + 3) ^ (2 * Fintype.card C.Node * d)) *
          (max BQ 1 ^ Fintype.card C.Node * C.famWeight blk ν * ∏ a : C.NeBlock blk, ν a.1) :=
          mul_le_mul_of_nonneg_right hcardS (by positivity)
      _ = L ^ (2 * Fintype.card C.Node * d) *
          ((2 * R + 3) ^ (2 * d) * max BQ 1) ^ Fintype.card C.Node * C.famWeight blk ν *
            ∏ a : C.NeBlock blk, ν a.1 := by
          rw [mul_pow, ← pow_mul, show 2 * d * Fintype.card C.Node =
            2 * Fintype.card C.Node * d by ring]
          ring
      _ ≤ L ^ (2 * Fintype.card C.Node * d) * Λ₂ ^ Fintype.card C.Node * C.famWeight blk ν *
            ∏ a : C.NeBlock blk, ν a.1 := by
          gcongr
  have hmain := FlowerXi.lintegral_sum_blocks_le_eps (ι := C.NeBlock blk)
    (ν := fun a ↦ ν a.1) (fun a ↦ hν a.1 a.2) hε' hε'1 hγ hB0
    (C.famPiece e blk L ε R k p₀ k₀ lab) (fun a κ x ↦ C.blockF e blk L ε ν Q a.1 κ.1 x)
    (fun a κ _ x ↦ C.blockF_nonneg e blk L ε ν Q a.1 κ.1 x) hcentral
    (fun a κ ↦ (∏ v ∈ C.maskBlock blk a.1, ‖C.nodeWeight L Q κ.1 v‖) *
        (ν a.1 ^ ((C.maskBlock blk a.1).card - 1))⁻¹)
    (fun a κ _ ↦ mul_nonneg (prod_nonneg fun _ _ ↦ norm_nonneg _)
      (inv_nonneg.mpr (pow_nonneg (hν a.1 a.2).le _)))
    (fun a κ ↦ ε⁻¹ * C.maskPhase L blk κ.1 e a.2.choose) hretain hwsum
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  have hcard : Fintype.card (C.NeBlock blk) ≤ 4 :=
    (Fintype.card_subtype_le _).trans (by simp)
  have hε0 : 0 ≤ ε' ^ (1 / (40 * (P : ℝ)) / 4 * (C.flowerComplexity e blk lab : ℝ)) := by
    positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (FlowerXi.xiGainConst_mono hcard) hB0) hε0

/-- **The decoration sum of the masses** (summed over all classes): for any set `D` of decorations
in the flower fibre,
`∑_{κ ∈ D} ∏_a m_a(κ) ≤ X₄ (L^{2nd} Λ₂^n W) · flowerWeight(h ↦ ε^{(θ/4)h})`; the non-admissible
classes are empty (`famPiece_eq_empty`). -/
theorem sum_prod_blockMass_le (he : e ∈ C.compatibleOrders) (hd : 0 < d) {L ε ε' : ℝ}
    (hL : 1 ≤ L) (hε : 0 < ε) (hεε' : ε ≤ ε') (hε'1 : ε' ≤ 1) (hLε' : 1 / L ≤ Real.sqrt ε')
    {P : ℕ}
    (hP : 5 * d + 1 ≤ P) {Q : Fin 2 → Multiplier d} {BQ : ℝ} (hBQ : ∀ η, ‖Q η‖ ≤ BQ)
    {K : Fin 2 → ℝ≥0} (hK : ∀ η, LipschitzWith (K η) fun p ↦ Q η p)
    (hQint : ∀ η, Integrable fun p ↦ Q η p) {R : ℝ} (hR : 0 ≤ R)
    (hn : 1 ≤ Fintype.card C.Node) {q : ℕ}
    (hpin : (univ.filter fun a : Fin (Fintype.card C.Node) ↦ blk (e a) = none).card ≤ q)
    {ν : Fin 4 → ℝ} (hν : ∀ a, (C.maskBlock blk a).Nonempty → 0 < ν a) {Ctr : ℝ}
    (hCtr : ∀ w, blk w ≠ none → C.neutralConst d P Q BQ K w ≤ Ctr)
    (hgood : ∀ w b, blk w = some b → ∀ q' ≤ 5 * d,
      goodConst L ε (ν b) P BQ ((2 * Fintype.card C.Node + 1) * ⌈R * L⌉) q' ≤ ε' ^ (1 / 4 : ℝ))
    {Λ₂ : ℝ} (hΛ₂ : FlowerCutRank.flowerClassConst d q R Ctr BQ ≤ Λ₂)
    (hΛ₂' : (2 * R + 3) ^ (2 * d) * max BQ 1 ≤ Λ₂)
    (k : Fin d → ℤ) (p₀ : C.PosLeaf) (k₀ : Fin d → ℤ) (D : Finset (C.Decorations d k))
    (hD : D ⊆ C.famDecos L R k p₀ k₀) :
    ∑ κ ∈ D, ∏ a : Fin 4, blockMass (ν a) (C.maskBlock blk a)
        (fun w ↦ ε⁻¹ * C.maskPhase L blk κ.1 e w) (fun w ↦ ‖C.nodeWeight L Q κ.1 w‖) ≤
      ENNReal.ofReal (FlowerXi.xiGainConst 4 *
        (L ^ (2 * Fintype.card C.Node * d) * Λ₂ ^ Fintype.card C.Node * C.famWeight blk ν) *
        C.flowerWeight e blk (fun h ↦ ε' ^ (1 / (40 * (P : ℝ)) / 4 * (h : ℝ)))) := by
  classical
  have hν' : ∀ w b, blk w = some b → 0 < ν b := fun w b hw ↦ hν b ⟨w, mem_maskBlock.mpr hw⟩
  have hε' : 0 < ε' := hε.trans_le hεε'
  have hL0 : 0 < L := by linarith
  have hW0 : 0 ≤ C.famWeight blk ν := (famWeight_pos hν').le
  have hΛ₂0 : 0 ≤ Λ₂ := le_trans (by positivity) hΛ₂'
  set A : ℝ := FlowerXi.xiGainConst 4 *
    (L ^ (2 * Fintype.card C.Node * d) * Λ₂ ^ Fintype.card C.Node * C.famWeight blk ν) with hA
  have hA0 : 0 ≤ A := mul_nonneg (FlowerXi.xiGainConst_nonneg 4) (by positivity)
  set G : C.Decorations d k → ENNReal := fun κ ↦ ∏ a : Fin 4, blockMass (ν a) (C.maskBlock blk a)
    (fun w ↦ ε⁻¹ * C.maskPhase L blk κ.1 e w) (fun w ↦ ‖C.nodeWeight L Q κ.1 w‖) with hG
  -- the partition into classes
  have hpart : ∑ κ ∈ C.famDecos L R k p₀ k₀, G κ =
      ∑ lab ∈ C.famLabels blk, ∑ κ ∈ C.famPiece e blk L ε R k p₀ k₀ lab, G κ := by
    have hmaps : ∀ κ ∈ C.famDecos L R k p₀ k₀, C.famLabOf e blk L ε κ ∈ C.famLabels blk := by
      intro κ _
      simp only [famLabels, mem_filter, mem_univ, true_and]
      intro w hw
      simp [famLabOf, hw]
    rw [← sum_fiberwise_of_maps_to hmaps]
    exact sum_congr rfl fun lab hlab ↦ by rw [famPiece_eq_filter hlab]
  have hclass : ∀ lab ∈ C.famLabels blk,
      ∑ κ ∈ C.famPiece e blk L ε R k p₀ k₀ lab, G κ ≤
        ENNReal.ofReal (A * (if ∀ w, blk w ≠ none → lab w = true → C.IsDeg e w then
          ε' ^ (1 / (40 * (P : ℝ)) / 4 * (C.flowerComplexity e blk lab : ℝ)) else 0)) := by
    intro lab _
    split_ifs with hadm
    · exact sum_famPiece_prod_blockMass_le he hd hL hε hεε' hε'1 hLε' hP hBQ hK hQint hR hn hpin
        hν hCtr hgood hΛ₂ hΛ₂' k p₀ k₀ lab
    · push Not at hadm
      obtain ⟨w, hw, hl, hdeg⟩ := hadm
      rw [famPiece_eq_empty hw hl hdeg, sum_empty]
      exact zero_le
  calc ∑ κ ∈ D, G κ ≤ ∑ κ ∈ C.famDecos L R k p₀ k₀, G κ := sum_le_sum_of_subset hD
    _ = ∑ lab ∈ C.famLabels blk, ∑ κ ∈ C.famPiece e blk L ε R k p₀ k₀ lab, G κ := hpart
    _ ≤ ∑ lab ∈ C.famLabels blk, ENNReal.ofReal (A *
          (if ∀ w, blk w ≠ none → lab w = true → C.IsDeg e w then
            ε' ^ (1 / (40 * (P : ℝ)) / 4 * (C.flowerComplexity e blk lab : ℝ)) else 0)) :=
        sum_le_sum hclass
    _ = ENNReal.ofReal (∑ lab ∈ C.famLabels blk, A *
          (if ∀ w, blk w ≠ none → lab w = true → C.IsDeg e w then
            ε' ^ (1 / (40 * (P : ℝ)) / 4 * (C.flowerComplexity e blk lab : ℝ)) else 0)) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun lab _ ↦ mul_nonneg hA0 (by split_ifs <;> positivity)]
    _ = _ := by
        rw [← mul_sum]
        rfl

end Couple

end WaveTurbulence

