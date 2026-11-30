/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.FlowerOrderedKernel
public import WaveTurbulence.FlowerCutRankMask

/-!
# The ordered flower kernels in the masked node layer

A step of the library's proof of Proposition 3.24 (flower-kernel estimate): the identification of
the majorant of `FlowerOrderedKernel` (segmented phases `segPhase`, block masses) with the masked
node layer of `FlowerCutRankMask` (`Couple.maskPhase`, `Couple.maskFactor`):

* `FlowerCouple.concatOrder ρ₀ ρ₁`: the concatenation of `ρ₀ ∈ 𝕄(𝒩(T₀))` and `ρ₁ ∈ 𝕄(𝒩(T₁))`,
  a compatible order of `𝒩(C)` (`concatOrder_mem_compatibleOrders`);
* `FlowerCouple.blockMask`: `some 0, some 1, some 2, some 3` on `𝒩^{>_{ρ₀}}(T₀)`, `𝒩^{<_{ρ₀}}(T₀)`,
  `𝒩^{>_{ρ₁}}(T₁)`, `𝒩^{<_{ρ₁}}(T₁)` (with the Fourier variables `ξ₁, …, ξ₄` of the four resolvent
  integrals), `none` at the pinned nodes; `blockDamping δ` the dampings `ν = (block size)/δ`;
* `maskPhase_inl`, `maskPhase_inr`: at a block node, `maskPhase = segPhase` (the segmented phase
  `ω^ρ_𝔫`);
* `pieceMass_mul_pieceMass_eq_prod_blockMass`: the product of the two tree masses is the product of
  the four block masses, with the masked tails;
* `pinnedMass_eq_prod_blockMass`, `rootPinnedMass_eq_prod_blockMass`: the masses in the masked
  form.

Everything is generic in the integrated-node predicates `P₀, P₁`, so it covers both `𝒢_C` (all
nodes but `P(𝔣_i)`) and `𝒢'_C` (also without the roots, which then get `blk = none`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Complex
open scoped Real

namespace WaveTurbulence

open Torus

namespace FlowerCouple

open PinnedSimplex FlowerMajorant

variable {N m₁ m₂ : ℕ} {η η' : Fin 2} {ι : ℤˣ} (C : FlowerCouple N m₁ m₂ η η' ι) {d : ℕ}

/-! ### The concatenated order -/

/-- The concatenation `ρ₀ ρ₁` of two node-time orders: an enumeration of
`𝒩(C) = 𝒩(T₀) ⊔ 𝒩(T₁)` listing all of `𝒩(T₀)` (in the order `ρ₀`) before `𝒩(T₁)` (in `ρ₁`). -/
def concatOrder (ρ₀ : Fin (Fintype.card ↥C.T₀.toTree.nodeSet) ≃ ↥C.T₀.toTree.nodeSet)
    (ρ₁ : Fin (Fintype.card ↥C.T₁.toTree.nodeSet) ≃ ↥C.T₁.toTree.nodeSet) :
    Fin (Fintype.card C.toCouple.Node) ≃ C.toCouple.Node :=
  (finCongr Fintype.card_sum).trans (finSumFinEquiv.symm.trans (Equiv.sumCongr ρ₀ ρ₁))

variable {C}
variable (ρ₀ : Fin (Fintype.card ↥C.T₀.toTree.nodeSet) ≃ ↥C.T₀.toTree.nodeSet)
  (ρ₁ : Fin (Fintype.card ↥C.T₁.toTree.nodeSet) ≃ ↥C.T₁.toTree.nodeSet)

theorem concatOrder_symm_inl_val (v : ↥C.T₀.toTree.nodeSet) :
    (((C.concatOrder ρ₀ ρ₁).symm (Sum.inl v) : Fin _) : ℕ) = ρ₀.symm v := by
  rfl

theorem concatOrder_symm_inr_val (v : ↥C.T₁.toTree.nodeSet) :
    (((C.concatOrder ρ₀ ρ₁).symm (Sum.inr v) : Fin _) : ℕ) =
      Fintype.card ↥C.T₀.toTree.nodeSet + ρ₁.symm v := by
  rfl

theorem concatOrder_symm_inl_le_iff (v w : ↥C.T₀.toTree.nodeSet) :
    (C.concatOrder ρ₀ ρ₁).symm (Sum.inl v) ≤ (C.concatOrder ρ₀ ρ₁).symm (Sum.inl w) ↔
      ρ₀.symm v ≤ ρ₀.symm w := by
  rw [Fin.le_iff_val_le_val, Fin.le_iff_val_le_val, concatOrder_symm_inl_val,
    concatOrder_symm_inl_val]

theorem concatOrder_symm_inr_le_iff (v w : ↥C.T₁.toTree.nodeSet) :
    (C.concatOrder ρ₀ ρ₁).symm (Sum.inr v) ≤ (C.concatOrder ρ₀ ρ₁).symm (Sum.inr w) ↔
      ρ₁.symm v ≤ ρ₁.symm w := by
  rw [Fin.le_iff_val_le_val, Fin.le_iff_val_le_val, concatOrder_symm_inr_val,
    concatOrder_symm_inr_val, Nat.add_le_add_iff_left]

/-- The concatenation of compatible orders is a compatible order of `𝒩(C)`. -/
theorem concatOrder_mem_compatibleOrders {ρ₀ ρ₁} (h₀ : ρ₀ ∈ linExt C.T₀.toTree.nodeLE)
    (h₁ : ρ₁ ∈ linExt C.T₁.toTree.nodeLE) :
    C.concatOrder ρ₀ ρ₁ ∈ C.toCouple.compatibleOrders := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rintro (a | a) (b | b) hab
  · exact (concatOrder_symm_inl_le_iff ρ₀ ρ₁ a b).2 ((Finset.mem_filter.mp h₀).2 a b hab)
  · exact hab.elim
  · exact hab.elim
  · exact (concatOrder_symm_inr_le_iff ρ₀ ρ₁ a b).2 ((Finset.mem_filter.mp h₁).2 a b hab)

/-! ### The block mask and the dampings -/

variable (ñ₀ : ↥C.T₀.toTree.nodeSet) (P₀ : ↥C.T₀.toTree.nodeSet → Prop) [DecidablePred P₀]
  (ñ₁ : ↥C.T₁.toTree.nodeSet) (P₁ : ↥C.T₁.toTree.nodeSet → Prop) [DecidablePred P₁]

/-- The block mask: `some 0` on `𝒩^{>_{ρ₀}}(T₀)`, `some 1` on `𝒩^{<_{ρ₀}}(T₀)`, `some 2` on
`𝒩^{>_{ρ₁}}(T₁)`, `some 3` on `𝒩^{<_{ρ₁}}(T₁)` (blocks of the integrated nodes `P_i`, around the
pinned nodes `ñ_i`), `none` elsewhere (the pinned nodes). -/
def blockMask : C.toCouple.Node → Option (Fin 4) :=
  Sum.elim
    (fun v : ↥C.T₀.toTree.nodeSet ↦ if v ∈ upperBlock ñ₀ P₀ ρ₀ then some 0
      else if v ∈ lowerBlock ñ₀ P₀ ρ₀ then some 1 else none)
    (fun v : ↥C.T₁.toTree.nodeSet ↦ if v ∈ upperBlock ñ₁ P₁ ρ₁ then some 2
      else if v ∈ lowerBlock ñ₁ P₁ ρ₁ then some 3 else none)

/-- The dampings `ν_a = (size of block a)/δ`, `a = 0, 1, 2, 3`. -/
def blockDamping (δ : ℝ) : Fin 4 → ℝ :=
  ![(upperBlock ñ₀ P₀ ρ₀).card / δ, (lowerBlock ñ₀ P₀ ρ₀).card / δ,
    (upperBlock ñ₁ P₁ ρ₁).card / δ, (lowerBlock ñ₁ P₁ ρ₁).card / δ]

/-- The four blocks as finsets of `𝒩(C)`. -/
def blockSet : Fin 4 → Finset C.toCouple.Node :=
  ![(upperBlock ñ₀ P₀ ρ₀).map ⟨Sum.inl, Sum.inl_injective⟩,
    (lowerBlock ñ₀ P₀ ρ₀).map ⟨Sum.inl, Sum.inl_injective⟩,
    (upperBlock ñ₁ P₁ ρ₁).map ⟨Sum.inr, Sum.inr_injective⟩,
    (lowerBlock ñ₁ P₁ ρ₁).map ⟨Sum.inr, Sum.inr_injective⟩]

section Lemmas

variable {ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁}

theorem blockMask_inl_eq_zero_iff (w : ↥C.T₀.toTree.nodeSet) :
    blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ (Sum.inl w) = some 0 ↔ w ∈ upperBlock ñ₀ P₀ ρ₀ := by
  change (if w ∈ upperBlock ñ₀ P₀ ρ₀ then some 0
      else if w ∈ lowerBlock ñ₀ P₀ ρ₀ then some 1 else none) = some (0 : Fin 4) ↔ _
  split_ifs with h1 h2 <;> simp_all

theorem blockMask_inl_eq_one_iff (w : ↥C.T₀.toTree.nodeSet) :
    blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ (Sum.inl w) = some 1 ↔ w ∈ lowerBlock ñ₀ P₀ ρ₀ := by
  change (if w ∈ upperBlock ñ₀ P₀ ρ₀ then some 0
      else if w ∈ lowerBlock ñ₀ P₀ ρ₀ then some 1 else none) = some (1 : Fin 4) ↔ _
  split_ifs with h1 h2
  · simp only [Option.some.injEq, Fin.reduceEq, false_iff]
    intro h
    simp only [upperBlock, lowerBlock, Finset.mem_filter] at h1 h
    exact absurd (h.2.2.trans h1.2.2) (lt_irrefl _)
  · simp [h2]
  · simp [h2]

theorem blockMask_inr_eq_two_iff (w : ↥C.T₁.toTree.nodeSet) :
    blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ (Sum.inr w) = some 2 ↔ w ∈ upperBlock ñ₁ P₁ ρ₁ := by
  change (if w ∈ upperBlock ñ₁ P₁ ρ₁ then some 2
      else if w ∈ lowerBlock ñ₁ P₁ ρ₁ then some 3 else none) = some (2 : Fin 4) ↔ _
  split_ifs with h1 h2 <;> simp_all

theorem blockMask_inr_eq_three_iff (w : ↥C.T₁.toTree.nodeSet) :
    blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ (Sum.inr w) = some 3 ↔ w ∈ lowerBlock ñ₁ P₁ ρ₁ := by
  change (if w ∈ upperBlock ñ₁ P₁ ρ₁ then some 2
      else if w ∈ lowerBlock ñ₁ P₁ ρ₁ then some 3 else none) = some (3 : Fin 4) ↔ _
  split_ifs with h1 h2
  · simp only [Option.some.injEq, Fin.reduceEq, false_iff]
    intro h
    simp only [upperBlock, lowerBlock, Finset.mem_filter] at h1 h
    exact absurd (h.2.2.trans h1.2.2) (lt_irrefl _)
  · simp [h2]
  · simp [h2]

theorem blockMask_inl_ne_inr (v : ↥C.T₀.toTree.nodeSet) (w : ↥C.T₁.toTree.nodeSet)
    (hv : blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ (Sum.inl v) ≠ none) :
    blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ (Sum.inr w) ≠ blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ (Sum.inl v) := by
  change (if v ∈ upperBlock ñ₀ P₀ ρ₀ then some 0
      else if v ∈ lowerBlock ñ₀ P₀ ρ₀ then some 1 else none) ≠ (none : Option (Fin 4)) at hv
  change (if w ∈ upperBlock ñ₁ P₁ ρ₁ then some 2
      else if w ∈ lowerBlock ñ₁ P₁ ρ₁ then some 3 else none) ≠
    (if v ∈ upperBlock ñ₀ P₀ ρ₀ then some (0 : Fin 4)
      else if v ∈ lowerBlock ñ₀ P₀ ρ₀ then some 1 else none)
  split_ifs at hv ⊢ <;> simp_all

theorem maskAux_mem_upper_or_lower {ñ : ↥C.T₀.toTree.nodeSet} {P : ↥C.T₀.toTree.nodeSet → Prop}
    [DecidablePred P] (hñ : ¬ P ñ) {e : Fin (Fintype.card ↥C.T₀.toTree.nodeSet) ≃ _}
    {v : ↥C.T₀.toTree.nodeSet} (hv : P v) :
    v ∈ upperBlock ñ P e ∨ v ∈ lowerBlock ñ P e := by
  have hne : e.symm v ≠ e.symm ñ := fun h ↦ hñ (e.symm.injective h ▸ hv)
  simp only [upperBlock, lowerBlock, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hne.lt_or_gt with h | h
  · exact Or.inr ⟨hv, h⟩
  · exact Or.inl ⟨hv, h⟩

theorem maskAux_mem_upper_or_lower₁ {ñ : ↥C.T₁.toTree.nodeSet} {P : ↥C.T₁.toTree.nodeSet → Prop}
    [DecidablePred P] (hñ : ¬ P ñ) {e : Fin (Fintype.card ↥C.T₁.toTree.nodeSet) ≃ _}
    {v : ↥C.T₁.toTree.nodeSet} (hv : P v) :
    v ∈ upperBlock ñ P e ∨ v ∈ lowerBlock ñ P e := by
  have hne : e.symm v ≠ e.symm ñ := fun h ↦ hñ (e.symm.injective h ▸ hv)
  simp only [upperBlock, lowerBlock, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hne.lt_or_gt with h | h
  · exact Or.inr ⟨hv, h⟩
  · exact Or.inl ⟨hv, h⟩

end Lemmas

/-! ### Segmented phase = masked phase -/

set_option linter.unusedDecidableInType false in
/-- A tail sum over one tree restricted to a block, as a sum over all nodes of that tree. -/
theorem maskAux_sum_ite_and {α : Type*} [Fintype α] [DecidableEq α] (B : Finset α) (c : α → Prop)
    [DecidablePred c] (m : α → Prop) [DecidablePred m] (hm : ∀ w, m w ↔ w ∈ B) (f : α → ℝ) :
    ∑ w, (if c w ∧ m w then f w else 0) = ∑ w ∈ B, if c w then f w else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hm]
  exact and_comm

variable {ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁}

/-- **Segmented phase = masked phase** at a node of `T₀` in one of its two blocks. -/
theorem maskPhase_inl (L : ℝ) (κ : C.toCouple.Decoration d) (hñ₀ : ¬ P₀ ñ₀)
    {v : ↥C.T₀.toTree.nodeSet} (hv : P₀ v) :
    C.toCouple.maskPhase L (blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁) κ (C.concatOrder ρ₀ ρ₁) (Sum.inl v) =
      segPhase ñ₀ P₀ ρ₀ (fun w ↦ C.signedRes L κ (Sum.inl w)) v := by
  have hnone : blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ (Sum.inl v) ≠ none := by
    rcases maskAux_mem_upper_or_lower (e := ρ₀) hñ₀ hv with h | h
    · rw [(blockMask_inl_eq_zero_iff v).2 h]; simp
    · rw [(blockMask_inl_eq_one_iff v).2 h]; simp
  rw [Couple.maskPhase, Fintype.sum_sum_type]
  have hr : ∑ w : ↥C.toCouple.T'.nodeSet,
      (if (C.concatOrder ρ₀ ρ₁).symm (Sum.inl v) ≤ (C.concatOrder ρ₀ ρ₁).symm (Sum.inr w) ∧
          blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ (Sum.inr w) = blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ (Sum.inl v) then
        ((C.toCouple.nodeSign (Sum.inr w) : ℤ) : ℝ) * C.toCouple.nodeResonance L κ (Sum.inr w)
      else 0) = 0 :=
    Finset.sum_eq_zero fun w _ ↦ ite_eq_right fun h ↦ blockMask_inl_ne_inr v w hnone h.2
  rw [hr, add_zero]
  rcases maskAux_mem_upper_or_lower (e := ρ₀) hñ₀ hv with h | h
  · rw [segPhase_of_mem_upperBlock ρ₀ _ h, tailIn, (blockMask_inl_eq_zero_iff v).2 h]
    refine (maskAux_sum_ite_and (upperBlock ñ₀ P₀ ρ₀) _ _ (blockMask_inl_eq_zero_iff) _).trans ?_
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [concatOrder_symm_inl_le_iff, signedRes]
  · rw [segPhase_of_mem_lowerBlock ρ₀ _ h, tailIn, (blockMask_inl_eq_one_iff v).2 h]
    refine (maskAux_sum_ite_and (lowerBlock ñ₀ P₀ ρ₀) _ _ (blockMask_inl_eq_one_iff) _).trans ?_
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [concatOrder_symm_inl_le_iff, signedRes]

theorem blockMask_inr_ne_inl (v : ↥C.T₁.toTree.nodeSet) (w : ↥C.T₀.toTree.nodeSet)
    (hv : blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ (Sum.inr v) ≠ none) :
    blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ (Sum.inl w) ≠ blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ (Sum.inr v) := by
  change (if v ∈ upperBlock ñ₁ P₁ ρ₁ then some 2
      else if v ∈ lowerBlock ñ₁ P₁ ρ₁ then some 3 else none) ≠ (none : Option (Fin 4)) at hv
  change (if w ∈ upperBlock ñ₀ P₀ ρ₀ then some 0
      else if w ∈ lowerBlock ñ₀ P₀ ρ₀ then some 1 else none) ≠
    (if v ∈ upperBlock ñ₁ P₁ ρ₁ then some (2 : Fin 4)
      else if v ∈ lowerBlock ñ₁ P₁ ρ₁ then some 3 else none)
  split_ifs at hv ⊢ <;> simp_all

/-- **Segmented phase = masked phase** at a node of `T₁` in one of its two blocks. -/
theorem maskPhase_inr (L : ℝ) (κ : C.toCouple.Decoration d) (hñ₁ : ¬ P₁ ñ₁)
    {v : ↥C.T₁.toTree.nodeSet} (hv : P₁ v) :
    C.toCouple.maskPhase L (blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁) κ (C.concatOrder ρ₀ ρ₁) (Sum.inr v) =
      segPhase ñ₁ P₁ ρ₁ (fun w ↦ C.signedRes L κ (Sum.inr w)) v := by
  have hnone : blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ (Sum.inr v) ≠ none := by
    rcases maskAux_mem_upper_or_lower₁ (e := ρ₁) hñ₁ hv with h | h
    · rw [(blockMask_inr_eq_two_iff v).2 h]; simp
    · rw [(blockMask_inr_eq_three_iff v).2 h]; simp
  rw [Couple.maskPhase, Fintype.sum_sum_type]
  have hl : ∑ w : ↥C.toCouple.T.nodeSet,
      (if (C.concatOrder ρ₀ ρ₁).symm (Sum.inr v) ≤ (C.concatOrder ρ₀ ρ₁).symm (Sum.inl w) ∧
          blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ (Sum.inl w) = blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ (Sum.inr v) then
        ((C.toCouple.nodeSign (Sum.inl w) : ℤ) : ℝ) * C.toCouple.nodeResonance L κ (Sum.inl w)
      else 0) = 0 :=
    Finset.sum_eq_zero fun w _ ↦ ite_eq_right fun h ↦ blockMask_inr_ne_inl v w hnone h.2
  rw [hl, zero_add]
  rcases maskAux_mem_upper_or_lower₁ (e := ρ₁) hñ₁ hv with h | h
  · rw [segPhase_of_mem_upperBlock ρ₁ _ h, tailIn, (blockMask_inr_eq_two_iff v).2 h]
    refine (maskAux_sum_ite_and (upperBlock ñ₁ P₁ ρ₁) _ _ (blockMask_inr_eq_two_iff) _).trans ?_
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [concatOrder_symm_inr_le_iff, signedRes]
  · rw [segPhase_of_mem_lowerBlock ρ₁ _ h, tailIn, (blockMask_inr_eq_three_iff v).2 h]
    refine (maskAux_sum_ite_and (lowerBlock ñ₁ P₁ ρ₁) _ _ (blockMask_inr_eq_three_iff) _).trans ?_
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [concatOrder_symm_inr_le_iff, signedRes]

theorem blockMask_inl_cases (v : ↥C.T₀.toTree.nodeSet) :
    blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ (Sum.inl v) = some 0 ∨
      blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ (Sum.inl v) = some 1 ∨
        blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ (Sum.inl v) = none := by
  by_cases h0 : v ∈ upperBlock ñ₀ P₀ ρ₀
  · exact Or.inl ((blockMask_inl_eq_zero_iff v).2 h0)
  by_cases h1 : v ∈ lowerBlock ñ₀ P₀ ρ₀
  · exact Or.inr (Or.inl ((blockMask_inl_eq_one_iff v).2 h1))
  refine Or.inr (Or.inr ?_)
  change (if v ∈ upperBlock ñ₀ P₀ ρ₀ then some (0 : Fin 4)
      else if v ∈ lowerBlock ñ₀ P₀ ρ₀ then some 1 else none) = none
  rw [ite_eq_right h0, ite_eq_right h1]

theorem blockMask_inr_cases (v : ↥C.T₁.toTree.nodeSet) :
    blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ (Sum.inr v) = some 2 ∨
      blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ (Sum.inr v) = some 3 ∨
        blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ (Sum.inr v) = none := by
  by_cases h0 : v ∈ upperBlock ñ₁ P₁ ρ₁
  · exact Or.inl ((blockMask_inr_eq_two_iff v).2 h0)
  by_cases h1 : v ∈ lowerBlock ñ₁ P₁ ρ₁
  · exact Or.inr (Or.inl ((blockMask_inr_eq_three_iff v).2 h1))
  refine Or.inr (Or.inr ?_)
  change (if v ∈ upperBlock ñ₁ P₁ ρ₁ then some (2 : Fin 4)
      else if v ∈ lowerBlock ñ₁ P₁ ρ₁ then some 3 else none) = none
  rw [ite_eq_right h0, ite_eq_right h1]

/-- The nodes of `blockSet a` have mask `some a`. -/
theorem blockMask_of_mem_blockSet {a : Fin 4} {w : C.toCouple.Node}
    (hw : w ∈ blockSet ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ a) : blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ w = some a := by
  fin_cases a
  · change w ∈ (upperBlock ñ₀ P₀ ρ₀).map ⟨Sum.inl, Sum.inl_injective⟩ at hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
    exact (blockMask_inl_eq_zero_iff v).2 hv
  · change w ∈ (lowerBlock ñ₀ P₀ ρ₀).map ⟨Sum.inl, Sum.inl_injective⟩ at hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
    exact (blockMask_inl_eq_one_iff v).2 hv
  · change w ∈ (upperBlock ñ₁ P₁ ρ₁).map ⟨Sum.inr, Sum.inr_injective⟩ at hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
    exact (blockMask_inr_eq_two_iff v).2 hv
  · change w ∈ (lowerBlock ñ₁ P₁ ρ₁).map ⟨Sum.inr, Sum.inr_injective⟩ at hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
    exact (blockMask_inr_eq_three_iff v).2 hv

/-- **The masses in the masked form**: the product of the two tree masses (segmented phases
`segPhase`) is `∏_{a=0}^{3}` of the block masses over `blockSet a`, with dampings
`blockDamping δ a` and tails `ε^{-1} maskPhase`. -/
theorem pieceMass_mul_pieceMass_eq_prod_blockMass (hñ₀ : ¬ P₀ ñ₀) (hñ₁ : ¬ P₁ ñ₁)
    (ε L δ : ℝ) (Q : Fin 2 → Multiplier d) (κ : C.toCouple.Decoration d) :
    pieceMass ñ₀ P₀ δ ρ₀ ε⁻¹ (fun v ↦ C.signedRes L κ (Sum.inl v))
        (fun v ↦ ‖C.toCouple.nodeWeight L Q κ (Sum.inl v)‖) *
      pieceMass ñ₁ P₁ δ ρ₁ ε⁻¹ (fun v ↦ C.signedRes L κ (Sum.inr v))
        (fun v ↦ ‖C.toCouple.nodeWeight L Q κ (Sum.inr v)‖) =
      ∏ a : Fin 4, blockMass (blockDamping ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ δ a) (blockSet ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ a)
        (fun w ↦ ε⁻¹ * C.toCouple.maskPhase L (blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁) κ
          (C.concatOrder ρ₀ ρ₁) w)
        (fun w ↦ ‖C.toCouple.nodeWeight L Q κ w‖) := by
  have h0 : blockMass (blockDamping ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ δ 0) (blockSet ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ 0)
      (fun w ↦ ε⁻¹ * C.toCouple.maskPhase L (blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁) κ
        (C.concatOrder ρ₀ ρ₁) w) (fun w ↦ ‖C.toCouple.nodeWeight L Q κ w‖) =
      blockMass ((upperBlock ñ₀ P₀ ρ₀).card / δ) (upperBlock ñ₀ P₀ ρ₀)
        (fun v ↦ ε⁻¹ * segPhase ñ₀ P₀ ρ₀ (fun w ↦ C.signedRes L κ (Sum.inl w)) v)
        (fun v ↦ ‖C.toCouple.nodeWeight L Q κ (Sum.inl v)‖) := by
    refine (blockMass_map
      (⟨Sum.inl, Sum.inl_injective⟩ : ↥C.T₀.toTree.nodeSet ↪ C.toCouple.Node)
      ((upperBlock ñ₀ P₀ ρ₀).card / δ) (upperBlock ñ₀ P₀ ρ₀) _ _).trans ?_
    refine blockMass_congr (fun v hv ↦ ?_) (fun _ _ ↦ rfl)
    exact congrArg (ε⁻¹ * ·) (maskPhase_inl L κ hñ₀ (Finset.mem_filter.mp hv).2.1)
  have h1 : blockMass (blockDamping ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ δ 1) (blockSet ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ 1)
      (fun w ↦ ε⁻¹ * C.toCouple.maskPhase L (blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁) κ
        (C.concatOrder ρ₀ ρ₁) w) (fun w ↦ ‖C.toCouple.nodeWeight L Q κ w‖) =
      blockMass ((lowerBlock ñ₀ P₀ ρ₀).card / δ) (lowerBlock ñ₀ P₀ ρ₀)
        (fun v ↦ ε⁻¹ * segPhase ñ₀ P₀ ρ₀ (fun w ↦ C.signedRes L κ (Sum.inl w)) v)
        (fun v ↦ ‖C.toCouple.nodeWeight L Q κ (Sum.inl v)‖) := by
    refine (blockMass_map
      (⟨Sum.inl, Sum.inl_injective⟩ : ↥C.T₀.toTree.nodeSet ↪ C.toCouple.Node)
      ((lowerBlock ñ₀ P₀ ρ₀).card / δ) (lowerBlock ñ₀ P₀ ρ₀) _ _).trans ?_
    refine blockMass_congr (fun v hv ↦ ?_) (fun _ _ ↦ rfl)
    exact congrArg (ε⁻¹ * ·) (maskPhase_inl L κ hñ₀ (Finset.mem_filter.mp hv).2.1)
  have h2 : blockMass (blockDamping ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ δ 2) (blockSet ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ 2)
      (fun w ↦ ε⁻¹ * C.toCouple.maskPhase L (blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁) κ
        (C.concatOrder ρ₀ ρ₁) w) (fun w ↦ ‖C.toCouple.nodeWeight L Q κ w‖) =
      blockMass ((upperBlock ñ₁ P₁ ρ₁).card / δ) (upperBlock ñ₁ P₁ ρ₁)
        (fun v ↦ ε⁻¹ * segPhase ñ₁ P₁ ρ₁ (fun w ↦ C.signedRes L κ (Sum.inr w)) v)
        (fun v ↦ ‖C.toCouple.nodeWeight L Q κ (Sum.inr v)‖) := by
    refine (blockMass_map
      (⟨Sum.inr, Sum.inr_injective⟩ : ↥C.T₁.toTree.nodeSet ↪ C.toCouple.Node)
      ((upperBlock ñ₁ P₁ ρ₁).card / δ) (upperBlock ñ₁ P₁ ρ₁) _ _).trans ?_
    refine blockMass_congr (fun v hv ↦ ?_) (fun _ _ ↦ rfl)
    exact congrArg (ε⁻¹ * ·) (maskPhase_inr L κ hñ₁ (Finset.mem_filter.mp hv).2.1)
  have h3 : blockMass (blockDamping ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ δ 3) (blockSet ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ 3)
      (fun w ↦ ε⁻¹ * C.toCouple.maskPhase L (blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁) κ
        (C.concatOrder ρ₀ ρ₁) w) (fun w ↦ ‖C.toCouple.nodeWeight L Q κ w‖) =
      blockMass ((lowerBlock ñ₁ P₁ ρ₁).card / δ) (lowerBlock ñ₁ P₁ ρ₁)
        (fun v ↦ ε⁻¹ * segPhase ñ₁ P₁ ρ₁ (fun w ↦ C.signedRes L κ (Sum.inr w)) v)
        (fun v ↦ ‖C.toCouple.nodeWeight L Q κ (Sum.inr v)‖) := by
    refine (blockMass_map
      (⟨Sum.inr, Sum.inr_injective⟩ : ↥C.T₁.toTree.nodeSet ↪ C.toCouple.Node)
      ((lowerBlock ñ₁ P₁ ρ₁).card / δ) (lowerBlock ñ₁ P₁ ρ₁) _ _).trans ?_
    refine blockMass_congr (fun v hv ↦ ?_) (fun _ _ ↦ rfl)
    exact congrArg (ε⁻¹ * ·) (maskPhase_inr L κ hñ₁ (Finset.mem_filter.mp hv).2.1)
  rw [Fin.prod_univ_four, h0, h1, h2, h3]
  simp only [pieceMass]
  ring

/-! ### The kernel and derivative-kernel masses -/

/-- `m_C^{ρ₀,ρ₁}(κ)` (`pinnedMass`) in the masked form: blocks of `𝒩(C) ∖ {P(𝔣₀), P(𝔣₁)}`. -/
theorem pinnedMass_eq_prod_blockMass (ε L δ : ℝ) (Q : Fin 2 → Multiplier d) (hm₁ : 1 ≤ m₁)
    (hm₂ : 1 ≤ m₂) (κ : C.toCouple.Decoration d) :
    C.pinnedMass ε L δ Q hm₁ hm₂ ρ₀ ρ₁ κ =
      ∏ a : Fin 4, blockMass
        (blockDamping ρ₀ ρ₁ (C.T₀.flowerParent hm₁) (· ≠ C.T₀.flowerParent hm₁)
          (C.T₁.flowerParent hm₂) (· ≠ C.T₁.flowerParent hm₂) δ a)
        (blockSet ρ₀ ρ₁ (C.T₀.flowerParent hm₁) (· ≠ C.T₀.flowerParent hm₁)
          (C.T₁.flowerParent hm₂) (· ≠ C.T₁.flowerParent hm₂) a)
        (fun w ↦ ε⁻¹ * C.toCouple.maskPhase L
          (blockMask ρ₀ ρ₁ (C.T₀.flowerParent hm₁) (· ≠ C.T₀.flowerParent hm₁)
            (C.T₁.flowerParent hm₂) (· ≠ C.T₁.flowerParent hm₂)) κ (C.concatOrder ρ₀ ρ₁) w)
        (fun w ↦ ‖C.toCouple.nodeWeight L Q κ w‖) :=
  pieceMass_mul_pieceMass_eq_prod_blockMass (fun h ↦ h rfl) (fun h ↦ h rfl) ε L δ Q κ

/-- `m'^{ρ₀,ρ₁}_C(κ)` (`rootPinnedMass`) in the masked form: blocks of
`𝒩(C) ∖ {P(𝔣₀), P(𝔣₁), r_{T₀}, r_{T₁}}`; the roots are masked out, so the masked tails are the
tails `ω^{pin}` with the root term removed. -/
theorem rootPinnedMass_eq_prod_blockMass (ε L δ : ℝ) (Q : Fin 2 → Multiplier d) (hm₁ : 1 ≤ m₁)
    (hm₂ : 1 ≤ m₂) (κ : C.toCouple.Decoration d) :
    C.rootPinnedMass ε L δ Q hm₁ hm₂ ρ₀ ρ₁ κ =
      ∏ a : Fin 4, blockMass
        (blockDamping ρ₀ ρ₁ (C.T₀.flowerParent hm₁)
          (fun v ↦ v ≠ C.T₀.flowerParent hm₁ ∧ v.1 ≠ []) (C.T₁.flowerParent hm₂)
          (fun v ↦ v ≠ C.T₁.flowerParent hm₂ ∧ v.1 ≠ []) δ a)
        (blockSet ρ₀ ρ₁ (C.T₀.flowerParent hm₁) (fun v ↦ v ≠ C.T₀.flowerParent hm₁ ∧ v.1 ≠ [])
          (C.T₁.flowerParent hm₂) (fun v ↦ v ≠ C.T₁.flowerParent hm₂ ∧ v.1 ≠ []) a)
        (fun w ↦ ε⁻¹ * C.toCouple.maskPhase L
          (blockMask ρ₀ ρ₁ (C.T₀.flowerParent hm₁)
            (fun v ↦ v ≠ C.T₀.flowerParent hm₁ ∧ v.1 ≠ []) (C.T₁.flowerParent hm₂)
            (fun v ↦ v ≠ C.T₁.flowerParent hm₂ ∧ v.1 ≠ [])) κ (C.concatOrder ρ₀ ρ₁) w)
        (fun w ↦ ‖C.toCouple.nodeWeight L Q κ w‖) :=
  pieceMass_mul_pieceMass_eq_prod_blockMass (fun h ↦ h.1 rfl) (fun h ↦ h.1 rfl) ε L δ Q κ

end FlowerCouple

end WaveTurbulence
