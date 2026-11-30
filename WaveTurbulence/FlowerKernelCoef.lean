/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.FlowerKernelMass
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The per-couple coefficients of `𝒢_C` and `𝒢'_C`

Part of the library's proof of Proposition 3.24 (flower-kernel estimate), and of the same bound for
the time derivatives of the flower kernels: each flower-couple kernel is bounded by a coefficient
times any bound on the two pinned coefficients `|Q_{P(𝔣₀)}| |Q_{P(𝔣₁)}|` (in the paper this bound
is `𝔮(k_𝔣)²`, as in eq. (3.68)).

* `FlowerCouple.blockSet_eq_maskBlock`, `blockDamping_eq_card_div`: the four blocks of the pair of
  orders `(ρ₀, ρ₁)` are the blocks of the mask `blockMask`, with dampings `ν_a = s_a/δ`.
* `FlowerCouple.ordCoef`: `X₄ L^{2nd} Λ₂^n W(ρ) · flowerWeight(ε^{(θ/4)h})`, the bound of the
  decoration sum of the masses of one pair of orders (`sum_prod_blockMass_flower_le`).
* `FlowerCouple.kernelCoef`, `FlowerCouple.derivCoef`: the coefficients `c_C`, `c'_C` of the core
  lemma `flowerKernel_pinned_bound` (sums over `(ρ₀, ρ₁) ∈ 𝕄(𝒩(T₀)) × 𝕄(𝒩(T₁))`), with the
  order coefficients in the gain base `ε'` (in the application `ε' = ε^{min(1,2β)}`).
* `FlowerCouple.norm_kernel_le_kernelCoef`, `FlowerCouple.norm_derivKernel_le_derivCoef`:
  `|𝒢_C| ≤ c_C B` and `|𝒢'_C| ≤ c'_C B` for every bound `B` on the two pinned coefficients.
-/

@[expose] public section

noncomputable section

open MeasureTheory Complex Finset
open scoped Real NNReal

namespace WaveTurbulence

open Torus

namespace FlowerCouple

open PinnedSimplex FlowerMajorant

variable {N m₁ m₂ : ℕ} {η η' : Fin 2} {ι : ℤˣ} {C : FlowerCouple N m₁ m₂ η η' ι} {d : ℕ}

section Blocks

variable {ρ₀ : Fin (Fintype.card ↥C.T₀.toTree.nodeSet) ≃ ↥C.T₀.toTree.nodeSet}
  {ρ₁ : Fin (Fintype.card ↥C.T₁.toTree.nodeSet) ≃ ↥C.T₁.toTree.nodeSet}
  {ñ₀ : ↥C.T₀.toTree.nodeSet} {P₀ : ↥C.T₀.toTree.nodeSet → Prop} [DecidablePred P₀]
  {ñ₁ : ↥C.T₁.toTree.nodeSet} {P₁ : ↥C.T₁.toTree.nodeSet → Prop} [DecidablePred P₁]

theorem kerAux_mem_blockSet_iff {a : Fin 4} {w : C.toCouple.Node} :
    w ∈ blockSet ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ a ↔ blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ w = some a := by
  refine ⟨blockMask_of_mem_blockSet, fun h ↦ ?_⟩
  rcases w with v | v
  · rcases blockMask_inl_cases (ρ₀ := ρ₀) (ρ₁ := ρ₁) (ñ₀ := ñ₀) (P₀ := P₀) (ñ₁ := ñ₁)
      (P₁ := P₁) v with h' | h' | h'
    · rw [h', Option.some.injEq] at h
      subst h
      change Sum.inl v ∈ (upperBlock ñ₀ P₀ ρ₀).map ⟨Sum.inl, Sum.inl_injective⟩
      exact Finset.mem_map_of_mem _ ((blockMask_inl_eq_zero_iff v).1 h')
    · rw [h', Option.some.injEq] at h
      subst h
      change Sum.inl v ∈ (lowerBlock ñ₀ P₀ ρ₀).map ⟨Sum.inl, Sum.inl_injective⟩
      exact Finset.mem_map_of_mem _ ((blockMask_inl_eq_one_iff v).1 h')
    · rw [h'] at h
      exact absurd h (by simp)
  · rcases blockMask_inr_cases (ρ₀ := ρ₀) (ρ₁ := ρ₁) (ñ₀ := ñ₀) (P₀ := P₀) (ñ₁ := ñ₁)
      (P₁ := P₁) v with h' | h' | h'
    · rw [h', Option.some.injEq] at h
      subst h
      change Sum.inr v ∈ (upperBlock ñ₁ P₁ ρ₁).map ⟨Sum.inr, Sum.inr_injective⟩
      exact Finset.mem_map_of_mem _ ((blockMask_inr_eq_two_iff v).1 h')
    · rw [h', Option.some.injEq] at h
      subst h
      change Sum.inr v ∈ (lowerBlock ñ₁ P₁ ρ₁).map ⟨Sum.inr, Sum.inr_injective⟩
      exact Finset.mem_map_of_mem _ ((blockMask_inr_eq_three_iff v).1 h')
    · rw [h'] at h
      exact absurd h (by simp)

/-- The four blocks of `(ρ₀, ρ₁)` are the blocks of the mask. -/
theorem blockSet_eq_maskBlock (a : Fin 4) :
    blockSet ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ a = C.toCouple.maskBlock (blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁) a := by
  ext w
  rw [Couple.mem_maskBlock, kerAux_mem_blockSet_iff]

/-- The dampings are `ν_a = s_a/δ` with `s_a` the size of block `a`. -/
theorem blockDamping_eq_card_div (δ : ℝ) (a : Fin 4) :
    blockDamping ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ δ a =
      ((C.toCouple.maskBlock (blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁) a).card : ℝ) / δ := by
  rw [← blockSet_eq_maskBlock]
  fin_cases a
  · exact congrArg (fun x : ℕ ↦ (x : ℝ) / δ) (card_map _).symm
  · exact congrArg (fun x : ℕ ↦ (x : ℝ) / δ) (card_map _).symm
  · exact congrArg (fun x : ℕ ↦ (x : ℝ) / δ) (card_map _).symm
  · exact congrArg (fun x : ℕ ↦ (x : ℝ) / δ) (card_map _).symm

/-- The pinned nodes of the mask are non-integrated nodes of the two trees: if every
non-integrated node lies in `X`, the mask has at most `|X|` pinned nodes. -/
theorem card_blockMask_none_le (hñ₀ : ¬ P₀ ñ₀) (hñ₁ : ¬ P₁ ñ₁) (X : Finset C.toCouple.Node)
    (hX₀ : ∀ v, ¬ P₀ v → (Sum.inl v : C.toCouple.Node) ∈ X)
    (hX₁ : ∀ v, ¬ P₁ v → (Sum.inr v : C.toCouple.Node) ∈ X) :
    (univ.filter fun w ↦ blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ w = none).card ≤ X.card := by
  refine card_le_card fun w hw ↦ ?_
  have hw' := (mem_filter.mp hw).2
  rcases w with v | v
  · refine hX₀ v fun hv ↦ ?_
    rcases maskAux_mem_upper_or_lower (e := ρ₀) hñ₀ hv with h | h
    · rw [(blockMask_inl_eq_zero_iff v).2 h] at hw'
      exact absurd hw' (by simp)
    · rw [(blockMask_inl_eq_one_iff v).2 h] at hw'
      exact absurd hw' (by simp)
  · refine hX₁ v fun hv ↦ ?_
    rcases maskAux_mem_upper_or_lower₁ (e := ρ₁) hñ₁ hv with h | h
    · rw [(blockMask_inr_eq_two_iff v).2 h] at hw'
      exact absurd hw' (by simp)
    · rw [(blockMask_inr_eq_three_iff v).2 h] at hw'
      exact absurd hw' (by simp)

end Blocks

/-! ### The coefficient of one pair of orders -/

variable (C) in
/-- The coefficient of one pair of orders `(ρ₀, ρ₁)`, for the integrated-node predicates
`P₀, P₁` (`𝒢_C`: all nodes but `P(𝔣_i)`; `𝒢'_C`: also without the roots):
`X₄ (L^{2nd} Λ₂^n W(ρ)) · flowerWeight(ε^{(θ/4)h})`, `θ = 1/(40P)`. -/
def ordCoef (d P : ℕ) (ε L δ Λ₂ : ℝ)
    (ρ₀ : Fin (Fintype.card ↥C.T₀.toTree.nodeSet) ≃ ↥C.T₀.toTree.nodeSet)
    (ρ₁ : Fin (Fintype.card ↥C.T₁.toTree.nodeSet) ≃ ↥C.T₁.toTree.nodeSet)
    (ñ₀ : ↥C.T₀.toTree.nodeSet) (P₀ : ↥C.T₀.toTree.nodeSet → Prop) [DecidablePred P₀]
    (ñ₁ : ↥C.T₁.toTree.nodeSet) (P₁ : ↥C.T₁.toTree.nodeSet → Prop) [DecidablePred P₁] : ℝ :=
  FlowerXi.xiGainConst 4 * (L ^ (2 * Fintype.card C.toCouple.Node * d) *
      Λ₂ ^ Fintype.card C.toCouple.Node *
      C.toCouple.famWeight (blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁) (blockDamping ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ δ)) *
    C.toCouple.flowerWeight (C.concatOrder ρ₀ ρ₁) (blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁)
      (fun h ↦ ε ^ (1 / (40 * (P : ℝ)) / 4 * (h : ℝ)))

section Mass

variable {ρ₀ : Fin (Fintype.card ↥C.T₀.toTree.nodeSet) ≃ ↥C.T₀.toTree.nodeSet}
  {ρ₁ : Fin (Fintype.card ↥C.T₁.toTree.nodeSet) ≃ ↥C.T₁.toTree.nodeSet}
  {ñ₀ : ↥C.T₀.toTree.nodeSet} {P₀ : ↥C.T₀.toTree.nodeSet → Prop} [DecidablePred P₀]
  {ñ₁ : ↥C.T₁.toTree.nodeSet} {P₁ : ↥C.T₁.toTree.nodeSet → Prop} [DecidablePred P₁]

theorem blockDamping_nonneg {δ : ℝ} (hδ : 0 < δ) (a : Fin 4) :
    0 ≤ blockDamping ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ δ a := by
  rw [blockDamping_eq_card_div]
  positivity

theorem ordCoef_nonneg {P : ℕ} {ε L δ Λ₂ : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L) (hδ : 0 < δ)
    (hΛ₂ : 0 ≤ Λ₂) : 0 ≤ C.ordCoef d P ε L δ Λ₂ ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ := by
  have hW : 0 ≤ C.toCouple.famWeight (blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁)
      (blockDamping ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ δ) := by
    rw [Couple.famWeight_eq_prod_maskBlock]
    exact prod_nonneg fun a _ ↦ inv_nonneg.mpr (pow_nonneg (blockDamping_nonneg hδ a) _)
  have hF : 0 ≤ C.toCouple.flowerWeight (C.concatOrder ρ₀ ρ₁) (blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁)
      (fun h ↦ ε ^ (1 / (40 * (P : ℝ)) / 4 * (h : ℝ))) :=
    Couple.flowerWeight_nonneg _ _ _ fun h ↦ by positivity
  unfold ordCoef
  have := FlowerXi.xiGainConst_nonneg 4
  positivity

/-- **The decoration sum of the masses of one pair of orders** (generic integrated-node
predicates): `∑_{κ ∈ 𝒟_{k,k_𝔣}(C), κ(ℒ(C)_+ ∖ {𝔣₀,𝔣₁}) ⊆ B_R} ∏_a m_a(κ) ≤ ordCoef`. -/
theorem sum_prod_blockMass_flower_le
    (hσ : C.σ (Sum.inl C.T₀.flowerLeaf) = Sum.inr C.T₁.flowerLeaf)
    (hρ₀ : ρ₀ ∈ linExt C.T₀.toTree.nodeLE) (hρ₁ : ρ₁ ∈ linExt C.T₁.toTree.nodeLE)
    (hd : 0 < d) {L ε ε' δ : ℝ} (hL : 1 ≤ L) (hε : 0 < ε) (hεε' : ε ≤ ε') (hε'1 : ε' ≤ 1)
    (hLε' : 1 / L ≤ Real.sqrt ε') (hδ : 0 < δ) {P : ℕ} (hP : 5 * d + 1 ≤ P)
    {Q : Fin 2 → Multiplier d} {BQ : ℝ} (hBQ : ∀ η, ‖Q η‖ ≤ BQ)
    {K : Fin 2 → ℝ≥0} (hK : ∀ η, LipschitzWith (K η) fun p ↦ Q η p)
    (hQint : ∀ η, Integrable fun p ↦ Q η p) {R : ℝ} (hR : 0 ≤ R)
    (hn : 1 ≤ Fintype.card C.toCouple.Node) {q : ℕ}
    (hpin : (univ.filter fun w ↦ blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ w = none).card ≤ q) {Ctr : ℝ}
    (hCtr : ∀ w, C.toCouple.neutralConst d P Q BQ K w ≤ Ctr)
    (hgood : ∀ ν', 0 ≤ ν' → ν' ≤ (Fintype.card C.toCouple.Node : ℝ) / δ → ∀ q' ≤ 5 * d,
      Couple.goodConst L ε ν' P BQ ((2 * Fintype.card C.toCouple.Node + 1) * ⌈R * L⌉) q' ≤
        ε' ^ (1 / 4 : ℝ))
    {Λ₂ : ℝ} (hΛ₂ : FlowerCutRank.flowerClassConst d q R Ctr BQ ≤ Λ₂)
    (hΛ₂' : (2 * R + 3) ^ (2 * d) * max BQ 1 ≤ Λ₂) (k k𝔣 : Fin d → ℤ) :
    ∑ κ ∈ C.flowerBoundedDecos L R k k𝔣, ∏ a : Fin 4,
        blockMass (blockDamping ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ δ a) (blockSet ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ a)
          (fun w ↦ ε⁻¹ * C.toCouple.maskPhase L (blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁) κ.1.1
            (C.concatOrder ρ₀ ρ₁) w)
          (fun w ↦ ‖C.toCouple.nodeWeight L Q κ.1.1 w‖) ≤
      ENNReal.ofReal (C.ordCoef d P ε' L δ Λ₂ ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁) := by
  classical
  simp only [blockSet_eq_maskBlock]
  -- the positive flower leaf
  obtain ⟨p₀, sgn, -, -, hs, hp⟩ := Couple.exists_posLeaf_of_σ_eq (C := C.toCouple)
    (d := d) (l₀ := Sum.inl C.T₀.flowerLeaf) (l₁ := Sum.inr C.T₁.flowerLeaf) hσ
  -- (membership in finsets built from `C.toCouple` is only handled through `rw` with the
  -- membership lemmas: elaborating such a membership proof as a term triggers an expensive `whnf`)
  have hD : (C.flowerBoundedDecos L R k k𝔣).map (Function.Embedding.subtype _) ⊆
      C.toCouple.famDecos L R k p₀ (sgn • k𝔣) := by
    intro κ' hκ'
    rw [mem_map] at hκ'
    obtain ⟨κ, hκ, hκe⟩ := hκ'
    rw [C.mem_flowerBoundedDecos hσ] at hκ
    subst hκe
    rw [Couple.mem_famDecos]
    refine ⟨?_, fun p hp' ↦ hκ ⟨p, (hp p hp').1, (hp p hp').2⟩⟩
    simp only [Function.Embedding.coe_subtype]
    rw [hs κ.1.1, κ.2]
  have hν : ∀ a, (C.toCouple.maskBlock (blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁) a).Nonempty →
      0 < blockDamping ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ δ a := fun a ha ↦ by
    rw [blockDamping_eq_card_div]
    have : (0 : ℝ) < (C.toCouple.maskBlock (blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁) a).card := by
      exact_mod_cast ha.card_pos
    positivity
  have hgood' : ∀ w b, blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ w = some b → ∀ q' ≤ 5 * d,
      Couple.goodConst L ε (blockDamping ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ δ b) P BQ
        ((2 * Fintype.card C.toCouple.Node + 1) * ⌈R * L⌉) q' ≤ ε' ^ (1 / 4 : ℝ) := by
    intro w b _ q' hq'
    refine hgood _ (blockDamping_nonneg hδ b) ?_ q' hq'
    rw [blockDamping_eq_card_div]
    gcongr
    exact_mod_cast card_le_univ _
  have hpin' : (univ.filter fun a : Fin (Fintype.card C.toCouple.Node) ↦
      blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ (C.concatOrder ρ₀ ρ₁ a) = none).card ≤ q := by
    rw [Couple.card_filter_none_comp]
    exact hpin
  have hmain := Couple.sum_prod_blockMass_le (concatOrder_mem_compatibleOrders hρ₀ hρ₁) hd hL hε
    hεε' hε'1 hLε' hP hBQ hK hQint hR hn hpin' hν (fun w _ ↦ hCtr w) hgood' hΛ₂ hΛ₂' k p₀ (sgn • k𝔣)
    _ hD
  refine le_trans (le_of_eq ?_) hmain
  rw [sum_map]
  rfl

end Mass

/-! ### The coefficients `c_C` and `c'_C` -/

variable (C) in
/-- **The coefficient `c_C` of `𝒢_C`**: the sum over the pairs of compatible orders of
`ε² L^{-2d(n-1)} e^{n-2} B_M^{2n} · ordCoef(ρ₀, ρ₁)` (integrated nodes: all but `P(𝔣_i)`); the
order coefficients carry the gain base `ε'` (in the application `ε' = ε^{min(1,2β)}`). -/
def kernelCoef (d P : ℕ) (ε ε' L δ Λ₂ BM : ℝ) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) : ℝ :=
  ∑ ρ₀ ∈ linExt C.T₀.toTree.nodeLE, ∑ ρ₁ ∈ linExt C.T₁.toTree.nodeLE,
    ε ^ 2 * (L ^ (2 * d * (Fintype.card C.toCouple.Node - 1)))⁻¹ *
      Real.exp ((Fintype.card C.toCouple.Node : ℝ) - 2) * BM ^ (2 * Fintype.card C.toCouple.Node) *
      C.ordCoef d P ε' L δ Λ₂ ρ₀ ρ₁ (C.T₀.flowerParent hm₁) (· ≠ C.T₀.flowerParent hm₁)
        (C.T₁.flowerParent hm₂) (· ≠ C.T₁.flowerParent hm₂)

variable (C) in
/-- **The coefficient `c'_C` of `𝒢'_C`**: as `kernelCoef`, with the doubly pinned blocks (the roots
are not integrated), `e^{n-4}`, and the factor `B_Q²` for the two root coefficients. -/
def derivCoef (d P : ℕ) (ε ε' L δ Λ₂ BM BQ : ℝ) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) : ℝ :=
  ∑ ρ₀ ∈ linExt C.T₀.toTree.nodeLE, ∑ ρ₁ ∈ linExt C.T₁.toTree.nodeLE,
    ε ^ 2 * (L ^ (2 * d * (Fintype.card C.toCouple.Node - 1)))⁻¹ *
      Real.exp ((Fintype.card C.toCouple.Node : ℝ) - 4) * BM ^ (2 * Fintype.card C.toCouple.Node) *
      (BQ ^ 2 * C.ordCoef d P ε' L δ Λ₂ ρ₀ ρ₁ (C.T₀.flowerParent hm₁)
        (fun v ↦ v ≠ C.T₀.flowerParent hm₁ ∧ v.1 ≠ []) (C.T₁.flowerParent hm₂)
        (fun v ↦ v ≠ C.T₁.flowerParent hm₂ ∧ v.1 ≠ []))

theorem kernelCoef_nonneg {P : ℕ} {ε ε' L δ Λ₂ BM : ℝ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hε' : 0 ≤ ε') (hL : 0 ≤ L) (hδ : 0 < δ) (hΛ₂ : 0 ≤ Λ₂) (hBM : 0 ≤ BM) :
    0 ≤ C.kernelCoef d P ε ε' L δ Λ₂ BM hm₁ hm₂ :=
  sum_nonneg fun ρ₀ _ ↦ sum_nonneg fun ρ₁ _ ↦
    mul_nonneg (by positivity) (ordCoef_nonneg hε' hL hδ hΛ₂)

theorem derivCoef_nonneg {P : ℕ} {ε ε' L δ Λ₂ BM BQ : ℝ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hε' : 0 ≤ ε') (hL : 0 ≤ L) (hδ : 0 < δ) (hΛ₂ : 0 ≤ Λ₂) (hBM : 0 ≤ BM) :
    0 ≤ C.derivCoef d P ε ε' L δ Λ₂ BM BQ hm₁ hm₂ :=
  sum_nonneg fun ρ₀ _ ↦ sum_nonneg fun ρ₁ _ ↦
    mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (ordCoef_nonneg hε' hL hδ hΛ₂))

/-- **`|𝒢_C| ≤ c_C B`** for every bound `B ≥ 0` on `|Q_{P(𝔣₀)}| |Q_{P(𝔣₁)}|` over
`𝒟_{k,k_𝔣}(C)`, `0 ≤ t_𝔣 ≤ t ≤ δ` (by the pinned simplex decomposition, the resolvent identity on
the time blocks and the class bounds). -/
theorem norm_kernel_le_kernelCoef (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hσ : C.σ (Sum.inl C.T₀.flowerLeaf) = Sum.inr C.T₁.flowerLeaf) (hd : 0 < d) {L ε ε' δ : ℝ}
    (hL : 1 ≤ L) (hε : 0 < ε) (hεε' : ε ≤ ε') (hε'1 : ε' ≤ 1) (hLε' : 1 / L ≤ Real.sqrt ε')
    (hδ : 0 < δ) {P : ℕ}
    (hP : 5 * d + 1 ≤ P) {Q : Fin 2 → Multiplier d} {BQ : ℝ} (hBQ : ∀ η, ‖Q η‖ ≤ BQ)
    {K : Fin 2 → ℝ≥0} (hK : ∀ η, LipschitzWith (K η) fun p ↦ Q η p)
    (hQint : ∀ η, Integrable fun p ↦ Q η p) {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ} {R BM : ℝ}
    (hR : 0 ≤ R) (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (hn : 1 ≤ Fintype.card C.toCouple.Node) {Ctr : ℝ}
    (hCtr : ∀ w, C.toCouple.neutralConst d P Q BQ K w ≤ Ctr)
    (hgood : ∀ ν', 0 ≤ ν' → ν' ≤ (Fintype.card C.toCouple.Node : ℝ) / δ → ∀ q' ≤ 5 * d,
      Couple.goodConst L ε ν' P BQ ((2 * Fintype.card C.toCouple.Node + 1) * ⌈R * L⌉) q' ≤
        ε' ^ (1 / 4 : ℝ))
    {Λ₂ : ℝ} (hΛ₂ : FlowerCutRank.flowerClassConst d 2 R Ctr BQ ≤ Λ₂)
    (hΛ₂' : (2 * R + 3) ^ (2 * d) * max BQ 1 ≤ Λ₂) {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (htδ : t ≤ δ) (k k𝔣 : Fin d → ℤ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ κ : C.Decorations d k k𝔣,
      ‖C.toCouple.nodeWeight L Q κ.1.1 (Sum.inl (C.T₀.flowerParent hm₁))‖ *
        ‖C.toCouple.nodeWeight L Q κ.1.1 (Sum.inr (C.T₁.flowerParent hm₂))‖ ≤ B) :
    ‖C.kernel ε L Q M hm₁ hm₂ hσ t s k k𝔣‖ ≤ C.kernelCoef d P ε ε' L δ Λ₂ BM hm₁ hm₂ * B := by
  have : Fact (0 < L) := ⟨by linarith⟩
  have hε' : 0 < ε' := hε.trans_le hεε'
  have hΛ₂0 : 0 ≤ Λ₂ := le_trans (by positivity) hΛ₂'
  rw [C.kernel_eq_sum_orderedKernel ε Q hR hM hm₁ hm₂ hσ hs hst k k𝔣, kernelCoef, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun ρ₀ hρ₀ ↦ ?_)
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun ρ₁ hρ₁ ↦ ?_)
  have hpin : (univ.filter fun w ↦ blockMask ρ₀ ρ₁ (C.T₀.flowerParent hm₁)
      (· ≠ C.T₀.flowerParent hm₁) (C.T₁.flowerParent hm₂) (· ≠ C.T₁.flowerParent hm₂) w =
        none).card ≤ 2 := by
    refine (card_blockMask_none_le (fun h ↦ h rfl) (fun h ↦ h rfl)
      {Sum.inl (C.T₀.flowerParent hm₁), Sum.inr (C.T₁.flowerParent hm₂)} ?_ ?_).trans
      card_le_two
    · intro v hv
      rw [not_not] at hv
      rw [hv]
      exact mem_insert_self _ _
    · intro v hv
      rw [not_not] at hv
      rw [hv]
      exact mem_insert_of_mem (mem_singleton_self _)
  have hmass : ∑ κ ∈ C.flowerBoundedDecos L R k k𝔣, C.pinnedMass ε L δ Q hm₁ hm₂ ρ₀ ρ₁ κ.1.1 ≤
      ENNReal.ofReal (C.ordCoef d P ε' L δ Λ₂ ρ₀ ρ₁ (C.T₀.flowerParent hm₁)
        (· ≠ C.T₀.flowerParent hm₁) (C.T₁.flowerParent hm₂) (· ≠ C.T₁.flowerParent hm₂)) := by
    simp only [pinnedMass_eq_prod_blockMass]
    exact C.sum_prod_blockMass_flower_le hσ hρ₀ hρ₁ hd hL hε hεε' hε'1 hLε' hδ hP hBQ hK hQint hR
      hn hpin hCtr hgood hΛ₂ hΛ₂' k k𝔣
  refine (C.norm_orderedKernel_le_of_mass_le ε Q hR hMb hM hm₁ hm₂ hσ ρ₀ ρ₁ hδ hs hst htδ k k𝔣
    hB0 hB (ordCoef_nonneg hε'.le (by linarith) hδ hΛ₂0) hmass).trans (le_of_eq ?_)
  ring

/-- Each node coefficient is at most `B_Q`. -/
theorem kerAux_norm_nodeWeight_le (L : ℝ) {Q : Fin 2 → Multiplier d} {BQ : ℝ}
    (hBQ : ∀ η, ‖Q η‖ ≤ BQ) (κ : C.toCouple.Decoration d) (w : C.toCouple.Node) :
    ‖C.toCouple.nodeWeight L Q κ w‖ ≤ BQ := by
  rcases w with v | v
  · exact (norm_signedMultiplier_le _ _ _).trans (hBQ _)
  · exact (norm_signedMultiplier_le _ _ _).trans (hBQ _)

/-- **`|𝒢'_C| ≤ c'_C B`** for every bound `B ≥ 0` on `|Q_{P(𝔣₀)}| |Q_{P(𝔣₁)}|` over
`𝒟_{k,k_𝔣}(C)`, `0 ≤ t_𝔣 ≤ t ≤ δ` (the root coefficients are at most `B_Q`). -/
theorem norm_derivKernel_le_derivCoef (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hσ : C.σ (Sum.inl C.T₀.flowerLeaf) = Sum.inr C.T₁.flowerLeaf) (hd : 0 < d) {L ε ε' δ : ℝ}
    (hL : 1 ≤ L) (hε : 0 < ε) (hεε' : ε ≤ ε') (hε'1 : ε' ≤ 1) (hLε' : 1 / L ≤ Real.sqrt ε')
    (hδ : 0 < δ) {P : ℕ}
    (hP : 5 * d + 1 ≤ P) {Q : Fin 2 → Multiplier d} {BQ : ℝ} (hBQ : ∀ η, ‖Q η‖ ≤ BQ)
    {K : Fin 2 → ℝ≥0} (hK : ∀ η, LipschitzWith (K η) fun p ↦ Q η p)
    (hQint : ∀ η, Integrable fun p ↦ Q η p) {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ} {R BM : ℝ}
    (hR : 0 ≤ R) (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (hn : 1 ≤ Fintype.card C.toCouple.Node) {Ctr : ℝ}
    (hCtr : ∀ w, C.toCouple.neutralConst d P Q BQ K w ≤ Ctr)
    (hgood : ∀ ν', 0 ≤ ν' → ν' ≤ (Fintype.card C.toCouple.Node : ℝ) / δ → ∀ q' ≤ 5 * d,
      Couple.goodConst L ε ν' P BQ ((2 * Fintype.card C.toCouple.Node + 1) * ⌈R * L⌉) q' ≤
        ε' ^ (1 / 4 : ℝ))
    {Λ₂ : ℝ} (hΛ₂ : FlowerCutRank.flowerClassConst d 4 R Ctr BQ ≤ Λ₂)
    (hΛ₂' : (2 * R + 3) ^ (2 * d) * max BQ 1 ≤ Λ₂) {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (htδ : t ≤ δ) (k k𝔣 : Fin d → ℤ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ κ : C.Decorations d k k𝔣,
      ‖C.toCouple.nodeWeight L Q κ.1.1 (Sum.inl (C.T₀.flowerParent hm₁))‖ *
        ‖C.toCouple.nodeWeight L Q κ.1.1 (Sum.inr (C.T₁.flowerParent hm₂))‖ ≤ B) :
    ‖C.derivKernel ε L Q M hm₁ hm₂ hσ t s k k𝔣‖ ≤
      C.derivCoef d P ε ε' L δ Λ₂ BM BQ hm₁ hm₂ * B := by
  have : Fact (0 < L) := ⟨by linarith⟩
  have hε' : 0 < ε' := hε.trans_le hεε'
  have hΛ₂0 : 0 ≤ Λ₂ := le_trans (by positivity) hΛ₂'
  have hBQ0 : 0 ≤ BQ := (norm_nonneg _).trans (hBQ 0)
  rw [C.derivKernel_eq_sum_orderedDerivKernel ε Q hR hM hm₁ hm₂ hσ hs hst k k𝔣, derivCoef,
    sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun ρ₀ hρ₀ ↦ ?_)
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun ρ₁ hρ₁ ↦ ?_)
  have hpin : (univ.filter fun w ↦ blockMask ρ₀ ρ₁ (C.T₀.flowerParent hm₁)
      (fun v ↦ v ≠ C.T₀.flowerParent hm₁ ∧ v.1 ≠ []) (C.T₁.flowerParent hm₂)
      (fun v ↦ v ≠ C.T₁.flowerParent hm₂ ∧ v.1 ≠ []) w = none).card ≤ 4 := by
    refine (card_blockMask_none_le (fun h ↦ h.1 rfl) (fun h ↦ h.1 rfl)
      {Sum.inl (C.T₀.flowerParent hm₁), Sum.inl (C.T₀.rootNode hm₁),
        Sum.inr (C.T₁.flowerParent hm₂), Sum.inr (C.T₁.rootNode hm₂)} ?_ ?_).trans card_le_four
    · intro v hv
      rw [not_and_or, not_not, not_not] at hv
      rcases hv with hv | hv
      · rw [hv]
        exact mem_insert_self _ _
      · have : v = C.T₀.rootNode hm₁ := Subtype.ext hv
        rw [this]
        exact mem_insert_of_mem (mem_insert_self _ _)
    · intro v hv
      rw [not_and_or, not_not, not_not] at hv
      rcases hv with hv | hv
      · rw [hv]
        exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
      · have : v = C.T₁.rootNode hm₂ := Subtype.ext hv
        rw [this]
        exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
  have hmass : ∑ κ ∈ C.flowerBoundedDecos L R k k𝔣,
      C.rootPinnedMass ε L δ Q hm₁ hm₂ ρ₀ ρ₁ κ.1.1 ≤
      ENNReal.ofReal (C.ordCoef d P ε' L δ Λ₂ ρ₀ ρ₁ (C.T₀.flowerParent hm₁)
        (fun v ↦ v ≠ C.T₀.flowerParent hm₁ ∧ v.1 ≠ []) (C.T₁.flowerParent hm₂)
        (fun v ↦ v ≠ C.T₁.flowerParent hm₂ ∧ v.1 ≠ [])) := by
    simp only [rootPinnedMass_eq_prod_blockMass]
    exact C.sum_prod_blockMass_flower_le hσ hρ₀ hρ₁ hd hL hε hεε' hε'1 hLε' hδ hP hBQ hK hQint hR
      hn hpin hCtr hgood hΛ₂ hΛ₂' k k𝔣
  have hmass' : ∑ κ ∈ C.flowerBoundedDecos L R k k𝔣,
      ENNReal.ofReal (‖C.toCouple.nodeWeight L Q κ.1.1 (Sum.inl (C.T₀.rootNode hm₁))‖ *
          ‖C.toCouple.nodeWeight L Q κ.1.1 (Sum.inr (C.T₁.rootNode hm₂))‖) *
        C.rootPinnedMass ε L δ Q hm₁ hm₂ ρ₀ ρ₁ κ.1.1 ≤
      ENNReal.ofReal (BQ ^ 2 * C.ordCoef d P ε' L δ Λ₂ ρ₀ ρ₁ (C.T₀.flowerParent hm₁)
        (fun v ↦ v ≠ C.T₀.flowerParent hm₁ ∧ v.1 ≠ []) (C.T₁.flowerParent hm₂)
        (fun v ↦ v ≠ C.T₁.flowerParent hm₂ ∧ v.1 ≠ [])) := by
    rw [ENNReal.ofReal_mul (sq_nonneg _)]
    calc ∑ κ ∈ C.flowerBoundedDecos L R k k𝔣,
          ENNReal.ofReal (‖C.toCouple.nodeWeight L Q κ.1.1 (Sum.inl (C.T₀.rootNode hm₁))‖ *
            ‖C.toCouple.nodeWeight L Q κ.1.1 (Sum.inr (C.T₁.rootNode hm₂))‖) *
          C.rootPinnedMass ε L δ Q hm₁ hm₂ ρ₀ ρ₁ κ.1.1
        ≤ ∑ κ ∈ C.flowerBoundedDecos L R k k𝔣, ENNReal.ofReal (BQ ^ 2) *
          C.rootPinnedMass ε L δ Q hm₁ hm₂ ρ₀ ρ₁ κ.1.1 := by
          refine sum_le_sum fun κ _ ↦ mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          rw [sq]
          exact mul_le_mul (kerAux_norm_nodeWeight_le L hBQ _ _)
            (kerAux_norm_nodeWeight_le L hBQ _ _) (norm_nonneg _) hBQ0
      _ = ENNReal.ofReal (BQ ^ 2) * ∑ κ ∈ C.flowerBoundedDecos L R k k𝔣,
          C.rootPinnedMass ε L δ Q hm₁ hm₂ ρ₀ ρ₁ κ.1.1 := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul' le_rfl hmass
  refine (C.norm_orderedDerivKernel_le_of_mass_le ε Q hR hMb hM hm₁ hm₂ hσ ρ₀ ρ₁ hδ hs hst htδ k
    k𝔣 hB0 hB (mul_nonneg (sq_nonneg _) (ordCoef_nonneg hε'.le (by linarith) hδ hΛ₂0))
    hmass').trans (le_of_eq ?_)
  ring

end FlowerCouple

end WaveTurbulence

