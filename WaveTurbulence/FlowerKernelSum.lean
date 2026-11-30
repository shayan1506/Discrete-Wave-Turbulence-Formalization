/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.FlowerKernelCoef
public import Mathlib.Algebra.Order.Star.Real

/-!
# Summing the coefficients over the flower-couple class

The couple sum of the library's proof of Proposition 3.24 (flower-kernel estimate), and of the
same bound for the time derivatives of the flower kernels: the sum of the per-couple coefficients
over the flower couples, through the order sum, the count of the coupling maps and the count of
the flower trees (in the paper: `|𝓜_𝔣(Node(C))| ≤ (n/2 - 1)!` and at most `Λ^{n/2+1}` choices of
the two flower trees, good/neutral prescriptions and selected neutral pairs).

* `PinnedSimplex.kerAux_sum_inv_factorial_le`: `∑_ρ 1/(n^>_ρ! n^<_ρ!) ≤ 8^{n(T)}` over the orders
  of one tree (at most `n(T)!` orders, and `n(T)!/(n^>! n^<!) ≤ n(T)^2 2^{n(T)}`).
* `FlowerCouple.famWeight_blockDamping_le`: `W(ρ) ≤ δ^{n-q} ∏_b 1/s_b!` (`ν_b = s_b/δ`, `s! ≤ s^s`,
  `δ ≤ 1`, at most `q` pinned nodes).
* `FlowerCouple.sum_orders_famWeight_le`: `∑_{ρ₀,ρ₁} W(ρ) ≤ δ^{n-q} 8^n`.
* `FlowerCouple.CountHyp`: the counting bound of `Couple.exists_eps_sum_couplingMaps_flowerWeight`
  (all complexities, weight `ε'^{θ' h}` in the gain base `ε'`) at a fixed `ε`.
* `FlowerCouple.sum_couplingMaps_kernelCoef_le`, `sum_couplingMaps_derivCoef_le`: for fixed trees,
  the sum over the coupling maps (the counting bound, then the order sum).
* `FlowerTree.card_filter_le`: at most `2 · 160^b` flower trees with underlying tree in `𝒯_b`.
* `FlowerCouple.sum_flowerCoupleFinset_kernelCoef_le`, `sum_flowerCoupleFinset_derivCoef_le`: the
  sums over `\tilde 𝒞` (`sum_flowerCoupleFinset_le`, then the tree count).

The per-class factors (`(h+10)!`, and `(h+18)!` for the time derivatives) and the geometric series
are those of `FlowerCutRankCount.lean`. Since the summed bound claims no gain in `ε`, only the
all-complexity bound `flowerSeries n c (ε^{θ'h}) ≤ 9 (c+2)! 4^n` is used (its factorials are
beaten by `ε^{θ'h}`, which is why `n ≤ |ln ε|³` and small `ε` are still needed, as `n/2 ≤ |ln ε|³`
in the proof of Proposition 3.24).
-/

@[expose] public section

noncomputable section

open MeasureTheory Complex Finset
open scoped Real NNReal

namespace WaveTurbulence

open Torus

namespace PinnedSimplex

/-- `n₀! ≤ 8^{n₀} u! l!` when `u + l = m ≤ n₀ ≤ m + 2`. -/
theorem kerAux_factorial_le {n₀ m u l : ℕ} (hul : l + u = m) (hm : m ≤ n₀) (hn : n₀ ≤ m + 2) :
    n₀.factorial ≤ 8 ^ n₀ * (u.factorial * l.factorial) := by
  have h1 : n₀.factorial ≤ m.factorial * n₀ ^ (n₀ - m) := by
    have := cntAux_factorial_add_le (n₀ - m) m
    rwa [Nat.sub_add_cancel hm] at this
  have h2 : n₀ ^ (n₀ - m) ≤ 4 ^ n₀ := by
    calc n₀ ^ (n₀ - m) ≤ (2 ^ n₀) ^ (n₀ - m) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ ≤ (2 ^ n₀) ^ 2 := Nat.pow_le_pow_right Nat.one_le_two_pow (by omega)
      _ = 4 ^ n₀ := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h3 : m.factorial ≤ 2 ^ n₀ * (u.factorial * l.factorial) := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := m) (k := l) (by omega)
    rw [show m - l = u by omega] at h
    calc m.factorial = m.choose l * l.factorial * u.factorial := h.symm
      _ ≤ 2 ^ m * l.factorial * u.factorial := by
          gcongr
          exact Nat.choose_le_two_pow m l
      _ ≤ 2 ^ n₀ * l.factorial * u.factorial :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hm))
      _ = 2 ^ n₀ * (u.factorial * l.factorial) := by ring
  calc n₀.factorial ≤ m.factorial * n₀ ^ (n₀ - m) := h1
    _ ≤ (2 ^ n₀ * (u.factorial * l.factorial)) * 4 ^ n₀ := Nat.mul_le_mul h3 h2
    _ = 8 ^ n₀ * (u.factorial * l.factorial) := by
        rw [show (8 : ℕ) = 2 * 4 by norm_num, mul_pow]
        ring

variable {α : Type*} [Fintype α] [DecidableEq α]

set_option linter.unusedDecidableInType false in
/-- **The order sum of one tree**:
`∑_{ρ ∈ S} 1/(n^>_ρ! n^<_ρ!) ≤ 8^{n(T)}` for any set `S` of enumerations, when at most two nodes
are not integrated. -/
theorem kerAux_sum_inv_factorial_le {ñ : α} {P : α → Prop} [DecidablePred P] (hñ : ¬ P ñ)
    (hP : Fintype.card α ≤ Fintype.card {v // P v} + 2)
    (S : Finset (Fin (Fintype.card α) ≃ α)) :
    ∑ e ∈ S, (((upperBlock ñ P e).card.factorial : ℝ) *
      (lowerBlock ñ P e).card.factorial)⁻¹ ≤ 8 ^ Fintype.card α := by
  have hS : (S.card : ℝ) ≤ (Fintype.card α).factorial := by
    have h1 := card_le_univ S
    rw [Fintype.card_equiv (Fintype.equivFin α).symm, Fintype.card_fin] at h1
    exact_mod_cast h1
  have hfac : (0 : ℝ) < (Fintype.card α).factorial := by exact_mod_cast Nat.factorial_pos _
  have hterm : ∀ e ∈ S, (((upperBlock ñ P e).card.factorial : ℝ) *
      (lowerBlock ñ P e).card.factorial)⁻¹ ≤ 8 ^ Fintype.card α / (Fintype.card α).factorial := by
    intro e _
    have hul := card_lowerBlock_add_card_upperBlock hñ e
    have hm : Fintype.card {v // P v} ≤ Fintype.card α := Fintype.card_subtype_le _
    have h := kerAux_factorial_le hul hm hP
    have hpos : (0 : ℝ) < ((upperBlock ñ P e).card.factorial : ℝ) *
        (lowerBlock ñ P e).card.factorial := by positivity
    rw [le_div_iff₀ hfac, inv_mul_eq_div, div_le_iff₀ hpos]
    exact_mod_cast h
  calc ∑ e ∈ S, (((upperBlock ñ P e).card.factorial : ℝ) * (lowerBlock ñ P e).card.factorial)⁻¹
      ≤ ∑ _e ∈ S, 8 ^ Fintype.card α / ((Fintype.card α).factorial : ℝ) := sum_le_sum hterm
    _ = S.card * (8 ^ Fintype.card α / ((Fintype.card α).factorial : ℝ)) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card α).factorial * (8 ^ Fintype.card α / ((Fintype.card α).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right hS (by positivity)
    _ = 8 ^ Fintype.card α := by field_simp

set_option linter.unusedDecidableInType false in
/-- At most two non-integrated nodes: `|α| ≤ |{P}| + 2`. -/
theorem kerAux_card_le_add_two {P : α → Prop} [DecidablePred P] (a b : α)
    (h : ∀ v, ¬ P v → v = a ∨ v = b) : Fintype.card α ≤ Fintype.card {v // P v} + 2 := by
  have hsub : univ.filter (fun v ↦ ¬ P v) ⊆ {a, b} := by
    intro v hv
    rcases h v (mem_filter.mp hv).2 with rfl | rfl
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_singleton_self _)
  have h1 := (card_le_card hsub).trans card_le_two
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset α)) P
  rw [card_univ] at h2
  have h3 : Fintype.card {v // P v} = (univ.filter P).card := Fintype.card_subtype P
  omega

end PinnedSimplex

namespace FlowerCouple

open PinnedSimplex FlowerMajorant

variable {N m₁ m₂ : ℕ} {η η' : Fin 2} {ι : ℤˣ} {C : FlowerCouple N m₁ m₂ η η' ι} {d : ℕ}

section Weight

variable {ρ₀ : Fin (Fintype.card ↥C.T₀.toTree.nodeSet) ≃ ↥C.T₀.toTree.nodeSet}
  {ρ₁ : Fin (Fintype.card ↥C.T₁.toTree.nodeSet) ≃ ↥C.T₁.toTree.nodeSet}
  {ñ₀ : ↥C.T₀.toTree.nodeSet} {P₀ : ↥C.T₀.toTree.nodeSet → Prop} [DecidablePred P₀]
  {ñ₁ : ↥C.T₁.toTree.nodeSet} {P₁ : ↥C.T₁.toTree.nodeSet → Prop} [DecidablePred P₁]

theorem kerAux_card_maskBlock_zero :
    (C.toCouple.maskBlock (blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁) 0).card = (upperBlock ñ₀ P₀ ρ₀).card := by
  rw [← blockSet_eq_maskBlock]
  exact card_map _

theorem kerAux_card_maskBlock_one :
    (C.toCouple.maskBlock (blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁) 1).card = (lowerBlock ñ₀ P₀ ρ₀).card := by
  rw [← blockSet_eq_maskBlock]
  exact card_map _

theorem kerAux_card_maskBlock_two :
    (C.toCouple.maskBlock (blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁) 2).card = (upperBlock ñ₁ P₁ ρ₁).card := by
  rw [← blockSet_eq_maskBlock]
  exact card_map _

theorem kerAux_card_maskBlock_three :
    (C.toCouple.maskBlock (blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁) 3).card = (lowerBlock ñ₁ P₁ ρ₁).card := by
  rw [← blockSet_eq_maskBlock]
  exact card_map _

/-- **The weight against the block factorials**: with `ν_b = s_b/δ`, `0 < δ ≤ 1` and at most `q`
pinned nodes, `W(ρ) ≤ δ^{n-q} / (n^>_{ρ₀}! n^<_{ρ₀}! n^>_{ρ₁}! n^<_{ρ₁}!)`. -/
theorem famWeight_blockDamping_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {q : ℕ}
    (hq : (univ.filter fun w ↦ blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ w = none).card ≤ q) :
    C.toCouple.famWeight (blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁) (blockDamping ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ δ) ≤
      δ ^ (Fintype.card C.toCouple.Node - q) *
        ((((upperBlock ñ₀ P₀ ρ₀).card.factorial : ℝ) * (lowerBlock ñ₀ P₀ ρ₀).card.factorial)⁻¹ *
          (((upperBlock ñ₁ P₁ ρ₁).card.factorial : ℝ) *
            (lowerBlock ñ₁ P₁ ρ₁).card.factorial)⁻¹) := by
  have hν : blockDamping ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ δ =
      C.toCouple.blockDamp (blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁) δ := by
    funext a
    rw [blockDamping_eq_card_div]
    rfl
  rw [hν]
  refine (Couple.famWeight_blockDamp_le _ hδ).trans ?_
  have hsum := C.toCouple.sum_card_maskBlock_add (blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁)
  have hexp : Fintype.card C.toCouple.Node - q ≤
      ∑ b : Fin 4, (univ.filter fun w ↦ blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ w = some b).card := by
    have : ∑ b : Fin 4, (C.toCouple.maskBlock (blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁) b).card =
        ∑ b : Fin 4, (univ.filter fun w ↦ blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ w = some b).card := rfl
    omega
  have hprod : ∏ b : Fin 4,
      ((univ.filter fun w ↦ blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ w = some b).card.factorial : ℝ) =
      (((upperBlock ñ₀ P₀ ρ₀).card.factorial : ℝ) * (lowerBlock ñ₀ P₀ ρ₀).card.factorial) *
        (((upperBlock ñ₁ P₁ ρ₁).card.factorial : ℝ) * (lowerBlock ñ₁ P₁ ρ₁).card.factorial) := by
    have h : ∀ b : Fin 4, (univ.filter fun w ↦ blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ w = some b).card =
        (C.toCouple.maskBlock (blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁) b).card := fun b ↦ rfl
    rw [Fin.prod_univ_four, h 0, h 1, h 2, h 3, kerAux_card_maskBlock_zero,
      kerAux_card_maskBlock_one, kerAux_card_maskBlock_two, kerAux_card_maskBlock_three]
    ring
  rw [hprod, div_eq_mul_inv, mul_inv]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hδ.le hδ1 hexp) (by positivity)

/-- **The order sum** (with the count of compatible orders; compare the bound
`|𝓜_𝔣(Node(C))| ≤ (n/2 - 1)!` in the proof of Proposition 3.24):
`∑_{ρ₀ ∈ 𝕄(𝒩(T₀))} ∑_{ρ₁ ∈ 𝕄(𝒩(T₁))} W(ρ) ≤ δ^{n-q} 8^n` (at most two non-integrated nodes per
tree, at most `q` pinned nodes in all). -/
theorem sum_orders_famWeight_le (C : FlowerCouple N m₁ m₂ η η' ι)
    (ñ₀ : ↥C.T₀.toTree.nodeSet) (P₀ : ↥C.T₀.toTree.nodeSet → Prop) [DecidablePred P₀]
    (ñ₁ : ↥C.T₁.toTree.nodeSet) (P₁ : ↥C.T₁.toTree.nodeSet → Prop) [DecidablePred P₁]
    (hñ₀ : ¬ P₀ ñ₀) (hñ₁ : ¬ P₁ ñ₁)
    (hP₀ : Fintype.card ↥C.T₀.toTree.nodeSet ≤ Fintype.card {v // P₀ v} + 2)
    (hP₁ : Fintype.card ↥C.T₁.toTree.nodeSet ≤ Fintype.card {v // P₁ v} + 2)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {q : ℕ}
    (hq : ∀ ρ₀ ρ₁, (univ.filter fun w ↦ blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ w = none).card ≤ q) :
    ∑ ρ₀ ∈ linExt C.T₀.toTree.nodeLE, ∑ ρ₁ ∈ linExt C.T₁.toTree.nodeLE,
        C.toCouple.famWeight (blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁) (blockDamping ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ δ) ≤
      δ ^ (Fintype.card C.toCouple.Node - q) * 8 ^ Fintype.card C.toCouple.Node := by
  have hδq : 0 ≤ δ ^ (Fintype.card C.toCouple.Node - q) := by positivity
  calc ∑ ρ₀ ∈ linExt C.T₀.toTree.nodeLE, ∑ ρ₁ ∈ linExt C.T₁.toTree.nodeLE,
        C.toCouple.famWeight (blockMask ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁) (blockDamping ρ₀ ρ₁ ñ₀ P₀ ñ₁ P₁ δ)
      ≤ ∑ ρ₀ ∈ linExt C.T₀.toTree.nodeLE, ∑ ρ₁ ∈ linExt C.T₁.toTree.nodeLE,
          δ ^ (Fintype.card C.toCouple.Node - q) *
            ((((upperBlock ñ₀ P₀ ρ₀).card.factorial : ℝ) *
              (lowerBlock ñ₀ P₀ ρ₀).card.factorial)⁻¹ *
            (((upperBlock ñ₁ P₁ ρ₁).card.factorial : ℝ) *
              (lowerBlock ñ₁ P₁ ρ₁).card.factorial)⁻¹) :=
        sum_le_sum fun ρ₀ _ ↦ sum_le_sum fun ρ₁ _ ↦ famWeight_blockDamping_le hδ hδ1 (hq ρ₀ ρ₁)
    _ = δ ^ (Fintype.card C.toCouple.Node - q) *
          ((∑ ρ₀ ∈ linExt C.T₀.toTree.nodeLE, (((upperBlock ñ₀ P₀ ρ₀).card.factorial : ℝ) *
              (lowerBlock ñ₀ P₀ ρ₀).card.factorial)⁻¹) *
          (∑ ρ₁ ∈ linExt C.T₁.toTree.nodeLE, (((upperBlock ñ₁ P₁ ρ₁).card.factorial : ℝ) *
              (lowerBlock ñ₁ P₁ ρ₁).card.factorial)⁻¹)) := by
        rw [sum_mul_sum, mul_sum]
        refine sum_congr rfl fun ρ₀ _ ↦ ?_
        rw [mul_sum]
    _ ≤ δ ^ (Fintype.card C.toCouple.Node - q) *
          (8 ^ Fintype.card ↥C.T₀.toTree.nodeSet * 8 ^ Fintype.card ↥C.T₁.toTree.nodeSet) := by
        gcongr
        · exact kerAux_sum_inv_factorial_le hñ₀ hP₀ _
        · exact kerAux_sum_inv_factorial_le hñ₁ hP₁ _
    _ = δ ^ (Fintype.card C.toCouple.Node - q) * 8 ^ Fintype.card C.toCouple.Node := by
        rw [← pow_add]
        congr 2
        exact Fintype.card_sum.symm

end Weight

/-! ### The sum over the coupling maps of fixed trees -/

/-- Finite-sum algebra: `∑_a ∑_b ∑_c A (Y_{bc} F_{abc}) ≤ A K ∑_{b,c} Y_{bc}` when
`∑_a F_{abc} ≤ K`. -/
theorem kerAux_sum_sum_le {α β γ : Type*} (S : Finset α) (R₀ : Finset β) (R₁ : Finset γ)
    {A K : ℝ} (Y : β → γ → ℝ) (F : α → β → γ → ℝ) (hA : 0 ≤ A)
    (hY : ∀ b ∈ R₀, ∀ c ∈ R₁, 0 ≤ Y b c) (hF : ∀ b ∈ R₀, ∀ c ∈ R₁, ∑ a ∈ S, F a b c ≤ K) :
    ∑ a ∈ S, ∑ b ∈ R₀, ∑ c ∈ R₁, A * (Y b c * F a b c) ≤ A * K * ∑ b ∈ R₀, ∑ c ∈ R₁, Y b c := by
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun b hb ↦ ?_
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun c hc ↦ ?_
  rw [← mul_sum, ← mul_sum]
  calc A * (Y b c * ∑ a ∈ S, F a b c) ≤ A * (Y b c * K) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hF b hb c hc) (hY b hb c hc)) hA
    _ = A * K * Y b c := by ring

/-- The same with a second constant factor: `A (B (Y F))`. -/
theorem kerAux_sum_sum_le' {α β γ : Type*} (S : Finset α) (R₀ : Finset β) (R₁ : Finset γ)
    {A B K : ℝ} (Y : β → γ → ℝ) (F : α → β → γ → ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hY : ∀ b ∈ R₀, ∀ c ∈ R₁, 0 ≤ Y b c) (hF : ∀ b ∈ R₀, ∀ c ∈ R₁, ∑ a ∈ S, F a b c ≤ K) :
    ∑ a ∈ S, ∑ b ∈ R₀, ∑ c ∈ R₁, A * (B * (Y b c * F a b c)) ≤
      A * B * K * ∑ b ∈ R₀, ∑ c ∈ R₁, Y b c := by
  have h := kerAux_sum_sum_le S R₀ R₁ Y F (mul_nonneg hA hB) hY hF
  simp only [mul_assoc] at h ⊢
  exact h

/-- The counting bound of `Couple.exists_eps_sum_couplingMaps_flowerWeight` (all complexities) as
a hypothesis at a fixed `ε` (`n ≤ |ln ε|³`), with weight `h ↦ ε'^{θh}` in the gain base `ε'` (in
the application `ε' = ε^{min(1,2β)}`). -/
def CountHyp (q : ℕ) (θ ε ε' : ℝ) : Prop :=
  ∀ (C : Couple) (e : Fin (Fintype.card C.Node) ≃ C.Node), e ∈ C.compatibleOrders →
    ∀ blk : C.Node → Option (Fin 4),
      (univ.filter fun a : Fin (Fintype.card C.Node) ↦ blk (e a) = none).card ≤ q →
      (Fintype.card C.Node : ℝ) ≤ |Real.log ε| ^ 3 → ∀ S : Finset C.CouplingMaps,
        ∑ σ ∈ S, (C.withσ σ).flowerWeight e blk (fun h ↦ ε' ^ (θ * h)) ≤
          9 * ((4 * q + 2).factorial : ℝ) * (800000 : ℝ) ^ Fintype.card C.Node

/-- **The kernel coefficients summed over the coupling maps of fixed trees** (the pairing count, the
order sum and the complexity sum of the proof of Proposition 3.24): for a base
flower couple `C₀` (trees `T₀, T₁`) and any set `S` of coupling maps,
`∑_{σ ∈ S} c_{(T₀,T₁,σ)} ≤ ε² L^{-2d(n-1)} e^{n-2} B_M^{2n} X₄ L^{2nd} Λ₂^n · 9 · 10! · 800000^n
  · δ^{n-2} 8^n`. -/
theorem sum_couplingMaps_kernelCoef_le (T₀ : FlowerTree N m₁ ι η)
    (T₁ : FlowerTree N m₂ (-ι) η')
    (σ₀ : {σ : CoupleLeaf T₀.toTree T₁.toTree → CoupleLeaf T₀.toTree T₁.toTree //
      IsCouplingMap σ}) (hm₁ : 1 ≤ m₁)
    (hm₂ : 1 ≤ m₂) {P : ℕ} {ε ε' L δ Λ₂ BM : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hΛ₂ : 0 ≤ Λ₂) (hBM : 0 ≤ BM)
    (hcount : CountHyp 2 (1 / (40 * (P : ℝ)) / 4) ε ε') {n : ℕ}
    (hcard : Fintype.card ↥T₀.toTree.nodeSet + Fintype.card ↥T₁.toTree.nodeSet = n)
    (hn : (n : ℝ) ≤ |Real.log ε| ^ 3)
    (S : Finset {σ : CoupleLeaf T₀.toTree T₁.toTree → CoupleLeaf T₀.toTree T₁.toTree //
      IsCouplingMap σ}) :
    ∑ σ ∈ S, (⟨T₀, T₁, σ.1, σ.2⟩ : FlowerCouple N m₁ m₂ η η' ι).kernelCoef d P ε ε' L δ Λ₂ BM
        hm₁ hm₂ ≤
      ε ^ 2 * (L ^ (2 * d * (n - 1)))⁻¹ * Real.exp ((n : ℝ) - 2) * BM ^ (2 * n) *
        (FlowerXi.xiGainConst 4 * (L ^ (2 * n * d) * Λ₂ ^ n) *
          (9 * ((4 * 2 + 2).factorial : ℝ) * (800000 : ℝ) ^ n) * (δ ^ (n - 2) * 8 ^ n)) := by
  set C₀ : FlowerCouple N m₁ m₂ η η' ι := ⟨T₀, T₁, σ₀.1, σ₀.2⟩ with hC₀
  have hc : Fintype.card C₀.toCouple.Node = n := by
    rw [Fintype.card_sum]
    exact hcard
  subst hc
  set A : ℝ := ε ^ 2 * (L ^ (2 * d * (Fintype.card C₀.toCouple.Node - 1)))⁻¹ *
    Real.exp ((Fintype.card C₀.toCouple.Node : ℝ) - 2) *
    BM ^ (2 * Fintype.card C₀.toCouple.Node) with hA
  set X : ℝ := FlowerXi.xiGainConst 4 * (L ^ (2 * Fintype.card C₀.toCouple.Node * d) *
    Λ₂ ^ Fintype.card C₀.toCouple.Node) with hX
  set K : ℝ := 9 * ((4 * 2 + 2).factorial : ℝ) * (800000 : ℝ) ^ Fintype.card C₀.toCouple.Node
    with hK
  have hA0 : 0 ≤ A := by positivity
  have hX0 : 0 ≤ X := mul_nonneg (FlowerXi.xiGainConst_nonneg 4) (by positivity)
  have hK0 : 0 ≤ K := by positivity
  have hterm : ∀ σ ∈ S,
      (⟨T₀, T₁, σ.1, σ.2⟩ : FlowerCouple N m₁ m₂ η η' ι).kernelCoef d P ε ε' L δ Λ₂ BM
        hm₁ hm₂ =
      ∑ ρ₀ ∈ linExt C₀.T₀.toTree.nodeLE, ∑ ρ₁ ∈ linExt C₀.T₁.toTree.nodeLE,
        A * (FlowerXi.xiGainConst 4 * (L ^ (2 * Fintype.card C₀.toCouple.Node * d) *
          Λ₂ ^ Fintype.card C₀.toCouple.Node *
          C₀.toCouple.famWeight (blockMask ρ₀ ρ₁ (C₀.T₀.flowerParent hm₁)
            (· ≠ C₀.T₀.flowerParent hm₁) (C₀.T₁.flowerParent hm₂) (· ≠ C₀.T₁.flowerParent hm₂))
            (blockDamping ρ₀ ρ₁ (C₀.T₀.flowerParent hm₁) (· ≠ C₀.T₀.flowerParent hm₁)
              (C₀.T₁.flowerParent hm₂) (· ≠ C₀.T₁.flowerParent hm₂) δ)) *
          (C₀.toCouple.withσ σ).flowerWeight (C₀.concatOrder ρ₀ ρ₁)
            (blockMask ρ₀ ρ₁ (C₀.T₀.flowerParent hm₁) (· ≠ C₀.T₀.flowerParent hm₁)
              (C₀.T₁.flowerParent hm₂) (· ≠ C₀.T₁.flowerParent hm₂))
            (fun h ↦ ε' ^ (1 / (40 * (P : ℝ)) / 4 * (h : ℝ)))) := fun σ _ ↦ rfl
  rw [sum_congr rfl hterm]
  have hY : ∀ ρ₀ ∈ linExt C₀.T₀.toTree.nodeLE, ∀ ρ₁ ∈ linExt C₀.T₁.toTree.nodeLE,
      0 ≤ FlowerXi.xiGainConst 4 * (L ^ (2 * Fintype.card C₀.toCouple.Node * d) *
          Λ₂ ^ Fintype.card C₀.toCouple.Node *
          C₀.toCouple.famWeight (blockMask ρ₀ ρ₁ (C₀.T₀.flowerParent hm₁)
            (· ≠ C₀.T₀.flowerParent hm₁) (C₀.T₁.flowerParent hm₂) (· ≠ C₀.T₁.flowerParent hm₂))
            (blockDamping ρ₀ ρ₁ (C₀.T₀.flowerParent hm₁) (· ≠ C₀.T₀.flowerParent hm₁)
              (C₀.T₁.flowerParent hm₂) (· ≠ C₀.T₁.flowerParent hm₂) δ)) := by
    intro ρ₀ _ ρ₁ _
    have hW : 0 ≤ C₀.toCouple.famWeight (blockMask ρ₀ ρ₁ (C₀.T₀.flowerParent hm₁)
        (· ≠ C₀.T₀.flowerParent hm₁) (C₀.T₁.flowerParent hm₂) (· ≠ C₀.T₁.flowerParent hm₂))
        (blockDamping ρ₀ ρ₁ (C₀.T₀.flowerParent hm₁) (· ≠ C₀.T₀.flowerParent hm₁)
          (C₀.T₁.flowerParent hm₂) (· ≠ C₀.T₁.flowerParent hm₂) δ) := by
      rw [Couple.famWeight_eq_prod_maskBlock]
      exact prod_nonneg fun a _ ↦ inv_nonneg.mpr (pow_nonneg (blockDamping_nonneg hδ a) _)
    exact mul_nonneg (FlowerXi.xiGainConst_nonneg 4) (by positivity)
  have hpin : ∀ ρ₀ ρ₁, (univ.filter fun w ↦ blockMask ρ₀ ρ₁ (C₀.T₀.flowerParent hm₁)
      (· ≠ C₀.T₀.flowerParent hm₁) (C₀.T₁.flowerParent hm₂) (· ≠ C₀.T₁.flowerParent hm₂) w =
        none).card ≤ 2 := by
    intro ρ₀ ρ₁
    refine (card_blockMask_none_le (fun h ↦ h rfl) (fun h ↦ h rfl)
      {Sum.inl (C₀.T₀.flowerParent hm₁), Sum.inr (C₀.T₁.flowerParent hm₂)} ?_ ?_).trans
      card_le_two
    · intro v hv
      rw [not_not] at hv
      rw [hv]
      exact mem_insert_self _ _
    · intro v hv
      rw [not_not] at hv
      rw [hv]
      exact mem_insert_of_mem (mem_singleton_self _)
  have hF : ∀ ρ₀ ∈ linExt C₀.T₀.toTree.nodeLE, ∀ ρ₁ ∈ linExt C₀.T₁.toTree.nodeLE,
      ∑ σ ∈ S, (C₀.toCouple.withσ σ).flowerWeight (C₀.concatOrder ρ₀ ρ₁)
        (blockMask ρ₀ ρ₁ (C₀.T₀.flowerParent hm₁) (· ≠ C₀.T₀.flowerParent hm₁)
          (C₀.T₁.flowerParent hm₂) (· ≠ C₀.T₁.flowerParent hm₂))
        (fun h ↦ ε' ^ (1 / (40 * (P : ℝ)) / 4 * (h : ℝ))) ≤ K := by
    intro ρ₀ hρ₀ ρ₁ hρ₁
    refine hcount C₀.toCouple (C₀.concatOrder ρ₀ ρ₁) (concatOrder_mem_compatibleOrders hρ₀ hρ₁)
      _ ?_ hn S
    rw [Couple.card_filter_none_comp]
    exact hpin ρ₀ ρ₁
  refine (kerAux_sum_sum_le S _ _ _ _ hA0 hY hF).trans ?_
  have hP₀ : Fintype.card ↥C₀.T₀.toTree.nodeSet ≤
      Fintype.card {v // v ≠ C₀.T₀.flowerParent hm₁} + 2 := by
    have := ordAux_card_ne_add_one (C₀.T₀.flowerParent hm₁)
    omega
  have hP₁ : Fintype.card ↥C₀.T₁.toTree.nodeSet ≤
      Fintype.card {v // v ≠ C₀.T₁.flowerParent hm₂} + 2 := by
    have := ordAux_card_ne_add_one (C₀.T₁.flowerParent hm₂)
    omega
  have hord := sum_orders_famWeight_le C₀ (C₀.T₀.flowerParent hm₁) (· ≠ C₀.T₀.flowerParent hm₁)
    (C₀.T₁.flowerParent hm₂) (· ≠ C₀.T₁.flowerParent hm₂) (fun h ↦ h rfl) (fun h ↦ h rfl)
    hP₀ hP₁ hδ hδ1 hpin
  simp only [← mul_sum]
  calc A * K * (FlowerXi.xiGainConst 4 * (L ^ (2 * Fintype.card C₀.toCouple.Node * d) *
        Λ₂ ^ Fintype.card C₀.toCouple.Node *
        ∑ ρ₀ ∈ linExt C₀.T₀.toTree.nodeLE, ∑ ρ₁ ∈ linExt C₀.T₁.toTree.nodeLE,
          C₀.toCouple.famWeight (blockMask ρ₀ ρ₁ (C₀.T₀.flowerParent hm₁)
            (· ≠ C₀.T₀.flowerParent hm₁) (C₀.T₁.flowerParent hm₂) (· ≠ C₀.T₁.flowerParent hm₂))
            (blockDamping ρ₀ ρ₁ (C₀.T₀.flowerParent hm₁) (· ≠ C₀.T₀.flowerParent hm₁)
              (C₀.T₁.flowerParent hm₂) (· ≠ C₀.T₁.flowerParent hm₂) δ)))
      ≤ A * K * (FlowerXi.xiGainConst 4 * (L ^ (2 * Fintype.card C₀.toCouple.Node * d) *
          Λ₂ ^ Fintype.card C₀.toCouple.Node *
          (δ ^ (Fintype.card C₀.toCouple.Node - 2) * 8 ^ Fintype.card C₀.toCouple.Node))) := by
        have := FlowerXi.xiGainConst_nonneg 4
        gcongr
    _ = _ := by rw [hX]; ring

/-- **The derivative coefficients summed over the coupling maps of fixed trees**:
`∑_{σ ∈ S} c'_{(T₀,T₁,σ)} ≤ ε² L^{-2d(n-1)} e^{n-4} B_M^{2n} B_Q² X₄ L^{2nd} Λ₂^n
  · 9 · 18! · 800000^n · δ^{n-4} 8^n`. -/
theorem sum_couplingMaps_derivCoef_le (T₀ : FlowerTree N m₁ ι η)
    (T₁ : FlowerTree N m₂ (-ι) η')
    (σ₀ : {σ : CoupleLeaf T₀.toTree T₁.toTree → CoupleLeaf T₀.toTree T₁.toTree //
      IsCouplingMap σ}) (hm₁ : 1 ≤ m₁)
    (hm₂ : 1 ≤ m₂) {P : ℕ} {ε ε' L δ Λ₂ BM BQ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hΛ₂ : 0 ≤ Λ₂) (hBM : 0 ≤ BM)
    (hcount : CountHyp 4 (1 / (40 * (P : ℝ)) / 4) ε ε') {n : ℕ}
    (hcard : Fintype.card ↥T₀.toTree.nodeSet + Fintype.card ↥T₁.toTree.nodeSet = n)
    (hn : (n : ℝ) ≤ |Real.log ε| ^ 3)
    (S : Finset {σ : CoupleLeaf T₀.toTree T₁.toTree → CoupleLeaf T₀.toTree T₁.toTree //
      IsCouplingMap σ}) :
    ∑ σ ∈ S, (⟨T₀, T₁, σ.1, σ.2⟩ : FlowerCouple N m₁ m₂ η η' ι).derivCoef d P ε ε' L δ Λ₂ BM
        BQ hm₁ hm₂ ≤
      ε ^ 2 * (L ^ (2 * d * (n - 1)))⁻¹ * Real.exp ((n : ℝ) - 4) * BM ^ (2 * n) *
        (BQ ^ 2 * (FlowerXi.xiGainConst 4 * (L ^ (2 * n * d) * Λ₂ ^ n) *
          (9 * ((4 * 4 + 2).factorial : ℝ) * (800000 : ℝ) ^ n) * (δ ^ (n - 4) * 8 ^ n))) := by
  set C₀ : FlowerCouple N m₁ m₂ η η' ι := ⟨T₀, T₁, σ₀.1, σ₀.2⟩ with hC₀
  have hc : Fintype.card C₀.toCouple.Node = n := by
    rw [Fintype.card_sum]
    exact hcard
  subst hc
  set A : ℝ := ε ^ 2 * (L ^ (2 * d * (Fintype.card C₀.toCouple.Node - 1)))⁻¹ *
    Real.exp ((Fintype.card C₀.toCouple.Node : ℝ) - 4) *
    BM ^ (2 * Fintype.card C₀.toCouple.Node) with hA
  set X : ℝ := FlowerXi.xiGainConst 4 * (L ^ (2 * Fintype.card C₀.toCouple.Node * d) *
    Λ₂ ^ Fintype.card C₀.toCouple.Node) with hX
  set K : ℝ := 9 * ((4 * 4 + 2).factorial : ℝ) * (800000 : ℝ) ^ Fintype.card C₀.toCouple.Node
    with hK
  have hA0 : 0 ≤ A := by positivity
  have hterm : ∀ σ ∈ S,
      (⟨T₀, T₁, σ.1, σ.2⟩ : FlowerCouple N m₁ m₂ η η' ι).derivCoef d P ε ε' L δ Λ₂ BM BQ
        hm₁ hm₂ =
      ∑ ρ₀ ∈ linExt C₀.T₀.toTree.nodeLE, ∑ ρ₁ ∈ linExt C₀.T₁.toTree.nodeLE,
        A * (BQ ^ 2 * (FlowerXi.xiGainConst 4 * (L ^ (2 * Fintype.card C₀.toCouple.Node * d) *
          Λ₂ ^ Fintype.card C₀.toCouple.Node *
          C₀.toCouple.famWeight (blockMask ρ₀ ρ₁ (C₀.T₀.flowerParent hm₁)
            (fun v ↦ v ≠ C₀.T₀.flowerParent hm₁ ∧ v.1 ≠ []) (C₀.T₁.flowerParent hm₂)
            (fun v ↦ v ≠ C₀.T₁.flowerParent hm₂ ∧ v.1 ≠ []))
            (blockDamping ρ₀ ρ₁ (C₀.T₀.flowerParent hm₁)
              (fun v ↦ v ≠ C₀.T₀.flowerParent hm₁ ∧ v.1 ≠ []) (C₀.T₁.flowerParent hm₂)
              (fun v ↦ v ≠ C₀.T₁.flowerParent hm₂ ∧ v.1 ≠ []) δ)) *
          (C₀.toCouple.withσ σ).flowerWeight (C₀.concatOrder ρ₀ ρ₁)
            (blockMask ρ₀ ρ₁ (C₀.T₀.flowerParent hm₁)
              (fun v ↦ v ≠ C₀.T₀.flowerParent hm₁ ∧ v.1 ≠ []) (C₀.T₁.flowerParent hm₂)
              (fun v ↦ v ≠ C₀.T₁.flowerParent hm₂ ∧ v.1 ≠ []))
            (fun h ↦ ε' ^ (1 / (40 * (P : ℝ)) / 4 * (h : ℝ))))) := fun σ _ ↦ rfl
  rw [sum_congr rfl hterm]
  have hY : ∀ ρ₀ ∈ linExt C₀.T₀.toTree.nodeLE, ∀ ρ₁ ∈ linExt C₀.T₁.toTree.nodeLE,
      0 ≤ FlowerXi.xiGainConst 4 * (L ^ (2 * Fintype.card C₀.toCouple.Node * d) *
          Λ₂ ^ Fintype.card C₀.toCouple.Node *
          C₀.toCouple.famWeight (blockMask ρ₀ ρ₁ (C₀.T₀.flowerParent hm₁)
            (fun v ↦ v ≠ C₀.T₀.flowerParent hm₁ ∧ v.1 ≠ []) (C₀.T₁.flowerParent hm₂)
            (fun v ↦ v ≠ C₀.T₁.flowerParent hm₂ ∧ v.1 ≠ []))
            (blockDamping ρ₀ ρ₁ (C₀.T₀.flowerParent hm₁)
              (fun v ↦ v ≠ C₀.T₀.flowerParent hm₁ ∧ v.1 ≠ []) (C₀.T₁.flowerParent hm₂)
              (fun v ↦ v ≠ C₀.T₁.flowerParent hm₂ ∧ v.1 ≠ []) δ)) := by
    intro ρ₀ _ ρ₁ _
    have hW : 0 ≤ C₀.toCouple.famWeight (blockMask ρ₀ ρ₁ (C₀.T₀.flowerParent hm₁)
        (fun v ↦ v ≠ C₀.T₀.flowerParent hm₁ ∧ v.1 ≠ []) (C₀.T₁.flowerParent hm₂)
        (fun v ↦ v ≠ C₀.T₁.flowerParent hm₂ ∧ v.1 ≠ []))
        (blockDamping ρ₀ ρ₁ (C₀.T₀.flowerParent hm₁)
          (fun v ↦ v ≠ C₀.T₀.flowerParent hm₁ ∧ v.1 ≠ []) (C₀.T₁.flowerParent hm₂)
          (fun v ↦ v ≠ C₀.T₁.flowerParent hm₂ ∧ v.1 ≠ []) δ) := by
      rw [Couple.famWeight_eq_prod_maskBlock]
      exact prod_nonneg fun a _ ↦ inv_nonneg.mpr (pow_nonneg (blockDamping_nonneg hδ a) _)
    exact mul_nonneg (FlowerXi.xiGainConst_nonneg 4) (by positivity)
  have hpin : ∀ ρ₀ ρ₁, (univ.filter fun w ↦ blockMask ρ₀ ρ₁ (C₀.T₀.flowerParent hm₁)
      (fun v ↦ v ≠ C₀.T₀.flowerParent hm₁ ∧ v.1 ≠ []) (C₀.T₁.flowerParent hm₂)
      (fun v ↦ v ≠ C₀.T₁.flowerParent hm₂ ∧ v.1 ≠ []) w = none).card ≤ 4 := by
    intro ρ₀ ρ₁
    refine (card_blockMask_none_le (fun h ↦ h.1 rfl) (fun h ↦ h.1 rfl)
      {Sum.inl (C₀.T₀.flowerParent hm₁), Sum.inl (C₀.T₀.rootNode hm₁),
        Sum.inr (C₀.T₁.flowerParent hm₂), Sum.inr (C₀.T₁.rootNode hm₂)} ?_ ?_).trans card_le_four
    · intro v hv
      rw [not_and_or, not_not, not_not] at hv
      rcases hv with hv | hv
      · rw [hv]
        exact mem_insert_self _ _
      · have : v = C₀.T₀.rootNode hm₁ := Subtype.ext hv
        rw [this]
        exact mem_insert_of_mem (mem_insert_self _ _)
    · intro v hv
      rw [not_and_or, not_not, not_not] at hv
      rcases hv with hv | hv
      · rw [hv]
        exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
      · have : v = C₀.T₁.rootNode hm₂ := Subtype.ext hv
        rw [this]
        exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
  have hF : ∀ ρ₀ ∈ linExt C₀.T₀.toTree.nodeLE, ∀ ρ₁ ∈ linExt C₀.T₁.toTree.nodeLE,
      ∑ σ ∈ S, (C₀.toCouple.withσ σ).flowerWeight (C₀.concatOrder ρ₀ ρ₁)
        (blockMask ρ₀ ρ₁ (C₀.T₀.flowerParent hm₁)
          (fun v ↦ v ≠ C₀.T₀.flowerParent hm₁ ∧ v.1 ≠ []) (C₀.T₁.flowerParent hm₂)
          (fun v ↦ v ≠ C₀.T₁.flowerParent hm₂ ∧ v.1 ≠ []))
        (fun h ↦ ε' ^ (1 / (40 * (P : ℝ)) / 4 * (h : ℝ))) ≤ K := by
    intro ρ₀ hρ₀ ρ₁ hρ₁
    refine hcount C₀.toCouple (C₀.concatOrder ρ₀ ρ₁) (concatOrder_mem_compatibleOrders hρ₀ hρ₁)
      _ ?_ hn S
    rw [Couple.card_filter_none_comp]
    exact hpin ρ₀ ρ₁
  refine (kerAux_sum_sum_le' S _ _ _ _ hA0 (sq_nonneg BQ) hY hF).trans ?_
  have hP₀ : Fintype.card ↥C₀.T₀.toTree.nodeSet ≤
      Fintype.card {v // v ≠ C₀.T₀.flowerParent hm₁ ∧ v.1 ≠ []} + 2 :=
    kerAux_card_le_add_two (C₀.T₀.flowerParent hm₁) (C₀.T₀.rootNode hm₁) fun v hv ↦ by
      rw [not_and_or, not_not, not_not] at hv
      exact hv.imp id fun h ↦ Subtype.ext h
  have hP₁ : Fintype.card ↥C₀.T₁.toTree.nodeSet ≤
      Fintype.card {v // v ≠ C₀.T₁.flowerParent hm₂ ∧ v.1 ≠ []} + 2 :=
    kerAux_card_le_add_two (C₀.T₁.flowerParent hm₂) (C₀.T₁.rootNode hm₂) fun v hv ↦ by
      rw [not_and_or, not_not, not_not] at hv
      exact hv.imp id fun h ↦ Subtype.ext h
  have hord := sum_orders_famWeight_le C₀ (C₀.T₀.flowerParent hm₁)
    (fun v ↦ v ≠ C₀.T₀.flowerParent hm₁ ∧ v.1 ≠ []) (C₀.T₁.flowerParent hm₂)
    (fun v ↦ v ≠ C₀.T₁.flowerParent hm₂ ∧ v.1 ≠ []) (fun h ↦ h.1 rfl) (fun h ↦ h.1 rfl)
    hP₀ hP₁ hδ hδ1 hpin
  simp only [← mul_sum]
  calc A * BQ ^ 2 * K * (FlowerXi.xiGainConst 4 * (L ^ (2 * Fintype.card C₀.toCouple.Node * d) *
        Λ₂ ^ Fintype.card C₀.toCouple.Node *
        ∑ ρ₀ ∈ linExt C₀.T₀.toTree.nodeLE, ∑ ρ₁ ∈ linExt C₀.T₁.toTree.nodeLE,
          C₀.toCouple.famWeight (blockMask ρ₀ ρ₁ (C₀.T₀.flowerParent hm₁)
            (fun v ↦ v ≠ C₀.T₀.flowerParent hm₁ ∧ v.1 ≠ []) (C₀.T₁.flowerParent hm₂)
            (fun v ↦ v ≠ C₀.T₁.flowerParent hm₂ ∧ v.1 ≠ []))
            (blockDamping ρ₀ ρ₁ (C₀.T₀.flowerParent hm₁)
              (fun v ↦ v ≠ C₀.T₀.flowerParent hm₁ ∧ v.1 ≠ []) (C₀.T₁.flowerParent hm₂)
              (fun v ↦ v ≠ C₀.T₁.flowerParent hm₂ ∧ v.1 ≠ []) δ)))
      ≤ A * BQ ^ 2 * K * (FlowerXi.xiGainConst 4 * (L ^ (2 * Fintype.card C₀.toCouple.Node * d) *
          Λ₂ ^ Fintype.card C₀.toCouple.Node *
          (δ ^ (Fintype.card C₀.toCouple.Node - 4) * 8 ^ Fintype.card C₀.toCouple.Node))) := by
        have := FlowerXi.xiGainConst_nonneg 4
        gcongr
    _ = _ := by rw [hX]; ring

end FlowerCouple

/-! ### The flower-tree count -/

theorem kerAux_four_mul_add_one_le (b : ℕ) : 4 * b + 1 ≤ 5 ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h1 : 1 ≤ 5 ^ b := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ]
    omega

open Classical in
/-- **The flower-tree count**: at most `2 · 160^b` flower trees whose underlying tree lies in
`𝒯_b^{ι,η}` (the tree, at most `2^{5b+1}` choices, `card_treesFinset_le`, and the flower position,
one of its `4b + 1` leaves; `marking_injective`). -/
theorem FlowerTree.card_filter_le (N m n : ℕ) (ι : ℤˣ) (η : Fin 2) (ι𝔣 : ℤˣ) (η𝔣 : Fin 2)
    (b : ℕ) :
    ((flowerTreesLeavesSC N m n ι η ι𝔣 η𝔣).filter
      (fun T : FlowerTree N m ι η ↦ T.toTree ∈ trees b ι η)).card ≤
      2 * 160 ^ b := by
  classical
  set A := (flowerTreesLeavesSC N m n ι η ι𝔣 η𝔣).filter
    (fun T : FlowerTree N m ι η ↦ T.toTree ∈ trees b ι η)
  have hmaps : ∀ F ∈ A, (⟨F.toTree, F.flowerPos⟩ : Σ _ : LabelledTree, List (Fin 5)) ∈
      (treesFinset b ι η).sigma fun T ↦ T.leafSet := by
    intro F hF
    rw [mem_sigma]
    exact ⟨mem_treesFinset.mpr (mem_filter.mp hF).2, F.flowerPos_mem_leafSet⟩
  have hinj : Set.InjOn (fun F : FlowerTree N m ι η ↦
      (⟨F.toTree, F.flowerPos⟩ : Σ _ : LabelledTree, List (Fin 5))) A := by
    intro F _ G _ h
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    exact FlowerTree.marking_injective (Prod.ext h.1 h.2)
  refine (card_le_card_of_injOn _ hmaps hinj).trans ?_
  rw [card_sigma]
  have hleaf : ∀ T ∈ treesFinset b ι η, T.leafSet.card = 4 * b + 1 := fun T hT ↦ by
    rw [LabelledTree.card_leafSet, IsTree.numLeaves_eq (mem_treesFinset.mp hT)]
  rw [sum_congr rfl hleaf, sum_const, smul_eq_mul]
  have h1 : (treesFinset b ι η).card ≤ 2 ^ (5 * b + 1) :=
    (card_treesFinset_le b ι η).trans (Nat.choose_le_two_pow _ _)
  calc (treesFinset b ι η).card * (4 * b + 1) ≤ 2 ^ (5 * b + 1) * 5 ^ b :=
        Nat.mul_le_mul h1 (kerAux_four_mul_add_one_le b)
    _ = 2 * 160 ^ b := by
        rw [pow_succ, pow_mul, show (160 : ℕ) = 2 ^ 5 * 5 by norm_num, mul_pow]
        ring

/-! ### Summing over the flower-couple class -/

namespace FlowerCouple

/-- The number of nodes of a flower couple with trees in `𝒯_{b₁} × 𝒯_{b₂}`. -/
theorem kerAux_card_node_eq {N m₁ m₂ b₁ b₂ : ℕ} {η η' : Fin 2} {ι : ℤˣ}
    (C : FlowerCouple N m₁ m₂ η η' ι) (h₀ : C.T₀.toTree ∈ trees b₁ ι η)
    (h₁ : C.T₁.toTree ∈ trees b₂ (-ι) η') : Fintype.card C.toCouple.Node = b₁ + b₂ := by
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, LabelledTree.card_nodeSet,
    LabelledTree.card_nodeSet]
  exact congrArg₂ (· + ·) (IsTree.numNodes_eq h₀) (IsTree.numNodes_eq h₁)

open Classical in
/-- **The kernel coefficients summed over `\tilde 𝒞`** (the couple sum in the proof of
Proposition 3.24): at most
`4 · 160^n` tree pairs (`FlowerTree.card_filter_le`), each contributing at most the bound of
`sum_couplingMaps_kernelCoef_le` (`n = b₁ + b₂`). -/
theorem sum_flowerCoupleFinset_kernelCoef_le {N m₁ b₁ m₂ b₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {η η' η𝔣 η𝔣' : Fin 2} {ι ι𝔣 : ℤˣ} {d P : ℕ} {ε ε' L δ Λ₂ BM : ℝ} (hε' : 0 ≤ ε')
    (hL : 0 ≤ L) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hΛ₂ : 0 ≤ Λ₂) (hBM : 0 ≤ BM)
    (hcount : CountHyp 2 (1 / (40 * (P : ℝ)) / 4) ε ε')
    (hn : ((b₁ + b₂ : ℕ) : ℝ) ≤ |Real.log ε| ^ 3) :
    ∑ C ∈ flowerCoupleFinset N m₁ b₁ m₂ b₂ hm₁ hm₂ η η' ι ι𝔣 η𝔣 η𝔣',
        C.kernelCoef d P ε ε' L δ Λ₂ BM hm₁ hm₂ ≤
      4 * 160 ^ (b₁ + b₂) * (ε ^ 2 * (L ^ (2 * d * (b₁ + b₂ - 1)))⁻¹ *
        Real.exp (((b₁ + b₂ : ℕ) : ℝ) - 2) * BM ^ (2 * (b₁ + b₂)) *
        (FlowerXi.xiGainConst 4 * (L ^ (2 * (b₁ + b₂) * d) * Λ₂ ^ (b₁ + b₂)) *
          (9 * ((4 * 2 + 2).factorial : ℝ) * (800000 : ℝ) ^ (b₁ + b₂)) *
          (δ ^ (b₁ + b₂ - 2) * 8 ^ (b₁ + b₂)))) := by
  set G : ℝ := ε ^ 2 * (L ^ (2 * d * (b₁ + b₂ - 1)))⁻¹ *
    Real.exp (((b₁ + b₂ : ℕ) : ℝ) - 2) * BM ^ (2 * (b₁ + b₂)) *
    (FlowerXi.xiGainConst 4 * (L ^ (2 * (b₁ + b₂) * d) * Λ₂ ^ (b₁ + b₂)) *
      (9 * ((4 * 2 + 2).factorial : ℝ) * (800000 : ℝ) ^ (b₁ + b₂)) *
      (δ ^ (b₁ + b₂ - 2) * 8 ^ (b₁ + b₂))) with hG
  have hG0 : 0 ≤ G := by
    have := FlowerXi.xiGainConst_nonneg 4
    positivity
  refine (sum_flowerCoupleFinset_le (fun C ↦ C.kernelCoef d P ε ε' L δ Λ₂ BM hm₁ hm₂)
    (fun C ↦ kernelCoef_nonneg hm₁ hm₂ hε' hL hδ hΛ₂ hBM)).trans ?_
  have hpair : ∀ T₀ ∈ (flowerTreesLeavesSC N m₁ (4 * b₁) ι η ι𝔣 η𝔣).filter
        (fun T₀ ↦ T₀.toTree ∈ trees b₁ ι η),
      ∀ T₁ ∈ (flowerTreesLeavesSC N m₂ (4 * b₂) (-ι) η' (-ι𝔣) η𝔣').filter
        (fun T₁ ↦ T₁.toTree ∈ trees b₂ (-ι) η'),
      ∑ σ ∈ (univ : Finset {σ : CoupleLeaf T₀.toTree T₁.toTree →
          CoupleLeaf T₀.toTree T₁.toTree // IsCouplingMap σ}).filter
          (fun σ ↦ σ.1 (Sum.inl T₀.flowerLeaf) = Sum.inr T₁.flowerLeaf),
        (⟨T₀, T₁, σ.1, σ.2⟩ : FlowerCouple N m₁ m₂ η η' ι).kernelCoef d P ε ε' L δ Λ₂ BM hm₁ hm₂ ≤
        G := by
    intro T₀ hT₀ T₁ hT₁
    rw [mem_filter] at hT₀ hT₁
    rcases ((univ : Finset {σ : CoupleLeaf T₀.toTree T₁.toTree →
          CoupleLeaf T₀.toTree T₁.toTree // IsCouplingMap σ}).filter
          (fun σ ↦ σ.1 (Sum.inl T₀.flowerLeaf) = Sum.inr T₁.flowerLeaf)).eq_empty_or_nonempty
      with hS | ⟨σ₀, -⟩
    · rw [hS, sum_empty]
      exact hG0
    have hcard : Fintype.card ↥T₀.toTree.nodeSet + Fintype.card ↥T₁.toTree.nodeSet =
        b₁ + b₂ := by
      have := kerAux_card_node_eq (⟨T₀, T₁, σ₀.1, σ₀.2⟩ : FlowerCouple N m₁ m₂ η η' ι)
        hT₀.2 hT₁.2
      rwa [Fintype.card_sum] at this
    exact sum_couplingMaps_kernelCoef_le T₀ T₁ σ₀ hm₁ hm₂ hL hδ hδ1 hΛ₂ hBM hcount hcard hn _
  calc ∑ T₀ ∈ (flowerTreesLeavesSC N m₁ (4 * b₁) ι η ι𝔣 η𝔣).filter
          (fun T₀ ↦ T₀.toTree ∈ trees b₁ ι η),
        ∑ T₁ ∈ (flowerTreesLeavesSC N m₂ (4 * b₂) (-ι) η' (-ι𝔣) η𝔣').filter
          (fun T₁ ↦ T₁.toTree ∈ trees b₂ (-ι) η'),
        ∑ σ ∈ (univ : Finset {σ : CoupleLeaf T₀.toTree T₁.toTree →
            CoupleLeaf T₀.toTree T₁.toTree // IsCouplingMap σ}).filter
            (fun σ ↦ σ.1 (Sum.inl T₀.flowerLeaf) = Sum.inr T₁.flowerLeaf),
          (⟨T₀, T₁, σ.1, σ.2⟩ : FlowerCouple N m₁ m₂ η η' ι).kernelCoef d P ε ε' L δ Λ₂ BM hm₁ hm₂
      ≤ ∑ _T₀ ∈ (flowerTreesLeavesSC N m₁ (4 * b₁) ι η ι𝔣 η𝔣).filter
          (fun T₀ ↦ T₀.toTree ∈ trees b₁ ι η),
        ∑ _T₁ ∈ (flowerTreesLeavesSC N m₂ (4 * b₂) (-ι) η' (-ι𝔣) η𝔣').filter
          (fun T₁ ↦ T₁.toTree ∈ trees b₂ (-ι) η'), G :=
        sum_le_sum fun T₀ hT₀ ↦ sum_le_sum fun T₁ hT₁ ↦ hpair T₀ hT₀ T₁ hT₁
    _ = (((flowerTreesLeavesSC N m₁ (4 * b₁) ι η ι𝔣 η𝔣).filter
          (fun T₀ ↦ T₀.toTree ∈ trees b₁ ι η)).card : ℝ) *
        (((flowerTreesLeavesSC N m₂ (4 * b₂) (-ι) η' (-ι𝔣) η𝔣').filter
          (fun T₁ ↦ T₁.toTree ∈ trees b₂ (-ι) η')).card * G) := by
        rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    _ ≤ ((2 * 160 ^ b₁ : ℕ) : ℝ) * (((2 * 160 ^ b₂ : ℕ) : ℝ) * G) := by
        have h1 := FlowerTree.card_filter_le N m₁ (4 * b₁) ι η ι𝔣 η𝔣 b₁
        have h2 := FlowerTree.card_filter_le N m₂ (4 * b₂) (-ι) η' (-ι𝔣) η𝔣' b₂
        gcongr
    _ = 4 * 160 ^ (b₁ + b₂) * G := by
        push_cast
        rw [pow_add]
        ring

open Classical in
/-- **The derivative coefficients summed over `\tilde 𝒞`**: at most
`4 · 160^n` tree pairs (`FlowerTree.card_filter_le`), each contributing at most the bound of
`sum_couplingMaps_derivCoef_le` (`n = b₁ + b₂`). -/
theorem sum_flowerCoupleFinset_derivCoef_le {N m₁ b₁ m₂ b₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {η η' η𝔣 η𝔣' : Fin 2} {ι ι𝔣 : ℤˣ} {d P : ℕ} {ε ε' L δ Λ₂ BM BQ : ℝ} (hε' : 0 ≤ ε')
    (hL : 0 ≤ L) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hΛ₂ : 0 ≤ Λ₂) (hBM : 0 ≤ BM)
    (hcount : CountHyp 4 (1 / (40 * (P : ℝ)) / 4) ε ε')
    (hn : ((b₁ + b₂ : ℕ) : ℝ) ≤ |Real.log ε| ^ 3) :
    ∑ C ∈ flowerCoupleFinset N m₁ b₁ m₂ b₂ hm₁ hm₂ η η' ι ι𝔣 η𝔣 η𝔣',
        C.derivCoef d P ε ε' L δ Λ₂ BM BQ hm₁ hm₂ ≤
      4 * 160 ^ (b₁ + b₂) * (ε ^ 2 * (L ^ (2 * d * (b₁ + b₂ - 1)))⁻¹ *
        Real.exp (((b₁ + b₂ : ℕ) : ℝ) - 4) * BM ^ (2 * (b₁ + b₂)) *
        (BQ ^ 2 * (FlowerXi.xiGainConst 4 * (L ^ (2 * (b₁ + b₂) * d) * Λ₂ ^ (b₁ + b₂)) *
          (9 * ((4 * 4 + 2).factorial : ℝ) * (800000 : ℝ) ^ (b₁ + b₂)) *
          (δ ^ (b₁ + b₂ - 4) * 8 ^ (b₁ + b₂))))) := by
  set G : ℝ := ε ^ 2 * (L ^ (2 * d * (b₁ + b₂ - 1)))⁻¹ *
    Real.exp (((b₁ + b₂ : ℕ) : ℝ) - 4) * BM ^ (2 * (b₁ + b₂)) *
    (BQ ^ 2 * (FlowerXi.xiGainConst 4 * (L ^ (2 * (b₁ + b₂) * d) * Λ₂ ^ (b₁ + b₂)) *
      (9 * ((4 * 4 + 2).factorial : ℝ) * (800000 : ℝ) ^ (b₁ + b₂)) *
      (δ ^ (b₁ + b₂ - 4) * 8 ^ (b₁ + b₂)))) with hG
  have hG0 : 0 ≤ G := by
    have := FlowerXi.xiGainConst_nonneg 4
    positivity
  refine (sum_flowerCoupleFinset_le (fun C ↦ C.derivCoef d P ε ε' L δ Λ₂ BM BQ hm₁ hm₂)
    (fun C ↦ derivCoef_nonneg hm₁ hm₂ hε' hL hδ hΛ₂ hBM)).trans ?_
  have hpair : ∀ T₀ ∈ (flowerTreesLeavesSC N m₁ (4 * b₁) ι η ι𝔣 η𝔣).filter
        (fun T₀ ↦ T₀.toTree ∈ trees b₁ ι η),
      ∀ T₁ ∈ (flowerTreesLeavesSC N m₂ (4 * b₂) (-ι) η' (-ι𝔣) η𝔣').filter
        (fun T₁ ↦ T₁.toTree ∈ trees b₂ (-ι) η'),
      ∑ σ ∈ (univ : Finset {σ : CoupleLeaf T₀.toTree T₁.toTree →
          CoupleLeaf T₀.toTree T₁.toTree // IsCouplingMap σ}).filter
          (fun σ ↦ σ.1 (Sum.inl T₀.flowerLeaf) = Sum.inr T₁.flowerLeaf),
        (⟨T₀, T₁, σ.1, σ.2⟩ : FlowerCouple N m₁ m₂ η η' ι).derivCoef d P ε ε' L δ Λ₂ BM BQ hm₁ hm₂ ≤
        G := by
    intro T₀ hT₀ T₁ hT₁
    rw [mem_filter] at hT₀ hT₁
    rcases ((univ : Finset {σ : CoupleLeaf T₀.toTree T₁.toTree →
          CoupleLeaf T₀.toTree T₁.toTree // IsCouplingMap σ}).filter
          (fun σ ↦ σ.1 (Sum.inl T₀.flowerLeaf) = Sum.inr T₁.flowerLeaf)).eq_empty_or_nonempty
      with hS | ⟨σ₀, -⟩
    · rw [hS, sum_empty]
      exact hG0
    have hcard : Fintype.card ↥T₀.toTree.nodeSet + Fintype.card ↥T₁.toTree.nodeSet =
        b₁ + b₂ := by
      have := kerAux_card_node_eq (⟨T₀, T₁, σ₀.1, σ₀.2⟩ : FlowerCouple N m₁ m₂ η η' ι)
        hT₀.2 hT₁.2
      rwa [Fintype.card_sum] at this
    exact sum_couplingMaps_derivCoef_le T₀ T₁ σ₀ hm₁ hm₂ hL hδ hδ1 hΛ₂ hBM hcount hcard hn _
  calc ∑ T₀ ∈ (flowerTreesLeavesSC N m₁ (4 * b₁) ι η ι𝔣 η𝔣).filter
          (fun T₀ ↦ T₀.toTree ∈ trees b₁ ι η),
        ∑ T₁ ∈ (flowerTreesLeavesSC N m₂ (4 * b₂) (-ι) η' (-ι𝔣) η𝔣').filter
          (fun T₁ ↦ T₁.toTree ∈ trees b₂ (-ι) η'),
        ∑ σ ∈ (univ : Finset {σ : CoupleLeaf T₀.toTree T₁.toTree →
            CoupleLeaf T₀.toTree T₁.toTree // IsCouplingMap σ}).filter
            (fun σ ↦ σ.1 (Sum.inl T₀.flowerLeaf) = Sum.inr T₁.flowerLeaf),
          (⟨T₀, T₁, σ.1, σ.2⟩ : FlowerCouple N m₁ m₂ η η' ι).derivCoef d P ε ε' L δ Λ₂ BM BQ hm₁ hm₂
      ≤ ∑ _T₀ ∈ (flowerTreesLeavesSC N m₁ (4 * b₁) ι η ι𝔣 η𝔣).filter
          (fun T₀ ↦ T₀.toTree ∈ trees b₁ ι η),
        ∑ _T₁ ∈ (flowerTreesLeavesSC N m₂ (4 * b₂) (-ι) η' (-ι𝔣) η𝔣').filter
          (fun T₁ ↦ T₁.toTree ∈ trees b₂ (-ι) η'), G :=
        sum_le_sum fun T₀ hT₀ ↦ sum_le_sum fun T₁ hT₁ ↦ hpair T₀ hT₀ T₁ hT₁
    _ = (((flowerTreesLeavesSC N m₁ (4 * b₁) ι η ι𝔣 η𝔣).filter
          (fun T₀ ↦ T₀.toTree ∈ trees b₁ ι η)).card : ℝ) *
        (((flowerTreesLeavesSC N m₂ (4 * b₂) (-ι) η' (-ι𝔣) η𝔣').filter
          (fun T₁ ↦ T₁.toTree ∈ trees b₂ (-ι) η')).card * G) := by
        rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    _ ≤ ((2 * 160 ^ b₁ : ℕ) : ℝ) * (((2 * 160 ^ b₂ : ℕ) : ℝ) * G) := by
        have h1 := FlowerTree.card_filter_le N m₁ (4 * b₁) ι η ι𝔣 η𝔣 b₁
        have h2 := FlowerTree.card_filter_le N m₂ (4 * b₂) (-ι) η' (-ι𝔣) η𝔣' b₂
        gcongr
    _ = 4 * 160 ^ (b₁ + b₂) * G := by
        push_cast
        rw [pow_add]
        ring

end FlowerCouple

end WaveTurbulence
