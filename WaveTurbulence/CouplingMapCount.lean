/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.ResonantDefs
public import WaveTurbulence.SummedCoupleBounds
public import WaveTurbulence.SignRule

/-!
# Counting coupling maps and couples (Remark 3.8)

This file proves the counts of Remark 3.8 (couple cardinality) of the paper. The paper calls a
coupling map a pairing.

* `IsSignedCoupling.equivPN`: signed couplings of a finite signed set are the bijections
  `{sgn = 1} ≃ {sgn = -1}`; `natCard_isSignedCoupling` counts them.
* `Couple.card_leaves`: a couple with `n(C) = n` has `4n+2` leaves, of which `2n+1` have each
  sign. `natCard_couplingMaps_eq_factorial`: for a fixed pair of signed and coloured trees with
  opposite root signs there are exactly `(2n+1)!` coupling maps (`n = n₁ + n₂`).
* `card_treePairs_le`: the number of pairs of ordered quintic trees with total branching order
  `n`, including their signs and colours, is at most `Λ^{n+1}`; `crude_couple_count`
  (eq. (3.12)): `|⨆_{n₁+n₂=n} 𝒞_{n₁,n₂}| ≤ Λ^{n+1} (2n+1)!`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree Finset

/-! ## Signed couplings as bijections `{sgn = 1} ≃ {sgn = -1}` -/

section SignedCoupling

variable {α : Type*} (sgn : α → ℤˣ)

/-- The involution attached to a bijection `e : {sgn = 1} ≃ {sgn = -1}`. -/
def ofEquivPN (e : {a // sgn a = 1} ≃ {a // sgn a = -1}) (a : α) : α :=
  if h : sgn a = 1 then (e ⟨a, h⟩).1
  else (e.symm ⟨a, (Int.units_eq_one_or (sgn a)).resolve_left h⟩).1

variable {sgn}

theorem ofEquivPN_of_pos (e : {a // sgn a = 1} ≃ {a // sgn a = -1}) {a : α} (h : sgn a = 1) :
    ofEquivPN sgn e a = (e ⟨a, h⟩).1 := dite_eq_left h

theorem ofEquivPN_of_neg (e : {a // sgn a = 1} ≃ {a // sgn a = -1}) {a : α} (h : sgn a = -1) :
    ofEquivPN sgn e a = (e.symm ⟨a, h⟩).1 :=
  dite_eq_right (by rw [h]; decide)

theorem isSignedCoupling_ofEquivPN (e : {a // sgn a = 1} ≃ {a // sgn a = -1}) :
    IsSignedCoupling sgn (ofEquivPN sgn e) := by
  refine IsSignedCoupling.of_sign_apply (fun a ↦ ?_) (fun a ↦ ?_)
  · rcases Int.units_eq_one_or (sgn a) with h | h
    · rw [ofEquivPN_of_pos e h, ofEquivPN_of_neg e (e ⟨a, h⟩).2]
      simp
    · rw [ofEquivPN_of_neg e h, ofEquivPN_of_pos e (e.symm ⟨a, h⟩).2]
      simp
  · rcases Int.units_eq_one_or (sgn a) with h | h
    · rw [ofEquivPN_of_pos e h, (e ⟨a, h⟩).2, h]
    · rw [ofEquivPN_of_neg e h, (e.symm ⟨a, h⟩).2, h, neg_neg]

/-- The signed couplings of `sgn` are the bijections `{sgn = 1} ≃ {sgn = -1}`. -/
def IsSignedCoupling.equivPN :
    {σ : α → α // IsSignedCoupling sgn σ} ≃ ({a // sgn a = 1} ≃ {a // sgn a = -1}) where
  toFun σ :=
    { toFun := fun p ↦ ⟨σ.1 p.1, σ.2.sign_of_pos p.2⟩
      invFun := fun m ↦ ⟨σ.1 m.1, σ.2.sign_of_neg m.2⟩
      left_inv := fun p ↦ Subtype.ext (σ.2.1 p.1)
      right_inv := fun m ↦ Subtype.ext (σ.2.1 m.1) }
  invFun e := ⟨ofEquivPN sgn e, isSignedCoupling_ofEquivPN e⟩
  left_inv σ := by
    apply Subtype.ext
    funext a
    dsimp only
    rcases Int.units_eq_one_or (sgn a) with h | h
    · rw [ofEquivPN_of_pos _ h]
      rfl
    · rw [ofEquivPN_of_neg _ h]
      rfl
  right_inv e := by
    ext p
    change ofEquivPN sgn e p.1 = (e p).1
    rw [ofEquivPN_of_pos e p.2]

variable [Fintype α]

/-- The number of signed couplings: `|{sgn = 1}|!` if `|{sgn = 1}| = |{sgn = -1}|`, else `0`. -/
theorem natCard_isSignedCoupling :
    Nat.card {σ : α → α // IsSignedCoupling sgn σ} =
      if Fintype.card {a // sgn a = 1} = Fintype.card {a // sgn a = -1} then
        (Fintype.card {a // sgn a = 1}).factorial else 0 := by
  classical
  rw [Nat.card_congr IsSignedCoupling.equivPN]
  split_ifs with h
  · rw [Nat.card_eq_fintype_card, Fintype.card_equiv (Fintype.equivOfCardEq h)]
  · have : IsEmpty ({a // sgn a = 1} ≃ {a // sgn a = -1}) :=
      ⟨fun e ↦ h (Fintype.card_congr e)⟩
    exact Nat.card_of_isEmpty

/-- `|{sgn = 1}| + |{sgn = -1}| = |α|`. -/
theorem card_pos_add_card_neg :
    (Fintype.card {a // sgn a = 1} : ℤ) + Fintype.card {a // sgn a = -1} = Fintype.card α := by
  classical
  have h : ∀ a, ((if sgn a = 1 then 1 else 0) + (if sgn a = -1 then 1 else 0) : ℤ) = 1 := by
    intro a
    rcases Int.units_eq_one_or (sgn a) with h | h <;> rw [h] <;> decide
  rw [Fintype.card_subtype, Fintype.card_subtype, Finset.natCast_card_filter,
    Finset.natCast_card_filter, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun a _ ↦ h a]
  simp

/-- `|{sgn = 1}| - |{sgn = -1}| = ∑_a sgn a`. -/
theorem card_pos_sub_card_neg :
    (Fintype.card {a // sgn a = 1} : ℤ) - Fintype.card {a // sgn a = -1} = ∑ a, (sgn a : ℤ) := by
  classical
  have h : ∀ a, ((if sgn a = 1 then 1 else 0) - (if sgn a = -1 then 1 else 0) : ℤ) = sgn a := by
    intro a
    rcases Int.units_eq_one_or (sgn a) with h | h <;> rw [h] <;> decide
  rw [Fintype.card_subtype, Fintype.card_subtype, Finset.natCast_card_filter,
    Finset.natCast_card_filter, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun a _ ↦ h a]

end SignedCoupling

/-! ## Leaves of a pair of trees -/

theorem IsTree.sum_signAt_leafSet {n : ℕ} {ι : ℤˣ} {η : Fin 2} {T : LabelledTree}
    (hT : IsTree n ι η T) : ∑ l ∈ T.leafSet, ((T.signAt l : ℤˣ) : ℤ) = ι := by
  have h := hT.sum_signAt_leaves T.nil_mem_vtxSet
  rw [filter_true_of_mem fun l _ ↦ List.nil_prefix] at h
  rw [h, signAt, subtreeAt_nil, hT.sign_eq]

/-- `∑_{𝔩 ∈ ℒ(T) ⊔ ℒ(T')} ι_𝔩 = ι + ι'`. -/
theorem sum_coupleLeafSign {n₁ n₂ : ℕ} {ι ι' : ℤˣ} {η η' : Fin 2} {T T' : LabelledTree}
    (hT : T ∈ trees n₁ ι η) (hT' : T' ∈ trees n₂ ι' η') :
    ∑ l : CoupleLeaf T T', (coupleLeafSign l : ℤ) = ι + ι' := by
  rw [Fintype.sum_sum_type]
  simp only [coupleLeafSign, Sum.elim_inl, Sum.elim_inr]
  rw [Finset.sum_coe_sort T.leafSet (fun l ↦ ((T.signAt l : ℤˣ) : ℤ)),
    Finset.sum_coe_sort T'.leafSet (fun l ↦ ((T'.signAt l : ℤˣ) : ℤ)),
    IsTree.sum_signAt_leafSet hT, IsTree.sum_signAt_leafSet hT']

/-- `|ℒ(T) ⊔ ℒ(T')| = 4(n(T) + n(T')) + 2`. -/
theorem card_coupleLeaf (T T' : LabelledTree) :
    Fintype.card (CoupleLeaf T T') = 4 * (T.numNodes + T'.numNodes) + 2 := by
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, card_leafSet, card_leafSet,
    numLeaves_eq_four_mul_add_one, numLeaves_eq_four_mul_add_one]
  ring

/-- For trees with `n(T) + n(T') = n`, there are at most `(2n+1)!` coupling maps. -/
theorem natCard_couplingMaps_le_factorial (T T' : LabelledTree) :
    Nat.card {σ : CoupleLeaf T T' → CoupleLeaf T T' // IsCouplingMap σ} ≤
      (2 * (T.numNodes + T'.numNodes) + 1).factorial := by
  change Nat.card {σ : CoupleLeaf T T' → CoupleLeaf T T' // IsSignedCoupling coupleLeafSign σ} ≤ _
  rw [natCard_isSignedCoupling]
  split_ifs with h
  · have h1 := card_pos_add_card_neg (sgn := coupleLeafSign (T := T) (T' := T'))
    rw [card_coupleLeaf] at h1
    have h2 : Fintype.card {a : CoupleLeaf T T' // coupleLeafSign a = 1} =
        2 * (T.numNodes + T'.numNodes) + 1 := by
      rw [h] at h1 ⊢; omega
    rw [h2]
  · exact Nat.zero_le _

/-- **Remark 3.8 (couple cardinality).** For a fixed pair of signed and
coloured trees `T ∈ 𝒯_{n₁}^{ι,η}`, `T' ∈ 𝒯_{n₂}^{-ι,η'}` with opposite root signs, there are
exactly `(2n+1)!` coupling maps, `n = n₁ + n₂`. -/
theorem natCard_couplingMaps_eq_factorial {n₁ n₂ : ℕ} {ι : ℤˣ} {η η' : Fin 2}
    {T T' : LabelledTree} (hT : T ∈ trees n₁ ι η) (hT' : T' ∈ trees n₂ (-ι) η') :
    Nat.card {σ : CoupleLeaf T T' → CoupleLeaf T T' // IsCouplingMap σ} =
      (2 * (n₁ + n₂) + 1).factorial := by
  change Nat.card {σ : CoupleLeaf T T' → CoupleLeaf T T' // IsSignedCoupling coupleLeafSign σ} = _
  rw [natCard_isSignedCoupling]
  have h1 := card_pos_add_card_neg (sgn := coupleLeafSign (T := T) (T' := T'))
  have h2 := card_pos_sub_card_neg (sgn := coupleLeafSign (T := T) (T' := T'))
  rw [card_coupleLeaf, IsTree.numNodes_eq hT, IsTree.numNodes_eq hT'] at h1
  rw [sum_coupleLeafSign hT hT', Units.val_neg, add_neg_cancel] at h2
  have hP : Fintype.card {a : CoupleLeaf T T' // coupleLeafSign a = 1} = 2 * (n₁ + n₂) + 1 := by
    omega
  have hN : Fintype.card {a : CoupleLeaf T T' // coupleLeafSign a = -1} = 2 * (n₁ + n₂) + 1 := by
    omega
  rw [ite_eq_left (hP.trans hN.symm), hP]

/-! ## The same counts for the trees of a couple -/

namespace Couple

variable (C : Couple)

/-- **Remark 3.8 (couple cardinality).** A couple with `n(C) = n` has
`4n+2` leaves, of which `2n+1` have each sign. -/
theorem card_leaves :
    Fintype.card (CoupleLeaf C.T C.T') = 4 * Fintype.card C.Node + 2 ∧
      Fintype.card C.PosLeaf = 2 * Fintype.card C.Node + 1 ∧
      Fintype.card C.NegLeaf = 2 * Fintype.card C.Node + 1 := by
  have hL : Fintype.card (CoupleLeaf C.T C.T') = 4 * Fintype.card C.Node + 2 := by
    have hN : Fintype.card C.Node = C.T.numNodes + C.T'.numNodes := by
      simp only [Couple.Node, Fintype.card_sum, Fintype.card_coe, card_nodeSet]
    rw [card_coupleLeaf, hN]
  have hP := C.card_posLeaf
  have h1 := card_pos_add_card_neg (sgn := coupleLeafSign (T := C.T) (T' := C.T'))
  refine ⟨hL, hP, ?_⟩
  change Fintype.card {l : CoupleLeaf C.T C.T' // coupleLeafSign l = -1} = _
  change Fintype.card {l : CoupleLeaf C.T C.T' // coupleLeafSign l = 1} = _ at hP
  omega

end Couple

/-! ## The crude couple count -/

open Classical in
/-- One class: `|𝒞_{n₁,n₂}^{η,η',ι,ι'}| ≤ |𝒯_{n₁}^{ι,η}| |𝒯_{n₂}^{ι',η'}| (2(n₁+n₂)+1)!`. -/
theorem card_coupleFinset_le (n₁ n₂ : ℕ) (η η' : Fin 2) (ι ι' : ℤˣ) :
    ((coupleFinset n₁ n₂ η η' ι ι').card : ℝ) ≤
      (treesFinset n₁ ι η).card * (treesFinset n₂ ι' η').card *
        (2 * (n₁ + n₂) + 1).factorial := by
  have h := sum_coupleFinset_le (n₁ := n₁) (n₂ := n₂) (η := η) (η' := η') (ι := ι) (ι' := ι')
    (fun _ ↦ (1 : ℝ)) fun _ ↦ zero_le_one
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at h
  refine h.trans ?_
  calc ∑ p ∈ treesFinset n₁ ι η ×ˢ treesFinset n₂ ι' η',
        (Fintype.card {σ : CoupleLeaf p.1 p.2 → CoupleLeaf p.1 p.2 // IsCouplingMap σ} : ℝ)
      ≤ ∑ _p ∈ treesFinset n₁ ι η ×ˢ treesFinset n₂ ι' η',
          ((2 * (n₁ + n₂) + 1).factorial : ℝ) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
        have hle := natCard_couplingMaps_le_factorial p.1 p.2
        rw [numNodes_eq_of_mem_treesFinset hp1, numNodes_eq_of_mem_treesFinset hp2] at hle
        rw [Fintype.card_eq_nat_card]
        exact_mod_cast hle
    _ = (treesFinset n₁ ι η).card * (treesFinset n₂ ι' η').card *
          ((2 * (n₁ + n₂) + 1).factorial : ℝ) := by
        rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul]
        push_cast
        ring

/-- The tree constant `(n+1) · 16 · (40e)^{n+2} ≤ Λ^{n+1}` with `Λ = 32 (40e)²`. -/
theorem treePairs_const_le (n : ℕ) :
    ((n : ℝ) + 1) * (16 * (40 * Real.exp 1) ^ (n + 2)) ≤
      (32 * (40 * Real.exp 1) ^ 2) ^ (n + 1) := by
  set A : ℝ := 40 * Real.exp 1 with hA
  have hA1 : 1 ≤ A := by
    have := Real.add_one_le_exp 1
    rw [hA]; nlinarith
  clear_value A
  have hn : ((n : ℝ) + 1) ≤ 2 ^ (n + 1) := by
    have := (n + 1).lt_two_pow_self
    exact_mod_cast this.le
  have h16 : (16 : ℝ) ≤ 16 ^ (n + 1) := le_self_pow₀ (by norm_num) (Nat.succ_ne_zero n)
  have hAp : A ^ (n + 2) ≤ (A ^ 2) ^ (n + 1) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hA1 (by omega)
  calc ((n : ℝ) + 1) * (16 * A ^ (n + 2)) ≤ 2 ^ (n + 1) * (16 ^ (n + 1) * (A ^ 2) ^ (n + 1)) := by
        gcongr
    _ = (32 * A ^ 2) ^ (n + 1) := by
        rw [show (32 : ℝ) * A ^ 2 = 2 * (16 * A ^ 2) by ring, mul_pow, mul_pow]

/-- **Remark 3.8 (couple cardinality).** The number of pairs of ordered
quintic trees with total branching order `n`, including their signs and colours, is bounded by
`Λ^{n+1}`: `∑_{n₁+n₂=n} ∑_{ι,η,ι',η'} |𝒯_{n₁}^{ι,η}| |𝒯_{n₂}^{ι',η'}| ≤ Λ^{n+1}`, with an absolute
constant `Λ`. (`treesFinset n ι η` is the finite set `𝒯_n^{ι,η}`, `mem_treesFinset`.) -/
theorem card_treePairs_le : ∃ Λ : ℝ, 0 < Λ ∧ ∀ n : ℕ,
    ((∑ n₁ ∈ range (n + 1), ∑ η : Fin 2, ∑ η' : Fin 2, ∑ ι : ℤˣ, ∑ ι' : ℤˣ,
      (treesFinset n₁ ι η).card * (treesFinset (n - n₁) ι' η').card : ℕ) : ℝ) ≤ Λ ^ (n + 1) := by
  refine ⟨32 * (40 * Real.exp 1) ^ 2, by positivity, fun n ↦ ?_⟩
  refine le_trans ?_ (treePairs_const_le n)
  rw [← sum_const_classes]
  push_cast
  refine sum_le_sum fun n₁ hn₁ ↦ sum_le_sum fun η _ ↦ sum_le_sum fun η' _ ↦
    sum_le_sum fun ι _ ↦ sum_le_sum fun ι' _ ↦ ?_
  have h12 : n₁ + 1 + (n - n₁ + 1) = n + 2 := by
    have := mem_range.mp hn₁; omega
  calc ((treesFinset n₁ ι η).card : ℝ) * (treesFinset (n - n₁) ι' η').card
      ≤ (40 * Real.exp 1) ^ (n₁ + 1) * (40 * Real.exp 1) ^ (n - n₁ + 1) :=
        mul_le_mul (card_treesFinset_le_pow n₁ ι η) (card_treesFinset_le_pow (n - n₁) ι' η')
          (by positivity) (by positivity)
    _ = (40 * Real.exp 1) ^ (n + 2) := by rw [← pow_add, h12]

/-- **Remark 3.8 (couple cardinality), eq. (3.12).**
`|⨆_{n₁+n₂=n} 𝒞_{n₁,n₂}| ≤ Λ^{n+1} (2n+1)!`, where `𝒞_{n₁,n₂} = ⨆_{η,η',ι,ι'} 𝒞_{n₁,n₂}^{η,η',ι,ι'}`
(Definition 2.9). The cardinality of the disjoint union is the sum of the
cardinalities of the classes; `Λ` is an absolute constant (it does not depend on `n`). -/
theorem crude_couple_count : ∃ Λ : ℝ, 0 < Λ ∧ ∀ n : ℕ,
    ((∑ n₁ ∈ range (n + 1), ∑ η : Fin 2, ∑ η' : Fin 2, ∑ ι : ℤˣ, ∑ ι' : ℤˣ,
      (coupleFinset n₁ (n - n₁) η η' ι ι').card : ℕ) : ℝ) ≤
      Λ ^ (n + 1) * (2 * n + 1).factorial := by
  obtain ⟨Λ, hΛ, hT⟩ := card_treePairs_le
  refine ⟨Λ, hΛ, fun n ↦ ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hT n) (by positivity))
  push_cast
  rw [sum_mul]
  refine sum_le_sum fun n₁ hn₁ ↦ ?_
  rw [sum_mul]
  refine sum_le_sum fun η _ ↦ ?_
  rw [sum_mul]
  refine sum_le_sum fun η' _ ↦ ?_
  rw [sum_mul]
  refine sum_le_sum fun ι _ ↦ ?_
  rw [sum_mul]
  refine sum_le_sum fun ι' _ ↦ ?_
  have h12 : n₁ + (n - n₁) = n := by have := mem_range.mp hn₁; omega
  have h := card_coupleFinset_le n₁ (n - n₁) η η' ι ι'
  rw [h12] at h
  exact h

end WaveTurbulence
