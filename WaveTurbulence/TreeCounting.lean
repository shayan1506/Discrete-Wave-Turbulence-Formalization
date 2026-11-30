/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.TreeFinset
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# Counting signed and coloured trees

The tree count of Section 2.1 (the display after the branching-rule figure):
`|⨆_{ι,η} 𝒯_n^{ι,η}| ≤ 4 binom(5n+1, n) ≤ (40e)^{n+1}` (`card_trees_le`).

Proof: the preorder code of a tree (`true` for a branching node, `false` for a leaf) is a word of
length `5n + 1` with exactly `n` letters `true`, and it determines a tree of `𝒯_n^{ι,η}` (the
labels are determined by the root labels `(ι, η)`). Hence `|𝒯_n^{ι,η}| ≤ binom(5n+1, n)`.
-/

@[expose] public section

namespace WaveTurbulence

open LabelledTree Finset

/-- The preorder code of a tree: `true` for a branching node, `false` for a leaf. -/
def LabelledTree.code : LabelledTree → List Bool
  | leaf _ _ => [false]
  | node _ _ T₁ T₂ T₃ T₄ T₅ => true :: (T₁.code ++ T₂.code ++ T₃.code ++ T₄.code ++ T₅.code)

theorem LabelledTree.length_code (T : LabelledTree) :
    T.code.length = T.numNodes + T.numLeaves := by
  induction T with
  | leaf => rfl
  | node _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ h₅ =>
    simp only [code, numNodes, numLeaves, List.length_cons, List.length_append, h₁, h₂, h₃, h₄,
      h₅]
    ring

theorem LabelledTree.count_code (T : LabelledTree) : T.code.count true = T.numNodes := by
  induction T with
  | leaf => rfl
  | node _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ h₅ =>
    simp only [code, numNodes, List.count_cons_self, List.count_append, h₁, h₂, h₃, h₄, h₅]

/-- The code is prefix-free on each `𝒯^{ι,η}`: it determines the tree and the remainder. -/
theorem code_append_inj {n n' : ℕ} {ι : ℤˣ} {η : Fin 2} {T T' : LabelledTree}
    (hT : IsTree n ι η T) (hT' : IsTree n' ι η T') {r r' : List Bool}
    (h : T.code ++ r = T'.code ++ r') : T = T' ∧ r = r' := by
  induction hT generalizing n' T' r r' with
  | leaf ι η =>
    cases hT' with
    | leaf => simpa [code] using h
    | node => simp [code] at h
  | node h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ ih₃ ih₄ ih₅ =>
    cases hT' with
    | leaf => simp [code] at h
    | node h₁' h₂' h₃' h₄' h₅' =>
      simp only [code, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
      obtain ⟨e₁, g₁⟩ := ih₁ h₁' h
      obtain ⟨e₂, g₂⟩ := ih₂ h₂' g₁
      obtain ⟨e₃, g₃⟩ := ih₃ h₃' g₂
      obtain ⟨e₄, g₄⟩ := ih₄ h₄' g₃
      obtain ⟨e₅, g₅⟩ := ih₅ h₅' g₄
      exact ⟨by rw [e₁, e₂, e₃, e₄, e₅], g₅⟩

/-- The set of positions of the letter `true` in a word. -/
def trueIdx (l : List Bool) : Finset ℕ := (range l.length).filter fun i ↦ l[i]? = some true

theorem trueIdx_cons (b : Bool) (l : List Bool) :
    trueIdx (b :: l) = (if b then {0} else ∅) ∪ (trueIdx l).map ⟨Nat.succ, Nat.succ_injective⟩ := by
  ext i
  cases i with
  | zero => cases b <;> simp [trueIdx]
  | succ i => cases b <;> simp [trueIdx]

theorem card_trueIdx (l : List Bool) : (trueIdx l).card = l.count true := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [trueIdx_cons, card_union_of_disjoint]
    · cases b <;> simp [ih, add_comm]
    · rw [disjoint_left]
      intro a ha hb
      cases b <;> simp_all

theorem trueIdx_subset (l : List Bool) : trueIdx l ⊆ range l.length := filter_subset _ _

theorem eq_of_trueIdx_eq {l l' : List Bool} (hlen : l.length = l'.length)
    (h : trueIdx l = trueIdx l') : l = l' := by
  refine List.ext_getElem hlen fun i hi hi' ↦ ?_
  have key : ∀ m : List Bool, ∀ hm : i < m.length, (m[i] = true ↔ i ∈ trueIdx m) := by
    intro m hm
    simp [trueIdx, hm]
  have h1 := key l hi
  have h2 := key l' hi'
  rw [h] at h1
  cases hl : l[i] <;> cases hl' : l'[i] <;> simp_all

/-- `|𝒯_n^{ι,η}| ≤ binom(5n+1, n)`. -/
theorem card_treesFinset_le (n : ℕ) (ι : ℤˣ) (η : Fin 2) :
    (treesFinset n ι η).card ≤ (5 * n + 1).choose n := by
  have hlen : ∀ T ∈ treesFinset n ι η, T.code.length = 5 * n + 1 := by
    intro T hT
    have hT := mem_treesFinset.mp hT
    rw [LabelledTree.length_code, IsTree.numNodes_eq hT, IsTree.numLeaves_eq hT]
    ring
  rw [← card_range (5 * n + 1), ← card_powersetCard]
  refine card_le_card_of_injOn (fun T ↦ trueIdx T.code) (fun T hT ↦ ?_) (fun T hT T' hT' h ↦ ?_)
  · rw [mem_coe, mem_powersetCard]
    refine ⟨(hlen T hT) ▸ trueIdx_subset _, ?_⟩
    rw [card_trueIdx, LabelledTree.count_code, IsTree.numNodes_eq (mem_treesFinset.mp hT)]
  · have hc := eq_of_trueIdx_eq ((hlen T hT).trans (hlen T' hT').symm) h
    exact (code_append_inj (r := []) (r' := []) (mem_treesFinset.mp hT)
      (mem_treesFinset.mp hT') (by simpa using hc)).1

/-- **The tree count of Section 2.1**:
`|⨆_{ι ∈ {±}, η ∈ {0,1}} 𝒯_n^{ι,η}| ≤ 4 binom(5n+1, n) ≤ (40e)^{n+1}`. -/
theorem card_trees_le (n : ℕ) :
    (∑ ι : ℤˣ, ∑ η : Fin 2, (treesFinset n ι η).card) ≤ 4 * (5 * n + 1).choose n ∧
      (4 * (5 * n + 1).choose n : ℝ) ≤ (40 * Real.exp 1) ^ (n + 1) := by
  constructor
  · calc (∑ ι : ℤˣ, ∑ η : Fin 2, (treesFinset n ι η).card)
        ≤ ∑ _ι : ℤˣ, ∑ _η : Fin 2, (5 * n + 1).choose n :=
          sum_le_sum fun ι _ ↦ sum_le_sum fun η _ ↦ card_treesFinset_le n ι η
      _ = 4 * (5 * n + 1).choose n := by
          simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Fintype.card_units_int]
          ring
  · have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hchoose : ((5 * n + 1).choose n : ℝ) ≤ 2 ^ (5 * n + 1) := by
      exact_mod_cast Nat.choose_le_two_pow (5 * n + 1) n
    calc (4 * (5 * n + 1).choose n : ℝ)
        ≤ 4 * 2 ^ (5 * n + 1) := by gcongr
      _ = 8 * 32 ^ n := by rw [pow_succ, pow_mul]; norm_num; ring
      _ ≤ 80 * 80 ^ n := by gcongr <;> norm_num
      _ = 80 ^ (n + 1) := by ring
      _ ≤ (40 * Real.exp 1) ^ (n + 1) := by gcongr; linarith

end WaveTurbulence
