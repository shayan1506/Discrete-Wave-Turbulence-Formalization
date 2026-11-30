/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.Trees
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FinCases

/-!
# Finite enumeration of `𝒯_n^{ι,η}`

`treesFinset n ι η` is a `Finset` enumerating `𝒯_n^{ι,η}` (`mem_treesFinset`), built along the
recursion (2.4): `𝒯_{n+1}^{ι,η}` is the disjoint union over `(n₁,…,n₅)` with `∑ n_i = n` of the
images of `𝒯_{n₁}^{ι,η} × 𝒯_{n₂}^{-ι,η} × 𝒯_{n₃}^{-ι,η} × 𝒯_{n₄}^{ι,\bar η} × 𝒯_{n₅}^{ι,\bar η}`
under `•`. The resulting sum decomposition `sum_treesFinset_succ` is what turns the recursion of
the Dyson coefficients into sums over trees (Lemma 2.5).
-/

@[expose] public section

namespace WaveTurbulence

open LabelledTree Finset

/-- The signs of the five children of a node of sign `ι`: `(ι, -ι, -ι, ι, ι)`. -/
def childSign (ι : ℤˣ) : Fin 5 → ℤˣ := ![ι, -ι, -ι, ι, ι]

/-- The colours of the five children of a node of colour `η`: `(η, η, η, \bar η, \bar η)`. -/
def childColour (η : Fin 2) : Fin 5 → Fin 2 := ![η, η, η, 1 - η, 1 - η]

/-- `•(T₀,…,T₄)` with root sign `ι` and colour `η`, from a tuple of children. -/
def nodeOf (ι : ℤˣ) (η : Fin 2) (T : Fin 5 → LabelledTree) : LabelledTree :=
  node ι η (T 0) (T 1) (T 2) (T 3) (T 4)

theorem nodeOf_injective (ι : ℤˣ) (η : Fin 2) : Function.Injective (nodeOf ι η) := by
  intro T T' h
  simp only [nodeOf, node.injEq, true_and] at h
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  ext i
  fin_cases i <;> assumption

theorem le_of_mem_antidiagonalTuple {n : ℕ} {m : Fin 5 → ℕ}
    (hm : m ∈ Nat.antidiagonalTuple 5 n) (i : Fin 5) : m i ≤ n := by
  rw [Nat.mem_antidiagonalTuple] at hm
  rw [← hm]
  exact Finset.single_le_sum (fun j _ ↦ Nat.zero_le (m j)) (Finset.mem_univ i)

/-- A `Finset` enumerating `𝒯_n^{ι,η}`, defined along the recursion (2.4). -/
def treesFinset : ℕ → ℤˣ → Fin 2 → Finset LabelledTree
  | 0, ι, η => {leaf ι η}
  | n + 1, ι, η => (Nat.antidiagonalTuple 5 n).attach.biUnion fun m ↦
      (Fintype.piFinset fun i : Fin 5 ↦
          treesFinset (m.1 i) (childSign ι i) (childColour η i)).image (nodeOf ι η)
decreasing_by exact Nat.lt_succ_of_le (le_of_mem_antidiagonalTuple m.2 i)

theorem treesFinset_zero (ι : ℤˣ) (η : Fin 2) : treesFinset 0 ι η = {leaf ι η} := by
  rw [treesFinset]

theorem treesFinset_succ (n : ℕ) (ι : ℤˣ) (η : Fin 2) :
    treesFinset (n + 1) ι η = (Nat.antidiagonalTuple 5 n).attach.biUnion fun m ↦
      (Fintype.piFinset fun i : Fin 5 ↦
          treesFinset (m.1 i) (childSign ι i) (childColour η i)).image (nodeOf ι η) := by
  rw [treesFinset]

theorem isTree_nodeOf_iff {n₁ n₂ n₃ n₄ n₅ : ℕ} {ι : ℤˣ} {η : Fin 2} {T : Fin 5 → LabelledTree} :
    (IsTree n₁ ι η (T 0) ∧ IsTree n₂ (-ι) η (T 1) ∧ IsTree n₃ (-ι) η (T 2) ∧
        IsTree n₄ ι (1 - η) (T 3) ∧ IsTree n₅ ι (1 - η) (T 4)) →
      IsTree (n₁ + n₂ + n₃ + n₄ + n₅ + 1) ι η (nodeOf ι η T) :=
  fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ IsTree.node h₁ h₂ h₃ h₄ h₅

/-- `treesFinset` enumerates exactly `𝒯_n^{ι,η}`. -/
theorem mem_treesFinset {n : ℕ} {ι : ℤˣ} {η : Fin 2} {T : LabelledTree} :
    T ∈ treesFinset n ι η ↔ T ∈ trees n ι η := by
  induction n using Nat.strong_induction_on generalizing ι η T with
  | _ n ih =>
  cases n with
  | zero => rw [treesFinset_zero, mem_singleton, mem_trees_zero]
  | succ n =>
    rw [treesFinset_succ, mem_trees_succ]
    simp only [mem_biUnion, mem_attach, true_and, mem_image, Fintype.mem_piFinset,
      Subtype.exists]
    constructor
    · rintro ⟨m, hm, T', hT', rfl⟩
      have hle := le_of_mem_antidiagonalTuple hm
      have hT'' : ∀ i, T' i ∈ trees (m i) (childSign ι i) (childColour η i) :=
        fun i ↦ (ih (m i) (Nat.lt_succ_of_le (hle i))).mp (hT' i)
      refine ⟨m 0, m 1, m 2, m 3, m 4, T' 0, T' 1, T' 2, T' 3, T' 4, rfl, hT'' 0, hT'' 1,
        hT'' 2, hT'' 3, hT'' 4, ?_⟩
      rw [Nat.mem_antidiagonalTuple, Fin.sum_univ_five] at hm
      exact hm
    · rintro ⟨n₁, n₂, n₃, n₄, n₅, T₁, T₂, T₃, T₄, T₅, rfl, h₁, h₂, h₃, h₄, h₅, hn⟩
      refine ⟨![n₁, n₂, n₃, n₄, n₅], ?_, ![T₁, T₂, T₃, T₄, T₅], fun i ↦ ?_, rfl⟩
      · rw [Nat.mem_antidiagonalTuple, Fin.sum_univ_five]
        simpa using hn
      · fin_cases i
        · exact (ih n₁ (by omega)).mpr h₁
        · exact (ih n₂ (by omega)).mpr h₂
        · exact (ih n₃ (by omega)).mpr h₃
        · exact (ih n₄ (by omega)).mpr h₄
        · exact (ih n₅ (by omega)).mpr h₅

theorem numNodes_eq_of_mem_treesFinset {n : ℕ} {ι : ℤˣ} {η : Fin 2} {T : LabelledTree}
    (hT : T ∈ treesFinset n ι η) : T.numNodes = n :=
  IsTree.numNodes_eq (mem_treesFinset.mp hT)

/-- The images in the recursion (2.4) for distinct `(n₁,…,n₅)` are disjoint. -/
theorem pairwiseDisjoint_treesFinset_succ (n : ℕ) (ι : ℤˣ) (η : Fin 2) :
    ((Nat.antidiagonalTuple 5 n).attach : Set {m // m ∈ Nat.antidiagonalTuple 5 n}).PairwiseDisjoint
      fun m ↦ (Fintype.piFinset fun i : Fin 5 ↦
          treesFinset (m.1 i) (childSign ι i) (childColour η i)).image (nodeOf ι η) := by
  intro m _ m' _ hne
  refine Finset.disjoint_left.mpr fun T hT hT' ↦ hne ?_
  simp only [mem_image, Fintype.mem_piFinset] at hT hT'
  obtain ⟨A, hA, rfl⟩ := hT
  obtain ⟨B, hB, hAB⟩ := hT'
  have hAB' := nodeOf_injective ι η hAB
  subst hAB'
  apply Subtype.ext
  funext i
  rw [← numNodes_eq_of_mem_treesFinset (hA i), ← numNodes_eq_of_mem_treesFinset (hB i)]

/-- **Sum decomposition along (2.4).** A sum over `𝒯_{n+1}^{ι,η}` is a sum over `(n₁,…,n₅)` with
`∑ n_i = n` and over the five subtrees. -/
theorem sum_treesFinset_succ {M : Type*} [AddCommMonoid M] (n : ℕ) (ι : ℤˣ) (η : Fin 2)
    (f : LabelledTree → M) :
    ∑ T ∈ treesFinset (n + 1) ι η, f T =
      ∑ m ∈ Nat.antidiagonalTuple 5 n,
        ∑ T ∈ Fintype.piFinset
            (fun i : Fin 5 ↦ treesFinset (m i) (childSign ι i) (childColour η i)),
          f (nodeOf ι η T) := by
  rw [treesFinset_succ, sum_biUnion (pairwiseDisjoint_treesFinset_succ n ι η)]
  rw [← sum_attach (Nat.antidiagonalTuple 5 n)]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [sum_image fun A _ B _ h ↦ nodeOf_injective ι η h]

/-- Multiplying all signs by `-1` is a bijection `𝒯_n^{ι,η} → 𝒯_n^{-ι,η}`. -/
theorem sum_treesFinset_neg {M : Type*} [AddCommMonoid M] (n : ℕ) (ι : ℤˣ) (η : Fin 2)
    (f : LabelledTree → M) :
    ∑ T ∈ treesFinset n ι η, f (T.mulSign (-1)) = ∑ T ∈ treesFinset n (-ι) η, f T := by
  refine sum_nbij (fun T ↦ T.mulSign (-1)) (fun T hT ↦ ?_) (fun T _ T' _ h ↦ ?_)
    (fun T hT ↦ ?_) (fun _ _ ↦ rfl)
  · rw [mem_treesFinset] at hT ⊢
    simpa using mulSign_mem_trees (-1) hT
  · simpa [mulSign_mulSign] using congrArg (LabelledTree.mulSign (-1)) h
  · refine ⟨T.mulSign (-1), ?_, ?_⟩
    · rw [mem_coe, mem_treesFinset] at hT ⊢
      simpa using mulSign_mem_trees (-1) hT
    · simp [mulSign_mulSign]

end WaveTurbulence
