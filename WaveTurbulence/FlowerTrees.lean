/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.CoupleObjects
public import WaveTurbulence.TreePositions
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Flower trees, `J^𝔣_T`, `𝓛`, `𝒢_T`, `𝒴` and flower couples

The objects of Section 3.4: the remainder terms of eq. (3.47), flower trees (Definition 3.18), the
flower tree functional (Definition 3.19), the flower kernel `𝒢_T` (eq. (3.53)), the kernel sums
`𝒴` (eq. (3.56)) and flower couples (Definition 3.22).

* Flower trees `(𝒯_n^{ι,η})^𝔣` are the inductive family `FlowerTree N n ι η`. Its two
  constructors are the two clauses of the recursion (3.48), and the constructor tag `i` is the
  outer `⊔_{i ∈ ⟦1,5⟧}`. The forgetful map `F ↦ (F.toTree, F.flowerPos)` to an ordinary tree with a
  marked leaf is injective (`marking_injective`). So `𝒟_k`, `K_T`, `Ω`, `Q`, `I_T`, `n(T)`, `ℒ(T)`
  and couples are the existing objects applied to `F.toTree`.
* **Internal auxiliaries.** `flowerLinear` (`𝓛`), `flowerForcing` (`𝒲`), `flowerRemainder1`–`4`
  (`𝓡^j`), `signedFlowerIterate` and `flowerTerm` (`J^𝔣_T`) act on paths
  `v : ℝ → Fin 2 → A(𝕋_L^d)` with values in the Wiener algebra, and their time integrals are
  Bochner integrals. They denote the paper's objects only for `v` continuous on `[0, tEnd]` and
  `t ∈ [0, tEnd]`, which every statement about them assumes. The operators on
  `𝒳² = C([0, δε⁻¹], H^s)²` of Section 3.5 are built from them in `FlowerX.lean`.
* `LabelledTree.stemNodes` is an internal helper: the nodes on the stem. `FlowerTree.height` is
  their number, which is `n` for `T ∈ (𝒯_n^{ι,η})^𝔣` (`height_eq`).
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree Finset MeasureTheory Torus WienerAlgebra

/-! ### General tree lemmas -/

namespace LabelledTree

theorem child_nodeOf (ι : ℤˣ) (η : Fin 2) (c : Fin 5 → LabelledTree) (i : Fin 5) :
    (nodeOf ι η c).child i = c i := by
  fin_cases i <;> rfl

theorem nodeSet_nodeOf (ι : ℤˣ) (η : Fin 2) (c : Fin 5 → LabelledTree) :
    (nodeOf ι η c).nodeSet = insert [] ((univ.sigma fun j ↦ (c j).nodeSet).map consEmb) := by
  rw [nodeOf, nodeSet_node]
  congr 3
  funext j
  fin_cases j <;> rfl

/-- Internal helper: the nodes of `T` on the path to position `𝔣`. For a flower marking (`𝔣` a leaf)
these are the nodes of the stem. -/
def stemNodes (T : LabelledTree) (𝔣 : List (Fin 5)) : Finset (List (Fin 5)) :=
  T.nodeSet.filter (· <+: 𝔣)

theorem card_stemNodes_nodeOf (ι : ℤˣ) (η : Fin 2) (c : Fin 5 → LabelledTree) (i : Fin 5)
    (p : List (Fin 5)) :
    ((nodeOf ι η c).stemNodes (i :: p)).card = ((c i).stemNodes p).card + 1 := by
  rw [stemNodes, nodeSet_nodeOf, filter_insert]
  simp only [List.nil_prefix, ↓reduceIte]
  rw [filter_map, card_insert_of_notMem (nil_not_mem_map_consEmb _), card_map]
  congr 1
  rw [stemNodes]
  symm
  refine Finset.card_nbij' (fun q ↦ (⟨i, q⟩ : Σ _ : Fin 5, List (Fin 5))) (fun x ↦ x.2)
    ?_ ?_ ?_ ?_
  · intro q hq
    simp only [coe_filter, Set.mem_ofPred_eq] at hq
    simp [hq.1, hq.2]
  · rintro ⟨j, q⟩ hx
    simp only [coe_filter, mem_sigma, mem_univ, true_and, Function.comp_apply, consEmb_apply,
      List.cons_prefix_cons, Set.mem_ofPred_eq] at hx
    obtain ⟨hq, rfl, hp⟩ := hx
    simp [hq, hp]
  · intro q _
    rfl
  · rintro ⟨j, q⟩ hx
    simp only [coe_filter, mem_sigma, mem_univ, true_and, Function.comp_apply, consEmb_apply,
      List.cons_prefix_cons, Set.mem_ofPred_eq] at hx
    obtain ⟨-, rfl, -⟩ := hx
    rfl

/-- `n(T) ≤ |𝔣| (4N+1)` when every subtree hanging off the stem to the leaf `𝔣` has at most `N`
branching nodes. -/
theorem numNodes_le_of_offStem (N : ℕ) (T : LabelledTree) :
    ∀ f : List (Fin 5), f ∈ T.leafSet →
      (∀ p ∈ T.stemNodes f, ∀ i : Fin 5, ¬ p ++ [i] <+: f →
        (T.subtreeAt (p ++ [i])).numNodes ≤ N) →
      T.numNodes ≤ f.length * (4 * N + 1) := by
  induction T with
  | leaf ι η => intro f _ _; simp [numNodes]
  | node ι η T₀ T₁ T₂ T₃ T₄ ih₀ ih₁ ih₂ ih₃ ih₄ =>
    intro f hf hoff
    cases f with
    | nil => exact absurd hf nil_not_mem_leafSet_node
    | cons i f =>
      have hf' : f ∈ ((node ι η T₀ T₁ T₂ T₃ T₄).child i).leafSet := (mem_leafSet_cons.mp hf).2
      have hoff' : ∀ p ∈ ((node ι η T₀ T₁ T₂ T₃ T₄).child i).stemNodes f, ∀ j : Fin 5,
          ¬ p ++ [j] <+: f →
            (((node ι η T₀ T₁ T₂ T₃ T₄).child i).subtreeAt (p ++ [j])).numNodes ≤ N := by
        intro p hp j hj
        have hp' : i :: p ∈ (node ι η T₀ T₁ T₂ T₃ T₄).stemNodes (i :: f) := by
          simp only [stemNodes, Finset.mem_filter, List.cons_prefix_cons, true_and] at hp ⊢
          exact ⟨mem_nodeSet_cons.mpr ⟨⟨ι, η, T₀, T₁, T₂, T₃, T₄, rfl⟩, hp.1⟩, hp.2⟩
        have := hoff (i :: p) hp' j (by simpa [List.cons_prefix_cons] using hj)
        simpa using this
      have hroot : ∀ j, j ≠ i → ((node ι η T₀ T₁ T₂ T₃ T₄).child j).numNodes ≤ N := by
        intro j hj
        have h0 : [] ∈ (node ι η T₀ T₁ T₂ T₃ T₄).stemNodes (i :: f) := by
          simp only [stemNodes, Finset.mem_filter, List.nil_prefix, and_true]
          exact nil_mem_nodeSet_node
        have := hoff [] h0 j (by simp [List.cons_prefix_cons, hj])
        simpa using this
      have hi : ((node ι η T₀ T₁ T₂ T₃ T₄).child i).numNodes ≤ f.length * (4 * N + 1) := by
        fin_cases i
        · exact ih₀ f hf' hoff'
        · exact ih₁ f hf' hoff'
        · exact ih₂ f hf' hoff'
        · exact ih₃ f hf' hoff'
        · exact ih₄ f hf' hoff'
      have hsum : (node ι η T₀ T₁ T₂ T₃ T₄).numNodes =
          ∑ j, ((node ι η T₀ T₁ T₂ T₃ T₄).child j).numNodes + 1 := by
        simp [numNodes, Fin.sum_univ_five, child_node]
      have hrest : ∑ j ∈ univ.erase i, ((node ι η T₀ T₁ T₂ T₃ T₄).child j).numNodes ≤
          ∑ _j ∈ univ.erase i, N :=
        Finset.sum_le_sum fun j hj ↦ hroot j (Finset.ne_of_mem_erase hj)
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, smul_eq_mul] at hrest
      rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), List.length_cons, Nat.succ_mul]
      omega

end LabelledTree

/-! ### `𝒯_{≤N}^{ι,η}` -/

/-- `𝒯_{≤N}^{ι,η} = ⊔_{m=0}^N 𝒯_m^{ι,η}` (the union is disjoint since `m = n(T)`). -/
def treesLE (N : ℕ) (ι : ℤˣ) (η : Fin 2) : Set LabelledTree :=
  {T | ∃ m ≤ N, T ∈ trees m ι η}

/-- A `Finset` enumerating `𝒯_{≤N}^{ι,η}`. -/
def treesLEFinset (N : ℕ) (ι : ℤˣ) (η : Fin 2) : Finset LabelledTree :=
  (range (N + 1)).biUnion fun m ↦ treesFinset m ι η

theorem mem_treesLEFinset {N : ℕ} {ι : ℤˣ} {η : Fin 2} {T : LabelledTree} :
    T ∈ treesLEFinset N ι η ↔ T ∈ treesLE N ι η := by
  simp [treesLEFinset, treesLE, mem_treesFinset]

instance (N : ℕ) (ι : ℤˣ) (η : Fin 2) : Fintype (treesLE N ι η) :=
  Fintype.ofFinset (treesLEFinset N ι η) fun _ ↦ mem_treesLEFinset

/-! ### Flower trees (Definition 3.18) -/

/-- **Flower trees** `(𝒯_n^{ι,η})^𝔣` (Definition 3.18, off-stem scale `N`), eq. (3.48):
* `flower ι η` is the trivial flower tree `(𝔣, ι, η)`, the only element of `(𝒯_0^{ι,η})^𝔣`;
* `node i F T` is `•(T₁,…,T₅)` with the flower subtree `F ∈ (𝒯^i_n)^𝔣` in slot `i` and the
  ordinary trees `T_j ∈ 𝒯^j_{≤N}` in the slots `j ≠ i`, where `𝒯^1 = 𝒯^{ι,η}`,
  `𝒯^2 = 𝒯^3 = 𝒯^{-ι,η}`, `𝒯^4 = 𝒯^5 = 𝒯^{ι,\bar η}` (`childSign ι`, `childColour η`). -/
inductive FlowerTree (N : ℕ) : ℕ → ℤˣ → Fin 2 → Type
  | flower (ι : ℤˣ) (η : Fin 2) : FlowerTree N 0 ι η
  | node {n : ℕ} {ι : ℤˣ} {η : Fin 2} (i : Fin 5)
      (F : FlowerTree N n (childSign ι i) (childColour η i))
      (T : (j : {j : Fin 5 // j ≠ i}) → ↥(treesLE N (childSign ι j) (childColour η j))) :
      FlowerTree N (n + 1) ι η

namespace FlowerTree

variable {N : ℕ}

/-- The underlying ordinary tree; the flower becomes the leaf `(⊥, ι_𝔣, η_𝔣)`. -/
def toTree : {n : ℕ} → {ι : ℤˣ} → {η : Fin 2} → FlowerTree N n ι η → LabelledTree
  | _, ι, η, flower _ _ => leaf ι η
  | _, ι, η, node i F T => nodeOf ι η fun j ↦ if h : j = i then F.toTree else (T ⟨j, h⟩).1

/-- The position of the flower `𝔣` (child indices read from the root). -/
def flowerPos : {n : ℕ} → {ι : ℤˣ} → {η : Fin 2} → FlowerTree N n ι η → List (Fin 5)
  | _, _, _, flower _ _ => []
  | _, _, _, node i F _ => i :: F.flowerPos

theorem flowerPos_mem_leafSet : {n : ℕ} → {ι : ℤˣ} → {η : Fin 2} → (F : FlowerTree N n ι η) →
    F.flowerPos ∈ F.toTree.leafSet
  | _, _, _, flower ι η => by simp [flowerPos, toTree, leafSet]
  | _, ι, η, node i F T => by
    rw [flowerPos, toTree, mem_leafSet_cons, child_nodeOf]
    simp only [↓reduceDIte]
    exact ⟨⟨_, _, _, _, _, _, _, rfl⟩, flowerPos_mem_leafSet F⟩

theorem length_flowerPos : {n : ℕ} → {ι : ℤˣ} → {η : Fin 2} → (F : FlowerTree N n ι η) →
    F.flowerPos.length = n
  | _, _, _, flower _ _ => rfl
  | _, _, _, node _ F _ => by rw [flowerPos, List.length_cons, length_flowerPos F]

theorem flowerPos_ne_nil {n : ℕ} {ι : ℤˣ} {η : Fin 2} (F : FlowerTree N n ι η) (hn : 1 ≤ n) :
    F.flowerPos ≠ [] := by
  cases F with
  | flower => exact absurd hn (by norm_num)
  | node i F T => exact List.cons_ne_nil _ _

/-- The flower `𝔣 ∈ ℒ(T)`. -/
def flowerLeaf {n : ℕ} {ι : ℤˣ} {η : Fin 2} (F : FlowerTree N n ι η) : ↥F.toTree.leafSet :=
  ⟨F.flowerPos, F.flowerPos_mem_leafSet⟩

/-- The sign `ι_𝔣` of the flower. -/
def flowerSign {n : ℕ} {ι : ℤˣ} {η : Fin 2} (F : FlowerTree N n ι η) : ℤˣ :=
  F.toTree.signAt F.flowerPos

/-- The colour `η_𝔣` of the flower. -/
def flowerColour {n : ℕ} {ι : ℤˣ} {η : Fin 2} (F : FlowerTree N n ι η) : Fin 2 :=
  F.toTree.colourAt F.flowerPos

/-- The parent `P(𝔣) ∈ 𝒩(T)` of the flower, for height `n ≥ 1`. -/
def flowerParent {n : ℕ} {ι : ℤˣ} {η : Fin 2} (F : FlowerTree N n ι η) (hn : 1 ≤ n) :
    ↥F.toTree.nodeSet :=
  ⟨F.flowerPos.dropLast,
    dropLast_mem_nodeSet (mem_union_right _ F.flowerPos_mem_leafSet) (F.flowerPos_ne_nil hn)⟩

/-- `(𝒯_0^{ι,η})^𝔣 = {(𝔣,ι,η)}`. -/
def equivZero (ι : ℤˣ) (η : Fin 2) : FlowerTree N 0 ι η ≃ Unit where
  toFun _ := ()
  invFun _ := flower ι η
  left_inv F := by cases F; rfl
  right_inv _ := rfl

/-- The recursion for `(𝒯_{n+1}^{ι,η})^𝔣` as a tagged disjoint union. -/
def equivSucc (n : ℕ) (ι : ℤˣ) (η : Fin 2) :
    FlowerTree N (n + 1) ι η ≃ Σ i : Fin 5, FlowerTree N n (childSign ι i) (childColour η i) ×
      ((j : {j : Fin 5 // j ≠ i}) → ↥(treesLE N (childSign ι j) (childColour η j))) where
  toFun
    | node i F T => ⟨i, F, T⟩
  invFun x := node x.1 x.2.1 x.2.2
  left_inv F := by cases F; rfl
  right_inv _ := rfl

/-- The `Fintype` structure of `(𝒯_n^{ι,η})^𝔣`, by recursion on `n`. -/
@[instance_reducible]
def fintypeAux : (n : ℕ) → (ι : ℤˣ) → (η : Fin 2) → Fintype (FlowerTree N n ι η)
  | 0, ι, η => Fintype.ofEquiv Unit (equivZero ι η).symm
  | n + 1, ι, η =>
    letI : ∀ ι η, Fintype (FlowerTree N n ι η) := fintypeAux n
    Fintype.ofEquiv _ (equivSucc n ι η).symm

instance (n : ℕ) (ι : ℤˣ) (η : Fin 2) : Fintype (FlowerTree N n ι η) := fintypeAux n ι η

/-- Sums over `(𝒯_{n+1}^{ι,η})^𝔣` along the recursion. -/
theorem sum_succ {M : Type*} [AddCommMonoid M] (n : ℕ) (ι : ℤˣ) (η : Fin 2)
    (g : FlowerTree N (n + 1) ι η → M) :
    ∑ F, g F = ∑ i : Fin 5, ∑ F : FlowerTree N n (childSign ι i) (childColour η i),
      ∑ T : (j : {j : Fin 5 // j ≠ i}) → ↥(treesLE N (childSign ι j) (childColour η j)),
        g (node i F T) := by
  rw [← (equivSucc n ι η).symm.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type]
  rfl

end FlowerTree

namespace FlowerTree

variable {N n : ℕ} {ι : ℤˣ} {η : Fin 2}

/-- The height of a flower tree: the number of nodes on its stem. -/
def height (F : FlowerTree N n ι η) : ℕ := (F.toTree.stemNodes F.flowerPos).card

/-! #### Identification with ordinary trees with a marked leaf -/

theorem toTree_mem_trees : {n : ℕ} → {ι : ℤˣ} → {η : Fin 2} → (F : FlowerTree N n ι η) →
    F.toTree ∈ trees F.toTree.numNodes ι η
  | _, ι, η, flower _ _ => IsTree.leaf ι η
  | _, ι, η, node i F T => by
    have hc : ∀ j : Fin 5,
        IsTree ((if h : j = i then F.toTree else (T ⟨j, h⟩).1).numNodes) (childSign ι j)
          (childColour η j) (if h : j = i then F.toTree else (T ⟨j, h⟩).1) := by
      intro j
      by_cases h : j = i
      · subst h
        simp only [↓reduceDIte]
        exact toTree_mem_trees F
      · simp only [h, ↓reduceDIte]
        obtain ⟨m, -, hm⟩ := (T ⟨j, h⟩).2
        rw [IsTree.numNodes_eq hm]
        exact hm
    exact isTree_nodeOf_iff ⟨hc 0, hc 1, hc 2, hc 3, hc 4⟩

/-- The height of `T ∈ (𝒯_n^{ι,η})^𝔣` is `n`. -/
theorem height_eq : {n : ℕ} → {ι : ℤˣ} → {η : Fin 2} → (F : FlowerTree N n ι η) → F.height = n
  | _, _, _, flower ι η => by simp [height, stemNodes, toTree, nodeSet]
  | _, ι, η, node i F T => by
    rw [height, toTree, flowerPos, card_stemNodes_nodeOf]
    simp only [↓reduceDIte]
    exact congrArg (· + 1) (height_eq F)

/-- Every subtree hanging off the stem lies in `𝒯_{≤N}`. -/
theorem offStem_le : {n : ℕ} → {ι : ℤˣ} → {η : Fin 2} → (F : FlowerTree N n ι η) →
    ∀ (q : List (Fin 5)) (j : Fin 5), q ∈ F.toTree.stemNodes F.flowerPos →
      ¬ q ++ [j] <+: F.flowerPos → (F.toTree.subtreeAt (q ++ [j])).numNodes ≤ N
  | _, _, _, flower ι η => by
    intro q j hq
    simp [stemNodes, toTree, nodeSet] at hq
  | _, ι, η, node i F T => by
    intro q j hq hj
    rw [stemNodes, toTree, flowerPos, nodeSet_nodeOf, mem_filter, mem_insert, mem_map] at hq
    rw [flowerPos] at hj
    rw [toTree]
    obtain ⟨rfl | ⟨⟨j', q'⟩, hx, rfl⟩, hp⟩ := hq
    · have hji : j ≠ i := fun h ↦ hj (by simp [h])
      rw [List.nil_append, subtreeAt_cons, child_nodeOf, subtreeAt_nil]
      simp only [hji, ↓reduceDIte]
      obtain ⟨m, hm, hTm⟩ := (T ⟨j, hji⟩).2
      rw [IsTree.numNodes_eq hTm]
      exact hm
    · simp only [consEmb_apply, List.cons_prefix_cons] at hp
      obtain ⟨rfl, hp⟩ := hp
      simp only [mem_sigma, mem_univ, true_and, ↓reduceDIte] at hx
      simp only [consEmb_apply, List.cons_append, subtreeAt_cons, child_nodeOf, ↓reduceDIte]
      refine offStem_le F q' j (by rw [stemNodes, mem_filter]; exact ⟨hx, hp⟩) ?_
      intro h
      exact hj (by simpa using h)

/-- The forgetful map `F ↦ (T, 𝔣)` is injective. -/
theorem marking_injective :
    Function.Injective fun F : FlowerTree N n ι η ↦ (F.toTree, F.flowerPos) := by
  intro F G h
  simp only [Prod.mk.injEq] at h
  revert G
  induction F with
  | flower ι η => intro G _; cases G; rfl
  | node i F T ih =>
    intro G h
    cases G with
    | node i' G T' =>
      simp only [toTree, flowerPos, List.cons.injEq] at h
      obtain ⟨h₁, rfl, h₂⟩ := h
      have hc := nodeOf_injective _ _ h₁
      have hF : F = G := ih ⟨by simpa using congrFun hc i, h₂⟩
      subst hF
      have hT : T = T' := by
        funext ⟨j, hj⟩
        apply Subtype.ext
        simpa [hj] using congrFun hc j
      subst hT
      rfl

/-! #### Counting -/

/-- `|ℒ(T)| = 4 n(T) + 1`. -/
theorem card_leafSet_toTree (F : FlowerTree N n ι η) :
    F.toTree.leafSet.card = 4 * F.toTree.numNodes + 1 := by
  rw [card_leafSet]
  exact IsTree.numLeaves_eq F.toTree_mem_trees

/-- `n ≤ n(T)`: the stem nodes are nodes. -/
theorem le_numNodes (F : FlowerTree N n ι η) : n ≤ F.toTree.numNodes := by
  have h : F.height ≤ F.toTree.numNodes := by
    rw [height, stemNodes, ← card_nodeSet]
    exact card_le_card (filter_subset _ _)
  rwa [F.height_eq] at h

/-- `n(T) ≤ n (4N+1)`. -/
theorem numNodes_le (F : FlowerTree N n ι η) : F.toTree.numNodes ≤ n * (4 * N + 1) := by
  have h := numNodes_le_of_offStem N F.toTree F.flowerPos F.flowerPos_mem_leafSet
    fun p hp i hi ↦ F.offStem_le p i hp hi
  rwa [F.length_flowerPos] at h

end FlowerTree

/-! ### `\tilde C^η`, `F_{≤N}`, `𝒲`, `𝓛`, `𝓡^1, …, 𝓡^4` (eqs. (3.40) and (3.47)) -/

variable {d : ℕ} {L : ℝ} [Fact (0 < L)]
variable (ε : ℝ) (Q : Fin 2 → Multiplier d) (fIni : Fin 2 → WienerAlgebra d L)

/-- `\tilde C^η(t,f₁,…,f₅) = C^+(t, f₁^η, \overline{f₂^η}, \overline{f₃^η}, f₄^{\bar η},
f₅^{\bar η})` for two-component `f_i : Fin 2 → A` (eq. (3.40); `C^+` carries the colour `η`, so
that it is the paper's `C_η^+`). -/
def flowerOperator (η : Fin 2) (t : ℝ) (f : Fin 5 → Fin 2 → WienerAlgebra d L) :
    WienerAlgebra d L :=
  signedOperator ε Q η 1 t
    ![f 0 η, conjugate (f 1 η), conjugate (f 2 η), f 3 (1 - η), f 4 (1 - η)]

/-- `F_{≤N}^η(t) = ∑_{n=0}^N F_n^η(t)`. -/
def dysonPartialSum (N : ℕ) : ℝ → Fin 2 → WienerAlgebra d L :=
  fun t η ↦ ∑ n ∈ range (N + 1), dysonCoeff ε Q fIni n η t

/-- `𝒲^η(t) = -F_{≤N}^η(t) + F_0^η(t) + ∫_0^t C^+(τ, F_{≤N}^η, \bar F_{≤N}^η, \bar F_{≤N}^η,
F_{≤N}^{\bar η}, F_{≤N}^{\bar η}) dτ`; it agrees with the form of `𝒲` in eq. (3.47)
(`flowerForcing_eq_sum`). -/
def flowerForcing (N : ℕ) : ℝ → Fin 2 → WienerAlgebra d L := fun t η ↦
  -dysonPartialSum ε Q fIni N t η + dysonCoeff ε Q fIni 0 η t +
    ∫ τ in (0 : ℝ)..t, signedOperator ε Q η 1 τ
      ![dysonPartialSum ε Q fIni N τ η, conjugate (dysonPartialSum ε Q fIni N τ η),
        conjugate (dysonPartialSum ε Q fIni N τ η), dysonPartialSum ε Q fIni N τ (1 - η),
        dysonPartialSum ε Q fIni N τ (1 - η)]

/-- `𝓛(v)^η(t) = ∫_0^t ∑_{i=1}^5 \tilde C^η(τ, f₁,…,f₅) dτ` with `f_i = v`, `f_j = F_{≤N}`
(`j ≠ i`). Values for `v` that are not interval integrable are Bochner defaults; all statements
assume `v` continuous on `[0, tEnd]`. -/
def flowerLinear (N : ℕ) (v : ℝ → Fin 2 → WienerAlgebra d L) : ℝ → Fin 2 → WienerAlgebra d L :=
  fun t η ↦ ∫ τ in (0 : ℝ)..t, ∑ i : Fin 5,
    flowerOperator ε Q η τ (Function.update (fun _ ↦ dysonPartialSum ε Q fIni N τ) i (v τ))

/-- `𝓡^1(v)^η(t)`: `∑_{i<j}`, `f_i = f_j = v`, `f_k = F_{≤N}` for `k ∉ {i,j}`. -/
def flowerRemainder1 (N : ℕ) (v : ℝ → Fin 2 → WienerAlgebra d L) :
    ℝ → Fin 2 → WienerAlgebra d L :=
  fun t η ↦ ∫ τ in (0 : ℝ)..t, ∑ i : Fin 5, ∑ j ∈ Ioi i,
    flowerOperator ε Q η τ fun l ↦ if l = i ∨ l = j then v τ else dysonPartialSum ε Q fIni N τ

/-- `𝓡^2(v)^η(t)`: `∑_{i<j<k}`, `f_i = f_j = f_k = v`, `f_l = F_{≤N}` for `l ∉ {i,j,k}`. -/
def flowerRemainder2 (N : ℕ) (v : ℝ → Fin 2 → WienerAlgebra d L) :
    ℝ → Fin 2 → WienerAlgebra d L :=
  fun t η ↦ ∫ τ in (0 : ℝ)..t, ∑ i : Fin 5, ∑ j ∈ Ioi i, ∑ k ∈ Ioi j,
    flowerOperator ε Q η τ fun l ↦
      if l = i ∨ l = j ∨ l = k then v τ else dysonPartialSum ε Q fIni N τ

/-- `𝓡^3(v)^η(t)`: `∑_i`, `f_i = F_{≤N}`, `f_j = v` for `j ≠ i`. -/
def flowerRemainder3 (N : ℕ) (v : ℝ → Fin 2 → WienerAlgebra d L) :
    ℝ → Fin 2 → WienerAlgebra d L :=
  fun t η ↦ ∫ τ in (0 : ℝ)..t, ∑ i : Fin 5,
    flowerOperator ε Q η τ (Function.update (fun _ ↦ v τ) i (dysonPartialSum ε Q fIni N τ))

/-- `𝓡^4(v)^η(t) = ∫_0^t C^+(τ, v^η, \bar v^η, \bar v^η, v^{\bar η}, v^{\bar η}) dτ`. -/
def flowerRemainder4 (v : ℝ → Fin 2 → WienerAlgebra d L) : ℝ → Fin 2 → WienerAlgebra d L :=
  fun t η ↦ ∫ τ in (0 : ℝ)..t, signedOperator ε Q η 1 τ
    ![v τ η, conjugate (v τ η), conjugate (v τ η), v τ (1 - η), v τ (1 - η)]

/-- The signed iterate `𝓛^n(v)^{η,ι}(t) = (𝓛^n(v)^η(t))^ι` (convention `z^+ = z`,
`z^- = \bar z`). -/
abbrev signedFlowerIterate (N n : ℕ) (v : ℝ → Fin 2 → WienerAlgebra d L) (η : Fin 2) (ι : ℤˣ)
    (t : ℝ) : WienerAlgebra d L :=
  signConjugate ι ((flowerLinear ε Q fIni N)^[n] v t η)

/-- The off-stem input of Proposition 3.20: `F_{≤N}^{η,ι} = ∑_{T ∈ 𝒯_{≤N}^{ι,η}} J_T` (Lemma 2.5
summed over `m ≤ N`). -/
theorem signConjugate_dysonPartialSum_eq_sum (N : ℕ) (η : Fin 2) (ι : ℤˣ) (t : ℝ) :
    signConjugate ι (dysonPartialSum ε Q fIni N t η) =
      ∑ T : treesLE N ι η, treeTermAux ε Q fIni T.1 t := by
  have hsc : signConjugate ι (∑ m ∈ range (N + 1), dysonCoeff ε Q fIni m η t) =
      ∑ m ∈ range (N + 1), signConjugate ι (dysonCoeff ε Q fIni m η t) := by
    rcases Int.units_eq_one_or ι with rfl | rfl
    · simp
    · simp [conjugate_sum]
  rw [dysonPartialSum, hsc, dysonCoeff_eq_dysonPhys]
  simp_rw [signConjugate_dysonPhys_eq_sum]
  rw [← Finset.sum_biUnion]
  · exact Finset.sum_subtype _ (fun _ ↦ mem_treesLEFinset) _
  · intro m _ m' _ hmm'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro T h1 h2
    exact hmm' ((numNodes_eq_of_mem_treesFinset h1).symm.trans
      (numNodes_eq_of_mem_treesFinset h2))

/-! ### The flower tree functional `J^𝔣_T` (Definition 3.19) -/

/-- `J^𝔣_T(t)`, eq. (3.49): `v^{η,ι}(t)` at the trivial flower tree,
and `∫_0^t C^{η,ι}(τ, J^𝔣_{T₁}(τ), …, J^𝔣_{T₅}(τ)) dτ` at `•(T₁,…,T₅)`, where `J^𝔣_{T_j} = J_{T_j}`
(`treeTermAux`) for the ordinary trees `T_j ∈ 𝒯^j_{≤N}`. -/
def flowerTerm {N : ℕ} (v : ℝ → Fin 2 → WienerAlgebra d L) :
    {n : ℕ} → {ι : ℤˣ} → {η : Fin 2} → FlowerTree N n ι η → ℝ → WienerAlgebra d L
  | _, ι, η, .flower _ _, t => signConjugate ι (v t η)
  | _, ι, η, .node i F T, t => ∫ τ in (0 : ℝ)..t, signedOperator ε Q η ι τ fun j ↦
      if h : j = i then flowerTerm v F τ else treeTermAux ε Q fIni (T ⟨j, h⟩).1 τ

theorem flowerTerm_flower {N : ℕ} (v : ℝ → Fin 2 → WienerAlgebra d L) (ι : ℤˣ) (η : Fin 2)
    (t : ℝ) :
    flowerTerm ε Q fIni v (FlowerTree.flower (N := N) ι η) t = signConjugate ι (v t η) :=
  rfl

theorem flowerTerm_node {N n : ℕ} {ι : ℤˣ} {η : Fin 2} (v : ℝ → Fin 2 → WienerAlgebra d L)
    (i : Fin 5) (F : FlowerTree N n (childSign ι i) (childColour η i))
    (T : (j : {j : Fin 5 // j ≠ i}) → ↥(treesLE N (childSign ι j) (childColour η j))) (t : ℝ) :
    flowerTerm ε Q fIni v (FlowerTree.node i F T) t =
      ∫ τ in (0 : ℝ)..t, signedOperator ε Q η ι τ fun j ↦
        if h : j = i then flowerTerm ε Q fIni v F τ else treeTermAux ε Q fIni (T ⟨j, h⟩).1 τ :=
  rfl

/-! ### `𝒟_{k,k_𝔣}(T)` and `I_T(t, t_ñ)` (Section 3.4, before Proposition 3.21) -/

/-- `𝒟_{k,k_𝔣}(T) = {κ ∈ 𝒟_k(T) | κ(𝔣) = k_𝔣}` for a flower tree `T`. -/
abbrev FlowerTree.Decorations {N n : ℕ} {ι : ℤˣ} {η : Fin 2} (F : FlowerTree N n ι η) (d : ℕ)
    (k k𝔣 : Fin d → ℤ) :=
  {κ : WaveTurbulence.Decorations d F.toTree k // κ.1 F.flowerLeaf = k𝔣}

/-- The decomposition `𝒟_k(T) = ⊔_{k_𝔣} 𝒟_{k,k_𝔣}(T)` of the proof of Proposition 3.21. -/
def FlowerTree.decorationsEquivSigma {N n : ℕ} {ι : ℤˣ} {η : Fin 2} (F : FlowerTree N n ι η)
    (k : Fin d → ℤ) :
    WaveTurbulence.Decorations d F.toTree k ≃ Σ k𝔣 : Fin d → ℤ, F.Decorations d k k𝔣 where
  toFun κ := ⟨κ.1 F.flowerLeaf, κ, rfl⟩
  invFun x := x.2.1
  left_inv _ := rfl
  right_inv := by rintro ⟨k𝔣, κ, rfl⟩; rfl

namespace LabelledTree

/-- The pinned time region `I_T(t, t_ñ)` (for a general node `ñ`; Section 3.4 uses `ñ = P(𝔣)`),
`s = t_ñ`:
`(t_𝔫)_{𝔫 ≠ ñ} ∈ [0,t]^{n(T)-1}` with `t_𝔫 ≤ t_{𝔫'}` for `𝔫 < 𝔫'` (`𝔫'` an ancestor of `𝔫`),
`t_ñ ≤ t_𝔫` for `ñ < 𝔫` and `t_𝔫 ≤ t_ñ` for `𝔫 < ñ`. -/
def pinnedTimeDomain (T : LabelledTree) (ñ : ↥T.nodeSet) (t s : ℝ) :
    Set ({v : ↥T.nodeSet // v ≠ ñ} → ℝ) :=
  {τ | (∀ v, τ v ∈ Set.Icc 0 t) ∧ (∀ v w : {v : ↥T.nodeSet // v ≠ ñ}, w.1.1 <+: v.1.1 → τ v ≤ τ w) ∧
    (∀ v : {v : ↥T.nodeSet // v ≠ ñ}, v.1.1 <+: ñ.1 → s ≤ τ v) ∧
    (∀ v : {v : ↥T.nodeSet // v ≠ ñ}, ñ.1 <+: v.1.1 → τ v ≤ s)}

/-- The factorization of `I_T(t)` along the time of the node `ñ` (the Fubini step in the proof of
Proposition 3.21). -/
theorem timeDomain_eq_pinned (T : LabelledTree) (ñ : ↥T.nodeSet) (t : ℝ) :
    T.timeDomain t = {τ | τ ñ ∈ Set.Icc 0 t ∧
      (fun v : {v : ↥T.nodeSet // v ≠ ñ} ↦ τ v.1) ∈ T.pinnedTimeDomain ñ t (τ ñ)} := by
  ext τ
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1 ñ, fun v ↦ h1 v.1, fun v w hvw ↦ h2 v.1 w.1 hvw, fun v hv ↦ h2 ñ v.1 hv,
      fun v hv ↦ h2 v.1 ñ hv⟩
  · rintro ⟨hp, h1, h2, h3, h4⟩
    refine ⟨fun v ↦ ?_, fun v w hvw ↦ ?_⟩
    · by_cases hv : v = ñ
      · subst hv
        exact hp
      · exact h1 ⟨v, hv⟩
    · by_cases hv : v = ñ
      · subst hv
        by_cases hw : w = v
        · subst hw
          exact le_rfl
        · exact h3 ⟨w, hw⟩ hvw
      · by_cases hw : w = ñ
        · subst hw
          exact h4 ⟨v, hv⟩ hvw
        · exact h2 ⟨v, hv⟩ ⟨w, hw⟩ hvw

end LabelledTree

/-! ### The flower kernel `𝒢_T` (Proposition 3.21) -/

/-- The kernel `𝒢_T(t, t_𝔣, k, k_𝔣)` of eq. (3.53), for a flower tree of height
`n ≥ 1` (so that `P(𝔣)` exists; `s = t_𝔣` is the time of `P(𝔣)`):
`(-iε)^{n(T)} / L^{d(2n(T)-1)} ∏_𝔫 ι_𝔫 ∑_{κ ∈ 𝒟_{k,k_𝔣}(T)} e^{iι_{P(𝔣)}Ω_{P(𝔣)}^T(κ)t_𝔣}
∏_𝔫 Q_𝔫^T(κ) ∫_{I_T(t,t_𝔣)} ∏_{𝔫 ≠ P(𝔣)} e^{iι_𝔫Ω_𝔫^T(κ)t_𝔫} dt ∏_{𝔩 ≠ 𝔣} μ_{κ(𝔩)}^{η_𝔩,ι_𝔩}`.
Here `n(T) ≥ n ≥ 1` (`FlowerTree.le_numNodes`), so the exponent `d(2n(T)-1)` is exact. -/
def FlowerTree.kernel {N n : ℕ} {ι : ℤˣ} {η : Fin 2} (F : FlowerTree N n ι η) (hn : 1 ≤ n)
    (t s : ℝ) (k k𝔣 : Fin d → ℤ) : ℂ :=
  (-(Complex.I * ε)) ^ F.toTree.numNodes / (L : ℂ) ^ (d * (2 * F.toTree.numNodes - 1)) *
    (∏ w ∈ F.toTree.nodeSet, ((F.toTree.signAt w : ℤ) : ℂ)) *
    ∑' κ : F.Decorations d k k𝔣,
      nodePhase L F.toTree κ.1.1 (F.flowerParent hn).1 s *
        (∏ w ∈ F.toTree.nodeSet, nodeWeight L Q F.toTree w κ.1.1) *
        (∫ τ in F.toTree.pinnedTimeDomain (F.flowerParent hn) t s,
          ∏ w : {w : ↥F.toTree.nodeSet // w ≠ F.flowerParent hn},
            nodePhase L F.toTree κ.1.1 w.1.1 (τ w)) *
        ∏ l : {l : ↥F.toTree.leafSet // l ≠ F.flowerLeaf},
          initialMode fIni (F.toTree.colourAt l.1.1) (F.toTree.signAt l.1.1) (κ.1.1 l.1)

/-! ### The kernel sums `𝒴` (eqs. (3.54)–(3.56)) -/

/-- `(𝒯_{m,n}^{ι,η})^𝔣 = {T ∈ (𝒯_m^{ι,η})^𝔣 | |ℒ(T)| = n + 1}` (eq. (3.54)). -/
def flowerTreesLeaves (N m n : ℕ) (ι : ℤˣ) (η : Fin 2) : Finset (FlowerTree N m ι η) :=
  univ.filter fun F ↦ F.toTree.leafSet.card = n + 1

/-- `(𝒯_{m,n}^{ι,η,ι_𝔣,η_𝔣})^𝔣`: the flower has sign `ι_𝔣` and colour `η_𝔣`. -/
def flowerTreesLeavesSC (N m n : ℕ) (ι : ℤˣ) (η : Fin 2) (ι𝔣 : ℤˣ) (η𝔣 : Fin 2) :
    Finset (FlowerTree N m ι η) :=
  (flowerTreesLeaves N m n ι η).filter fun F ↦ F.flowerSign = ι𝔣 ∧ F.flowerColour = η𝔣

/-- `𝒴_{m,n}^{η,ι,η_𝔣,ι_𝔣} = ∑_{T ∈ (𝒯_{m,n}^{ι,η,ι_𝔣,η_𝔣})^𝔣} 𝒢_T` (eq. (3.56)), `m ≥ 1`. -/
def flowerKernelSum (N m n : ℕ) (hm : 1 ≤ m) (η : Fin 2) (ι : ℤˣ) (η𝔣 : Fin 2) (ι𝔣 : ℤˣ)
    (t s : ℝ) (k k𝔣 : Fin d → ℤ) : ℂ :=
  ∑ F ∈ flowerTreesLeavesSC N m n ι η ι𝔣 η𝔣, F.kernel ε Q fIni hm t s k k𝔣

/-- The bounds `4m + 1 ≤ |ℒ(T)| ≤ 4m(4N+1) + 1`, behind the range `4m ≤ n ≤ 4m(4N+1)` of
eq. (3.55). -/
theorem FlowerTree.card_leafSet_bounds {N m : ℕ} {ι : ℤˣ} {η : Fin 2} (F : FlowerTree N m ι η) :
    4 * m + 1 ≤ F.toTree.leafSet.card ∧ F.toTree.leafSet.card ≤ 4 * m * (4 * N + 1) + 1 := by
  rw [F.card_leafSet_toTree]
  have h1 := F.le_numNodes
  have h2 := F.numNodes_le
  constructor
  · omega
  · rw [mul_assoc]
    omega

/-- The decomposition of `(𝒯_m^{ι,η})^𝔣` by the number of leaves and the sign and colour of the
flower, in summed form (behind eq. (3.55)). -/
theorem sum_flowerTrees_eq {M : Type*} [AddCommMonoid M] (N m : ℕ) (ι : ℤˣ) (η : Fin 2)
    (g : FlowerTree N m ι η → M) :
    ∑ F, g F = ∑ ι𝔣 : ℤˣ, ∑ η𝔣 : Fin 2, ∑ n ∈ Icc (4 * m) (4 * m * (4 * N + 1)),
      ∑ F ∈ flowerTreesLeavesSC N m n ι η ι𝔣 η𝔣, g F := by
  have hmaps : ∀ F ∈ (univ : Finset (FlowerTree N m ι η)),
      (F.flowerSign, F.flowerColour, F.toTree.leafSet.card - 1) ∈
        (univ : Finset ℤˣ) ×ˢ ((univ : Finset (Fin 2)) ×ˢ Icc (4 * m) (4 * m * (4 * N + 1))) := by
    intro F _
    have hb := F.card_leafSet_bounds
    simp only [mem_product, mem_univ, mem_Icc, true_and]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext F
  have hb := F.card_leafSet_bounds
  simp only [mem_filter, mem_univ, true_and, flowerTreesLeavesSC, flowerTreesLeaves,
    Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by omega, h1, h2⟩
  · rintro ⟨h3, h1, h2⟩
    exact ⟨h1, h2, by omega⟩

/-! ### Flower couples (Definition 3.22) -/

/-- A couple `(T₀, T₁, σ)` of flower trees `T₀ ∈ (𝒯_{m₁}^{ι,η})^𝔣`, `T₁ ∈ (𝒯_{m₂}^{-ι,η'})^𝔣`
(the flowers `𝔣₀, 𝔣₁` are part of the trees). -/
structure FlowerCouple (N m₁ m₂ : ℕ) (η η' : Fin 2) (ι : ℤˣ) where
  /-- The left flower tree `T₀`. -/
  T₀ : FlowerTree N m₁ ι η
  /-- The right flower tree `T₁`. -/
  T₁ : FlowerTree N m₂ (-ι) η'
  /-- The coupling map on `ℒ(T₀) ⊔ ℒ(T₁)`. -/
  σ : CoupleLeaf T₀.toTree T₁.toTree → CoupleLeaf T₀.toTree T₁.toTree
  isCouplingMap : IsCouplingMap σ

namespace FlowerCouple

variable {N m₁ m₂ : ℕ} {η η' : Fin 2} {ι : ℤˣ}

/-- The underlying couple `(T₀, T₁, σ)`. -/
def toCouple (C : FlowerCouple N m₁ m₂ η η' ι) : Couple :=
  ⟨C.T₀.toTree, C.T₁.toTree, C.σ, C.isCouplingMap⟩

/-- `𝒟_{k,k_𝔣}(C) = {κ ∈ 𝒟_k(C) | K_C(𝔣₀)(κ) = k_𝔣}`. -/
abbrev Decorations (C : FlowerCouple N m₁ m₂ η η' ι) (d : ℕ) (k k𝔣 : Fin d → ℤ) :=
  {κ : C.toCouple.Decorations d k // C.toCouple.leafWave κ.1 (Sum.inl C.T₀.flowerLeaf) = k𝔣}

instance : Finite (FlowerCouple N m₁ m₂ η η' ι) := by
  let e : FlowerCouple N m₁ m₂ η η' ι → Σ (T₀ : FlowerTree N m₁ ι η)
      (T₁ : FlowerTree N m₂ (-ι) η'),
      (CoupleLeaf T₀.toTree T₁.toTree → CoupleLeaf T₀.toTree T₁.toTree) :=
    fun C ↦ ⟨C.T₀, C.T₁, C.σ⟩
  refine Finite.of_injective e ?_
  rintro ⟨a, b, σ, h⟩ ⟨a', b', σ', h'⟩ he
  simp only [e, Sigma.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  simp only [heq_eq_eq, Sigma.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  simp only [heq_eq_eq] at he
  subst he
  rfl

end FlowerCouple

/-- The flower couples `\tilde 𝒞_{m₁,n₁,m₂,n₂}^{η,η',ι,-ι}(ι_𝔣,η_𝔣,η_𝔣')` of eq. (3.57), indexed by
`b_i = n_i / 4` (the paper's `n_i ∈ 4ℕ` is `n_i = 4 b_i`):
`(T₀,T₁,σ) ∈ 𝒞_{b₁,b₂}^{η,η',ι,-ι}`, `T₀ ∈ (𝒯_{m₁,n₁}^{ι,η,ι_𝔣,η_𝔣})^𝔣`,
`T₁ ∈ (𝒯_{m₂,n₂}^{-ι,η',-ι_𝔣,η_𝔣'})^𝔣` and `σ(𝔣₀) = 𝔣₁`. -/
def flowerCouples (N m₁ b₁ m₂ b₂ : ℕ) (_hm₁ : 1 ≤ m₁) (_hm₂ : 1 ≤ m₂) (η η' : Fin 2) (ι ι𝔣 : ℤˣ)
    (η𝔣 η𝔣' : Fin 2) : Set (FlowerCouple N m₁ m₂ η η' ι) :=
  {C | C.toCouple ∈ couples b₁ b₂ η η' ι (-ι) ∧
    C.T₀ ∈ flowerTreesLeavesSC N m₁ (4 * b₁) ι η ι𝔣 η𝔣 ∧
    C.T₁ ∈ flowerTreesLeavesSC N m₂ (4 * b₂) (-ι) η' (-ι𝔣) η𝔣' ∧
    C.σ (Sum.inl C.T₀.flowerLeaf) = Sum.inr C.T₁.flowerLeaf}

/-- The finite set `\tilde 𝒞_{m₁,4b₁,m₂,4b₂}^{η,η',ι,-ι}(ι_𝔣,η_𝔣,η_𝔣')`. -/
def flowerCoupleFinset (N m₁ b₁ m₂ b₂ : ℕ) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (η η' : Fin 2)
    (ι ι𝔣 : ℤˣ) (η𝔣 η𝔣' : Fin 2) : Finset (FlowerCouple N m₁ m₂ η η' ι) :=
  (Set.toFinite (flowerCouples N m₁ b₁ m₂ b₂ hm₁ hm₂ η η' ι ι𝔣 η𝔣 η𝔣')).toFinset

namespace FlowerCouple

variable {N m₁ m₂ b₁ b₂ : ℕ} {hm₁ : 1 ≤ m₁} {hm₂ : 1 ≤ m₂} {η η' η𝔣 η𝔣' : Fin 2} {ι ι𝔣 : ℤˣ}

/-- `b_i = n(T_i)` on the flower-couple class. -/
theorem numNodes_eq {C : FlowerCouple N m₁ m₂ η η' ι}
    (hC : C ∈ flowerCouples N m₁ b₁ m₂ b₂ hm₁ hm₂ η η' ι ι𝔣 η𝔣 η𝔣') :
    C.T₀.toTree.numNodes = b₁ ∧ C.T₁.toTree.numNodes = b₂ :=
  ⟨IsTree.numNodes_eq hC.1.1, IsTree.numNodes_eq hC.1.2⟩

end FlowerCouple

/-! ### Sanity checks -/

/-- The `n = 0` case of Proposition 3.20. -/
example (N : ℕ) (η : Fin 2) (ι : ℤˣ) (v : ℝ → Fin 2 → WienerAlgebra d L) (t : ℝ) :
    signedFlowerIterate ε Q fIni N 0 v η ι t =
      ∑ F : FlowerTree N 0 ι η, flowerTerm ε Q fIni v F t := by
  rw [Fintype.sum_equiv (FlowerTree.equivZero ι η) _ (fun _ ↦ signConjugate ι (v t η))
    (by intro F; cases F; rfl)]
  simp only [univ_unique, sum_singleton]
  rfl

/-- `\tilde C^η` agrees with the child-label form used by `dysonPhys`. -/
example (η : Fin 2) (t : ℝ) (f : Fin 5 → Fin 2 → WienerAlgebra d L) :
    flowerOperator ε Q η t f = signedOperator ε Q η 1 t fun i ↦
      signConjugate (childSign 1 i) (f i (childColour η i)) := by
  unfold flowerOperator
  congr 1
  funext i
  fin_cases i <;> simp [childSign, childColour]

/-- The slot-2 child family is literally `(𝒯_n^{-ι,η})^𝔣`. -/
example (N n : ℕ) (ι : ℤˣ) (η : Fin 2) :
    FlowerTree N n (childSign ι 1) (childColour η 1) = FlowerTree N n (-ι) η := rfl

end WaveTurbulence
