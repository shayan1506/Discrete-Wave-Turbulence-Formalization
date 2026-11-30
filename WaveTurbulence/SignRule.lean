/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.CutRankFunctions

/-!
# The quintic sign rule for leaf sums

The quintic sign rule: the signed leaf sum below a vertex is the sign of the vertex,
`∑_{𝔩 ∈ Off(v)} ι_𝔩 = ι_v`, by induction on its subtree. The paper uses it in the proof of
Proposition 3.5 (`K_C(r) ≠ 0`, evaluated at a constant decoration), in Remark 3.7, and in the proof
of Lemma 3.13, where the constant decoration `κ_e ≡ e` gives `K_C(v)(κ_e) = ι_v e`,
`G_S(κ_e) = 0` and `K_C(r_C)(κ_e) = ι_{r_C} e ≠ 0`.

* `IsTree.sum_signAt_leaves`: for `T ∈ 𝒯_n^{ι,η}` and a vertex `p`,
  `∑_{𝔩 leaf, p ≤ 𝔩} ι_𝔩 = ι_p`.
* `Couple.sum_kcoeff`: for a couple whose trees are signed trees, the coefficient vector of
  `K_C(𝔳)` has entry sum `ι_𝔳`, i.e. `K_C(𝔳) 𝟏 = ι_𝔳`.
-/

@[expose] public section

namespace WaveTurbulence

open LabelledTree Finset

theorem sum_childSign (ι : ℤˣ) : ∑ i : Fin 5, ((childSign ι i : ℤˣ) : ℤ) = ι := by
  simp only [Fin.sum_univ_five, childSign_zero, childSign_one, childSign_two, childSign_three,
    childSign_four, Units.val_neg]
  ring

/-- **The quintic sign rule**: the signed leaf sum below a vertex is the sign of the vertex. -/
theorem IsTree.sum_signAt_leaves {n : ℕ} {ι : ℤˣ} {η : Fin 2} {T : LabelledTree}
    (hT : IsTree n ι η T) : ∀ {p : List (Fin 5)}, p ∈ T.vtxSet →
      ∑ l ∈ T.leafSet.filter (fun l ↦ p <+: l), ((T.signAt l : ℤˣ) : ℤ) = T.signAt p := by
  induction hT with
  | leaf ι η =>
    intro p hp
    have : p = [] := by simpa [vtxSet, nodeSet, leafSet] using hp
    subst this
    simp [leafSet, signAt, subtreeAt, LabelledTree.sign]
  | @node ι η n₁ n₂ n₃ n₄ n₅ T₀ T₁ T₂ T₃ T₄ h₀ h₁ h₂ h₃ h₄ ih₀ ih₁ ih₂ ih₃ ih₄ =>
    set T := LabelledTree.node ι η T₀ T₁ T₂ T₃ T₄
    have hT : IsTree (n₁ + n₂ + n₃ + n₄ + n₅ + 1) ι η T := IsTree.node h₀ h₁ h₂ h₃ h₄
    have ih : ∀ i : Fin 5, ∀ {p : List (Fin 5)}, p ∈ (T.child i).vtxSet →
        ∑ l ∈ (T.child i).leafSet.filter (fun l ↦ p <+: l),
          (((T.child i).signAt l : ℤˣ) : ℤ) = (T.child i).signAt p := by
      intro i
      fin_cases i
      · exact fun hp ↦ ih₀ hp
      · exact fun hp ↦ ih₁ hp
      · exact fun hp ↦ ih₂ hp
      · exact fun hp ↦ ih₃ hp
      · exact fun hp ↦ ih₄ hp
    have hsum : ∀ p : List (Fin 5),
        ∑ l ∈ T.leafSet.filter (fun l ↦ p <+: l), ((T.signAt l : ℤˣ) : ℤ) =
          ∑ i : Fin 5, ∑ l' ∈ (T.child i).leafSet,
            if p <+: i :: l' then (((T.child i).signAt l' : ℤˣ) : ℤ) else 0 := by
      intro p
      rw [leafSet_node, sum_filter, sum_map, sum_sigma]
      rfl
    intro p hp
    rw [hsum]
    rcases p with _ | ⟨i, p'⟩
    · simp only [List.nil_prefix, ↓reduceIte]
      have : ∀ i : Fin 5, ∑ l' ∈ (T.child i).leafSet, (((T.child i).signAt l' : ℤˣ) : ℤ) =
          ((childSign ι i : ℤˣ) : ℤ) := by
        intro i
        have := ih i (nil_mem_vtxSet _)
        simp only [List.nil_prefix, filter_true_of_mem fun _ _ ↦ trivial] at this
        rw [this, signAt_child_nil hT]
      rw [sum_congr rfl fun i _ ↦ this i, sum_childSign]
      rfl
    · have hp' : p' ∈ (T.child i).vtxSet := (isNode_of_cons_mem_vtxSet hp).2
      simp only [List.cons_prefix_cons]
      rw [sum_eq_single i]
      · simp only [true_and]
        rw [← sum_filter, ih i hp']
        rfl
      · intro j _ hj
        exact sum_eq_zero fun l' _ ↦ by simp [Ne.symm hj]
      · intro h
        exact absurd (mem_univ i) h

namespace Couple

variable (C : Couple)

theorem sum_leafCoeff_eq_sign (x : CoupleLeaf C.T C.T') :
    ∑ m, C.leafCoeff x m = (coupleLeafSign x : ℤ) := by
  simp only [leafCoeff_eq, sum_ite_eq, mem_univ, ↓reduceIte]

variable {C}

theorem sum_sign_leavesBelow {n n' : ℕ} {ι ι' : ℤˣ} {η η' : Fin 2}
    (hT : C.T ∈ trees n ι η) (hT' : C.T' ∈ trees n' ι' η') (v : C.Vtx) :
    ∑ x ∈ C.leavesBelow v, (coupleLeafSign x : ℤ) = (C.vtxSign v : ℤ) := by
  rcases v with p | p
  · simp only [leavesBelow, sum_map, Function.Embedding.inl_apply, coupleLeafSign,
      Sum.elim_inl, vtxSign]
    rw [← IsTree.sum_signAt_leaves hT p.2]
    rw [← sum_coe_sort (C.T.leafSet.filter fun l ↦ p.1 <+: l)]
    refine sum_bij (fun l hl ↦ ⟨l.1, mem_filter.mpr ⟨l.2, (mem_filter.mp hl).2⟩⟩) ?_ ?_ ?_ ?_
    · intro l _
      exact mem_univ _
    · intro l₁ _ l₂ _ h
      exact Subtype.ext (congrArg (fun z : ↥(C.T.leafSet.filter fun l ↦ p.1 <+: l) ↦ z.1) h)
    · intro z _
      exact ⟨⟨z.1, (mem_filter.mp z.2).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp z.2).2⟩,
        rfl⟩
    · intro l _
      rfl
  · simp only [leavesBelow, sum_map, Function.Embedding.inr_apply, coupleLeafSign,
      Sum.elim_inr, vtxSign]
    rw [← IsTree.sum_signAt_leaves hT' p.2]
    rw [← sum_coe_sort (C.T'.leafSet.filter fun l ↦ p.1 <+: l)]
    refine sum_bij (fun l hl ↦ ⟨l.1, mem_filter.mpr ⟨l.2, (mem_filter.mp hl).2⟩⟩) ?_ ?_ ?_ ?_
    · intro l _
      exact mem_univ _
    · intro l₁ _ l₂ _ h
      exact Subtype.ext (congrArg (fun z : ↥(C.T'.leafSet.filter fun l ↦ p.1 <+: l) ↦ z.1) h)
    · intro z _
      exact ⟨⟨z.1, (mem_filter.mp z.2).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp z.2).2⟩,
        rfl⟩
    · intro l _
      rfl

/-- `K_C(𝔳) 𝟏 = ι_𝔳`: the coefficient vector of `K_C(𝔳)` sums to the sign of `𝔳`. -/
theorem sum_kcoeff {n n' : ℕ} {ι ι' : ℤˣ} {η η' : Fin 2}
    (hT : C.T ∈ trees n ι η) (hT' : C.T' ∈ trees n' ι' η') (v : C.Vtx) :
    ∑ m, C.kcoeff v m = (C.vtxSign v : ℤ) := by
  simp only [kcoeff]
  rw [sum_comm]
  simp only [sum_leafCoeff_eq_sign]
  exact C.sum_sign_leavesBelow hT hT' v

end Couple

end WaveTurbulence
