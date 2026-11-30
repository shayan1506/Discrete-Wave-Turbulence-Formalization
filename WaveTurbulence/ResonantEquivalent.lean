/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.ResonantCount
public import WaveTurbulence.SignRule

/-!
# Resonant nodes: `j`-resonance (Definition 3.6) and self-coupling (Remark 3.7)

* Definition 3.6: `Couple.IsJResonant` ("a resonant node is called `j`-resonant if its `j`-th
  child in the left-to-right order has momentum map `K_C(𝔫)`"). By eq. (3.11) and momentum
  conservation `K_C(𝔫_5) = K_C(𝔫)` (`momentum_fifth_eq`, in `ResonantNodes`), so every resonant
  node is `j`-resonant for some `j`.
* Remark 3.7: `Couple.isResonant_iff_selfCoupled`, both directions, together with the two claims
  of the remark: `momentum_child_add_child_eq_zero_iff`
  (`K_C(𝔫_a) + K_C(𝔫_b) = ∑_{𝔩 ∈ ℱ_a ⊔ ℱ_b} K_C(𝔩)` vanishes iff `ℱ_a ⊔ ℱ_b` is self-coupled) and
  `sum_sign_offspring` (`∑_{𝔩 ∈ ℱ_a} ι_𝔩 = ι_{𝔫_a}`, the quintic sign rule).

The offspring set `ℱ_a = {𝔩 ∈ ℒ(C) : 𝔩 ≤ 𝔫_a}` is `C.leavesBelow (C.child v a)`, and a set `ℱ` of
leaves is self-coupled iff `σ(ℱ) = ℱ` (Definition 2.10), i.e. `ℱ.image C.σ = ℱ`.
-/

@[expose] public section

namespace WaveTurbulence

open LabelledTree Finset

namespace Couple

variable (C : Couple) {d : ℕ}

/-! ## `j`-resonant nodes -/

/-- **Definition 3.6, `j`-resonant nodes.** A resonant node `𝔫` is `j`-resonant if its `j`-th
child in the left-to-right order has momentum map `K_C(𝔫)`.
The paper's index `j ∈ {1, …, 5}` is the Lean index `j : Fin 5` plus one; the `j`-th child from the
left of the node at position `v` is the vertex at position `v ++ [j]`, i.e. `C.child v j`. -/
def IsJResonant (d : ℕ) (v : C.Node) (j : Fin 5) : Prop :=
  C.IsResonant d v ∧ C.momentum d (C.child v j) = C.momentum d (C.nodeVtx v)

variable {C}

/-! ## The self-coupled characterization -/

/-- The sign of the partner leaf is opposite: `ι_{σ(𝔩)} = -ι_𝔩`. -/
theorem coupleLeafSign_σ (x : CoupleLeaf C.T C.T') :
    coupleLeafSign (C.σ x) = -coupleLeafSign x := by
  rcases C.sign_eq_one_or_neg_one x with hx | hx
  · rw [C.sign_σ_of_pos hx, hx]
  · rw [C.sign_σ_of_neg hx, hx, neg_neg]

/-- Membership in a self-coupled set is invariant under `σ`. -/
theorem σ_mem_iff_of_image_eq {F : Finset (CoupleLeaf C.T C.T')} (hF : F.image C.σ = F)
    (x : CoupleLeaf C.T C.T') : C.σ x ∈ F ↔ x ∈ F := by
  constructor
  · intro hx
    rw [← hF] at hx
    obtain ⟨y, hy, hyx⟩ := mem_image.mp hx
    rwa [← C.σ_involutive.injective hyx]
  · intro hx
    rw [← hF]
    exact mem_image_of_mem _ hx

/-- A self-coupled set has signed leaf sum `0`. -/
theorem sum_sign_eq_zero_of_image_eq {F : Finset (CoupleLeaf C.T C.T')}
    (hF : F.image C.σ = F) : ∑ x ∈ F, (coupleLeafSign x : ℤ) = 0 := by
  have h : ∑ x ∈ F, (coupleLeafSign x : ℤ) = -∑ x ∈ F, (coupleLeafSign x : ℤ) := by
    conv_lhs => rw [← hF]
    rw [sum_image fun x _ y _ h ↦ C.σ_involutive.injective h, ← sum_neg_distrib]
    exact sum_congr rfl fun x _ ↦ by rw [coupleLeafSign_σ, Units.val_neg]
  omega

/-- **Remark 3.7, the quintic sign rule**: `∑_{𝔩 ∈ ℱ_a} ι_𝔩 = ι_{𝔫_a}` for every child `𝔫_a` of a
node of a couple in `𝒞_{n₁,n₂}^{η,η',ι,ι'}`. -/
theorem sum_sign_offspring {n₁ n₂ : ℕ} {η η' : Fin 2} {ι ι' : ℤˣ}
    (hC : C ∈ couples n₁ n₂ η η' ι ι') (v : C.Node) (a : Fin 5) :
    ∑ x ∈ C.leavesBelow (C.child v a), (coupleLeafSign x : ℤ) = C.vtxSign (C.child v a) :=
  C.sum_sign_leavesBelow hC.1 hC.2 _

/-- **Remark 3.7, momentum maps of offspring sets**: for `d ≥ 1` and distinct children
`𝔫_a, 𝔫_b`, `K_C(𝔫_a) + K_C(𝔫_b)` vanishes as a momentum map precisely when `ℱ_a ⊔ ℱ_b` is
self-coupled. -/
theorem momentum_child_add_child_eq_zero_iff (hd : 0 < d) (v : C.Node) {a b : Fin 5}
    (hab : a ≠ b) :
    C.momentum d (C.child v a) + C.momentum d (C.child v b) = 0 ↔
      (C.leavesBelow (C.child v a) ∪ C.leavesBelow (C.child v b)).image C.σ =
        C.leavesBelow (C.child v a) ∪ C.leavesBelow (C.child v b) := by
  set F := C.leavesBelow (C.child v a) ∪ C.leavesBelow (C.child v b) with hFdef
  have hdisj := C.disjoint_leavesBelow_child v hab
  constructor
  · intro h
    have hinv := C.invariant_of_momentum_add_eq_zero hd hdisj h
    apply Finset.Subset.antisymm
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact (hinv x).mp hx
    · intro x hx
      refine mem_image.mpr ⟨C.σ x, ?_, C.σ_involutive x⟩
      exact (hinv (C.σ x)).mpr (by rwa [C.σ_involutive x])
  · intro hF
    have hk : C.kcoeff (C.child v a) + C.kcoeff (C.child v b) = 0 := by
      funext m
      simp only [Pi.add_apply, Pi.zero_apply, kcoeff]
      rw [← sum_union hdisj, ← hFdef, C.sum_leafCoeff_finset F m]
      simp only [C.σ_mem_iff_of_image_eq hF m.1, sub_self]
    rw [momentum_eq_realize, momentum_eq_realize, ← map_add, hk, map_zero]

/-- A self-coupled pair of offspring sets gives the opposite-sign condition
`ι_{𝔫_a} + ι_{𝔫_b} = 0` (Remark 3.7). -/
theorem vtxSign_child_add_child_eq_zero {n₁ n₂ : ℕ} {η η' : Fin 2} {ι ι' : ℤˣ}
    (hC : C ∈ couples n₁ n₂ η η' ι ι') (v : C.Node) {a b : Fin 5} (hab : a ≠ b)
    (hF : (C.leavesBelow (C.child v a) ∪ C.leavesBelow (C.child v b)).image C.σ =
      C.leavesBelow (C.child v a) ∪ C.leavesBelow (C.child v b)) :
    (C.vtxSign (C.child v a) : ℤ) + C.vtxSign (C.child v b) = 0 := by
  rw [← sum_sign_offspring hC v a, ← sum_sign_offspring hC v b,
    ← sum_union (C.disjoint_leavesBelow_child v hab)]
  exact C.sum_sign_eq_zero_of_image_eq hF

/-- **Remark 3.7.** For each child `𝔫_a` of `𝔫` let `ℱ_a = {𝔩 ∈ ℒ(C) : 𝔩 ≤ 𝔫_a}`. Then `𝔫` is
resonant if and only if its children can be labelled so that `ℱ_1 ⊔ ℱ_2` and `ℱ_3 ⊔ ℱ_4` are
self-coupled.

The labelling `𝔫_1, …, 𝔫_5` of the children is `𝔫_{i+1} = C.child v (π i)` for a permutation `π`,
as in `IsResonant`. Hypotheses: the couple lies in a class `𝒞_{n₁,n₂}^{η,η',ι,ι'}` (all couples of
the paper do; this is used for the quintic sign rule) and `d ≥ 1`. For `d = 0` the forward
direction fails: all momentum maps vanish and every node is resonant. -/
theorem isResonant_iff_selfCoupled {n₁ n₂ : ℕ} {η η' : Fin 2} {ι ι' : ℤˣ}
    (hC : C ∈ couples n₁ n₂ η η' ι ι') (hd : 0 < d) (v : C.Node) :
    C.IsResonant d v ↔ ∃ π : Equiv.Perm (Fin 5),
      (C.leavesBelow (C.child v (π 0)) ∪ C.leavesBelow (C.child v (π 1))).image C.σ =
          C.leavesBelow (C.child v (π 0)) ∪ C.leavesBelow (C.child v (π 1)) ∧
        (C.leavesBelow (C.child v (π 2)) ∪ C.leavesBelow (C.child v (π 3))).image C.σ =
          C.leavesBelow (C.child v (π 2)) ∪ C.leavesBelow (C.child v (π 3)) := by
  have h01 : ∀ π : Equiv.Perm (Fin 5), π 0 ≠ π 1 := fun π h ↦
    absurd (π.injective h) (by decide)
  have h23 : ∀ π : Equiv.Perm (Fin 5), π 2 ≠ π 3 := fun π h ↦
    absurd (π.injective h) (by decide)
  constructor
  · rintro ⟨π, ⟨-, h1⟩, ⟨-, h2⟩⟩
    exact ⟨π, (momentum_child_add_child_eq_zero_iff hd v (h01 π)).mp h1,
      (momentum_child_add_child_eq_zero_iff hd v (h23 π)).mp h2⟩
  · rintro ⟨π, hF1, hF2⟩
    exact ⟨π,
      ⟨vtxSign_child_add_child_eq_zero hC v (h01 π) hF1,
        (momentum_child_add_child_eq_zero_iff hd v (h01 π)).mpr hF1⟩,
      ⟨vtxSign_child_add_child_eq_zero hC v (h23 π) hF2,
        (momentum_child_add_child_eq_zero_iff hd v (h23 π)).mpr hF2⟩⟩

end Couple

end WaveTurbulence
