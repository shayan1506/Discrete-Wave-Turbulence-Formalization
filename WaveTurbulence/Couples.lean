/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.TreeVertices
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Data.Fintype.Sum

/-!
# Couples, coupling maps and the couple wave numbers

Definition 2.9 (couples and the classes `𝒞_{n,n'}^{η,η',ι,ι'}`), the wave numbers of
Definition 2.10 (eq. (2.10)) on integer decorations, and Remark 2.11.

For trees `T ∈ 𝒯_n^{ι,η}` and `T' ∈ 𝒯_{n'}^{ι',η'}`, the leaves of the couple are
`ℒ(C) = ℒ(T) ⊔ ℒ(T')`. A coupling map (called a pairing in the paper) is an involution `σ` of
`ℒ(C)` with `σ(ℒ(C)_+) = ℒ(C)_-`. A decoration is `κ ∈ (ℤ_L^d)^{ℒ(C)_+}`, with frequencies
labelled by `ℤ^d`, and `K_C(𝔩)(κ) = κ(𝔩)` for `𝔩 ∈ ℒ(C)_+`, `K_C(𝔩) = -K_C(σ(𝔩))` for
`𝔩 ∈ ℒ(C)_-`, and `K_C(𝔫) = ∑_{𝔩 < 𝔫} K_C(𝔩)` for nodes.
-/

@[expose] public section

namespace WaveTurbulence

open LabelledTree Finset

/-- The leaves `ℒ(C) = ℒ(T) ⊔ ℒ(T')` of a couple. -/
abbrev CoupleLeaf (T T' : LabelledTree) := ↥T.leafSet ⊕ ↥T'.leafSet

/-- The sign of a leaf of a couple. -/
def coupleLeafSign {T T' : LabelledTree} : CoupleLeaf T T' → ℤˣ :=
  Sum.elim (fun l ↦ T.signAt l.1) (fun l ↦ T'.signAt l.1)

/-- A coupling map (a pairing in Definition 2.9): an involution `σ` of `ℒ(C)` with
`σ(ℒ(C)_+) = ℒ(C)_-`. -/
def IsCouplingMap {T T' : LabelledTree} (σ : CoupleLeaf T T' → CoupleLeaf T T') : Prop :=
  Function.Involutive σ ∧
    σ '' {l | coupleLeafSign l = 1} = {l | coupleLeafSign l = -1}

/-- A couple `C = (T, T', σ)`. -/
structure Couple where
  /-- The left tree. -/
  T : LabelledTree
  /-- The right tree. -/
  T' : LabelledTree
  /-- The coupling map. -/
  σ : CoupleLeaf T T' → CoupleLeaf T T'
  isCouplingMap : IsCouplingMap σ

/-- The class `𝒞_{n,n'}^{η,η',ι,ι'}` of couples with `T ∈ 𝒯_n^{ι,η}` and `T' ∈ 𝒯_{n'}^{ι',η'}`. -/
def couples (n n' : ℕ) (η η' : Fin 2) (ι ι' : ℤˣ) : Set Couple :=
  {C | C.T ∈ trees n ι η ∧ C.T' ∈ trees n' ι' η'}

namespace Couple

variable (C : Couple)

/-- The positive leaves `ℒ(C)_+`. -/
abbrev PosLeaf := {l : CoupleLeaf C.T C.T' // coupleLeafSign l = 1}

theorem σ_involutive : Function.Involutive C.σ := C.isCouplingMap.1

theorem sign_σ_of_pos {l : CoupleLeaf C.T C.T'} (hl : coupleLeafSign l = 1) :
    coupleLeafSign (C.σ l) = -1 := by
  have : C.σ l ∈ C.σ '' {l | coupleLeafSign l = 1} := ⟨l, hl, rfl⟩
  rw [C.isCouplingMap.2] at this
  exact this

theorem sign_σ_of_neg {l : CoupleLeaf C.T C.T'} (hl : coupleLeafSign l = -1) :
    coupleLeafSign (C.σ l) = 1 := by
  have hmem : l ∈ C.σ '' {l | coupleLeafSign l = 1} := by
    rw [C.isCouplingMap.2]
    exact hl
  obtain ⟨m, hm, rfl⟩ := hmem
  rw [C.σ_involutive m]
  exact hm

theorem sign_eq_one_or_neg_one (l : CoupleLeaf C.T C.T') :
    coupleLeafSign l = 1 ∨ coupleLeafSign l = -1 := Int.units_eq_one_or _

variable {d : ℕ}

/-- Decorations `κ ∈ (ℤ_L^d)^{ℒ(C)_+}` of a couple. -/
abbrev Decoration (d : ℕ) := C.PosLeaf → (Fin d → ℤ)

/-- The wave number `K_C(𝔩)(κ)` of a leaf (eq. (2.10)): `κ(𝔩)` if `𝔩 ∈ ℒ(C)_+`, and `-K_C(σ(𝔩))`
if `𝔩 ∈ ℒ(C)_-`. -/
def leafWave (κ : C.Decoration d) (l : CoupleLeaf C.T C.T') : Fin d → ℤ :=
  if h : coupleLeafSign l = 1 then κ ⟨l, h⟩
  else -κ ⟨C.σ l, C.sign_σ_of_neg ((C.sign_eq_one_or_neg_one l).resolve_left h)⟩

/-- The wave number `K_C(𝔫)(κ) = ∑_{𝔩 < 𝔫} K_C(𝔩)(κ)` of a node of the left tree. -/
def nodeWaveLeft (κ : C.Decoration d) (v : List (Fin 5)) : Fin d → ℤ :=
  ∑ l ∈ univ.filter fun l : ↥C.T.leafSet ↦ v <+: l.1, C.leafWave κ (Sum.inl l)

/-- The wave number `K_C(𝔫)(κ) = ∑_{𝔩 < 𝔫} K_C(𝔩)(κ)` of a node of the right tree. -/
def nodeWaveRight (κ : C.Decoration d) (v : List (Fin 5)) : Fin d → ℤ :=
  ∑ l ∈ univ.filter fun l : ↥C.T'.leafSet ↦ v <+: l.1, C.leafWave κ (Sum.inr l)

/-- **Remark 2.11**: `K_C(𝔩) + K_C(σ(𝔩)) = 0` for every leaf. -/
theorem leafWave_add_leafWave_σ (κ : C.Decoration d) (l : CoupleLeaf C.T C.T') :
    C.leafWave κ l + C.leafWave κ (C.σ l) = 0 := by
  rcases C.sign_eq_one_or_neg_one l with hl | hl
  · have hσ := C.sign_σ_of_pos hl
    have hne : ¬coupleLeafSign (C.σ l) = 1 := by rw [hσ]; decide
    simp only [leafWave, hl, hne, dite_true, dite_false, C.σ_involutive l, add_neg_cancel]
  · have hσ := C.sign_σ_of_neg hl
    have hne : ¬coupleLeafSign l = 1 := by rw [hl]; decide
    simp only [leafWave, hne, hσ, dite_true, dite_false, neg_add_cancel]

/-- The sum of all leaf wave numbers of a couple vanishes. -/
theorem sum_leafWave (κ : C.Decoration d) : ∑ l, C.leafWave κ l = 0 := by
  have h2 : (2 : ℤ) • ∑ l, C.leafWave κ l = 0 := by
    rw [two_smul]
    nth_rewrite 2 [← Equiv.sum_comp (Function.Involutive.toPerm C.σ C.σ_involutive)]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun l _ ↦ C.leafWave_add_leafWave_σ κ l
  ext j
  have := congrFun h2 j
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
  omega

/-- **Remark 2.11**: `K_C(r_C) + K_C(r_C') = 0`. -/
theorem nodeWaveLeft_add_nodeWaveRight_root (κ : C.Decoration d) :
    C.nodeWaveLeft κ [] + C.nodeWaveRight κ [] = 0 := by
  simp only [nodeWaveLeft, nodeWaveRight, List.nil_prefix, filter_true]
  rw [← Fintype.sum_sum_type (f := C.leafWave κ)]
  exact C.sum_leafWave κ

/-- **Remark 2.11, eq. (2.11)**: for `d ≥ 1` and a set `F` of leaves, `∑_{𝔩 ∈ F} K_C(𝔩) = 0`
(as a linear map of the decoration) iff `σ(F) = F`. -/
theorem sum_leafWave_eq_zero_iff (hd : 0 < d) (F : Finset (CoupleLeaf C.T C.T')) :
    (∀ κ : C.Decoration d, ∑ l ∈ F, C.leafWave κ l = 0) ↔ F.image C.σ = F := by
  classical
  constructor
  · intro h
    -- test against the decoration supported at one positive leaf
    have key : ∀ m : C.PosLeaf, (m.1 ∈ F ↔ C.σ m.1 ∈ F) := by
      intro m
      let j : Fin d := ⟨0, hd⟩
      let κ : C.Decoration d := fun m' ↦ if m' = m then Pi.single j 1 else 0
      have hsum := congrFun (h κ) j
      have hterm : ∀ l, (C.leafWave κ l) j =
          (if l = m.1 then 1 else 0) - (if l = C.σ m.1 then 1 else 0) := by
        intro l
        rcases C.sign_eq_one_or_neg_one l with hl | hl
        · have hσl : l ≠ C.σ m.1 := by
            rintro rfl
            have := C.sign_σ_of_pos m.2
            rw [hl] at this
            exact absurd this (by decide)
          rw [show C.leafWave κ l = κ ⟨l, hl⟩ by simp [leafWave, hl]]
          simp only [hσl, ↓reduceIte, sub_zero]
          by_cases hlm : l = m.1
          · have h' : (⟨l, hl⟩ : C.PosLeaf) = m := Subtype.ext hlm
            rw [h']
            simp [κ, hlm, j]
          · have h' : (⟨l, hl⟩ : C.PosLeaf) ≠ m := fun h ↦ hlm (congrArg Subtype.val h)
            simp [κ, h', hlm]
        · have hne : ¬coupleLeafSign l = 1 := by rw [hl]; decide
          have hlm : l ≠ m.1 := by
            rintro rfl
            rw [m.2] at hl
            exact absurd hl (by decide)
          rw [show C.leafWave κ l = -κ ⟨C.σ l, C.sign_σ_of_neg hl⟩ by simp [leafWave, hne]]
          simp only [hlm, ↓reduceIte, zero_sub]
          by_cases hσ : l = C.σ m.1
          · have h' : (⟨C.σ l, C.sign_σ_of_neg hl⟩ : C.PosLeaf) = m :=
              Subtype.ext (show C.σ l = m.1 by rw [hσ, C.σ_involutive])
            rw [h']
            simp [κ, j, hσ]
          · have h' : (⟨C.σ l, C.sign_σ_of_neg hl⟩ : C.PosLeaf) ≠ m := by
              intro h'
              apply hσ
              rw [← congrArg Subtype.val h', C.σ_involutive]
            simp [κ, h', hσ]
      rw [Finset.sum_apply] at hsum
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Pi.zero_apply] at hsum
      constructor
      · intro hm
        by_contra hσm
        simp only [hm, hσm, ↓reduceIte] at hsum
        exact absurd hsum (by norm_num)
      · intro hσm
        by_contra hm
        simp only [hm, hσm, ↓reduceIte] at hsum
        exact absurd hsum (by norm_num)
    -- conclude `σ(F) = F`
    have hσF : ∀ l, l ∈ F → C.σ l ∈ F := by
      intro l hl
      rcases C.sign_eq_one_or_neg_one l with hs | hs
      · exact (key ⟨l, hs⟩).mp hl
      · have := (key ⟨C.σ l, C.sign_σ_of_neg hs⟩).mpr (by rwa [C.σ_involutive])
        exact this
    apply Finset.Subset.antisymm
    · intro x hx
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hx
      exact hσF l hl
    · intro x hx
      exact Finset.mem_image.mpr ⟨C.σ x, hσF x hx, C.σ_involutive x⟩
  · intro hF κ
    have h2 : (2 : ℤ) • ∑ l ∈ F, C.leafWave κ l = 0 := by
      rw [two_smul]
      nth_rewrite 2 [← hF]
      rw [Finset.sum_image fun x _ y _ h ↦ C.σ_involutive.injective h, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun l _ ↦ C.leafWave_add_leafWave_σ κ l
    ext j
    have := congrFun h2 j
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    omega

end Couple

end WaveTurbulence
