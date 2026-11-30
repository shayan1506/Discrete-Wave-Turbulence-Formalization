/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.FlowerCouples
public import WaveTurbulence.FlowerEnvelope
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The pointwise envelope fact `|Q_{P(𝔣₀)}(κ)| |Q_{P(𝔣₁)}(κ)| ≤ 𝔮(k_𝔣)²`

The bound on the two pinned coefficients behind the factor `𝔮(k_𝔣)²` in the proof of
Proposition 3.24, with the envelope `𝔮` of eq. (3.62).

The child of `P(𝔣_i)` in the slot `j_i = last entry of flowerPos` is the flower `𝔣_i` itself, a
leaf, so its momentum is `K_C(𝔣₀) = k_𝔣` resp. `K_C(𝔣₁) = -k_𝔣`. Hence
`|Q_{P(𝔣₀)}| ≤ slotEnv (Q_{ι'}^{η'}) j₀ (k_𝔣) ≤ 𝔮(k_𝔣)` (reflection `ς = +`) and
`|Q_{P(𝔣₁)}| ≤ slotEnv (Q_{ι''}^{η''}) j₁ (-k_𝔣) ≤ 𝔮(k_𝔣)` (reflection `ς = -`).
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open Finset MeasureTheory Torus

/-- A value of `G` is bounded by the slot envelope at its own slot entry. -/
theorem envAux_norm_le_slotEnv {d : ℕ} (G : (Fin 5 → Fin d → ℝ) → ℂ) {B : ℝ}
    (hB : ∀ p, ‖G p‖ ≤ B) (p : Fin 5 → Fin d → ℝ) (j : Fin 5) :
    ‖G p‖ ≤ slotEnv G j (p j) := by
  have h := le_ciSup (bddAbove_slotEnv hB j (p j)) p
  rw [Function.update_eq_self] at h
  exact h

/-- Each slot envelope of a signed coefficient at `ς z` is bounded by `𝔮(z)`. -/
theorem envAux_slotEnv_le_flowerEnv {d : ℕ} (Q : Fin 2 → Multiplier d) (η : Fin 2) (ι : ℤˣ)
    (j : Fin 5) (b : Bool) (z : Fin d → ℝ) :
    slotEnv (signedMultiplier (Q η) ι) j (if b then z else -z) ≤ flowerEnv Q z :=
  le_ciSup (f := fun c : Fin 2 × ℤˣ × Fin 5 × Bool ↦
      slotEnv (signedMultiplier (Q c.1) c.2.1) c.2.2.1 (if c.2.2.2 then z else -z))
    (Set.finite_range _).bddAbove (η, ι, j, b)

/-- At a leaf `𝔩` of the left tree, `K_C(𝔩)` as a node-type sum is the leaf momentum. -/
theorem envAux_nodeWaveLeft_leaf (C : Couple) {d : ℕ} (κ : C.Decoration d) (l : ↥C.T.leafSet) :
    C.nodeWaveLeft κ l.1 = C.leafWave κ (Sum.inl l) := by
  unfold Couple.nodeWaveLeft
  refine Finset.sum_eq_single_of_mem l (by simp) fun b hb hbl ↦ ?_
  exfalso
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
  exact hbl (Subtype.ext (LabelledTree.eq_of_leaf_prefix l.2 (Finset.mem_union_right _ b.2) hb))

/-- At a leaf `𝔩` of the right tree, `K_C(𝔩)` as a node-type sum is the leaf momentum. -/
theorem envAux_nodeWaveRight_leaf (C : Couple) {d : ℕ} (κ : C.Decoration d)
    (l : ↥C.T'.leafSet) :
    C.nodeWaveRight κ l.1 = C.leafWave κ (Sum.inr l) := by
  unfold Couple.nodeWaveRight
  refine Finset.sum_eq_single_of_mem l (by simp) fun b hb hbl ↦ ?_
  exfalso
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
  exact hbl (Subtype.ext (LabelledTree.eq_of_leaf_prefix l.2 (Finset.mem_union_right _ b.2) hb))

/-- `|Q_𝔫(κ)| ≤ slotEnv(Q_{ι_𝔫}^{η_𝔫}, j, K_C(𝔫_j))` at a node of the left tree. -/
theorem envAux_norm_nodeWeight_inl_le (C : Couple) {d : ℕ} (L : ℝ) (Q : Fin 2 → Multiplier d)
    (κ : C.Decoration d) (v : ↥C.T.nodeSet) (j : Fin 5) :
    ‖C.nodeWeight L Q κ (Sum.inl v)‖ ≤
      slotEnv (signedMultiplier (Q (C.T.colourAt v.1)) (C.T.signAt v.1)) j
        (freq L (C.nodeWaveLeft κ (v.1 ++ [j]))) :=
  envAux_norm_le_slotEnv _ (norm_signedMultiplier_le _ _) _ j

/-- `|Q_𝔫(κ)| ≤ slotEnv(Q_{ι_𝔫}^{η_𝔫}, j, K_C(𝔫_j))` at a node of the right tree. -/
theorem envAux_norm_nodeWeight_inr_le (C : Couple) {d : ℕ} (L : ℝ) (Q : Fin 2 → Multiplier d)
    (κ : C.Decoration d) (v : ↥C.T'.nodeSet) (j : Fin 5) :
    ‖C.nodeWeight L Q κ (Sum.inr v)‖ ≤
      slotEnv (signedMultiplier (Q (C.T'.colourAt v.1)) (C.T'.signAt v.1)) j
        (freq L (C.nodeWaveRight κ (v.1 ++ [j]))) :=
  envAux_norm_le_slotEnv _ (norm_signedMultiplier_le _ _) _ j

/-- The flower is the child of `P(𝔣)` in the slot given by the last entry of its position. -/
theorem envAux_flowerParent_append {N n : ℕ} {ι : ℤˣ} {η : Fin 2} (F : FlowerTree N n ι η)
    (hn : 1 ≤ n) :
    (F.flowerParent hn).1 ++ [F.flowerPos.getLast (F.flowerPos_ne_nil hn)] = F.flowerPos :=
  List.dropLast_append_getLast _

/-- `|Q_{P(𝔣₀)}(κ)| ≤ 𝔮(k_𝔣)` on `𝒟_{k,k_𝔣}(C)`. -/
theorem envAux_norm_nodeWeight_flowerParent₀_le {d N m₁ m₂ : ℕ} {η η' : Fin 2} {ι : ℤˣ}
    (C : FlowerCouple N m₁ m₂ η η' ι) (hm₁ : 1 ≤ m₁) (L : ℝ) (Q : Fin 2 → Multiplier d)
    {k k𝔣 : Fin d → ℤ} (κ : C.Decorations d k k𝔣) :
    ‖C.toCouple.nodeWeight L Q κ.1.1 (Sum.inl (C.T₀.flowerParent hm₁))‖ ≤
      flowerEnv Q (freq L k𝔣) := by
  set j := C.T₀.flowerPos.getLast (C.T₀.flowerPos_ne_nil hm₁)
  have h := envAux_norm_nodeWeight_inl_le C.toCouple L Q κ.1.1 (C.T₀.flowerParent hm₁) j
  have hw : C.toCouple.nodeWaveLeft κ.1.1 ((C.T₀.flowerParent hm₁).1 ++ [j]) = k𝔣 := by
    rw [envAux_flowerParent_append]
    exact (envAux_nodeWaveLeft_leaf C.toCouple κ.1.1 C.T₀.flowerLeaf).trans κ.2
  rw [hw] at h
  exact h.trans (envAux_slotEnv_le_flowerEnv Q _ _ j true (freq L k𝔣))

/-- `|Q_{P(𝔣₁)}(κ)| ≤ 𝔮(k_𝔣)` on `𝒟_{k,k_𝔣}(C)` when `σ(𝔣₀) = 𝔣₁` (`K_C(𝔣₁) = -k_𝔣`). -/
theorem envAux_norm_nodeWeight_flowerParent₁_le {d N m₁ m₂ : ℕ} {η η' : Fin 2} {ι : ℤˣ}
    (C : FlowerCouple N m₁ m₂ η η' ι) (hm₂ : 1 ≤ m₂)
    (hσ : C.σ (Sum.inl C.T₀.flowerLeaf) = Sum.inr C.T₁.flowerLeaf) (L : ℝ)
    (Q : Fin 2 → Multiplier d) {k k𝔣 : Fin d → ℤ} (κ : C.Decorations d k k𝔣) :
    ‖C.toCouple.nodeWeight L Q κ.1.1 (Sum.inr (C.T₁.flowerParent hm₂))‖ ≤
      flowerEnv Q (freq L k𝔣) := by
  set j := C.T₁.flowerPos.getLast (C.T₁.flowerPos_ne_nil hm₂)
  have h := envAux_norm_nodeWeight_inr_le C.toCouple L Q κ.1.1 (C.T₁.flowerParent hm₂) j
  have hw : C.toCouple.nodeWaveRight κ.1.1 ((C.T₁.flowerParent hm₂).1 ++ [j]) = -k𝔣 := by
    rw [envAux_flowerParent_append]
    exact (envAux_nodeWaveRight_leaf C.toCouple κ.1.1 C.T₁.flowerLeaf).trans
      (C.leafWave_flower₁_of_σ hσ κ)
  rw [hw, freq_neg] at h
  exact h.trans (envAux_slotEnv_le_flowerEnv Q _ _ j false (freq L k𝔣))

/-- **Pointwise envelope fact**: on `𝒟_{k,k_𝔣}(C)`,
`|Q_{P(𝔣₀)}(κ)| |Q_{P(𝔣₁)}(κ)| ≤ 𝔮(k_𝔣)²` (the flower occupies one slot of each pinned
coefficient, with momentum `k_𝔣` resp. `-k_𝔣`). -/
theorem FlowerCouple.norm_pinnedWeight_mul_le_flowerEnv {d N m₁ m₂ : ℕ} {η η' : Fin 2} {ι : ℤˣ}
    (C : FlowerCouple N m₁ m₂ η η' ι) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hσ : C.σ (Sum.inl C.T₀.flowerLeaf) = Sum.inr C.T₁.flowerLeaf) (L : ℝ)
    (Q : Fin 2 → Multiplier d) {k k𝔣 : Fin d → ℤ} (κ : C.Decorations d k k𝔣) :
    ‖C.toCouple.nodeWeight L Q κ.1.1 (Sum.inl (C.T₀.flowerParent hm₁))‖ *
        ‖C.toCouple.nodeWeight L Q κ.1.1 (Sum.inr (C.T₁.flowerParent hm₂))‖ ≤
      flowerEnv Q (freq L k𝔣) ^ 2 := by
  have h₀ := envAux_norm_nodeWeight_flowerParent₀_le C hm₁ L Q κ
  have h₁ := envAux_norm_nodeWeight_flowerParent₁_le C hm₂ hσ L Q κ
  rw [sq]
  exact mul_le_mul h₀ h₁ (norm_nonneg _) ((norm_nonneg _).trans h₀)

end WaveTurbulence
