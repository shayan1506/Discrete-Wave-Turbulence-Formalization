/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.DegreeIdentities

/-!
# Resonant nodes

The library's notion of a resonant node. A node `𝔫` is resonant (`Couple.IsResonant`) if its
children can be labelled `𝔫_1, …, 𝔫_5` (in any order) with
* `ι_{𝔫_1} + ι_{𝔫_2} = 0` and `K_C(𝔫_1) + K_C(𝔫_2) = 0`;
* `ι_{𝔫_3} + ι_{𝔫_4} = 0` and `K_C(𝔫_3) + K_C(𝔫_4) = 0`.

Then `K_C(𝔫_5) = K_C(𝔫)` (`momentum_fifth_eq`).

Definition 3.6 of the paper has no sign conditions. By Remark 3.7 they follow from the momentum
conditions for couples of signed trees when `d ≥ 1`, so the two notions agree on couples
(`resonant_node_definition`).
-/

@[expose] public section

namespace WaveTurbulence

open LabelledTree Finset

namespace Couple

variable (C : Couple)

/-- The sign `ι_𝔳` of a vertex. -/
def vtxSign : C.Vtx → ℤˣ
  | Sum.inl p => C.T.signAt p.1
  | Sum.inr p => C.T'.signAt p.1

/-- **Resonant node** (Definition 3.6, with the sign conditions of Remark 3.7). The children of
`𝔫` can be labelled `𝔫_1, …, 𝔫_5` (not necessarily from left to right) such that
`ι_{𝔫_1} + ι_{𝔫_2} = 0`, `K_C(𝔫_1) + K_C(𝔫_2) = 0`, `ι_{𝔫_3} + ι_{𝔫_4} = 0` and
`K_C(𝔫_3) + K_C(𝔫_4) = 0`. -/
def IsResonant (d : ℕ) (n : C.Node) : Prop :=
  ∃ π : Equiv.Perm (Fin 5),
    ((C.vtxSign (C.child n (π 0)) : ℤ) + C.vtxSign (C.child n (π 1)) = 0 ∧
      C.momentum d (C.child n (π 0)) + C.momentum d (C.child n (π 1)) = 0) ∧
    ((C.vtxSign (C.child n (π 2)) : ℤ) + C.vtxSign (C.child n (π 3)) = 0 ∧
      C.momentum d (C.child n (π 2)) + C.momentum d (C.child n (π 3)) = 0)

variable {C} {d : ℕ}

/-- For a resonant node, `K_C(𝔫_5) = K_C(𝔫)` (momentum conservation). -/
theorem momentum_fifth_eq {n : C.Node} {π : Equiv.Perm (Fin 5)}
    (h1 : C.momentum d (C.child n (π 0)) + C.momentum d (C.child n (π 1)) = 0)
    (h2 : C.momentum d (C.child n (π 2)) + C.momentum d (C.child n (π 3)) = 0) :
    C.momentum d (C.child n (π 4)) = C.momentum d (C.nodeVtx n) := by
  have hre : ∀ a b c e w : (C.PosLeaf → Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ),
      a + b + c + e + w = (a + b) + (c + e) + w := fun _ _ _ _ _ ↦ by abel
  rw [momentum_nodeVtx, ← Equiv.sum_comp π, Fin.sum_univ_five, hre, h1, h2, zero_add, zero_add]

end Couple

end WaveTurbulence
