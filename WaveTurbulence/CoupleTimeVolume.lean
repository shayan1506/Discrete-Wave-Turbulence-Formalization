/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.CoupleTimeIntegral
public import WaveTurbulence.OrderSimplex

/-!
# The parentality order on `𝒩(C)`, its compatible total orders `𝕄(𝒩(C))`, and `|I_C(t)|`

The compatible total orders `𝕄(𝒮)` of Definition 3.1, and the volume
`|I_C(t)| = |𝕄(𝒩(C))| tⁿ/n!` with `n = n(C)`, the first step of the proof of Lemma 3.2.

Nodes are positions. `𝔫 < 𝔫'` means that `𝔫'` is an ancestor of `𝔫`, i.e. the position of `𝔫'`
is a prefix of that of `𝔫` (the parentality order of Definition 2.3). On
`𝒩(C) = 𝒩(T) ⊔ 𝒩(T')`, two nodes are comparable only within the same tree. A compatible total
order is recorded by its enumeration `f_{<'}` (`linExt`).
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree MeasureTheory Set

/-- The (reflexive) parentality order on the nodes of a tree: `v ≤ w` iff `w` is a prefix of
`v` (`w` is `v` or an ancestor of `v`). -/
def LabelledTree.nodeLE (T : LabelledTree) (v w : ↥T.nodeSet) : Prop := w.1 <+: v.1

instance (T : LabelledTree) : DecidableRel T.nodeLE := fun v w ↦
  inferInstanceAs (Decidable (w.1 <+: v.1))

theorem LabelledTree.timeDomain_eq_orderPolytope (T : LabelledTree) (t : ℝ) :
    T.timeDomain t = orderPolytope T.nodeLE t := rfl

namespace Couple

variable (C : Couple)

/-- The parentality order on `𝒩(C) = 𝒩(T) ⊔ 𝒩(T')`. -/
def nodeLE : C.Node → C.Node → Prop
  | Sum.inl v, Sum.inl w => C.T.nodeLE v w
  | Sum.inr v, Sum.inr w => C.T'.nodeLE v w
  | _, _ => False

instance : DecidableRel C.nodeLE := fun a b ↦ by
  cases a <;> cases b <;> simp only [nodeLE] <;> infer_instance

/-- The compatible total orders `𝕄(𝒩(C))` of Definition 3.1, recorded by their enumerations. -/
def compatibleOrders : Finset (Fin (Fintype.card C.Node) ≃ C.Node) := linExt C.nodeLE

theorem timeDomain_eq_orderPolytope (t : ℝ) : C.timeDomain t = orderPolytope C.nodeLE t := by
  ext τ
  simp only [timeDomain, LabelledTree.timeDomain, orderPolytope, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h1', h2'⟩⟩
    refine ⟨fun i ↦ ?_, fun a b hab ↦ ?_⟩
    · rcases i with i | i
      · exact h1 i
      · exact h1' i
    · rcases a with a | a <;> rcases b with b | b
      · exact h2 a b hab
      · exact absurd hab id
      · exact absurd hab id
      · exact h2' a b hab
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun i ↦ h1 (Sum.inl i), fun a b hab ↦ h2 (Sum.inl a) (Sum.inl b) hab⟩,
      ⟨fun i ↦ h1 (Sum.inr i), fun a b hab ↦ h2 (Sum.inr a) (Sum.inr b) hab⟩⟩

/-- **`|I_C(t)| = |𝕄(𝒩(C))| tⁿ/n!`** with `n = n(C) = |𝒩(C)|` (proof of Lemma 3.2). -/
theorem volume_timeDomain (t : ℝ) :
    volume (C.timeDomain t) * (Fintype.card C.Node).factorial =
      C.compatibleOrders.card * ENNReal.ofReal t ^ Fintype.card C.Node := by
  rw [timeDomain_eq_orderPolytope]
  exact volume_orderPolytope C.nodeLE t

end Couple

end WaveTurbulence
