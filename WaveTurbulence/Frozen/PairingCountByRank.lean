/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.Paper.Section3Resolvent

/-!
# Lemma 3.14

Lemma 3.14 of S. Zahedi, *Discrete wave turbulence for a coupled system of quintic Schrödinger
equations*, eq. (3.27): the number of pairings with a given rank. The author approved this
statement. Its proof is `WaveTurbulence.pairing_count_by_rank`.
-/

public section

namespace WaveTurbulence.Frozen

open WaveTurbulence
open LabelledTree Finset Torus MeasureTheory Couple
open scoped NNReal

theorem pairing_count_by_rank {d : ℕ} (hd : 0 < d) (C : Couple) (𝒯 : Finset (Finset C.Vtx))
    (h𝒯 : ∀ p ∈ 𝒯, ∃ (w : C.Node) (i j : Fin 5), i ≠ j ∧ p = {C.child w i, C.child w j})
    (hdisj : ∀ p ∈ 𝒯, ∀ q ∈ 𝒯, p ≠ q → Disjoint p q) (r : ℕ) (hr : r ≤ 𝒯.card) :
    Nat.card {σ : C.CouplingMaps // Module.finrank ℝ (Submodule.span ℝ
        ((fun S ↦ ∑ l ∈ S, (C.withσ σ).leafMomentum d l) ''
          ((𝒯.image fun p ↦ p.biUnion C.leavesBelow : Finset _) :
            Set (Finset (CoupleLeaf C.T C.T'))))) = r} ≤
      (𝒯.card + 1) ^ (2 * r) * (2 * Fintype.card C.Node + 1 - 𝒯.card + r).factorial := by
  exact WaveTurbulence.pairing_count_by_rank hd C 𝒯 h𝒯 hdisj r hr

end WaveTurbulence.Frozen
