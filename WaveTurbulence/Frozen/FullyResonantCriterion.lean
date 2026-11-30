/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.Paper.Section3Resolvent

/-!
# Corollary 3.15

Corollary 3.15 of S. Zahedi, *Discrete wave turbulence for a coupled system of quintic Schrödinger
equations*: the good degree `g` and the cut rank `r` both vanish if and only if every node is
resonant, that is, the couple is fully resonant. The author approved this statement. Its proof is
`WaveTurbulence.fully_resonant_criterion`. It is stated in the library's convention, explained in
`docs/ERRATA-AND-DEVIATIONS.md`.
-/

public section

namespace WaveTurbulence.Frozen

open WaveTurbulence
open LabelledTree Finset Torus MeasureTheory Couple
open scoped NNReal

theorem fully_resonant_criterion {d : ℕ} (hd : 0 < d) {β : ℝ} (C : Couple) {n₁ n₂ : ℕ}
    {ι₁ ι₂ : ℤˣ} {η₁ η₂ : Fin 2} (hT : C.T ∈ trees n₁ ι₁ η₁) (hT' : C.T' ∈ trees n₂ ι₂ η₂)
    {e : Fin (Fintype.card C.Node) ≃ C.Node} (he : e ∈ C.compatibleOrders) {L : ℝ} (hL : 0 < L)
    (κ : C.Decoration d) :
    (C.goodDeg e (fun w ↦ decide (C.IsNeutralAt e L (L ^ (-1 / β)) (C.vtxWave κ) w)) = 0 ∧
      C.realCutRank d e (fun w ↦ decide (C.IsNeutralAt e L (L ^ (-1 / β)) (C.vtxWave κ) w)) = 0) ↔
      ∀ w, IsResonantNode C d w := by
  exact WaveTurbulence.fully_resonant_criterion hd C hT hT' he hL κ

end WaveTurbulence.Frozen
