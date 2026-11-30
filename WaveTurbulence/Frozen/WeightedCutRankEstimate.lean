/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.Paper.Section3Resolvent

/-!
# Lemma 3.13

Lemma 3.13 of S. Zahedi, *Discrete wave turbulence for a coupled system of quintic Schrödinger
equations*, eq. (3.24): the global resolvent bound, with the gain `ε^{θ(g + r)}` in the good degree
`g` and the cut rank `r`, where `θ = min(1, 2β)/(32(6d + 2))`. The author approved this statement.
Its proof is `WaveTurbulence.weighted_cut_rank_estimate`. It is stated in the library's convention,
explained in `docs/ERRATA-AND-DEVIATIONS.md`.
-/

public section

namespace WaveTurbulence.Frozen

open WaveTurbulence
open LabelledTree Finset Torus MeasureTheory Couple
open scoped NNReal

theorem weighted_cut_rank_estimate {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β) {R : ℝ}
    (hR : 0 < R) (BQ I : ℝ) (K : ℝ≥0) :
    ∃ Λ > (0 : ℝ), ∀ δ : ℝ, 0 < δ → ∃ L₀ > (0 : ℝ), ∀ L : ℝ, L₀ ≤ L →
      ∀ Q : Fin 2 → Multiplier d, (∀ η, ‖Q η‖ ≤ BQ) → (∀ η, LipschitzWith K fun p ↦ Q η p) →
        (∀ η, Integrable fun p ↦ Q η p) → (∀ η ι, ∫ p, ‖signedMultiplier (Q η) ι p‖ ≤ I) →
      ∀ (C : Couple) {n₁ n₂ : ℕ} {ι₁ ι₂ : ℤˣ} {η₁ η₂ : Fin 2}, C.T ∈ trees n₁ ι₁ η₁ →
        C.T' ∈ trees n₂ ι₂ η₂ → 1 ≤ Fintype.card C.Node →
        (Fintype.card C.Node : ℝ) ≤ |Real.log (L ^ (-1 / β))| ^ 3 →
      ∀ e ∈ C.compatibleOrders, ∀ (b : C.Node → Bool) (k : Fin d → ℤ) (ξ : ℝ),
        (L ^ (2 * Fintype.card C.Node * d))⁻¹ *
            ∑ κ ∈ C.pieceE e L (L ^ (-1 / β)) R k b,
              ∏ w, C.resolventFactor e L (L ^ (-1 / β)) δ ξ Q κ.1 w ≤
          Λ ^ (Fintype.card C.Node + 1) * (δ / Fintype.card C.Node) ^ Fintype.card C.Node *
            (L ^ (-1 / β)) ^ (min 1 (2 * β) / (32 * ((6 * d + 2 : ℕ) : ℝ)) *
              ((C.goodDeg e b + C.realCutRank d e b : ℕ) : ℝ)) := by
  exact WaveTurbulence.weighted_cut_rank_estimate hd hβ hR BQ I K

end WaveTurbulence.Frozen
