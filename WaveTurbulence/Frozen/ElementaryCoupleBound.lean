/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.ElementaryCoupleBound

/-!
# Lemma 3.2

Lemma 3.2 of S. Zahedi, *Discrete wave turbulence for a coupled system of quintic Schrödinger
equations*, eq. (3.1): the elementary bound on a couple term. The author approved this statement.
Its proof is `WaveTurbulence.elementary_couple_bound`. The box size `L` is the paper's: the
library's box of size `L / (2π)` is the paper's box of size `L`. The conventions are explained in
`docs/ERRATA-AND-DEVIATIONS.md`.
-/

public section

namespace WaveTurbulence.Frozen

open WaveTurbulence
open LabelledTree Finset MeasureTheory

theorem elementary_couple_bound (d : ℕ) {R : ℝ} (hR : 0 < R) (BQ BM : ℝ) :
    ∃ Λ > 0, ∀ (L : ℝ), 1 ≤ L → ∀ (ε : ℝ) (Q : Fin 2 → Multiplier d),
      (∀ η, ‖Q η‖ ≤ BQ) → ∀ (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ),
      (∀ η η' ξ, ‖M η η' ξ‖ ≤ BM) → (∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) →
      ∀ (C : Couple) {t : ℝ}, 0 ≤ t → ∀ k : Fin d → ℤ,
        ‖C.coupleTerm ε (L / (2 * Real.pi)) Q M t k‖ ≤
          Λ * C.compatibleOrders.card * (Λ * t) ^ Fintype.card C.Node /
            (Fintype.card C.Node).factorial := by
  exact WaveTurbulence.elementary_couple_bound d hR BQ BM

end WaveTurbulence.Frozen
