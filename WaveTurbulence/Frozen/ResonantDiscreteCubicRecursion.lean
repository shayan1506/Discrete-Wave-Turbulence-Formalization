/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.Paper.Section5Resonant

/-!
# Proposition 5.4

Proposition 5.4 of S. Zahedi, *Discrete wave turbulence for a coupled system of quintic Schrödinger
equations*, eqs. (5.9)–(5.10): the fully resonant coefficients satisfy the discrete cubic recursion,
and they are supported in the ball and bounded by `Λ(Λt)^n`. The author approved this statement.
Its proof is `WaveTurbulence.resonant_discrete_cubic_recursion`. It is stated in the library's
convention, explained in `docs/ERRATA-AND-DEVIATIONS.md`.
-/

public section

open scoped ComplexConjugate
open MeasureTheory Set

namespace WaveTurbulence.Frozen

open WaveTurbulence
open LabelledTree Torus

variable {d : ℕ}

theorem resonant_discrete_cubic_recursion (hd : 0 < d) (Q : Fin 2 → Multiplier d) {R : ℝ}
    (hR : 0 < R) (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {BM : ℝ}
    (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) :
    (∀ L : ℝ, 1 ≤ 2 * Real.pi * L → ∀ ε : ℝ,
      (∀ (η η' : Fin 2) (k : Fin d → ℤ), M η' η (freq L k) = conj (M η η' (freq L k))) →
      (∀ t, resTriple d ε L Q M 0 t = latInit L M) ∧
      ∀ (δ : ℝ) (n : ℕ), 1 ≤ n → ∀ t ∈ Icc 0 δ, ∀ k : Fin d → ℤ,
        (∀ η, (resTriple d ε L Q M n t).1 η k =
          ∑ p ∈ Finset.Nat.antidiagonalTuple 3 (n - 1), ∫ s in (0 : ℝ)..t,
            (latTri L Q (resTriple d ε L Q M (p 0) s) (resTriple d ε L Q M (p 1) s)
              (resTriple d ε L Q M (p 2) s)).1 η k) ∧
        (resTriple d ε L Q M n t).2 k =
          ∑ p ∈ Finset.Nat.antidiagonalTuple 3 (n - 1), ∫ s in (0 : ℝ)..t,
            (latTri L Q (resTriple d ε L Q M (p 0) s) (resTriple d ε L Q M (p 1) s)
              (resTriple d ε L Q M (p 2) s)).2 k) ∧
    ∃ Λ : ℝ, ∀ L : ℝ, 1 ≤ 2 * Real.pi * L → ∀ ε : ℝ,
      (∀ (η η' : Fin 2) (k : Fin d → ℤ), M η' η (freq L k) = conj (M η η' (freq L k))) →
      ∀ (δ : ℝ) (n : ℕ), ∀ t ∈ Icc 0 δ,
        LatSupported L R (resTriple d ε L Q M n t) ∧
        LatBound (resTriple d ε L Q M n t) (Λ * (Λ * t) ^ n) := by
  exact WaveTurbulence.resonant_discrete_cubic_recursion hd Q hR M hMb hM

end WaveTurbulence.Frozen
