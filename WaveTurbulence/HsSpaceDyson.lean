/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.HsSpace
public import WaveTurbulence.DysonTimeDerivative

/-!
# The Dyson coefficients as paths in `H^s(𝕋_L^d)`

On the event that the initial modes vanish outside `B_R`, `t ↦ F_n^η(t)` is a continuous path in
`H^s(𝕋_L^d)` for every `s > d/2` (`Sobolev.dysonPath`): only finitely many modes are nonzero, and
each mode is continuous in time. Corollary 3.17 measures `F_n^η` in the norm of
`𝒞([0,δε^{-1}], H^s(𝕋_L^d))`, which presupposes this continuity.
-/

@[expose] public section

noncomputable section

open scoped ENNReal ComplexConjugate
open MeasureTheory Filter Topology

set_option autoImplicit false

namespace WaveTurbulence

open Torus

variable {d : ℕ}



section Dyson

variable {L : ℝ} [hL : Fact (0 < L)]

/-- The Dyson coefficient `t ↦ F_n^η(t)` as an element of `𝒞([0,T], H^s(𝕋_L^d))`, on the event
that the initial modes vanish outside `B_R` (any `s > d/2`). -/
def Sobolev.dysonPath {s : ℝ} (hs : (d : ℝ) / 2 < s) (ε : ℝ) (Q : Fin 2 → Multiplier d)
    {R : ℝ} (fIni : Fin 2 → WienerAlgebra d L)
    (hzero : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode fIni η ι k = 0)
    (n : ℕ) (η : Fin 2) (T : ℝ) : C(Set.Icc (0 : ℝ) T, Sobolev d L s hs) where
  toFun τ := ⟨dysonCoeff ε Q fIni n η τ,
    summable_weighted_sq_of_finite_support s _ (boxF ⌈R * L⌉ n) fun p hp ↦ by
      have := fourierHat_signedDysonCoeff_eq_zero ε Q fIni hzero n η 1 τ.2.1 hp
      simpa [signedDysonCoeff] using this⟩
  continuous_toFun := by
    refine Sobolev.continuous_of_finite_support (boxF ⌈R * L⌉ n) (fun τ p hp ↦ ?_) fun p _ ↦ ?_
    · change fourierHat (dysonCoeff ε Q fIni n η τ) p = 0
      have := fourierHat_signedDysonCoeff_eq_zero ε Q fIni hzero n η 1 τ.2.1 hp
      simpa [signedDysonCoeff] using this
    · change Continuous fun τ : Set.Icc (0 : ℝ) T ↦ fourierHat (dysonCoeff ε Q fIni n η τ) p
      rw [dysonCoeff_eq_dysonPhys]
      exact ((WienerAlgebra.fourierHatCLM p).continuous.comp
        (continuous_dysonPhys ε Q fIni n η)).comp continuous_subtype_val

@[simp]
theorem Sobolev.toWiener_dysonPath {s : ℝ} (hs : (d : ℝ) / 2 < s) (ε : ℝ)
    (Q : Fin 2 → Multiplier d) {R : ℝ} (fIni : Fin 2 → WienerAlgebra d L)
    (hzero : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode fIni η ι k = 0)
    (n : ℕ) (η : Fin 2) (T : ℝ) (τ : Set.Icc (0 : ℝ) T) :
    (Sobolev.dysonPath hs ε Q fIni hzero n η T τ).toWiener = dysonCoeff ε Q fIni n η τ := rfl

end Dyson

end WaveTurbulence
