/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.HsSpace
public import WaveTurbulence.DysonSobolevTime
public import WaveTurbulence.FourierIdentities

/-!
# `H^s(𝕋_L^d)` and `hsNormSq`

`hsNormSq s f = ∑_{k ∈ ℤ_L^d} ⟨k⟩^{2s} |f̂(k)|²` (valued in `[0, ∞]`) is the squared `H^s` norm in
which the library states its bounds on the Dyson coefficients (Corollary 3.17). For `u ∈ H^s`,
`hsNormSq s u = ‖u‖²_{H^s}` (`Sobolev.hsNormSq_toWiener`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal ComplexConjugate
open MeasureTheory Filter Topology

set_option autoImplicit false

namespace WaveTurbulence

open Torus

variable {d : ℕ}

section NormSquare

variable {L : ℝ} [hL : Fact (0 < L)]

/-- For `u ∈ H^s`, `hsNormSq s u = ‖u‖²_{H^s}`. -/
theorem Sobolev.hsNormSq_toWiener {s : ℝ} {hs : (d : ℝ) / 2 < s} (u : Sobolev d L s hs) :
    hsNormSq s u.toWiener = ENNReal.ofReal (‖u‖ ^ 2) := by
  rw [Sobolev.norm_sq_eq_tsum, hsNormSq]
  exact (ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ mul_nonneg (Real.rpow_pos_of_pos (one_add_sqNorm_pos _) _).le (sq_nonneg _))
    u.summable_weighted_sq).symm

end NormSquare

end WaveTurbulence
