/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Ring.Units

/-!
# Invertibility of `1 - x` from a small power

Used in the proof of Proposition 3.26 for eq. (3.78): from `(Id - 𝓛) ∑_{j<N} 𝓛^j = Id - 𝓛^N` and
`‖𝓛^N‖ < 1`, the operator `Id - 𝓛` is invertible with
`‖(Id - 𝓛)^{-1}‖ ≤ (∑_{j<N} ‖𝓛^j‖) / (1 - ‖𝓛^N‖)`.

`isUnit_one_sub_of_norm_pow_lt_one` states this in a normed ring with summable geometric series
(for instance the bounded operators on a real Banach space).
-/

@[expose] public section

namespace WaveTurbulence

open Finset

variable {R : Type*} [NormedRing R] [HasSummableGeomSeries R] [NormOneClass R]

/-- **Neumann inversion from a small power**: if `‖x^N‖ < 1` then `1 - x` is invertible and
`‖(1 - x)^{-1}‖ ≤ (∑_{j<N} ‖x^j‖) (1 - ‖x^N‖)^{-1}`. -/
theorem isUnit_one_sub_of_norm_pow_lt_one {x : R} {N : ℕ} (h : ‖x ^ N‖ < 1) :
    IsUnit (1 - x) ∧
      ‖Ring.inverse (1 - x)‖ ≤ (∑ j ∈ range N, ‖x ^ j‖) * (1 - ‖x ^ N‖)⁻¹ := by
  set u : Rˣ := Units.oneSub (x ^ N) h with hu
  have hu1 : (u : R) = 1 - x ^ N := Units.val_oneSub _ _
  set S : R := ∑ j ∈ range N, x ^ j with hS
  have hcomm : Commute (u : R) (1 - x) := by
    rw [hu1]
    have hx : Commute (x ^ N) (1 - x) :=
      (Commute.one_right _).sub_right ((Commute.refl x).pow_left N)
    exact (Commute.one_left _).sub_left hx
  have hinv : Commute (↑u⁻¹ : R) (1 - x) := hcomm.units_inv_left
  have h1 : (1 - x) * (S * ↑u⁻¹) = 1 := by
    rw [← mul_assoc, hS, mul_neg_geom_sum, ← hu1, Units.mul_inv]
  have h2 : (S * ↑u⁻¹) * (1 - x) = 1 := by
    rw [mul_assoc, hinv.eq, ← mul_assoc, hS, geom_sum_mul_neg, ← hu1, Units.mul_inv]
  set w : Rˣ := ⟨1 - x, S * ↑u⁻¹, h1, h2⟩ with hw
  refine ⟨⟨w, rfl⟩, ?_⟩
  have hinvw : Ring.inverse (1 - x) = S * ↑u⁻¹ := by
    rw [show (1 - x : R) = (w : R) from rfl, Ring.inverse_unit]
    rfl
  have hu' : (↑u⁻¹ : R) = ∑' n : ℕ, (x ^ N) ^ n := by
    rw [geom_series_eq_inverse (x ^ N) h, NormedRing.inverse_one_sub _ h]
  rw [hinvw]
  calc ‖S * ↑u⁻¹‖ ≤ ‖S‖ * ‖(↑u⁻¹ : R)‖ := norm_mul_le _ _
    _ ≤ (∑ j ∈ range N, ‖x ^ j‖) * (1 - ‖x ^ N‖)⁻¹ := by
        refine mul_le_mul (norm_sum_le _ _) ?_ (norm_nonneg _)
          (sum_nonneg fun j _ ↦ norm_nonneg _)
        rw [hu']
        have := tsum_geometric_le_of_norm_lt_one (x ^ N) h
        rwa [norm_one, sub_self, zero_add] at this

end WaveTurbulence
