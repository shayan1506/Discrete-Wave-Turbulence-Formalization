/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.HsSpaceNorm
public import WaveTurbulence.HsSpaceDyson
public import WaveTurbulence.CoupleExpectation

/-!
# Paths in `H^s(𝕋_L^d)` for the contraction argument

Inputs of Proposition 3.26 (microscopic well-posedness) and of Proposition 3.25 (bounds on the
powers of the linear operator):

* `one_add_sqNorm_rpow_le_mul`: the Peetre-type weight inequality
  `⟨k⟩^{2s} ≤ 2^s ⟨k - z⟩^{2s} ⟨z⟩^{2s}` (`s ≥ 0`), used for the Schur weights in the library's
  proof of Proposition 3.25;
* `Sobolev.dysonPartialSumPath`: `F_{≤N}^η = ∑_{n ≤ N} F_n^η` as a path in `C([0,T], H^s)`;
* `Sobolev.norm_path_sq_le_iff`: the sup norm of a path is bounded iff `hsNormSq` is bounded
  pointwise (this passes from the bounds of Corollary 3.17, stated with `hsNormSq`, to
  `‖F_n^η‖_{𝒳}`);
* `IsGaussianInitialData.ae_initialMode_eq_zero`: almost surely the initial modes vanish outside
  `B_R`, which is the hypothesis `hzero` of `dysonPath`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal
open MeasureTheory Finset

namespace WaveTurbulence

open Torus

variable {d : ℕ}

/-- **Peetre's inequality** for the weight: `(1 + |k|²)^s ≤ 2^s (1 + |k - z|²)^s (1 + |z|²)^s`. -/
theorem one_add_sqNorm_rpow_le_mul {s : ℝ} (hs : 0 ≤ s) (k z : Fin d → ℝ) :
    (1 + sqNorm k) ^ s ≤ 2 ^ s * (1 + sqNorm (k - z)) ^ s * (1 + sqNorm z) ^ s := by
  have hbase : 1 + sqNorm k ≤ 2 * ((1 + sqNorm (k - z)) * (1 + sqNorm z)) := by
    unfold sqNorm
    have hpt : ∀ j, k j ^ 2 ≤ 2 * (k - z) j ^ 2 + 2 * z j ^ 2 := fun j ↦ by
      simp only [Pi.sub_apply]; nlinarith [sq_nonneg (k j - 2 * z j)]
    have h1 : ∑ j, k j ^ 2 ≤ 2 * ∑ j, (k - z) j ^ 2 + 2 * ∑ j, z j ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_le_sum fun j _ ↦ hpt j
    have h2 : 0 ≤ ∑ j, (k - z) j ^ 2 := sum_nonneg fun j _ ↦ sq_nonneg _
    have h3 : 0 ≤ ∑ j, z j ^ 2 := sum_nonneg fun j _ ↦ sq_nonneg _
    nlinarith [mul_nonneg h2 h3]
  have h0 : 0 ≤ 1 + sqNorm k := (one_add_sqNorm_pos k).le
  calc (1 + sqNorm k) ^ s ≤ (2 * ((1 + sqNorm (k - z)) * (1 + sqNorm z))) ^ s :=
        Real.rpow_le_rpow h0 hbase hs
    _ = 2 ^ s * (1 + sqNorm (k - z)) ^ s * (1 + sqNorm z) ^ s := by
        rw [Real.mul_rpow (by norm_num) (mul_nonneg (one_add_sqNorm_pos _).le
          (one_add_sqNorm_pos _).le), Real.mul_rpow (one_add_sqNorm_pos _).le
          (one_add_sqNorm_pos _).le, mul_assoc]

namespace Sobolev

variable {L : ℝ} [hL : Fact (0 < L)] {s : ℝ} {hs : (d : ℝ) / 2 < s}

/-- **The sup norm of a path and `hsNormSq`**: for `B ≥ 0`,
`‖u‖_{C([0,T],H^s)}² ≤ B ↔ ∀ τ, hsNormSq s (u τ) ≤ B`. -/
theorem norm_path_sq_le_iff {T : ℝ} (u : C(Set.Icc (0 : ℝ) T, Sobolev d L s hs)) {B : ℝ}
    (hB : 0 ≤ B) :
    ‖u‖ ^ 2 ≤ B ↔ ∀ τ, hsNormSq s (u τ).toWiener ≤ ENNReal.ofReal B := by
  have hsq : ∀ x : ℝ, 0 ≤ x → (x ^ 2 ≤ B ↔ x ≤ √B) := fun x hx ↦ by
    rw [Real.le_sqrt hx hB]
  rw [hsq _ (norm_nonneg _), ContinuousMap.norm_le _ (Real.sqrt_nonneg _)]
  refine forall_congr' fun τ ↦ ?_
  rw [Sobolev.hsNormSq_toWiener, ← hsq _ (norm_nonneg _)]
  exact (ENNReal.ofReal_le_ofReal_iff hB).symm

end Sobolev

section Dyson

variable {L : ℝ} [hL : Fact (0 < L)]

/-- `F_{≤N}^η = ∑_{n ≤ N} F_n^η` as a path in `C([0,T], H^s)`, on the event that the initial
modes vanish outside `B_R`. -/
def Sobolev.dysonPartialSumPath {s : ℝ} (hs : (d : ℝ) / 2 < s) (ε : ℝ)
    (Q : Fin 2 → Multiplier d) {R : ℝ} (fIni : Fin 2 → WienerAlgebra d L)
    (hzero : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode fIni η ι k = 0)
    (N : ℕ) (η : Fin 2) (T : ℝ) : C(Set.Icc (0 : ℝ) T, Sobolev d L s hs) :=
  ∑ n ∈ range (N + 1), Sobolev.dysonPath hs ε Q fIni hzero n η T

theorem Sobolev.toWiener_dysonPartialSumPath {s : ℝ} (hs : (d : ℝ) / 2 < s) (ε : ℝ)
    (Q : Fin 2 → Multiplier d) {R : ℝ} (fIni : Fin 2 → WienerAlgebra d L)
    (hzero : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode fIni η ι k = 0)
    (N : ℕ) (η : Fin 2) (T : ℝ) (τ : Set.Icc (0 : ℝ) T) :
    (Sobolev.dysonPartialSumPath hs ε Q fIni hzero N η T τ).toWiener =
      ∑ n ∈ range (N + 1), dysonCoeff ε Q fIni n η τ := by
  unfold Sobolev.dysonPartialSumPath
  rw [ContinuousMap.sum_apply]
  exact map_sum (Sobolev.toWienerₗ (d := d) (L := L) (s := s) (hs := hs)) _ _

end Dyson

namespace IsGaussianInitialData

variable {L : ℝ} [hL : Fact (0 < L)] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ}

/-- **Almost surely the initial modes vanish outside `B_R`** (the hypothesis `hzero` of
`Sobolev.dysonPath`). -/
theorem ae_initialMode_eq_zero {fIni : Ω → Fin 2 → WienerAlgebra d L}
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M) {R : ℝ}
    (hR : 0 ≤ R) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) :
    ∀ᵐ ω ∂P, ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode (fIni ω) η ι k = 0 :=
  (hdata.ae_signedMode_eq_zero hL.out hR hM).mono fun _ hω η ι k hk ↦ hω η ι k hk

end IsGaussianInitialData

end WaveTurbulence
