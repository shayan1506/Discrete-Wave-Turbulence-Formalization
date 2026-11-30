/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.CoupleExpectation

/-!
# Remark 2.8: elementary properties of the Dyson iterates

Remark 2.8 of the paper. The statement is in the library's convention (the torus `(ℝ/2πLℤ)^d`,
frequencies `n/L`, spatial measure `(2π)^{-d}` times Lebesgue measure; the paper's box of size `L`
is the library's box of size `L/(2π)`); the lattice point `k ∈ ℤ_L^d` is the label `k ∈ ℤ^d` with
momentum `freq L k`.

* `elementary_properties_of_dyson_iterates`: almost surely, the signed modes `μ_k^{η,ι}`
  vanish outside the ball `B_R(0)` and `supp \widehat{F_n^{η,ι}}(t,·) ⊆ B_{(4n+1)R}(0)` for every
  `n ≥ 0`, `t ≥ 0`; and `F_n^η(0) = 0` for `n ≥ 1`.

The polynomial claim of the remark ("`\widehat{F_n^{η,ι}}(t,k)` is a complex polynomial of degree
at most `4n+1` in the Gaussian initial data and their complex conjugates") is already in the
library: `ae_fourierHat_signedDysonCoeff_eq` and `polyF_mem` (`WaveTurbulence.DysonGaussianPoly`).

The balls are read as follows: "`M^{η,η'}` supported in a ball of radius `R`" is
`M^{η,η'}(ξ) = 0` for `|ξ| > R`, so `B_r(0)` is the closed Euclidean ball `{|ξ| ≤ r}` throughout.
The remark's intermediate strict inequality `Σ_𝔩 |κ(𝔩)| < (4n+1)R` would need `M = 0` on the
sphere `|ξ| = R` as well; the conclusion `supp ⊆ B_{(4n+1)R}(0)` holds with the closed ball.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset

namespace WaveTurbulence

open Torus LabelledTree WienerAlgebra

variable {d : ℕ}

/-- The Euclidean triangle inequality for `|ξ| = (sqNorm ξ)^{1/2}`. -/
theorem sqrt_sqNorm_sum_le {ι : Type*} (s : Finset ι) (x : ι → Fin d → ℝ) :
    Real.sqrt (sqNorm (∑ i ∈ s, x i)) ≤ ∑ i ∈ s, Real.sqrt (sqNorm (x i)) := by
  have h : ∀ y : Fin d → ℝ, Real.sqrt (sqNorm y) = ‖WithLp.toLp 2 y‖ := fun y ↦ by
    rw [EuclideanSpace.norm_eq]
    simp [sqNorm, Real.norm_eq_abs, sq_abs]
  simp_rw [h]
  have e : WithLp.toLp 2 (∑ i ∈ s, x i) = ∑ i ∈ s, WithLp.toLp 2 (x i) := by simp
  rw [e]
  exact norm_sum_le _ _

/-- A sum of `m` lattice points of `ℤ_L^d ∩ B_R(0)` lies in `B_{mR}(0)`. -/
theorem sqNorm_freq_sum_le {ι : Type*} {L R : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (s : Finset ι)
    (x : ι → Fin d → ℤ) (hx : ∀ i ∈ s, x i ∈ ballFinset L R d) :
    sqNorm (freq L (∑ i ∈ s, x i)) ≤ (s.card * R) ^ 2 := by
  have hle : Real.sqrt (sqNorm (freq L (∑ i ∈ s, x i))) ≤ s.card * R := by
    rw [freq_sum]
    refine (sqrt_sqNorm_sum_le s _).trans ?_
    calc ∑ i ∈ s, Real.sqrt (sqNorm (freq L (x i))) ≤ ∑ _i ∈ s, R := by
          refine sum_le_sum fun i hi ↦ ?_
          rw [Real.sqrt_le_left hR]
          exact (mem_ballFinset hL hR).mp (hx i hi)
      _ = s.card * R := by rw [sum_const, nsmul_eq_mul]
  have h0 : 0 ≤ sqNorm (freq L (∑ i ∈ s, x i)) := sum_nonneg fun _ _ ↦ sq_nonneg _
  calc sqNorm (freq L (∑ i ∈ s, x i)) = Real.sqrt (sqNorm (freq L (∑ i ∈ s, x i))) ^ 2 :=
        (Real.sq_sqrt h0).symm
    _ ≤ (s.card * R) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2

/-- **Deterministic support of the Dyson iterates**: if the signed initial modes vanish outside
`B_R(0)`, then `\widehat{F_n^{η,ι}}(t,k) = 0` for `|k| > (4n+1)R` and `t ≥ 0` (every nonzero summand
of eq. (2.8) has `|k| ≤ Σ_{𝔩 ∈ ℒ(T)} |κ(𝔩)| ≤ (4n+1)R`). -/
theorem fourierHat_signedDysonCoeff_eq_zero_of_lt {L : ℝ} [hL : Fact (0 < L)] (ε : ℝ)
    (Q : Fin 2 → Multiplier d) (fIni : Fin 2 → WienerAlgebra d L) {R : ℝ} (hR : 0 ≤ R)
    (hzero : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode fIni η ι k = 0)
    (n : ℕ) (η : Fin 2) (ι : ℤˣ) {t : ℝ} (ht : 0 ≤ t) {k : Fin d → ℤ}
    (hk : ((4 * n + 1) * R) ^ 2 < sqNorm (freq L k)) :
    fourierHat (signedDysonCoeff ε Q fIni n η ι t) k = 0 := by
  rw [fourierHat_signedDysonCoeff_eq_sum ε Q fIni hzero n η ι ht k]
  refine sum_eq_zero fun T _ ↦ ?_
  have hempty : decoFinset L R T.1 k = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro κ hκ
    obtain ⟨hball, hwave⟩ := mem_decoFinset.mp hκ
    have hw : waveNumber T.1 [] κ = ∑ l, κ l := by
      unfold waveNumber
      congr 1
      ext l
      simp
    have hcard : (univ : Finset ↥T.1.leafSet).card = 4 * n + 1 := by
      rw [card_univ, Fintype.card_coe, card_leafSet, IsTree.numLeaves_eq T.2]
    have hle := sqNorm_freq_sum_le hL.out hR univ κ fun l _ ↦ hball l
    rw [← hw, hwave, hcard] at hle
    push_cast at hle
    exact absurd hk (not_lt.mpr hle)
  rw [hempty, sum_empty, mul_zero]

/-- `F_n^η(0) = 0` for `n ≥ 1` (eq. (2.1): an integral over `[0,0]`). -/
theorem dysonCoeff_zero_time {L : ℝ} [Fact (0 < L)] (ε : ℝ) (Q : Fin 2 → Multiplier d)
    (fIni : Fin 2 → WienerAlgebra d L) {n : ℕ} (hn : 1 ≤ n) (η : Fin 2) :
    dysonCoeff ε Q fIni n η 0 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [dysonCoeff_succ, intervalIntegral.integral_same]

/-- **Remark 2.8 (elementary properties of the Dyson iterates)**, in the library's convention. Let
the random initial data satisfy eq. (1.6) (`IsGaussianInitialData`, with
`μ_k^η = \widehat{f_ini^η}(k)`) and let `M^{η,η'}` be supported in the ball `B_R(0)`, `R > 0` (read
as `M^{η,η'}(ξ) = 0` for `|ξ| > R`). Then:
* almost surely, `μ_k^{η,ι} = 0` for every `k ∉ B_R(0)`, and, for every `n ≥ 0`, `t ≥ 0`, `η`, `ι`,
  `supp \widehat{F_n^{η,ι}}(t,·) ⊆ B_{(4n+1)R}(0)`;
* `F_n^η(0) = 0` for `n ≥ 1` (for every realization).

Here `F_n^{η,ι} = (F_n^η)^ι` is `signedDysonCoeff` (the paper's notation `h^{η,±}` of Section 2),
`B_r(0)` is the closed Euclidean ball (see the module docstring), and `ε` is an arbitrary real
parameter (the remark holds for every `ε`, in particular for `ε = L^{-1/β}`). -/
theorem elementary_properties_of_dyson_iterates {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {L : ℝ} [hL : Fact (0 < L)] (ε : ℝ) (Q : Fin 2 → Multiplier d)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {R : ℝ} (hR : 0 < R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M) :
    (∀ᵐ ω ∂P,
      (∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), R ^ 2 < sqNorm (freq L k) →
        signedMode (fun k η ω ↦ fourierHat (fIni ω η) k) η ι k ω = 0) ∧
      ∀ (n : ℕ) (η : Fin 2) (ι : ℤˣ) (t : ℝ), 0 ≤ t → ∀ k : Fin d → ℤ,
        ((4 * n + 1) * R) ^ 2 < sqNorm (freq L k) →
          fourierHat (signedDysonCoeff ε Q (fIni ω) n η ι t) k = 0) ∧
    ∀ (ω : Ω) (n : ℕ), 1 ≤ n → ∀ η : Fin 2, dysonCoeff ε Q (fIni ω) n η 0 = 0 := by
  refine ⟨?_, fun ω n hn η ↦ dysonCoeff_zero_time ε Q (fIni ω) hn η⟩
  filter_upwards [hdata.ae_signedMode_eq_zero hL.out hR.le hM] with ω hω
  have hzero : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode (fIni ω) η ι k = 0 := fun η ι k hk ↦ hω η ι k hk
  refine ⟨fun η ι k hk ↦ hω η ι k fun hb ↦ ?_, fun n η ι t ht k hk ↦
    fourierHat_signedDysonCoeff_eq_zero_of_lt ε Q (fIni ω) hR.le hzero n η ι ht hk⟩
  exact absurd hk (not_lt.mpr ((mem_ballFinset hL.out hR.le).mp hb))

end WaveTurbulence
