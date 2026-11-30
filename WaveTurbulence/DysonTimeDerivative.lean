/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.DysonGaussianPoly

/-!
# The time derivative of a Dyson coefficient

The time derivative of a Dyson coefficient, from the Dyson recursion (2.1) of the paper, and the
support of the Dyson coefficients in a frequency box (compare Remark 2.8). These are inputs of
the moment bounds for the time derivatives of the Dyson iterates (`DysonDerivative.lean`).

* `hasDerivAt_fourierHat_dysonCoeff_succ`: `∂_s \widehat{F_{n+1}^η}(s,k)` is the Fourier
  coefficient of the integrand of the Dyson recursion;
* `fourierHat_dysonIntegrand`: that coefficient is
  `∑_{n₁+⋯+n₅=n} -(iε/L^{2d}) ∑_{k₁+⋯+k₅=k} e^{isΩ} Q^η ∏_a \widehat{F_{n_a}^{η_a,ι_a}}(s,k_a)`;
* `fourierHat_signedDysonCoeff_eq_zero`: if the modes outside `B_R` vanish, then
  `\widehat{F_r^{η,ι}}(s,·)` is supported in the box `|k_i| ≤ (4r+1)⌈RL⌉`;
* `norm_fourierHat_dysonIntegrand_le`: the pointwise bound by a finite sum over
  `k₁+⋯+k₅ = k` with `k_a` in the boxes.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open MeasureTheory Finset Torus LabelledTree WienerAlgebra

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]

variable (ε : ℝ) (Q : Fin 2 → Multiplier d) (fIni : Fin 2 → WienerAlgebra d L)

/-- **The derivative of a Dyson coefficient** (the recursion (2.1) and the fundamental theorem of
calculus). -/
theorem hasDerivAt_fourierHat_dysonCoeff_succ (n : ℕ) (η : Fin 2) (s : ℝ) (k : Fin d → ℤ) :
    HasDerivAt (fun s ↦ fourierHat (dysonCoeff ε Q fIni (n + 1) η s) k)
      (fourierHat (dysonIntegrand ε Q fIni n η s) k) s := by
  have h1 : HasDerivAt (fun s ↦ dysonPhys ε Q fIni (n + 1) η s)
      (dysonIntegrand ε Q fIni n η s) s := by
    have := ((continuous_dysonIntegrand ε Q fIni n η).integral_hasStrictDerivAt 0 s).hasDerivAt
    convert this using 1
    funext u
    exact dysonPhys_succ ε Q fIni n η u
  have h2 := ((fourierHatCLM (L := L) k).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s h1
  rw [dysonCoeff_eq_dysonPhys]
  exact h2

/-- The Fourier coefficient of the integrand of the Dyson recursion. -/
theorem fourierHat_dysonIntegrand (n : ℕ) (η : Fin 2) (s : ℝ) (k : Fin d → ℤ) :
    fourierHat (dysonIntegrand ε Q fIni n η s) k =
      ∑ m ∈ Nat.antidiagonalTuple 5 n, signedOperatorCoeff ε Q η 1 s
        (fun i ↦ signedDysonCoeff ε Q fIni (m i) (childColour η i) (childSign 1 i) s) k := by
  unfold dysonIntegrand
  rw [fourierHat_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [fourierHat_signedOperator]
  simp [signedDysonCoeff, dysonCoeff_eq_dysonPhys]

/-- The box `|k_i| ≤ (4r+1) c`. -/
def boxF (c : ℤ) (r : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ ↦ Icc (-((4 * r + 1 : ℕ) * c)) ((4 * r + 1 : ℕ) * c)

omit hL in
theorem abs_le_of_mem_ballFinset {R : ℝ} {k : Fin d → ℤ} (hk : k ∈ ballFinset L R d)
    (i : Fin d) : |k i| ≤ ⌈R * L⌉ := by
  have := Fintype.mem_piFinset.mp (mem_filter.mp hk).1 i
  rw [mem_Icc] at this
  exact abs_le.mpr this

/-- **Support of the Dyson coefficients**: if the modes outside `B_R` vanish, then
`\widehat{F_r^{η,ι}}(s,k) = 0` outside the box `|k_i| ≤ (4r+1)⌈RL⌉`. -/
theorem fourierHat_signedDysonCoeff_eq_zero {R : ℝ}
    (hzero : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode fIni η ι k = 0)
    (r : ℕ) (η : Fin 2) (ι : ℤˣ) {s : ℝ} (hs : 0 ≤ s) {p : Fin d → ℤ}
    (hp : p ∉ boxF ⌈R * L⌉ r) : fourierHat (signedDysonCoeff ε Q fIni r η ι s) p = 0 := by
  rw [fourierHat_signedDysonCoeff_eq_sum ε Q fIni hzero r η ι hs p]
  refine sum_eq_zero fun T _ ↦ ?_
  have hempty : decoFinset L R T.1 p = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro κ hκ
    obtain ⟨hball, hwave⟩ := mem_decoFinset.mp hκ
    apply hp
    rw [← hwave]
    have hw : waveNumber T.1 [] κ = ∑ l, κ l := by
      unfold waveNumber
      congr 1
      ext l
      simp
    have hcard : (univ : Finset ↥T.1.leafSet).card = 4 * r + 1 := by
      rw [card_univ, Fintype.card_coe, card_leafSet, IsTree.numLeaves_eq T.2]
    simp only [boxF, Fintype.mem_piFinset, mem_Icc]
    intro i
    rw [hw, Finset.sum_apply]
    have hb : |∑ l, κ l i| ≤ ((4 * r + 1 : ℕ) : ℤ) * ⌈R * L⌉ := by
      calc |∑ l, κ l i| ≤ ∑ l, |κ l i| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l : ↥T.1.leafSet, ⌈R * L⌉ :=
            sum_le_sum fun l _ ↦ abs_le_of_mem_ballFinset (hball l) i
        _ = ((4 * r + 1 : ℕ) : ℤ) * ⌈R * L⌉ := by
            rw [sum_const, hcard, nsmul_eq_mul]
    exact abs_le.mp hb
  rw [hempty, sum_empty, mul_zero]

/-- The momenta `k₁+⋯+k₅ = k` with `k_a` in the boxes of the orders `m_a`. -/
def Pset (c : ℤ) (m : Fin 5 → ℕ) (k : Fin d → ℤ) : Finset (Fin 5 → Fin d → ℤ) :=
  (Fintype.piFinset fun i ↦ boxF c (m i)).filter fun p ↦ ∑ i, p i = k

/-- **The pointwise bound** on `∂_s \widehat{F_{n+1}^η}(s,k)`. -/
theorem norm_fourierHat_dysonIntegrand_le {R : ℝ}
    (hzero : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode fIni η ι k = 0)
    (n : ℕ) (η : Fin 2) {s : ℝ} (hs : 0 ≤ s) (k : Fin d → ℤ) :
    ‖fourierHat (dysonIntegrand ε Q fIni n η s) k‖ ≤
      ∑ m ∈ Nat.antidiagonalTuple 5 n, |ε| / L ^ (2 * d) * ‖Q η‖ *
        ∑ p ∈ Pset ⌈R * L⌉ m k, ∏ i,
          ‖fourierHat (signedDysonCoeff ε Q fIni (m i) (childColour η i) (childSign 1 i) s)
            (p i)‖ := by
  have hL0 : 0 < L := hL.out
  rw [fourierHat_dysonIntegrand]
  refine (norm_sum_le _ _).trans (sum_le_sum fun m _ ↦ ?_)
  set f : Fin 5 → WienerAlgebra d L :=
    fun i ↦ signedDysonCoeff ε Q fIni (m i) (childColour η i) (childSign 1 i) s with hf
  set S : Finset {p : Fin 5 → Fin d → ℤ // ∑ i, p i = k} :=
    (Pset ⌈R * L⌉ m k).subtype fun p ↦ ∑ i, p i = k with hS
  have hvanish : ∀ b ∉ S, signedOperatorSummand Q η 1 s f k b = 0 := by
    intro b hb
    have hb' : b.1 ∉ Fintype.piFinset fun i ↦ boxF ⌈R * L⌉ (m i) := by
      intro h
      exact hb (mem_subtype.mpr (mem_filter.mpr ⟨h, b.2⟩))
    rw [Fintype.mem_piFinset] at hb'
    push Not at hb'
    obtain ⟨i, hi⟩ := hb'
    unfold signedOperatorSummand
    rw [prod_eq_zero (mem_univ i) (fourierHat_signedDysonCoeff_eq_zero ε Q fIni hzero _ _ _ hs hi),
      mul_zero]
  unfold signedOperatorCoeff
  rw [tsum_eq_sum hvanish, norm_mul]
  have hc : ‖-(Complex.I * (((1 : ℤˣ) : ℤ) : ℂ) * ε) / (L : ℂ) ^ (2 * d)‖ = |ε| / L ^ (2 * d) := by
    rw [norm_div, norm_pow]
    simp [abs_of_pos hL0]
  rw [hc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ‖∑ b ∈ S, signedOperatorSummand Q η 1 s f k b‖
      ≤ ∑ b ∈ S, ‖signedOperatorSummand Q η 1 s f k b‖ := norm_sum_le _ _
    _ ≤ ∑ b ∈ S, ‖Q η‖ * ∏ i, ‖fourierHat (f i) (b.1 i)‖ :=
        sum_le_sum fun b _ ↦ norm_signedOperatorSummand_le Q η 1 s f k b
    _ = ‖Q η‖ * ∑ p ∈ Pset ⌈R * L⌉ m k, ∏ i, ‖fourierHat (f i) (p i)‖ := by
        have hmem : ∀ p ∈ Pset ⌈R * L⌉ m k, ∑ i, p i = k := fun p hp ↦ by
          unfold Pset at hp
          exact (mem_filter.mp hp).2
        rw [← mul_sum, hS, sum_subtype_of_mem (s := Pset ⌈R * L⌉ m k)
          (p := fun p ↦ ∑ i, p i = k) (f := fun p ↦ ∏ i, ‖fourierHat (f i) (p i)‖) hmem]
    _ = _ := by rw [hf]

/-- **The finite-sum form** of `∂_s \widehat{F_{n+1}^η}(s,k)` when the modes outside `B_R`
vanish. -/
theorem fourierHat_dysonIntegrand_eq_finite {R : ℝ}
    (hzero : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode fIni η ι k = 0)
    (n : ℕ) (η : Fin 2) {s : ℝ} (hs : 0 ≤ s) (k : Fin d → ℤ) :
    fourierHat (dysonIntegrand ε Q fIni n η s) k =
      ∑ m ∈ Nat.antidiagonalTuple 5 n,
        -(Complex.I * (((1 : ℤˣ) : ℤ) : ℂ) * ε) / (L : ℂ) ^ (2 * d) *
          ∑ p ∈ Pset ⌈R * L⌉ m k, signedOperatorSummand Q η 1 s
            (fun i ↦ signedDysonCoeff ε Q fIni (m i) (childColour η i) (childSign 1 i) s) k p := by
  rw [fourierHat_dysonIntegrand]
  refine sum_congr rfl fun m _ ↦ ?_
  set f : Fin 5 → WienerAlgebra d L :=
    fun i ↦ signedDysonCoeff ε Q fIni (m i) (childColour η i) (childSign 1 i) s with hf
  set S : Finset {p : Fin 5 → Fin d → ℤ // ∑ i, p i = k} :=
    (Pset ⌈R * L⌉ m k).subtype fun p ↦ ∑ i, p i = k with hS
  have hvanish : ∀ b ∉ S, signedOperatorSummand Q η 1 s f k b = 0 := by
    intro b hb
    have hb' : b.1 ∉ Fintype.piFinset fun i ↦ boxF ⌈R * L⌉ (m i) := by
      intro h
      exact hb (mem_subtype.mpr (mem_filter.mpr ⟨h, b.2⟩))
    rw [Fintype.mem_piFinset] at hb'
    push Not at hb'
    obtain ⟨i, hi⟩ := hb'
    unfold signedOperatorSummand
    rw [prod_eq_zero (mem_univ i) (fourierHat_signedDysonCoeff_eq_zero ε Q fIni hzero _ _ _ hs hi),
      mul_zero]
  unfold signedOperatorCoeff
  rw [tsum_eq_sum hvanish]
  congr 1
  have hmem : ∀ p ∈ Pset ⌈R * L⌉ m k, ∑ i, p i = k := fun p hp ↦ by
    unfold Pset at hp
    exact (mem_filter.mp hp).2
  rw [hS, sum_subtype_of_mem (s := Pset ⌈R * L⌉ m k) (p := fun p ↦ ∑ i, p i = k)
    (f := fun p ↦ signedOperatorSummand Q η 1 s f k p) hmem]

end WaveTurbulence
