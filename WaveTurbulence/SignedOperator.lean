/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.WienerAlgebra
public import WaveTurbulence.Summation
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Signs, colours, the resonance factor, and the signed operator `C^{η,ι}`

The basic objects of Sections 1.2.1 and 2:
* The resonance factor of eq. (1.5):
  `Ω(k,k₁,…,k₅) = |k|² - |k₁|² + |k₂|² + |k₃|² - |k₄|² - |k₅|²`.
* The signed conjugation and the signed vertex coefficients of Section 1.2.1: `z^+ = z`,
  `z^- = \bar z`; and `Q_+^η = Q^η`, `Q_-^η(p₁,…,p₅) = \overline{Q^η(-p₁,…,-p₅)}`.
* The operator of Definition 2.1 (the paper's `C_η^ι`):
  `\widehat{C^ι(t,f₁,…,f₅)}(k) = -(iιε/L^{2d}) ∑_{k₁+⋯+k₅=k} e^{iιtΩ} Q^η_ι(k₁,…,k₅) ∏ f̂_i(k_i)`.
* The conjugation relation (2.3): `C^-(t,f₁,…,f₅) = \overline{C^+(t,\bar f₁,…,\bar f₅)}`.

Conventions: signs `ι ∈ {±}` are `ℤˣ`; colours `η ∈ {0,1}` are `Fin 2`; `Q^η` is a bounded
continuous function (the paper's `Q^η ∈ L¹ ∩ W^{1,∞}` has such a representative); the `f_i` and
`C^{η,ι}(t, f)` lie in the Wiener algebra; frequencies are labelled by `ℤ^d` via `freq`; the colour
`η` of the operator is written explicitly.

`C^{η,ι}(t,f)` is *defined* as the unique element of `A(𝕋_L^d)` whose Fourier transform is the
right-hand side of the formula of Definition 2.1; `existsUnique_fourierHat_eq_signedOperatorCoeff`
proves that this is well defined and `fourierHat_signedOperator`/`eq_signedOperator_iff` give its
characterisation.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate BoundedContinuousFunction

namespace WaveTurbulence

open Torus

/-- A quintic vertex coefficient `Q^η : (ℝ^d)^5 → ℂ`, taken as a bounded continuous function. -/
abbrev Multiplier (d : ℕ) := (Fin 5 → Fin d → ℝ) →ᵇ ℂ

variable {d : ℕ}

/-- The squared Euclidean norm `|k|² = ∑_j k_j²` on `ℝ^d`. -/
def sqNorm (k : Fin d → ℝ) : ℝ := ∑ j, k j ^ 2

@[simp]
theorem sqNorm_neg (k : Fin d → ℝ) : sqNorm (-k) = sqNorm k := by
  simp [sqNorm]

/-- The resonance factor `Ω(k,k₁,…,k₅) = |k|² - |k₁|² + |k₂|² + |k₃|² - |k₄|² - |k₅|²`, with the
five input frequencies `k₁,…,k₅` given as `p 0, …, p 4`. -/
def resonanceFactor (k : Fin d → ℝ) (p : Fin 5 → Fin d → ℝ) : ℝ :=
  sqNorm k - sqNorm (p 0) + sqNorm (p 1) + sqNorm (p 2) - sqNorm (p 3) - sqNorm (p 4)

@[simp]
theorem resonanceFactor_neg (k : Fin d → ℝ) (p : Fin 5 → Fin d → ℝ) :
    resonanceFactor (-k) (-p) = resonanceFactor k p := by
  simp [resonanceFactor]

/-- `resonanceFactor_neg` with the negated tuple written pointwise. -/
@[simp]
theorem resonanceFactor_neg' (k : Fin d → ℝ) (p : Fin 5 → Fin d → ℝ) :
    resonanceFactor (-k) (fun i ↦ -p i) = resonanceFactor k p :=
  resonanceFactor_neg k p

/-- Signed conjugation `z^ι`: `z^+ = z` and `z^- = \bar z`. -/
def signConj (ι : ℤˣ) (z : ℂ) : ℂ := if ι = 1 then z else conj z

/-- The signed vertex coefficient: `Q_+ = Q` and `Q_-(p₁,…,p₅) = \overline{Q(-p₁,…,-p₅)}`. -/
def signedMultiplier (Q : Multiplier d) (ι : ℤˣ) (p : Fin 5 → Fin d → ℝ) : ℂ :=
  if ι = 1 then Q p else conj (Q (-p))

theorem norm_signedMultiplier_le (Q : Multiplier d) (ι : ℤˣ) (p : Fin 5 → Fin d → ℝ) :
    ‖signedMultiplier Q ι p‖ ≤ ‖Q‖ := by
  unfold signedMultiplier
  split_ifs
  · exact Q.norm_coe_le_norm p
  · rw [Complex.norm_conj]
    exact Q.norm_coe_le_norm (-p)

/-- `\overline{Q_ι(-p)} = Q_{-ι}(p)`. -/
theorem conj_signedMultiplier_neg (Q : Multiplier d) (ι : ℤˣ) (p : Fin 5 → Fin d → ℝ) :
    conj (signedMultiplier Q ι (-p)) = signedMultiplier Q (-ι) p := by
  rcases Int.units_eq_one_or ι with rfl | rfl
  · simp [signedMultiplier]
  · simp [signedMultiplier]

/-- `conj_signedMultiplier_neg` with the negated tuple written pointwise. -/
theorem conj_signedMultiplier_neg' (Q : Multiplier d) (ι : ℤˣ) (p : Fin 5 → Fin d → ℝ) :
    conj (signedMultiplier Q ι (fun i ↦ -p i)) = signedMultiplier Q (-ι) p :=
  conj_signedMultiplier_neg Q ι p

/-- `|e^{i θ}| = 1` for the phases `e^{iιtΩ}` appearing in Definition 2.1. -/
theorem norm_exp_phase (ι : ℤˣ) (t r : ℝ) :
    ‖Complex.exp (Complex.I * ((ι : ℤ) : ℂ) * t * r)‖ = 1 := by
  have : Complex.I * ((ι : ℤ) : ℂ) * t * r = (((ι : ℤ) * t * r : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem conj_exp_phase (ι : ℤˣ) (t r : ℝ) :
    conj (Complex.exp (Complex.I * ((ι : ℤ) : ℂ) * t * r)) =
      Complex.exp (Complex.I * (((-ι : ℤˣ) : ℤ) : ℂ) * t * r) := by
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, map_intCast, Complex.conj_ofReal, Units.val_neg,
    Int.cast_neg]
  ring

section Operator

variable {L : ℝ} [Fact (0 < L)]

/-- The summand in Definition 2.1: `e^{iιtΩ(k,k₁,…,k₅)} Q^η_ι(k₁,…,k₅) ∏_i f̂_i(k_i)` with
`k = freq L n` and `k_i = freq L (p i)`. -/
def signedOperatorSummand (Q : Fin 2 → Multiplier d) (η : Fin 2) (ι : ℤˣ) (t : ℝ)
    (f : Fin 5 → WienerAlgebra d L) (n : Fin d → ℤ) (p : Fin 5 → Fin d → ℤ) : ℂ :=
  Complex.exp (Complex.I * ((ι : ℤ) : ℂ) * t *
      resonanceFactor (freq L n) (fun i ↦ freq L (p i))) *
    signedMultiplier (Q η) ι (fun i ↦ freq L (p i)) * ∏ i, fourierHat (f i) (p i)

/-- The right-hand side in Definition 2.1: the prescribed Fourier transform of
`C^{η,ι}(t, f₁,…,f₅)` at `k = freq L n`, namely
`-(iιε/L^{2d}) ∑_{k₁+⋯+k₅=k} e^{iιtΩ} Q^η_ι(k₁,…,k₅) ∏ f̂_i(k_i)`. -/
def signedOperatorCoeff (ε : ℝ) (Q : Fin 2 → Multiplier d) (η : Fin 2) (ι : ℤˣ) (t : ℝ)
    (f : Fin 5 → WienerAlgebra d L) (n : Fin d → ℤ) : ℂ :=
  -(Complex.I * ((ι : ℤ) : ℂ) * ε) / (L : ℂ) ^ (2 * d) *
    ∑' p : {p : Fin 5 → Fin d → ℤ // ∑ i, p i = n}, signedOperatorSummand Q η ι t f n p

variable (Q : Fin 2 → Multiplier d) (η : Fin 2) (ι : ℤˣ) (t : ℝ) (f : Fin 5 → WienerAlgebra d L)

theorem norm_signedOperatorSummand_le (n : Fin d → ℤ) (p : Fin 5 → Fin d → ℤ) :
    ‖signedOperatorSummand Q η ι t f n p‖ ≤ ‖Q η‖ * ∏ i, ‖fourierHat (f i) (p i)‖ := by
  rw [signedOperatorSummand, norm_mul, norm_mul, norm_exp_phase, one_mul, norm_prod]
  gcongr
  exact norm_signedMultiplier_le _ _ _

/-- The summand, with the output frequency taken to be the sum of the input frequencies; on the
fibre `∑ p_i = n` it agrees with `signedOperatorSummand … n`. -/
def signedOperatorKernel (p : Fin 5 → Fin d → ℤ) : ℂ :=
  signedOperatorSummand Q η ι t f (∑ i, p i) p

theorem summable_signedOperatorKernel : Summable (signedOperatorKernel Q η ι t f) := by
  refine Summable.of_norm_bounded
    ((summable_prod_pi_of_nonneg 5 (fun i k ↦ ‖fourierHat (f i) k‖) (fun _ _ ↦ norm_nonneg _)
      (fun i ↦ (WienerAlgebra.summable_fourierHat (f i)).norm)).mul_left ‖Q η‖) fun p ↦ ?_
  exact norm_signedOperatorSummand_le Q η ι t f _ p

/-- The 5-fold Fourier convolution in Definition 2.1 converges absolutely, and the prescribed
Fourier transform of `C^{η,ι}(t, f)` is summable over `ℤ_L^d`. -/
theorem summable_signedOperatorCoeff (ε : ℝ) :
    Summable (signedOperatorCoeff ε Q η ι t f) := by
  have h := (summable_signedOperatorKernel Q η ι t f).hasSum.tsum_fiberwise
    (fun p : Fin 5 → Fin d → ℤ ↦ ∑ i, p i)
  refine (h.summable.mul_left (-(Complex.I * ((ι : ℤ) : ℂ) * ε) / (L : ℂ) ^ (2 * d))).congr
    fun n ↦ ?_
  simp only [signedOperatorCoeff]
  congr 1
  refine tsum_congr fun p ↦ ?_
  simp only [signedOperatorKernel]
  rw [show (∑ i, p.1 i) = n from p.2]

/-- **Well-definedness of `C^{η,ι}`.** For every `t` and `f₁,…,f₅ ∈ A(𝕋_L^d)` there is exactly one
`g ∈ A(𝕋_L^d)` whose Fourier transform is the right-hand side in Definition 2.1. -/
theorem existsUnique_fourierHat_eq_signedOperatorCoeff (ε : ℝ) :
    ∃! g : WienerAlgebra d L, fourierHat g = signedOperatorCoeff ε Q η ι t f :=
  WienerAlgebra.existsUnique_fourierHat_eq (summable_signedOperatorCoeff Q η ι t f ε)

/-- The signed operator `C^{η,ι}(t, f₁,…,f₅)` of Definition 2.1 (the paper's `C_η^ι`): the unique
element of `A(𝕋_L^d)` whose Fourier transform is
`-(iιε/L^{2d}) ∑_{k₁+⋯+k₅=k} e^{iιtΩ} Q^η_ι(k₁,…,k₅) ∏ f̂_i(k_i)`. -/
def signedOperator (ε : ℝ) (Q : Fin 2 → Multiplier d) (η : Fin 2) (ι : ℤˣ) (t : ℝ)
    (f : Fin 5 → WienerAlgebra d L) : WienerAlgebra d L :=
  (existsUnique_fourierHat_eq_signedOperatorCoeff Q η ι t f ε).exists.choose

/-- **Characterisation of `C^{η,ι}`** (Definition 2.1): its Fourier transform is the prescribed
one. -/
theorem fourierHat_signedOperator (ε : ℝ) :
    fourierHat (signedOperator ε Q η ι t f) = signedOperatorCoeff ε Q η ι t f :=
  (existsUnique_fourierHat_eq_signedOperatorCoeff Q η ι t f ε).exists.choose_spec

/-- **Uniqueness in the characterisation of `C^{η,ι}`**: an element of `A(𝕋_L^d)` equals
`C^{η,ι}(t,f)` iff its Fourier transform is the right-hand side in Definition 2.1. -/
theorem eq_signedOperator_iff (ε : ℝ) (g : WienerAlgebra d L) :
    g = signedOperator ε Q η ι t f ↔ fourierHat g = signedOperatorCoeff ε Q η ι t f :=
  ⟨fun h ↦ h ▸ fourierHat_signedOperator Q η ι t f ε,
    fun h ↦ (existsUnique_fourierHat_eq_signedOperatorCoeff Q η ι t f ε).unique h
      (fourierHat_signedOperator Q η ι t f ε)⟩

/-- The fibre `{p : k₁+⋯+k₅ = k}` is mapped onto the fibre over `-k` by `p ↦ -p`. -/
def fiberNegEquiv (n : Fin d → ℤ) :
    {p : Fin 5 → Fin d → ℤ // ∑ i, p i = n} ≃ {p : Fin 5 → Fin d → ℤ // ∑ i, p i = -n} :=
  (Equiv.neg _).subtypeEquiv fun p ↦ by
    simp only [Equiv.neg_apply, Pi.neg_apply, Finset.sum_neg_distrib, neg_inj]

theorem signedOperatorSummand_neg (n : Fin d → ℤ) (p : Fin 5 → Fin d → ℤ) :
    conj (signedOperatorSummand Q η ι t (fun i ↦ WienerAlgebra.conjugate (f i)) (-n) (-p)) =
      signedOperatorSummand Q η (-ι) t f n p := by
  simp only [signedOperatorSummand, map_mul, map_prod, WienerAlgebra.fourierHat_conj,
    Pi.neg_apply, neg_neg, Complex.conj_conj, freq_neg, resonanceFactor_neg',
    conj_signedMultiplier_neg', conj_exp_phase]

/-- The coefficient form of the conjugation relation (2.3), for both signs. -/
theorem signedOperatorCoeff_neg (ε : ℝ) (n : Fin d → ℤ) :
    signedOperatorCoeff ε Q η (-ι) t f n =
      conj (signedOperatorCoeff ε Q η ι t (fun i ↦ WienerAlgebra.conjugate (f i)) (-n)) := by
  rw [signedOperatorCoeff, signedOperatorCoeff, map_mul, Complex.conj_tsum,
    ← (fiberNegEquiv n).tsum_eq]
  congr 1
  · simp only [map_div₀, map_neg, map_mul, Complex.conj_I, map_intCast,
      Complex.conj_ofReal, map_pow, Units.val_neg, Int.cast_neg]
    ring
  · refine tsum_congr fun p ↦ ?_
    exact (signedOperatorSummand_neg Q η ι t f n p).symm

/-- **Conjugation relation** (eq. (2.3), for both signs):
`C^{η,-ι}(t, f₁,…,f₅) = \overline{C^{η,ι}(t, \bar f₁,…,\bar f₅)}`. The paper's (2.3) is the case
`ι = +`. -/
theorem signedOperator_neg (ε : ℝ) :
    signedOperator ε Q η (-ι) t f =
      WienerAlgebra.conjugate
        (signedOperator ε Q η ι t (fun i ↦ WienerAlgebra.conjugate (f i))) := by
  refine WienerAlgebra.ext_fourierHat (funext fun n ↦ ?_)
  rw [WienerAlgebra.fourierHat_conj, fourierHat_signedOperator, fourierHat_signedOperator,
    signedOperatorCoeff_neg]

end Operator

end WaveTurbulence
