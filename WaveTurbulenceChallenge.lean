/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import Mathlib

/-!
# Discrete wave turbulence for a coupled system of quintic Schrödinger equations

This file states the main theorem (Theorem 1.1) of Shayan Zahedi's paper *Discrete wave turbulence
for a coupled system of quintic Schrödinger equations*, together with every definition that the
statement uses. It imports only Mathlib. The definitions are those of the library `WaveTurbulence`,
reproduced under the same names in the namespace `WaveTurbulence.Challenge`.

## The statement

`main_theorem`: let `d ≥ 1` and `β > 0`. There is a rate `ν`, with `ν A > 0` for every `A > 2d`,
such that the following holds for every `s > d/2`, all multipliers `Q⁰, Q¹` on `(ℝ^d)^5` that are
bounded, continuous, integrable and Lipschitz, and all covariances `M^{η,η'}` in
`W^{1,∞} ∩ W^{1,1}(ℝ^d)` with real diagonal entries and support in a ball of radius `R`. There are
`δ > 0`, a constant `Λ` and `ρ = (ρ⁰, ρ¹, ρ^×)` such that
* (ii) `ρ` is the unique solution of the macroscopic system (MS) in
  `C([0,δ], (W^{1,∞} ∩ W^{1,1})(ℝ^d; ℝ² × ℂ))`;
* for every `A > 2d` there is `L₀ ≥ 1` such that for every `L ≥ L₀`, with `ε = L^{-1/β}`, and all
  Gaussian initial data with covariance `M`:
  * (i) there is a measurable event `E` with `P(E) ≥ 1 - L^{-A}` on which (qNLS) has a unique
    solution `(f⁰, f¹) ∈ C([0, δ L^{1/β}], H^s(𝕋_L^d))²`;
  * (iii) for all `t ∈ [0,δ]` and `k ∈ ℤ_L^d` the expectations `𝔼(1_E |f̂^η(L^{1/β} t, k)|²)` and
    `𝔼(1_E f̂⁰(L^{1/β} t, k) \overline{f̂¹(L^{1/β} t, k)})` exist, and their distances to
    `ρ^η(t,k)` and to `ρ^×(t,k)`, multiplied by `(1 + |k|²)^s`, are at most `Λ L^{-ν A}`.

## Conventions

* `Torus d ℓ` is `(ℝ/2πℓℤ)^d`, realised as `Fin d → AddCircle (2πℓ)`; a frequency is labelled by
  `n ∈ ℤ^d` through `k = freq ℓ n = n/ℓ`. The paper's box `𝕋_L^d = (ℝ/Lℤ)^d` is
  `Torus d (L / (2 * π))`, and its frequency lattice `ℤ_L^d = (2π/L)ℤ^d` consists of the
  `freq (L / (2 * π)) n`.
* `fourierHatL L f n` is the paper's Fourier transform `f̂(k) = L^{-d/2} ∫_{𝕋_L^d} f(x) e^{ik·x} dx`
  at `k = freq (L / (2 * π)) n`, where `dx` is the Lebesgue measure. `fourierHat f n` is the
  transform `ℓ^{-d/2} ∫ f(x) e^{ik·x} dx` on `Torus d ℓ` for the measure `dx` of total mass `ℓ^d`;
  it is used inside the definitions of the function spaces and of the quintic operator.
* `WienerAlgebra d ℓ` is the space of continuous functions on `Torus d ℓ` with summable Fourier
  coefficients. `Sobolev d ℓ s hs` is `H^s(Torus d ℓ)` for `s > d/2`, with the norm
  `‖u‖² = ∑_n (1 + |freq ℓ n|²)^s |fourierHat u n|²`.
* Signs `ι ∈ {±}` are elements of `ℤˣ`; colours `η ∈ {0, 1}` are elements of `Fin 2`.
* `W^{1,∞} ∩ W^{1,1}(ℝ^d; ℂ)` is defined through weak derivatives (`MemW1InfW11`). An element
  `(u⁰, u¹, u^×)` of `EffTriple d` has real components `u⁰, u¹` and a complex component `u^×`.

## Comparator targets

The theorems proved by `sorry` are the comparator targets, all proved in the solution file:
* the main theorem `main_theorem`, at the end of the file;
* thirteen supporting lemmas used inside definitions: the linearity and conjugation identities of
  Fourier coefficients and of the Fourier transform, the existence and uniqueness results from
  which `signedOperator` and `Sobolev.ofCoeff` are chosen, two summability estimates, the weighted
  `ℓ²` criterion, and the injectivity of the map inducing the `H^s` norm;
* two theorems showing that the integral and the sums in the definitions are not Lean's default
  values: `H^s` is complete, and the convolution sums converge.

Every other theorem is proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

open scoped ComplexConjugate ENNReal Real BoundedContinuousFunction
open MeasureTheory

namespace WaveTurbulence.Challenge

/-! ## The torus and the Fourier transform -/

/-- The torus `(ℝ/2πLℤ)^d`, that is `[0, 2πL]^d` with periodic boundary conditions in every
variable, realised as `Fin d → AddCircle (2πL)`. -/
abbrev Torus (d : ℕ) (L : ℝ) := Fin d → AddCircle (2 * π * L)

namespace Torus

/-- `2πL > 0` when `L > 0`, so that `AddCircle (2πL)` is a circle of positive length. -/
instance fact_two_pi_mul_pos {L : ℝ} [hL : Fact (0 < L)] : Fact (0 < 2 * π * L) :=
  ⟨mul_pos (mul_pos two_pos Real.pi_pos) hL.out⟩

/-- The product of the normalised Haar measures on `Torus d L`; a probability measure. -/
abbrev haarTorus (d : ℕ) (L : ℝ) [Fact (0 < L)] : Measure (Torus d L) :=
  Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle

/-- Exponential monomials on `Torus d L`, indexed by `n ∈ ℤ^d`:
`mFourier n x = ∏ j, exp (i n_j x_j / L) = e^{ik·x}` with `k = n / L`. -/
def mFourier {d : ℕ} {L : ℝ} (n : Fin d → ℤ) : C(Torus d L, ℂ) where
  toFun x := ∏ i, fourier (n i) (x i)
  continuous_toFun :=
    continuous_finsetProd _ fun i _ ↦ (fourier (n i)).continuous.comp (continuous_apply i)

/-- The `n`-th (normalised) Fourier coefficient of a function `Torus d L → E`: the integral of
`mFourier (-n) t • f t` against the normalised Haar measure. -/
def mFourierCoeff {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (f : Torus d L → E) (n : Fin d → ℤ) : E :=
  ∫ t, mFourier (-n) t • f t ∂haarTorus d L

/-- Fourier coefficients are additive: `c_n(f + g) = c_n(f) + c_n(g)`. -/
theorem mFourierCoeff_add {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] (f g : C(Torus d L, ℂ)) :
    mFourierCoeff (⇑(f + g)) = mFourierCoeff f + mFourierCoeff g := by
  sorry

/-- Fourier coefficients are complex-homogeneous: `c_n(c • f) = c • c_n(f)`. -/
theorem mFourierCoeff_smul {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] (c : ℂ) (f : C(Torus d L, ℂ)) :
    mFourierCoeff (⇑(c • f)) = c • mFourierCoeff f := by
  sorry

/-- Fourier coefficients of the complex conjugate: `c_n(\bar f) = \overline{c_{-n}(f)}`. -/
theorem mFourierCoeff_star {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] (f : C(Torus d L, ℂ))
    (n : Fin d → ℤ) : mFourierCoeff (⇑(star f)) n = conj (mFourierCoeff f (-n)) := by
  sorry

/-- The frequency `k = n / L ∈ L⁻¹ℤ^d ⊂ ℝ^d` labelled by `n ∈ ℤ^d`. -/
def freq {d : ℕ} (L : ℝ) (n : Fin d → ℤ) : Fin d → ℝ := fun j ↦ (n j : ℝ) / L

/-- The frequency of `-n` is `-freq L n`. -/
theorem freq_neg {d : ℕ} {L : ℝ} (n : Fin d → ℤ) : freq L (-n) = -freq L n :=
  funext fun j ↦ (congrArg (· / L) (Int.cast_neg (n j))).trans (neg_div L (n j : ℝ))

/-- The measure `dx` on `Torus d L` of total mass `L^d`: `L^d` times the normalised Haar measure,
that is, the Lebesgue measure divided by `(2π)^d`. -/
def torusMeasure (d : ℕ) (L : ℝ) [Fact (0 < L)] : Measure (Torus d L) :=
  ENNReal.ofReal (L ^ d) • haarTorus d L

/-- The Fourier transform `f̂(k) = L^{-d/2} ∫ f(x) e^{ik·x} dx` of a continuous function `f` on
`Torus d L`, at the frequency `k = freq L n`, where `dx` is `torusMeasure d L` and `e^{ik·x}` is
`mFourier n x`. -/
def fourierHat {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {F : Type*} [FunLike F (Torus d L) ℂ]
    [ContinuousMapClass F (Torus d L) ℂ] (f : F) (n : Fin d → ℤ) : ℂ :=
  ((L : ℂ) ^ ((d : ℂ) / 2))⁻¹ * ∫ x, f x * mFourier n x ∂torusMeasure d L

end Torus

open WaveTurbulence.Challenge.Torus

/-! ## The paper's box `𝕋_L^d = (ℝ/Lℤ)^d` and its Fourier transform -/

/-- `L / (2π) > 0` when `L > 0`: the paper's box `(ℝ/Lℤ)^d` is `Torus d (L / (2 * π))`. -/
instance fact_div_two_pi_pos {L : ℝ} [h : Fact (0 < L)] : Fact (0 < L / (2 * π)) :=
  ⟨div_pos h.out (mul_pos two_pos Real.pi_pos)⟩

/-- The paper's Fourier transform on `𝕋_L^d = (ℝ/Lℤ)^d`:
`f̂(k) = L^{-d/2} ∫_{𝕋_L^d} f(x) e^{ik·x} dx`, with `dx` the Lebesgue measure (`volume`),
`k = freq (L / (2 * π)) n = (2π/L) n` and `e^{ik·x} = mFourier n x`. -/
def fourierHatL {d : ℕ} (L : ℝ) [Fact (0 < L)] {F : Type*} [FunLike F (Torus d (L / (2 * π))) ℂ]
    [ContinuousMapClass F (Torus d (L / (2 * π))) ℂ] (f : F) (n : Fin d → ℤ) : ℂ :=
  ((L : ℂ) ^ ((d : ℂ) / 2))⁻¹ * ∫ x, f x * mFourier n x

/-! ## The Wiener algebra -/

/-- The Wiener algebra of `Torus d L`: continuous functions on `Torus d L` whose Fourier
coefficients are (absolutely) summable. -/
structure WienerAlgebra (d : ℕ) (L : ℝ) [Fact (0 < L)] where
  /-- The underlying continuous function on `Torus d L`. -/
  toContinuousMap : C(Torus d L, ℂ)
  /-- Its Fourier coefficients are summable. -/
  summable_mFourierCoeff : Summable (mFourierCoeff toContinuousMap)

namespace WienerAlgebra

/-- An element of the Wiener algebra is determined by its underlying continuous function. -/
theorem toContinuousMap_injective {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] :
    Function.Injective (toContinuousMap : WienerAlgebra d L → C(Torus d L, ℂ)) := by
  intro f g h
  obtain ⟨f, hf⟩ := f
  obtain ⟨g, hg⟩ := g
  obtain rfl : f = g := h
  rfl

/-- Elements of the Wiener algebra are functions on `Torus d L`, through `toContinuousMap`. -/
instance {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] : FunLike (WienerAlgebra d L) (Torus d L) ℂ where
  coe f := f.toContinuousMap
  coe_injective _ _ h := toContinuousMap_injective (DFunLike.coe_injective h)

/-- Elements of the Wiener algebra are continuous functions. -/
instance {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] :
    ContinuousMapClass (WienerAlgebra d L) (Torus d L) ℂ where
  map_continuous f := f.toContinuousMap.continuous

/-- The zero function. -/
instance {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] : Zero (WienerAlgebra d L) where
  zero := ⟨0, by
    rw [← zero_smul ℂ (0 : C(Torus d L, ℂ)), mFourierCoeff_smul, zero_smul]; exact summable_zero⟩

/-- Pointwise addition; the Fourier coefficients of the sum are summable by `mFourierCoeff_add`. -/
instance {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] : Add (WienerAlgebra d L) where
  add f g := ⟨f.toContinuousMap + g.toContinuousMap, by
    rw [mFourierCoeff_add]; exact f.summable_mFourierCoeff.add g.summable_mFourierCoeff⟩

/-- Pointwise negation. -/
instance {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] : Neg (WienerAlgebra d L) where
  neg f := ⟨-f.toContinuousMap, by
    rw [← neg_one_smul ℂ f.toContinuousMap, mFourierCoeff_smul]
    exact f.summable_mFourierCoeff.const_smul (-1 : ℂ)⟩

/-- Pointwise subtraction. -/
instance {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] : Sub (WienerAlgebra d L) where
  sub f g := ⟨f.toContinuousMap - g.toContinuousMap, by
    rw [sub_eq_add_neg, mFourierCoeff_add, ← neg_one_smul ℂ g.toContinuousMap, mFourierCoeff_smul]
    exact f.summable_mFourierCoeff.add (g.summable_mFourierCoeff.const_smul (-1 : ℂ))⟩

/-- Pointwise multiplication by a complex number. -/
instance {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] : SMul ℂ (WienerAlgebra d L) where
  smul c f := ⟨c • f.toContinuousMap, by
    rw [mFourierCoeff_smul]; exact f.summable_mFourierCoeff.const_smul c⟩

/-- Pointwise multiplication by a natural number. -/
instance {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] : SMul ℕ (WienerAlgebra d L) where
  smul k f := ⟨k • f.toContinuousMap, by
    rw [← Nat.cast_smul_eq_nsmul ℂ, mFourierCoeff_smul]
    exact f.summable_mFourierCoeff.const_smul (k : ℂ)⟩

/-- Pointwise multiplication by an integer. -/
instance {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] : SMul ℤ (WienerAlgebra d L) where
  smul k f := ⟨k • f.toContinuousMap, by
    rw [← Int.cast_smul_eq_zsmul ℂ, mFourierCoeff_smul]
    exact f.summable_mFourierCoeff.const_smul (k : ℂ)⟩

/-- The Wiener algebra is an additive commutative group under the pointwise operations. -/
instance {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] : AddCommGroup (WienerAlgebra d L) :=
  toContinuousMap_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `toContinuousMap` as an additive homomorphism. -/
def toContinuousMapAddHom {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] :
    WienerAlgebra d L →+ C(Torus d L, ℂ) where
  toFun := toContinuousMap
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The Wiener algebra is a complex vector space under the pointwise operations. -/
instance {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] : Module ℂ (WienerAlgebra d L) :=
  toContinuousMap_injective.module ℂ toContinuousMapAddHom fun _ _ ↦ rfl

/-- Every summable family `c` on `ℤ^d` is the Fourier transform `f̂` of exactly one element `f` of
the Wiener algebra. -/
theorem existsUnique_fourierHat_eq {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {c : (Fin d → ℤ) → ℂ}
    (hc : Summable c) : ∃! f : WienerAlgebra d L, fourierHat f = c := by
  sorry

/-- Pointwise complex conjugation on the Wiener algebra. -/
def conjugate {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] (f : WienerAlgebra d L) :
    WienerAlgebra d L where
  toContinuousMap := star f.toContinuousMap
  summable_mFourierCoeff := by
    rw [funext (mFourierCoeff_star f.toContinuousMap)]
    exact ((Equiv.neg (Fin d → ℤ)).summable_iff.mpr f.summable_mFourierCoeff).map
      (starRingEnd ℂ) Complex.continuous_conj

/-- Fourier transform of a complex conjugate: `\hat{\bar f}(k) = \overline{f̂(-k)}`. -/
theorem fourierHat_conj {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] (f : WienerAlgebra d L)
    (n : Fin d → ℤ) : fourierHat (conjugate f) n = starRingEnd ℂ (fourierHat f (-n)) := by
  sorry

/-- The Fourier transform is additive on the Wiener algebra: `(u + v)^ = û + v̂`. -/
theorem fourierHat_add {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] (u v : WienerAlgebra d L) :
    fourierHat (u + v : WienerAlgebra d L) = fourierHat u + fourierHat v := by
  sorry

/-- The Fourier transform of a difference: `(u - v)^ = û - v̂`. -/
theorem fourierHat_sub {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] (u v : WienerAlgebra d L) :
    fourierHat (u - v : WienerAlgebra d L) = fourierHat u - fourierHat v := by
  sorry

/-- The Fourier transform is complex-homogeneous on the Wiener algebra: `(c • u)^ = c • û`. -/
theorem fourierHat_smul {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] (c : ℂ) (u : WienerAlgebra d L) :
    fourierHat (c • u : WienerAlgebra d L) = c • fourierHat u := by
  sorry

end WienerAlgebra

/-! ## The resonance factor and the signed operator `C^{η,ι}` -/

/-- A quintic vertex coefficient `Q^η : (ℝ^d)^5 → ℂ`, taken as a bounded continuous function. -/
abbrev Multiplier (d : ℕ) := (Fin 5 → Fin d → ℝ) →ᵇ ℂ

/-- The squared Euclidean norm `|k|² = ∑_j k_j²` on `ℝ^d`. -/
def sqNorm {d : ℕ} (k : Fin d → ℝ) : ℝ := ∑ j, k j ^ 2

/-- `|-k|² = |k|²`. -/
theorem sqNorm_neg {d : ℕ} (k : Fin d → ℝ) : sqNorm (-k) = sqNorm k :=
  Finset.sum_congr rfl fun j _ ↦ neg_sq (k j)

/-- The resonance factor `Ω(k,k₁,…,k₅) = |k|² - |k₁|² + |k₂|² + |k₃|² - |k₄|² - |k₅|²`, with the
five input frequencies `k₁,…,k₅` given as `p 0, …, p 4`. -/
def resonanceFactor {d : ℕ} (k : Fin d → ℝ) (p : Fin 5 → Fin d → ℝ) : ℝ :=
  sqNorm k - sqNorm (p 0) + sqNorm (p 1) + sqNorm (p 2) - sqNorm (p 3) - sqNorm (p 4)

/-- Signed conjugation `z^ι`: `z^+ = z` and `z^- = \bar z`. -/
def signConj (ι : ℤˣ) (z : ℂ) : ℂ := if ι = 1 then z else conj z

/-- The signed vertex coefficient: `Q_+ = Q` and `Q_-(p₁,…,p₅) = \overline{Q(-p₁,…,-p₅)}`. -/
def signedMultiplier {d : ℕ} (Q : Multiplier d) (ι : ℤˣ) (p : Fin 5 → Fin d → ℝ) : ℂ :=
  if ι = 1 then Q p else conj (Q (-p))

/-- The summand `e^{iιtΩ(k,k₁,…,k₅)} Q^η_ι(k₁,…,k₅) ∏_i f̂_i(k_i)` of the Fourier transform of the
quintic operator, with `k = freq L n` and `k_i = freq L (p i)`. -/
def signedOperatorSummand {d : ℕ} {L : ℝ} [Fact (0 < L)] (Q : Fin 2 → Multiplier d) (η : Fin 2)
    (ι : ℤˣ) (t : ℝ) (f : Fin 5 → WienerAlgebra d L) (n : Fin d → ℤ)
    (p : Fin 5 → Fin d → ℤ) : ℂ :=
  Complex.exp (Complex.I * ((ι : ℤ) : ℂ) * t *
      resonanceFactor (freq L n) (fun i ↦ freq L (p i))) *
    signedMultiplier (Q η) ι (fun i ↦ freq L (p i)) * ∏ i, fourierHat (f i) (p i)

/-- The prescribed Fourier transform of `C^{η,ι}(t, f₁,…,f₅)` at `k = freq L n`, namely
`-(iιε/L^{2d}) ∑_{k₁+⋯+k₅=k} e^{iιtΩ} Q^η_ι(k₁,…,k₅) ∏ f̂_i(k_i)`. -/
def signedOperatorCoeff {d : ℕ} {L : ℝ} [Fact (0 < L)] (ε : ℝ) (Q : Fin 2 → Multiplier d)
    (η : Fin 2) (ι : ℤˣ) (t : ℝ) (f : Fin 5 → WienerAlgebra d L) (n : Fin d → ℤ) : ℂ :=
  -(Complex.I * ((ι : ℤ) : ℂ) * ε) / (L : ℂ) ^ (2 * d) *
    ∑' p : {p : Fin 5 → Fin d → ℤ // ∑ i, p i = n}, signedOperatorSummand Q η ι t f n p

/-- **Well-definedness of `C^{η,ι}`.** For every `t` and all `f₁,…,f₅` in the Wiener algebra there
is exactly one `g` in the Wiener algebra whose Fourier transform is `signedOperatorCoeff`. -/
theorem existsUnique_fourierHat_eq_signedOperatorCoeff {d : ℕ} {L : ℝ} [Fact (0 < L)]
    (Q : Fin 2 → Multiplier d) (η : Fin 2) (ι : ℤˣ) (t : ℝ) (f : Fin 5 → WienerAlgebra d L)
    (ε : ℝ) : ∃! g : WienerAlgebra d L, fourierHat g = signedOperatorCoeff ε Q η ι t f := by
  sorry

/-- The signed quintic operator `C^{η,ι}(t, f₁,…,f₅)`: the unique element of the Wiener algebra
whose Fourier transform is `-(iιε/L^{2d}) ∑_{k₁+⋯+k₅=k} e^{iιtΩ} Q^η_ι(k₁,…,k₅) ∏ f̂_i(k_i)`. -/
def signedOperator {d : ℕ} {L : ℝ} [Fact (0 < L)] (ε : ℝ) (Q : Fin 2 → Multiplier d) (η : Fin 2)
    (ι : ℤˣ) (t : ℝ) (f : Fin 5 → WienerAlgebra d L) : WienerAlgebra d L :=
  (existsUnique_fourierHat_eq_signedOperatorCoeff Q η ι t f ε).exists.choose

/-! ## The random initial data -/

section GaussianData

open ProbabilityTheory

/-- The signed modes `μ_k^{η,+} = μ_k^η` and `μ_k^{η,-} = \overline{μ_{-k}^η}`. -/
def signedMode {Ω : Type*} {d : ℕ} (μ : (Fin d → ℤ) → Fin 2 → Ω → ℂ) (η : Fin 2) (ι : ℤˣ)
    (k : Fin d → ℤ) (ω : Ω) : ℂ :=
  if ι = 1 then μ k η ω else conj (μ (-k) η ω)

/-- The random initial data: each `(μ_k^0, μ_k^1)` is a centred complex Gaussian vector, these
vectors are independent for distinct `k`, and the signed second moments are
`𝔼(μ_k^{η,ι} μ_{k'}^{η',ι'}) = δ_{ι+ι',0} δ_{k+k',0} (M^{η,η'}(ιk))^ι`. -/
structure IsGaussianInitialData {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ} (P : Measure Ω)
    (L : ℝ) (μ : (Fin d → ℤ) → Fin 2 → Ω → ℂ) (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) :
    Prop where
  /-- Each vector `(μ_k^0, μ_k^1)` has a Gaussian law on `ℂ² = ℝ⁴`. -/
  hasGaussianLaw : ∀ k, HasGaussianLaw (fun ω η ↦ μ k η ω) P
  /-- The vectors `(μ_k^0, μ_k^1)`, `k ∈ ℤ^d`, are mutually independent. -/
  indep : iIndepFun (fun k ω η ↦ μ k η ω) P
  /-- The modes are centred: `𝔼 μ_k^η = 0`. -/
  integral_eq_zero : ∀ k η, ∫ ω, μ k η ω ∂P = 0
  /-- The signed second moments
  `𝔼(μ_k^{η,ι} μ_{k'}^{η',ι'}) = δ_{ι+ι',0} δ_{k+k',0} (M^{η,η'}(ιk))^ι`, with `M` evaluated at
  the frequency `freq L (ι • k)`. -/
  integral_signedMode_mul : ∀ (k k' : Fin d → ℤ) (η η' : Fin 2) (ι ι' : ℤˣ),
    ∫ ω, signedMode μ η ι k ω * signedMode μ η' ι' k' ω ∂P =
      if ι' = -ι ∧ k + k' = 0 then signConj ι (M η η' (freq L ((ι : ℤ) • k))) else 0

end GaussianData

/-! ## The Sobolev space `H^s`, `s > d/2` -/

/-- If `s > d/2` and `∑_k ⟨k⟩^{2s} |c(k)|² < ∞` with `⟨k⟩^{2s} = (1 + |k|²)^s`, then `c ∈ ℓ¹` and
`∑_k |c(k)| ≤ (∑_k ⟨k⟩^{-2s})^{1/2} (∑_k ⟨k⟩^{2s} |c(k)|²)^{1/2}`. -/
theorem summable_norm_and_tsum_norm_le {d : ℕ} {L : ℝ} (hL : 0 < L) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) {c : (Fin d → ℤ) → ℂ}
    (hc : Summable fun n ↦ (1 + sqNorm (freq L n)) ^ s * ‖c n‖ ^ 2) :
    (Summable fun n ↦ ‖c n‖) ∧
      ∑' n, ‖c n‖ ≤ Real.sqrt (∑' n : Fin d → ℤ, (1 + sqNorm (freq L n)) ^ (-s)) *
        Real.sqrt (∑' n, (1 + sqNorm (freq L n)) ^ s * ‖c n‖ ^ 2) := by
  sorry

/-- If `∑_k ⟨k⟩^{2s}|f̂_i(k)|² < ∞` for every `i`, then the same holds for `C^{η,ι}(t,f)`, and
`∑_k ⟨k⟩^{2s}|Ĉ(k)|² ≤ K² ∏_i ∑_k ⟨k⟩^{2s}|f̂_i(k)|²` with
`K = 5^{s+1} (∑_k ⟨k⟩^{-2s})² L^{-2d} |ε| ‖Q^η‖_∞`. -/
theorem summable_and_tsum_signedOperator_le {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {s : ℝ}
    (hs : (d : ℝ) / 2 < s) (ε : ℝ) (Q : Fin 2 → Multiplier d) (η : Fin 2) (ι : ℤˣ) (t : ℝ)
    (f : Fin 5 → WienerAlgebra d L)
    (hf : ∀ i, Summable fun n ↦ (1 + sqNorm (freq L n)) ^ s * ‖fourierHat (f i) n‖ ^ 2) :
    (Summable fun n ↦
        (1 + sqNorm (freq L n)) ^ s * ‖fourierHat (signedOperator ε Q η ι t f) n‖ ^ 2) ∧
      ∑' n, (1 + sqNorm (freq L n)) ^ s * ‖fourierHat (signedOperator ε Q η ι t f) n‖ ^ 2 ≤
        (5 ^ (s + 1) * (∑' n : Fin d → ℤ, (1 + sqNorm (freq L n)) ^ (-s)) ^ 2 / L ^ (2 * d) *
          |ε| * ‖Q η‖) ^ 2 *
          ∏ i, ∑' n, (1 + sqNorm (freq L n)) ^ s * ‖fourierHat (f i) n‖ ^ 2 := by
  sorry

/-- **The Sobolev space `H^s(Torus d L)` for `s > d/2`.** An element is a continuous function `f`
on `Torus d L` with summable Fourier transform (an element of the Wiener algebra) such that
`‖f‖²_{H^s} = ∑_k ⟨k⟩^{2s} |f̂(k)|² < ∞`, where `⟨k⟩^{2s} = (1 + |k|²)^s`, `k = freq L n = n/L`
and `f̂ = fourierHat f`.

For `s > d/2` every `H^s` class has exactly one continuous representative, and it lies in the
Wiener algebra, so the carrier is all of `H^s(Torus d L)`. The proof `hs` of `s > d/2` is a
parameter of the type. -/
structure Sobolev (d : ℕ) (L s : ℝ) [Fact (0 < L)] (hs : (d : ℝ) / 2 < s) where
  /-- The function, as an element of the Wiener algebra. -/
  toWiener : WienerAlgebra d L
  /-- `∑_k ⟨k⟩^{2s} |f̂(k)|² < ∞`. -/
  summable_weighted_sq :
    Summable fun n : Fin d → ℤ ↦ (1 + sqNorm (freq L n)) ^ s * ‖fourierHat toWiener n‖ ^ 2

namespace Sobolev

/-- An element of `H^s` is determined by its underlying element of the Wiener algebra. -/
theorem toWiener_injective {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {s : ℝ} {hs : (d : ℝ) / 2 < s} :
    Function.Injective (toWiener : Sobolev d L s hs → WienerAlgebra d L) := by
  intro u v h
  obtain ⟨u, hu⟩ := u
  obtain ⟨v, hv⟩ := v
  obtain rfl : u = v := h
  rfl

/-- Elements of `H^s` are functions on `Torus d L`, through `toWiener`. -/
instance {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {s : ℝ} {hs : (d : ℝ) / 2 < s} :
    FunLike (Sobolev d L s hs) (Torus d L) ℂ where
  coe u := u.toWiener
  coe_injective _ _ h := toWiener_injective (DFunLike.coe_injective h)

/-- Elements of `H^s`, `s > d/2`, are continuous functions; in particular the Fourier transforms
`fourierHat` and `fourierHatL` apply to them directly. -/
instance {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {s : ℝ} {hs : (d : ℝ) / 2 < s} :
    ContinuousMapClass (Sobolev d L s hs) (Torus d L) ℂ where
  map_continuous u := u.toWiener.toContinuousMap.continuous

/-- The weighted sequence `(⟨k⟩^s a(k))_k` lies in `ℓ²` iff `∑_k ⟨k⟩^{2s} |a(k)|² < ∞`. -/
theorem memℓp_weighted_iff {d : ℕ} {L s : ℝ} (a : (Fin d → ℤ) → ℂ) :
    Memℓp (fun n ↦ (((1 + sqNorm (freq L n)) ^ (s / 2) : ℝ) : ℂ) * a n) 2 ↔
      Summable fun n ↦ (1 + sqNorm (freq L n)) ^ s * ‖a n‖ ^ 2 := by
  sorry

/-- For `u ∈ H^s`, the weighted Fourier coefficients `(⟨k⟩^s û(k))_k` lie in `ℓ²`. -/
theorem memℓp_weighted {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {s : ℝ} {hs : (d : ℝ) / 2 < s}
    (u : Sobolev d L s hs) :
    Memℓp (fun n ↦ (((1 + sqNorm (freq L n)) ^ (s / 2) : ℝ) : ℂ) * fourierHat u n) 2 :=
  (memℓp_weighted_iff _).2 u.summable_weighted_sq

/-- The zero function. -/
instance {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {s : ℝ} {hs : (d : ℝ) / 2 < s} :
    Zero (Sobolev d L s hs) where
  zero := ⟨0, (memℓp_weighted_iff _).1 (by
    rw [show fourierHat (0 : WienerAlgebra d L) = 0 from funext fun n ↦ by
      change ((L : ℂ) ^ ((d : ℂ) / 2))⁻¹ * ∫ x, (0 : ℂ) * mFourier n x ∂torusMeasure d L = 0
      rw [funext fun x ↦ zero_mul (mFourier n x), integral_zero, mul_zero]]
    refine (congrArg (Memℓp · 2) (funext fun n ↦ ?_)).mp zero_memℓp
    exact (mul_zero _).symm)⟩

/-- Pointwise addition. -/
instance {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {s : ℝ} {hs : (d : ℝ) / 2 < s} :
    Add (Sobolev d L s hs) where
  add u v := ⟨u.toWiener + v.toWiener, (memℓp_weighted_iff _).1 (by
    rw [WienerAlgebra.fourierHat_add]
    refine (congrArg (Memℓp · 2) (funext fun n ↦ ?_)).mp (u.memℓp_weighted.add v.memℓp_weighted)
    exact (mul_add _ _ _).symm)⟩

/-- Pointwise negation. -/
instance {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {s : ℝ} {hs : (d : ℝ) / 2 < s} :
    Neg (Sobolev d L s hs) where
  neg u := ⟨-u.toWiener, (memℓp_weighted_iff _).1 (by
    rw [show fourierHat (-u.toWiener) = -fourierHat u.toWiener from funext fun n ↦ by
      change ((L : ℂ) ^ ((d : ℂ) / 2))⁻¹ * ∫ x, -u.toWiener x * mFourier n x ∂torusMeasure d L =
        -(((L : ℂ) ^ ((d : ℂ) / 2))⁻¹ * ∫ x, u.toWiener x * mFourier n x ∂torusMeasure d L)
      rw [funext fun x ↦ neg_mul (u.toWiener x) (mFourier n x), integral_neg, mul_neg]]
    refine (congrArg (Memℓp · 2) (funext fun n ↦ ?_)).mp u.memℓp_weighted.neg
    exact (mul_neg _ _).symm)⟩

/-- Pointwise subtraction. -/
instance {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {s : ℝ} {hs : (d : ℝ) / 2 < s} :
    Sub (Sobolev d L s hs) where
  sub u v := ⟨u.toWiener - v.toWiener, (memℓp_weighted_iff _).1 (by
    rw [WienerAlgebra.fourierHat_sub]
    refine (congrArg (Memℓp · 2) (funext fun n ↦ ?_)).mp (u.memℓp_weighted.sub v.memℓp_weighted)
    exact (mul_sub _ _ _).symm)⟩

/-- Pointwise multiplication by a complex number. -/
instance {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {s : ℝ} {hs : (d : ℝ) / 2 < s} :
    SMul ℂ (Sobolev d L s hs) where
  smul c u := ⟨c • u.toWiener, (memℓp_weighted_iff _).1 (by
    rw [WienerAlgebra.fourierHat_smul]
    refine (congrArg (Memℓp · 2) (funext fun n ↦ ?_)).mp (u.memℓp_weighted.const_smul c)
    exact mul_left_comm _ _ _)⟩

/-- Pointwise multiplication by a natural number. -/
instance {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {s : ℝ} {hs : (d : ℝ) / 2 < s} :
    SMul ℕ (Sobolev d L s hs) where
  smul k u := ⟨k • u.toWiener, (memℓp_weighted_iff _).1 (by
    rw [← Nat.cast_smul_eq_nsmul ℂ, WienerAlgebra.fourierHat_smul]
    refine (congrArg (Memℓp · 2) (funext fun n ↦ ?_)).mp
      (u.memℓp_weighted.const_smul (k : ℂ))
    exact mul_left_comm _ _ _)⟩

/-- Pointwise multiplication by an integer. -/
instance {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {s : ℝ} {hs : (d : ℝ) / 2 < s} :
    SMul ℤ (Sobolev d L s hs) where
  smul k u := ⟨k • u.toWiener, (memℓp_weighted_iff _).1 (by
    rw [← Int.cast_smul_eq_zsmul ℂ, WienerAlgebra.fourierHat_smul]
    refine (congrArg (Memℓp · 2) (funext fun n ↦ ?_)).mp
      (u.memℓp_weighted.const_smul (k : ℂ))
    exact mul_left_comm _ _ _)⟩

/-- `H^s` is an additive commutative group under the pointwise operations. -/
instance {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {s : ℝ} {hs : (d : ℝ) / 2 < s} :
    AddCommGroup (Sobolev d L s hs) :=
  toWiener_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `H^s` is a complex vector space under the pointwise operations. -/
instance {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {s : ℝ} {hs : (d : ℝ) / 2 < s} :
    Module ℂ (Sobolev d L s hs) :=
  toWiener_injective.module ℂ (AddMonoidHom.mk' toWiener fun _ _ ↦ rfl) fun _ _ ↦ rfl

/-- The Fourier transform is additive on `H^s`: `(u + v)^ = û + v̂`. -/
theorem fourierHat_add {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {s : ℝ} {hs : (d : ℝ) / 2 < s}
    (u v : Sobolev d L s hs) : fourierHat (u + v) = fourierHat u + fourierHat v :=
  WienerAlgebra.fourierHat_add u.toWiener v.toWiener

/-- The Fourier transform is complex-homogeneous on `H^s`: `(c • u)^ = c • û`. -/
theorem fourierHat_smul {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {s : ℝ} {hs : (d : ℝ) / 2 < s}
    (c : ℂ) (u : Sobolev d L s hs) : fourierHat (c • u) = c • fourierHat u :=
  WienerAlgebra.fourierHat_smul c u.toWiener

/-- The weighted Fourier coefficients `u ↦ (⟨k⟩^s û(k))_k ∈ ℓ²(ℤ^d)`, `⟨k⟩^s = (1 + |k|²)^{s/2}`;
the norm and inner product of `H^s` are induced by it. -/
def toEll2ₗ {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {s : ℝ} {hs : (d : ℝ) / 2 < s} :
    Sobolev d L s hs →ₗ[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2 where
  toFun u := ⟨fun n ↦ (((1 + sqNorm (freq L n)) ^ (s / 2) : ℝ) : ℂ) * fourierHat u n,
    u.memℓp_weighted⟩
  map_add' u v := lp.ext (funext fun n ↦ by
    change _ * fourierHat (u + v) n = _ * fourierHat u n + _ * fourierHat v n
    rw [fourierHat_add]
    exact mul_add _ _ _)
  map_smul' c u := lp.ext (funext fun n ↦ by
    change _ * fourierHat (c • u) n = c * (_ * fourierHat u n)
    rw [fourierHat_smul]
    exact mul_left_comm _ _ _)

/-- An element of `H^s` is determined by its weighted Fourier coefficients: `toEll2ₗ` is injective,
so the norm that it induces on `H^s` below is a norm. -/
theorem toEll2ₗ_injective {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {s : ℝ} {hs : (d : ℝ) / 2 < s} :
    Function.Injective (toEll2ₗ : Sobolev d L s hs →ₗ[ℂ] _) := by
  sorry

/-- **The `H^s` norm** `‖u‖_{H^s} = (∑_k ⟨k⟩^{2s} |û(k)|²)^{1/2}`. -/
instance {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {s : ℝ} {hs : (d : ℝ) / 2 < s} :
    NormedAddCommGroup (Sobolev d L s hs) :=
  NormedAddCommGroup.induced (Sobolev d L s hs) (lp (fun _ : Fin d → ℤ ↦ ℂ) 2) toEll2ₗ
    toEll2ₗ_injective

/-- **The `H^s` inner product** `⟪u, v⟫ = ∑_k ⟨k⟩^{2s} \overline{û(k)} v̂(k)`; it also provides
the `NormedSpace ℂ` structure. -/
instance {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {s : ℝ} {hs : (d : ℝ) / 2 < s} :
    InnerProductSpace ℂ (Sobolev d L s hs) :=
  InnerProductSpace.induced (toEll2ₗ (d := d) (L := L) (s := s) (hs := hs))

/-- The element of `H^s` whose Fourier transform is `c`, for any `c` with
`∑_k ⟨k⟩^{2s} |c(k)|² < ∞`. -/
def ofCoeff {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {s : ℝ} {hs : (d : ℝ) / 2 < s}
    (c : (Fin d → ℤ) → ℂ) (hc : Summable fun n ↦ (1 + sqNorm (freq L n)) ^ s * ‖c n‖ ^ 2) :
    Sobolev d L s hs where
  toWiener := (WienerAlgebra.existsUnique_fourierHat_eq
    (summable_norm_and_tsum_norm_le hL.out hs hc).1.of_norm).exists.choose
  summable_weighted_sq := by
    rw [(WienerAlgebra.existsUnique_fourierHat_eq
      (summable_norm_and_tsum_norm_le hL.out hs hc).1.of_norm).exists.choose_spec]
    exact hc

/-- Complex conjugation on `H^s`: `\widehat{\bar u}(k) = \overline{û(-k)}`. -/
def conjugate {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {s : ℝ} {hs : (d : ℝ) / 2 < s}
    (u : Sobolev d L s hs) : Sobolev d L s hs where
  toWiener := WienerAlgebra.conjugate u.toWiener
  summable_weighted_sq := by
    refine ((Equiv.neg (Fin d → ℤ)).summable_iff.mpr u.summable_weighted_sq).congr fun n ↦ ?_
    change (1 + sqNorm (freq L (-n))) ^ s * ‖fourierHat u.toWiener (-n)‖ ^ 2 =
      (1 + sqNorm (freq L n)) ^ s * ‖fourierHat (WienerAlgebra.conjugate u.toWiener) n‖ ^ 2
    rw [WienerAlgebra.fourierHat_conj, Complex.norm_conj, freq_neg, sqNorm_neg]

/-- The quintic operator `C^{η,ι}(t, u₁,…,u₅)` on `H^s`, `s > d/2`: the Wiener-algebra operator
`signedOperator` applied to the `u_i`. -/
def signedOperatorHs {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {s : ℝ} {hs : (d : ℝ) / 2 < s}
    (ε : ℝ) (Q : Fin 2 → Multiplier d) (η : Fin 2) (ι : ℤˣ) (t : ℝ)
    (f : Fin 5 → Sobolev d L s hs) : Sobolev d L s hs where
  toWiener := signedOperator ε Q η ι t fun i ↦ (f i).toWiener
  summable_weighted_sq := (summable_and_tsum_signedOperator_le hs ε Q η ι t _
    fun i ↦ (f i).summable_weighted_sq).1

end Sobolev

/-! ## The space `W^{1,∞} ∩ W^{1,1}(ℝ^d; ℂ)` -/

section SpaceB

open Filter Topology Set

/-- `g` is the weak partial derivative `∂_j u` of `u : ℝ^d → ℂ`: for every real test function
`φ ∈ C_c^∞(ℝ^d)`, `∫ (∂_j φ) u dx = -∫ φ g dx` (Lebesgue measure). -/
def IsWeakPartialDeriv {d : ℕ} (u g : (Fin d → ℝ) → ℂ) (j : Fin d) : Prop :=
  ∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
    ∫ x, fderiv ℝ φ x (Pi.single j 1) • u x = -∫ x, φ x • g x

/-- `u` is the continuous representative of an element of `W^{1,∞}(ℝ^d;ℂ) ∩ W^{1,1}(ℝ^d;ℂ)`,
and `g = (∂_1 u, …, ∂_d u)` is its weak gradient: `u, ∂_j u ∈ L^∞ ∩ L^1`. -/
structure IsW1InfW11Grad {d : ℕ} (u : (Fin d → ℝ) → ℂ) (g : Fin d → (Fin d → ℝ) → ℂ) :
    Prop where
  /-- `u` is continuous. -/
  continuous : Continuous u
  /-- `u ∈ L^∞`. -/
  memLp_top : MemLp u ⊤ volume
  /-- `u ∈ L¹`. -/
  memLp_one : MemLp u 1 volume
  /-- `∂_j u ∈ L^∞` for every `j`. -/
  grad_memLp_top : ∀ j, MemLp (g j) ⊤ volume
  /-- `∂_j u ∈ L¹` for every `j`. -/
  grad_memLp_one : ∀ j, MemLp (g j) 1 volume
  /-- `g j` is the weak partial derivative `∂_j u`. -/
  isWeakPartialDeriv : ∀ j, IsWeakPartialDeriv u (g j) j

/-- `u ∈ (W^{1,∞} ∩ W^{1,1})(ℝ^d; ℂ)` (as its continuous representative). -/
def MemW1InfW11 {d : ℕ} (u : (Fin d → ℝ) → ℂ) : Prop :=
  ∃ g, IsW1InfW11Grad u g

/-- The sum norm `‖u‖_{W^{1,∞}} + ‖u‖_{W^{1,1}}`, with `‖u‖_{W^{1,p}} = ‖u‖_p + ∑_j ‖∂_j u‖_p`,
computed from a weak gradient `g`. -/
def w1InfW11Norm {d : ℕ} (u : (Fin d → ℝ) → ℂ) (g : Fin d → (Fin d → ℝ) → ℂ) : ℝ≥0∞ :=
  eLpNorm u ⊤ volume + eLpNorm u 1 volume +
    ∑ j, (eLpNorm (g j) ⊤ volume + eLpNorm (g j) 1 volume)

/-- `t ↦ ρ(t)` belongs to `C([0,δ], W^{1,∞} ∩ W^{1,1}(ℝ^d;ℂ))`: each `ρ(t)`, `t ∈ [0,δ]`, lies
in the space with weak gradient `g(t)`, and `t ↦ ρ(t)` is continuous on `[0,δ]` for the sum norm.
(Values outside `[0,δ]` are not constrained.) -/
def IsContinuousW1InfW11Path {d : ℕ} (δ : ℝ) (ρ : ℝ → (Fin d → ℝ) → ℂ) : Prop :=
  ∃ g : ℝ → Fin d → (Fin d → ℝ) → ℂ,
    (∀ t ∈ Icc 0 δ, IsW1InfW11Grad (ρ t) (g t)) ∧
    ∀ t₀ ∈ Icc 0 δ,
      Tendsto (fun t ↦ w1InfW11Norm (ρ t - ρ t₀) (g t - g t₀)) (𝓝[Icc 0 δ] t₀) (𝓝 0)

end SpaceB

/-! ## The macroscopic system (MS) -/

section MS

open Set

/-- The six ordered resonant slices `(ξ₁, ξ₂, ξ) ↦ (k₁,…,k₅)` of (MS), `l = 0,…,5`. -/
def msSlice {d : ℕ} (l : Fin 6) (ξ₁ ξ₂ ξ : Fin d → ℝ) : Fin 5 → Fin d → ℝ :=
  ![![ξ, ξ₁, ξ₂, -ξ₁, -ξ₂], ![ξ, ξ₁, ξ₂, -ξ₂, -ξ₁], ![ξ₁, -ξ₁, ξ₂, ξ, -ξ₂],
    ![ξ₁, ξ₂, -ξ₁, ξ, -ξ₂], ![ξ₁, -ξ₁, ξ₂, -ξ₂, ξ], ![ξ₁, ξ₂, -ξ₁, -ξ₂, ξ]] l

/-- `ρ^{×,0} = ρ^×`, `ρ^{×,1} = \overline{ρ^×}`. -/
def crossOrient {d : ℕ} (η : Fin 2) (ρx : (Fin d → ℝ) → ℂ) : (Fin d → ℝ) → ℂ :=
  if η = 0 then ρx else fun ξ ↦ conj (ρx ξ)

/-- A triple `u = (u⁰, u¹, u^×)` of functions on `ℝ^d`, with `u⁰, u¹` real-valued and `u^×`
complex-valued: the carrier of the space `(W^{1,∞} ∩ W^{1,1})(ℝ^d; ℝ² × ℂ)` of (MS). -/
structure EffTriple (d : ℕ) where
  /-- The real components `(u⁰, u¹)`. -/
  diag : Fin 2 → (Fin d → ℝ) → ℝ
  /-- The complex component `u^×`. -/
  cross : (Fin d → ℝ) → ℂ

/-- The diagonal component `𝓑^η(u,v,w)(ξ)` of the real-trilinear right-hand side of (MS), with
`u^{×,0} = u^×`, `u^{×,1} = \overline{u^×}` (`crossOrient`), the resonant slices `msSlice`, and
`∫ dξ₁ dξ₂` the Lebesgue integral on `ℝ^d × ℝ^d`. -/
def effB {d : ℕ} (Q : Fin 2 → Multiplier d) (η : Fin 2) (u v w : EffTriple d)
    (ξ : Fin d → ℝ) : ℝ :=
  2 / (2 * π) ^ (2 * d) * ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
    (w.diag η ξ * (crossOrient (1 - η) u.cross (-p.1) * crossOrient (1 - η) v.cross (-p.2) *
        ∑ l ∈ ({0, 1} : Finset (Fin 6)), Q η (msSlice l p.1 p.2 ξ)).im +
      u.diag η p.1 * (crossOrient (1 - η) w.cross ξ * crossOrient (1 - η) v.cross (-p.2) *
        ∑ l ∈ ({2, 3, 4, 5} : Finset (Fin 6)), Q η (msSlice l p.1 p.2 ξ)).im)

/-- The cross component `𝓑^×(u,v,w)(ξ)` of the real-trilinear right-hand side of (MS). -/
def effBx {d : ℕ} (Q : Fin 2 → Multiplier d) (u v w : EffTriple d) (ξ : Fin d → ℝ) : ℂ :=
  -Complex.I / (((2 * π) ^ (2 * d) : ℝ) : ℂ) * ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
    conj (v.cross (-p.2)) *
      (w.cross ξ * conj (u.cross (-p.1)) *
          ∑ l ∈ ({0, 1} : Finset (Fin 6)),
            (Q 0 (msSlice l p.1 p.2 ξ) - conj (Q 1 (msSlice l p.1 p.2 ξ))) +
        (w.diag 1 ξ : ℂ) * (u.diag 0 p.1 : ℂ) *
          ∑ l ∈ ({2, 3, 4, 5} : Finset (Fin 6)), Q 0 (msSlice l p.1 p.2 ξ) -
        (w.diag 0 ξ : ℂ) * (u.diag 1 p.1 : ℂ) *
          ∑ l ∈ ({2, 3, 4, 5} : Finset (Fin 6)), conj (Q 1 (msSlice l p.1 p.2 ξ)))

/-- **Solution of (MS) in `C([0,δ], (W^{1,∞} ∩ W^{1,1})(ℝ^d; ℝ² × ℂ))`**: each component of
`ρ(t) = (ρ⁰, ρ¹, ρ^×)` is a continuous path in `W^{1,∞} ∩ W^{1,1}` on `[0,δ]`;
`ρ(0) = (M^{0,0}, M^{1,1}, M^{0,1})`; and `∂_t ρ = 𝓑(ρ, ρ, ρ)` holds at every `ξ ∈ ℝ^d` for
`t ∈ [0,δ]` (one-sided at the endpoints). -/
structure IsMSSolution {d : ℕ} (Q : Fin 2 → Multiplier d) (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ)
    (δ : ℝ) (ρ : ℝ → EffTriple d) : Prop where
  /-- `t ↦ ρ^η(t)` is a continuous path in `W^{1,∞} ∩ W^{1,1}` on `[0,δ]`, for `η = 0, 1`. -/
  continuous_diag : ∀ η, IsContinuousW1InfW11Path δ (fun t ξ ↦ ((ρ t).diag η ξ : ℂ))
  /-- `t ↦ ρ^×(t)` is a continuous path in `W^{1,∞} ∩ W^{1,1}` on `[0,δ]`. -/
  continuous_cross : IsContinuousW1InfW11Path δ (fun t ↦ (ρ t).cross)
  /-- `ρ^η(0) = M^{η,η}`. -/
  initial_diag : ∀ η ξ, ((ρ 0).diag η ξ : ℂ) = M η η ξ
  /-- `ρ^×(0) = M^{0,1}`. -/
  initial_cross : (ρ 0).cross = M 0 1
  /-- `∂_t ρ^η(t, ξ) = 𝓑^η(ρ(t), ρ(t), ρ(t))(ξ)` for `t ∈ [0,δ]` and every `ξ`, one-sided at the
  endpoints. -/
  hasDerivWithinAt_diag : ∀ η ξ, ∀ t ∈ Icc 0 δ,
    HasDerivWithinAt (fun τ ↦ (ρ τ).diag η ξ) (effB Q η (ρ t) (ρ t) (ρ t) ξ) (Icc 0 δ) t
  /-- `∂_t ρ^×(t, ξ) = 𝓑^×(ρ(t), ρ(t), ρ(t))(ξ)` for `t ∈ [0,δ]` and every `ξ`, one-sided at the
  endpoints. -/
  hasDerivWithinAt_cross : ∀ ξ, ∀ t ∈ Icc 0 δ,
    HasDerivWithinAt (fun τ ↦ (ρ τ).cross ξ) (effBx Q (ρ t) (ρ t) (ρ t) ξ) (Icc 0 δ) t

end MS

/-! ## The microscopic system (qNLS) -/

section QNLS

open Set

/-- The free Schrödinger group `e^{itΔ}` on `H^s`: the Fourier multiplier `e^{-it|k|²}`. -/
def Sobolev.expILaplacian {d : ℕ} {L : ℝ} [Fact (0 < L)] {s : ℝ} {hs : (d : ℝ) / 2 < s} (t : ℝ)
    (u : Sobolev d L s hs) : Sobolev d L s hs :=
  Sobolev.ofCoeff
    (fun n ↦ Complex.exp (((-(t * sqNorm (freq L n)) : ℝ) : ℂ) * Complex.I) * fourierHat u n)
    (u.summable_weighted_sq.congr fun n ↦ by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      rfl)

/-- The five arguments `(F^η, \bar F^η, \bar F^η, F^{\bar η}, F^{\bar η})` of `Q^η` and of
`C^{η,+}` in (qNLS). -/
def quinticArgs {d : ℕ} {L : ℝ} [Fact (0 < L)] {s : ℝ} {hs : (d : ℝ) / 2 < s}
    (F : Fin 2 → ℝ → Sobolev d L s hs) (η : Fin 2) (τ : ℝ) : Fin 5 → Sobolev d L s hs :=
  ![F η τ, Sobolev.conjugate (F η τ), Sobolev.conjugate (F η τ), F (1 - η) τ, F (1 - η) τ]

/-- **Solution of (qNLS) in `C([0,T], H^s)²`** (mild form). `f^η` is continuous on `[0,T]` with
values in `H^s`, and the interaction-picture field `F^η(t) = e^{-itΔ} f^η(t)` satisfies the
signed Duhamel equation
`F^η(t) = f_ini^η + ∫_0^t C^{η,+}(τ, F^η, \bar F^η, \bar F^η, F^{\bar η}, F^{\bar η}) dτ`
for `t ∈ [0,T]` (a Bochner integral in `H^s`; the identity is read in the Wiener algebra, which
contains `H^s`). At `t = 0` it gives `f^η(0) = f_ini^η`. -/
def IsQNLSSolution {d : ℕ} {L : ℝ} [Fact (0 < L)] {s : ℝ} {hs : (d : ℝ) / 2 < s} (ε : ℝ)
    (Q : Fin 2 → Multiplier d) (T : ℝ) (fIni : Fin 2 → WienerAlgebra d L)
    (f : Fin 2 → ℝ → Sobolev d L s hs) : Prop :=
  (∀ η, ContinuousOn (f η) (Icc 0 T)) ∧
  ∀ η, ∀ t ∈ Icc 0 T,
    (Sobolev.expILaplacian (-t) (f η t)).toWiener =
      fIni η + (∫ τ in (0 : ℝ)..t, Sobolev.signedOperatorHs ε Q η 1 τ
        (quinticArgs (fun η' τ' ↦ Sobolev.expILaplacian (-τ') (f η' τ')) η τ)).toWiener

end QNLS

/-! ## Well-definedness of the integral and the sums

Mathlib's Bochner integral is `0` in a space that is not complete, and `∑'` is `0` for a family that
is not summable. The two theorems below show that neither default occurs in the definitions above:
`H^s` is complete, and every five-fold convolution sum in `signedOperatorCoeff` converges. -/

/-- `H^s` is complete, so the integral in `IsQNLSSolution` is a genuine Bochner integral. -/
theorem Sobolev.completeSpace {d : ℕ} {L : ℝ} [Fact (0 < L)] {s : ℝ} (hs : (d : ℝ) / 2 < s) :
    CompleteSpace (Sobolev d L s hs) := by
  sorry

/-- The convolution sum `∑_{k₁+⋯+k₅=k}` in `signedOperatorCoeff` converges: the summands are
summable over the fibre of every output frequency. -/
theorem summable_signedOperatorSummand {d : ℕ} {L : ℝ} [Fact (0 < L)]
    (Q : Fin 2 → Multiplier d) (η : Fin 2) (ι : ℤˣ) (t : ℝ) (f : Fin 5 → WienerAlgebra d L)
    (n : Fin d → ℤ) :
    Summable fun p : {p : Fin 5 → Fin d → ℤ // ∑ i, p i = n} ↦
      signedOperatorSummand Q η ι t f n p := by
  sorry

/-! ## The main theorem -/

section MainTheorem

open MeasureTheory Filter Topology Set

/-- **Main theorem** (Theorem 1.1). The paper's box of side `L` is `Torus d (L / (2 * π))`, its
frequencies are `freq (L / (2 * π)) n`, `n ∈ ℤ^d`, and its Fourier transform is `fourierHatL L`.
For `d ≥ 1` and `β > 0` there is a rate `ν`, positive on `(2d, ∞)`, such that for every `s > d/2`,
all bounded continuous, integrable and Lipschitz multipliers `Q⁰, Q¹` on `(ℝ^d)^5`, and all
covariances `M^{η,η'} ∈ W^{1,∞} ∩ W^{1,1}(ℝ^d)` with real diagonal entries that vanish outside the
ball of radius `R`, there are `δ > 0`, `Λ` and `ρ = (ρ⁰, ρ¹, ρ^×)` such that:

* (ii) `ρ` is the unique solution of (MS) in `C([0,δ], (W^{1,∞} ∩ W^{1,1})(ℝ^d; ℝ² × ℂ))`;
* for every `A > 2d` there is `L₀ ≥ 1` such that for every `L ≥ L₀`, with `ε = L^{-1/β}`, and all
  Gaussian initial data with covariance `M`:
  * (i) there is a measurable event `E` with `P(E) ≥ 1 - L^{-A}` on which (qNLS) has a unique
    solution `f ∈ C([0, δ L^{1/β}], H^s(𝕋_L^d))²`;
  * (iii) for all `t ∈ [0,δ]` and `n ∈ ℤ^d`, with `k = freq (L / (2 * π)) n`, the expectations
    `𝔼(1_E |f̂^η(L^{1/β} t, k)|²)` and `𝔼(1_E f̂⁰(L^{1/β} t, k) \overline{f̂¹(L^{1/β} t, k)})`
    exist, and `(1 + |k|²)^s` times their distances to `ρ^η(t,k)` and `ρ^×(t,k)` are at most
    `Λ L^{-ν A}`. -/
theorem main_theorem {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β) :
    ∃ ν : ℝ → ℝ, (∀ A : ℝ, 2 * (d : ℝ) < A → 0 < ν A) ∧
    ∀ (s : ℝ) (hs : (d : ℝ) / 2 < s) (Q : Fin 2 → Multiplier d),
      (∀ η, Integrable fun p ↦ Q η p) → (∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p) →
    ∀ M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ, (∀ η η', MemW1InfW11 (M η η')) →
      (∀ η ξ, (M η η ξ).im = 0) →
    ∀ R : ℝ, 0 < R → (∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) →
    ∃ δ > (0 : ℝ), ∃ Λ : ℝ,
    ∃ ρ : ℝ → EffTriple d,
      -- (ii)
      (IsMSSolution Q M δ ρ ∧ ∀ ρ', IsMSSolution Q M δ ρ' → ∀ t ∈ Icc 0 δ, ρ' t = ρ t) ∧
      ∀ A : ℝ, 2 * (d : ℝ) < A → ∃ L₀ ≥ (1 : ℝ), ∀ L ≥ L₀,
      ∀ [Fact (0 < L)] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        (fIni : Ω → Fin 2 → WienerAlgebra d (L / (2 * π))),
        IsGaussianInitialData P (L / (2 * π)) (fun k η ω ↦ fourierHatL L (fIni ω η) k) M →
        ∃ (E : Set Ω) (f : Ω → Fin 2 → ℝ → Sobolev d (L / (2 * π)) s hs),
          -- (i)
          MeasurableSet E ∧ ENNReal.ofReal (1 - L ^ (-A)) ≤ P E ∧
          (∀ ω ∈ E, IsQNLSSolution (L ^ (-1 / β)) Q (δ * L ^ (1 / β)) (fIni ω) (f ω) ∧
            ∀ g, IsQNLSSolution (L ^ (-1 / β)) Q (δ * L ^ (1 / β)) (fIni ω) g →
              ∀ η, EqOn (g η) (f ω η) (Icc 0 (δ * L ^ (1 / β)))) ∧
          -- (iii), eqs. (1.10) and (1.11)
          ∀ t ∈ Icc 0 δ, ∀ n : Fin d → ℤ,
            (∀ η,
              Integrable
                (E.indicator fun ω ↦ ‖fourierHatL L (f ω η (L ^ (1 / β) * t)) n‖ ^ 2) P ∧
              (1 + sqNorm (freq (L / (2 * π)) n)) ^ s *
                |(∫ ω, E.indicator
                    (fun ω ↦ ‖fourierHatL L (f ω η (L ^ (1 / β) * t)) n‖ ^ 2) ω ∂P)
                  - (ρ t).diag η (freq (L / (2 * π)) n)| ≤ Λ * L ^ (-ν A)) ∧
            Integrable (E.indicator fun ω ↦ fourierHatL L (f ω 0 (L ^ (1 / β) * t)) n *
              conj (fourierHatL L (f ω 1 (L ^ (1 / β) * t)) n)) P ∧
            (1 + sqNorm (freq (L / (2 * π)) n)) ^ s *
              ‖(∫ ω, E.indicator (fun ω ↦ fourierHatL L (f ω 0 (L ^ (1 / β) * t)) n *
                  conj (fourierHatL L (f ω 1 (L ^ (1 / β) * t)) n)) ω ∂P)
                - (ρ t).cross (freq (L / (2 * π)) n)‖ ≤ Λ * L ^ (-ν A) := by
  sorry

end MainTheorem

end WaveTurbulence.Challenge

end

end
