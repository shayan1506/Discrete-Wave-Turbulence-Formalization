/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.Paper.Statement
public import WaveTurbulence.EffectiveSystemX

/-!
# The rescaling between the paper's convention and the library's convention

The paper works on `(ℝ/Lℤ)^d` with the lattice `(2π/L)ℤ^d`, Lebesgue measure and Fourier
coefficients with the factor `L^{-d/2}` (eq. (1.1)). The library works on the torus
`Torus d L = (ℝ/2πLℤ)^d`, with frequencies `freq L n = n / L` and spatial measure `(2π)^{-d}` times
Lebesgue measure. The paper's box `(ℝ/Lℤ)^d` is the library's `Torus d (L / (2 * π))`. At this
box:

* `fourierHatL_eq`: `fourierHatL L f n = (2π)^{d/2} · fourierHat f n`;
* `IsGaussianInitialData.of_real_smul`: multiplying the modes by a real `c` multiplies the
  covariance by `c²` (used with `c = (2π)^{-d/2}`, covariance `(2π)^{-d} M`);
* `isQNLSSolution_real_smul`: `IsQNLSSolution ε (c • Q) = IsQNLSSolution (ε c) Q` (the equation
  depends on `(ε, Q)` only through `ε Q`);
* `effB_eq_of_scaled`, `effBx_eq_of_scaled`: the paper's cubic map `𝓑` of eq. (1.9) on a triple
  `u = b · (ρ, ρ^×)` is `b a` times the library's (MS) field of `(ρ, ρ^×)` for the coefficient
  `c Q`, when `b² = (2π)^{2d}` and `c a = 1`;
* `isMSSolution_of_isMSSolutionLib`, `isMSSolutionLib_of_isMSSolution`: the two notions of solution
  of (MS) correspond under `ρ(t) = b ρ'(a t)`, `Q' = c Q`, `M' = b⁻¹ M`, `δ = c δ'`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal ComplexConjugate Real
open MeasureTheory ProbabilityTheory Filter Topology Set

set_option autoImplicit false

namespace WaveTurbulence

open Torus


variable {d : ℕ}

/-! ### The Fourier transform -/

/-- The paper's Fourier transform on `(ℝ/Lℤ)^d` is `(2π)^{d/2}` times the library's transform at
the box `L / (2π)`. -/
theorem fourierHatL_eq (L : ℝ) [hL : Fact (0 < L)] {F : Type*}
    [FunLike F (Torus d (L / (2 * π))) ℂ] [ContinuousMapClass F (Torus d (L / (2 * π))) ℂ]
    (f : F) (n : Fin d → ℤ) :
    fourierHatL L f n = (((2 * π) ^ ((d : ℝ) / 2) : ℝ) : ℂ) * fourierHat f n := by
  have hL0 : 0 < L := hL.out
  have h2π : (0 : ℝ) < 2 * π := by positivity
  simp only [fourierHatL, fourierHat, torusMeasure_eq_smul_volume, integral_smul_measure]
  rw [Torus.cpow_half_eq (L := L / (2 * π)), Torus.cpow_half_eq (L := L),
    ENNReal.toReal_ofReal (by positivity), Real.div_rpow hL0.le h2π.le]
  set I := ∫ x, f x * mFourier n x
  have hpow : ((2 * π) ^ d : ℝ) = (2 * π) ^ ((d : ℝ) / 2) * (2 * π) ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_add h2π, add_halves, Real.rpow_natCast]
  have ha : 0 < (2 * π) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos h2π _
  have hb : 0 < L ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hL0 _
  rw [Complex.real_smul, hpow]
  push_cast
  have ha' : (((2 * π) ^ ((d : ℝ) / 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : ((L ^ ((d : ℝ) / 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  field_simp

/-! ### The Gaussian initial data -/

/-- Multiplying the modes by a real number `c` multiplies the covariance by `c²`. -/
theorem IsGaussianInitialData.of_real_smul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {L : ℝ} {μ μ' : (Fin d → ℤ) → Fin 2 → Ω → ℂ}
    {M M' : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ} (h : IsGaussianInitialData P L μ M) (c : ℝ)
    (hμ : ∀ k η ω, μ' k η ω = (c : ℂ) * μ k η ω)
    (hM : ∀ η η' ξ, M' η η' ξ = ((c ^ 2 : ℝ) : ℂ) * M η η' ξ) :
    IsGaussianInitialData P L μ' M' where
  hasGaussianLaw k := by
    have h1 := (h.hasGaussianLaw k).fun_smul c
    convert h1 using 1
    funext ω η
    simp [hμ, Complex.real_smul]
  indep := by
    have h1 := h.indep.comp (fun _ (x : Fin 2 → ℂ) ↦ c • x) fun _ ↦ measurable_id.const_smul c
    convert h1 using 1
    funext k ω η
    simp [hμ, Complex.real_smul]
  integral_eq_zero k η := by
    simp only [hμ]
    rw [integral_const_mul, h.integral_eq_zero, mul_zero]
  integral_signedMode_mul k k' η η' ι ι' := by
    have hs : ∀ η ι k ω, signedMode μ' η ι k ω = (c : ℂ) * signedMode μ η ι k ω := by
      intro η ι k ω
      unfold signedMode
      split_ifs <;> simp [hμ, map_mul, Complex.conj_ofReal]
    have hprod : ∀ ω, signedMode μ' η ι k ω * signedMode μ' η' ι' k' ω =
        ((c ^ 2 : ℝ) : ℂ) * (signedMode μ η ι k ω * signedMode μ η' ι' k' ω) := by
      intro ω
      rw [hs, hs]
      push_cast
      ring
    simp only [hprod]
    rw [integral_const_mul, h.integral_signedMode_mul]
    split_ifs
    · rw [hM]
      unfold signConj
      split_ifs <;> simp [map_mul, Complex.conj_ofReal]
    · rw [mul_zero]

/-! ### (qNLS): only `ε • Q` enters -/

theorem signedMultiplier_real_smul (Q : Multiplier d) (c : ℝ) (ι : ℤˣ)
    (p : Fin 5 → Fin d → ℝ) :
    signedMultiplier (c • Q) ι p = (c : ℂ) * signedMultiplier Q ι p := by
  unfold signedMultiplier
  split_ifs <;> simp [Complex.real_smul, map_mul, Complex.conj_ofReal]

theorem signedOperatorCoeff_real_smul {L : ℝ} [Fact (0 < L)] (ε c : ℝ)
    (Q : Fin 2 → Multiplier d) (η : Fin 2) (ι : ℤˣ) (t : ℝ) (f : Fin 5 → WienerAlgebra d L) :
    signedOperatorCoeff ε (fun η ↦ c • Q η) η ι t f = signedOperatorCoeff (ε * c) Q η ι t f := by
  funext n
  simp only [signedOperatorCoeff, signedOperatorSummand, signedMultiplier_real_smul]
  have hterm : ∀ p : {p : Fin 5 → Fin d → ℤ // ∑ i, p i = n},
      Complex.exp (Complex.I * ((ι : ℤ) : ℂ) * t *
          resonanceFactor (freq L n) (fun i ↦ freq L (p.1 i))) *
        ((c : ℂ) * signedMultiplier (Q η) ι (fun i ↦ freq L (p.1 i))) *
        ∏ i, fourierHat (f i) (p.1 i) =
      (c : ℂ) * (Complex.exp (Complex.I * ((ι : ℤ) : ℂ) * t *
          resonanceFactor (freq L n) (fun i ↦ freq L (p.1 i))) *
        signedMultiplier (Q η) ι (fun i ↦ freq L (p.1 i)) * ∏ i, fourierHat (f i) (p.1 i)) :=
    fun p ↦ by ring
  simp only [hterm, tsum_mul_left]
  push_cast
  ring

theorem signedOperator_real_smul {L : ℝ} [Fact (0 < L)] (ε c : ℝ) (Q : Fin 2 → Multiplier d)
    (η : Fin 2) (ι : ℤˣ) (t : ℝ) (f : Fin 5 → WienerAlgebra d L) :
    signedOperator ε (fun η ↦ c • Q η) η ι t f = signedOperator (ε * c) Q η ι t f := by
  rw [eq_signedOperator_iff, fourierHat_signedOperator, signedOperatorCoeff_real_smul]

theorem signedOperatorHs_real_smul {L : ℝ} [Fact (0 < L)] {s : ℝ} {hs : (d : ℝ) / 2 < s}
    (ε c : ℝ) (Q : Fin 2 → Multiplier d) (η : Fin 2) (ι : ℤˣ) (t : ℝ)
    (f : Fin 5 → Sobolev d L s hs) :
    Sobolev.signedOperatorHs ε (fun η ↦ c • Q η) η ι t f =
      Sobolev.signedOperatorHs (ε * c) Q η ι t f :=
  Sobolev.toWiener_injective (signedOperator_real_smul ε c Q η ι t _)

/-- **(qNLS) depends on `(ε, Q)` only through `ε Q`**: for real `c`,
`IsQNLSSolution ε (c • Q) = IsQNLSSolution (ε c) Q`. -/
theorem isQNLSSolution_real_smul {L : ℝ} [Fact (0 < L)] {s : ℝ} {hs : (d : ℝ) / 2 < s}
    (ε c : ℝ) (Q : Fin 2 → Multiplier d) (T : ℝ) (fIni : Fin 2 → WienerAlgebra d L)
    (f : Fin 2 → ℝ → Sobolev d L s hs) :
    IsQNLSSolution ε (fun η ↦ c • Q η) T fIni f ↔ IsQNLSSolution (ε * c) Q T fIni f := by
  simp only [IsQNLSSolution, signedOperatorHs_real_smul]

/-! ### Paths in `B = W^{1,∞} ∩ W^{1,1}` -/

/-- A `C([0,δ], B)` path only depends on its values on `[0,δ]`. -/
theorem IsContinuousW1InfW11Path.congr {δ : ℝ} {ρ ρ' : ℝ → (Fin d → ℝ) → ℂ}
    (h : IsContinuousW1InfW11Path δ ρ) (heq : ∀ t ∈ Icc 0 δ, ρ' t = ρ t) :
    IsContinuousW1InfW11Path δ ρ' := by
  obtain ⟨g, hg, hc⟩ := h
  refine ⟨g, fun t ht ↦ by rw [heq t ht]; exact hg t ht, fun t₀ ht₀ ↦ (hc t₀ ht₀).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [heq t ht, heq t₀ ht₀]

theorem IsContinuousW1InfW11Path.integrable {δ : ℝ} {ρ : ℝ → (Fin d → ℝ) → ℂ}
    (h : IsContinuousW1InfW11Path δ ρ) {t : ℝ} (ht : t ∈ Icc 0 δ) : Integrable (ρ t) := by
  obtain ⟨g, hg, -⟩ := h
  exact memLp_one_iff_integrable.1 (hg t ht).memLp_one

/-- Rescaling the time and the amplitude of a `C([0,δ], B)` path. -/
theorem IsContinuousW1InfW11Path.comp_smul {δ δ' a : ℝ} {ρ : ℝ → (Fin d → ℝ) → ℂ}
    (h : IsContinuousW1InfW11Path δ ρ) (b : ℝ)
    (hmaps : MapsTo (fun t ↦ a * t) (Icc 0 δ') (Icc 0 δ)) :
    IsContinuousW1InfW11Path δ' (fun t ↦ b • ρ (a * t)) := by
  obtain ⟨u, hu, hρ⟩ := BSpace.exists_continuousOn_of_isContinuousW1InfW11Path h
  have hv : ContinuousOn (fun t ↦ b • u (a * t)) (Icc 0 δ') :=
    (hu.comp (continuous_const_mul a).continuousOn hmaps).const_smul b
  refine IsContinuousW1InfW11Path.congr (BSpace.isContinuousW1InfW11Path_of_continuousOn hv)
    fun t ht ↦ ?_
  simp only [BSpace.coe_smul, hρ (a * t) (hmaps ht)]

/-- The time change `t ↦ a t` maps `[0, c δ]` into `[0, δ]` when `c a = 1`, `a > 0`. -/
theorem mapsTo_mul_Icc {a c δ : ℝ} (ha : 0 < a) (hca : c * a = 1) :
    MapsTo (fun t ↦ a * t) (Icc 0 (c * δ)) (Icc 0 δ) := by
  intro t ht
  refine ⟨mul_nonneg ha.le ht.1, ?_⟩
  calc a * t ≤ a * (c * δ) := mul_le_mul_of_nonneg_left ht.2 ha.le
    _ = δ := by rw [← mul_assoc, mul_comm a c, hca, one_mul]

/-! ### Elementary identities -/

theorem sum_fin6_01 {N : Type*} [AddCommMonoid N] (f : Fin 6 → N) :
    ∑ l ∈ ({0, 1} : Finset (Fin 6)), f l = f 0 + f 1 := by
  simp [Finset.sum_insert]

theorem sum_fin6_2345 {N : Type*} [AddCommMonoid N] (f : Fin 6 → N) :
    ∑ l ∈ ({2, 3, 4, 5} : Finset (Fin 6)), f l = f 2 + f 3 + f 4 + f 5 := by
  simp [Finset.sum_insert, add_assoc]

/-- `u^{×,1-η} = \overline{u^{×,η}}`. -/
theorem crossOrient_one_sub (η : Fin 2) (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    crossOrient (1 - η) f x = conj (crossOrient η f x) := by
  fin_cases η <;> simp [crossOrient]

theorem crossOrient_real_smul (η : Fin 2) (b : ℝ) (f : (Fin d → ℝ) → ℂ) :
    crossOrient η (b • f) = b • crossOrient η f := by
  funext x
  by_cases h : η = 0 <;> simp [crossOrient, h, Complex.real_smul, map_mul, Complex.conj_ofReal]

theorem EffTriple.ext {u v : EffTriple d} (h1 : u.diag = v.diag) (h2 : u.cross = v.cross) :
    u = v := by
  cases u
  cases v
  cases h1
  cases h2
  rfl

/-! ### Homogeneity of the library's (MS) fields -/

theorem msDiagField_real_smul_left (Q : Fin 2 → Multiplier d) (c : ℝ) (η : Fin 2)
    (ρη X : (Fin d → ℝ) → ℂ) (ξ : Fin d → ℝ) :
    msDiagField (fun η ↦ c • Q η) η ρη X ξ = (c : ℂ) * msDiagField Q η ρη X ξ := by
  have hI : ∀ l : Fin 6, ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
      ((c • Q η) (msSlice l p.1 p.2 ξ) * conj (X (-p.1)) * conj (X (-p.2))).im =
      c * ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
        (Q η (msSlice l p.1 p.2 ξ) * conj (X (-p.1)) * conj (X (-p.2))).im := by
    intro l
    rw [← integral_const_mul]
    congr 1
    funext p
    rw [← Complex.im_ofReal_mul]
    congr 1
    simp only [BoundedContinuousFunction.coe_smul, Complex.real_smul]
    ring
  have hJ : ∀ l : Fin 6, ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
      (conj (X ξ) * (c • Q η) (msSlice l p.1 p.2 ξ) * ρη p.1 * conj (X (-p.2))).im =
      c * ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
        (conj (X ξ) * Q η (msSlice l p.1 p.2 ξ) * ρη p.1 * conj (X (-p.2))).im := by
    intro l
    rw [← integral_const_mul]
    congr 1
    funext p
    rw [← Complex.im_ofReal_mul]
    congr 1
    simp only [BoundedContinuousFunction.coe_smul, Complex.real_smul]
    ring
  simp only [msDiagField, hI, hJ, sum_fin6_01, sum_fin6_2345]
  push_cast
  ring

theorem msDiagField_real_smul_right (Q : Fin 2 → Multiplier d) (η : Fin 2) (b : ℝ)
    (ρη X : (Fin d → ℝ) → ℂ) (ξ : Fin d → ℝ) :
    msDiagField Q η (b • ρη) (b • X) ξ = ((b ^ 3 : ℝ) : ℂ) * msDiagField Q η ρη X ξ := by
  have hI : ∀ l : Fin 6, ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
      (Q η (msSlice l p.1 p.2 ξ) * conj ((b • X) (-p.1)) * conj ((b • X) (-p.2))).im =
      b ^ 2 * ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
        (Q η (msSlice l p.1 p.2 ξ) * conj (X (-p.1)) * conj (X (-p.2))).im := by
    intro l
    rw [← integral_const_mul]
    congr 1
    funext p
    rw [← Complex.im_ofReal_mul]
    congr 1
    simp only [Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  have hJ : ∀ l : Fin 6, ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
      (conj ((b • X) ξ) * Q η (msSlice l p.1 p.2 ξ) * (b • ρη) p.1 *
        conj ((b • X) (-p.2))).im =
      b ^ 3 * ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
        (conj (X ξ) * Q η (msSlice l p.1 p.2 ξ) * ρη p.1 * conj (X (-p.2))).im := by
    intro l
    rw [← integral_const_mul]
    congr 1
    funext p
    rw [← Complex.im_ofReal_mul]
    congr 1
    simp only [Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  simp only [msDiagField, hI, hJ]
  simp only [sum_fin6_01, sum_fin6_2345, Pi.smul_apply, Complex.real_smul]
  push_cast
  ring

theorem msCrossField_real_smul_left (Q : Fin 2 → Multiplier d) (c : ℝ)
    (ρ0 ρ1 ρx : (Fin d → ℝ) → ℂ) (ξ : Fin d → ℝ) :
    msCrossField (fun η ↦ c • Q η) ρ0 ρ1 ρx ξ = (c : ℂ) * msCrossField Q ρ0 ρ1 ρx ξ := by
  have hI : ∀ l : Fin 6, ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
      ((c • Q 0) (msSlice l p.1 p.2 ξ) - conj ((c • Q 1) (msSlice l p.1 p.2 ξ))) *
        conj (ρx (-p.1)) * conj (ρx (-p.2)) =
      (c : ℂ) * ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
        (Q 0 (msSlice l p.1 p.2 ξ) - conj (Q 1 (msSlice l p.1 p.2 ξ))) *
          conj (ρx (-p.1)) * conj (ρx (-p.2)) := by
    intro l
    rw [← integral_const_mul]
    congr 1
    funext p
    simp only [BoundedContinuousFunction.coe_smul, Complex.real_smul, map_mul,
      Complex.conj_ofReal]
    ring
  have hJ : ∀ l : Fin 6, ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
      (ρ1 ξ * (c • Q 0) (msSlice l p.1 p.2 ξ) * ρ0 p.1 -
        ρ0 ξ * conj ((c • Q 1) (msSlice l p.1 p.2 ξ)) * ρ1 p.1) * conj (ρx (-p.2)) =
      (c : ℂ) * ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
        (ρ1 ξ * Q 0 (msSlice l p.1 p.2 ξ) * ρ0 p.1 -
          ρ0 ξ * conj (Q 1 (msSlice l p.1 p.2 ξ)) * ρ1 p.1) * conj (ρx (-p.2)) := by
    intro l
    rw [← integral_const_mul]
    congr 1
    funext p
    simp only [BoundedContinuousFunction.coe_smul, Complex.real_smul, map_mul,
      Complex.conj_ofReal]
    ring
  simp only [msCrossField, hI, hJ, sum_fin6_01, sum_fin6_2345]
  ring

theorem msCrossField_real_smul_right (Q : Fin 2 → Multiplier d) (b : ℝ)
    (ρ0 ρ1 ρx : (Fin d → ℝ) → ℂ) (ξ : Fin d → ℝ) :
    msCrossField Q (b • ρ0) (b • ρ1) (b • ρx) ξ =
      ((b ^ 3 : ℝ) : ℂ) * msCrossField Q ρ0 ρ1 ρx ξ := by
  have hI : ∀ l : Fin 6, ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
      (Q 0 (msSlice l p.1 p.2 ξ) - conj (Q 1 (msSlice l p.1 p.2 ξ))) *
        conj ((b • ρx) (-p.1)) * conj ((b • ρx) (-p.2)) =
      ((b ^ 2 : ℝ) : ℂ) * ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
        (Q 0 (msSlice l p.1 p.2 ξ) - conj (Q 1 (msSlice l p.1 p.2 ξ))) *
          conj (ρx (-p.1)) * conj (ρx (-p.2)) := by
    intro l
    rw [← integral_const_mul]
    congr 1
    funext p
    simp only [Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  have hJ : ∀ l : Fin 6, ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
      ((b • ρ1) ξ * Q 0 (msSlice l p.1 p.2 ξ) * (b • ρ0) p.1 -
        (b • ρ0) ξ * conj (Q 1 (msSlice l p.1 p.2 ξ)) * (b • ρ1) p.1) *
          conj ((b • ρx) (-p.2)) =
      ((b ^ 3 : ℝ) : ℂ) * ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
        (ρ1 ξ * Q 0 (msSlice l p.1 p.2 ξ) * ρ0 p.1 -
          ρ0 ξ * conj (Q 1 (msSlice l p.1 p.2 ξ)) * ρ1 p.1) * conj (ρx (-p.2)) := by
    intro l
    rw [← integral_const_mul]
    congr 1
    funext p
    simp only [Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  simp only [msCrossField, hI, hJ]
  simp only [sum_fin6_01, sum_fin6_2345, Pi.smul_apply, Complex.real_smul]
  push_cast
  ring

/-! ### The paper's cubic map against the library's (MS) fields -/

/-- `𝓑^η(u,u,u)(ξ) = (2π)^{-2d} Re F^η(u^η, u^{×,η})(ξ)`, with the library's diagonal field
`msDiagField` evaluated at the complexified component `u^η`. The integrability of `u^η` and `u^×`
makes the integral of the sum in `effB` split. -/
theorem effB_self_eq (Q : Fin 2 → Multiplier d) (η : Fin 2) (u : EffTriple d)
    (hd : Integrable (u.diag η)) (hx : Integrable u.cross) (ξ : Fin d → ℝ) :
    effB Q η u u u ξ = ((2 * π) ^ (2 * d))⁻¹ *
      (msDiagField Q η (fun x ↦ (u.diag η x : ℂ)) (crossOrient η u.cross) ξ).re := by
  have hc : Integrable fun x ↦ conj (crossOrient η u.cross (-x)) :=
    integrable_conj_comp_neg (integrable_crossOrient η hx)
  have hr : Integrable fun x ↦ (u.diag η x : ℂ) := hd.ofReal
  have hA : ∀ l : Fin 6, Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ u.diag η ξ *
      (Q η (msSlice l p.1 p.2 ξ) * conj (crossOrient η u.cross (-p.1)) *
        conj (crossOrient η u.cross (-p.2))).im) := fun l ↦ by
    simpa using ((integrable_sliceInt_integrand_bcf (Q η) l hc hc ξ).im).const_mul (u.diag η ξ)
  have hB : ∀ l : Fin 6, Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
      (conj (crossOrient η u.cross ξ) * Q η (msSlice l p.1 p.2 ξ) * (u.diag η p.1 : ℂ) *
        conj (crossOrient η u.cross (-p.2))).im) := fun l ↦ by
    refine (((integrable_sliceInt_integrand_bcf (Q η) l hr hc ξ).const_mul
      (conj (crossOrient η u.cross ξ))).im).congr (Eventually.of_forall fun p ↦ ?_)
    simp only [RCLike.im_to_complex]
    congr 1
    ring
  have hint : (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
      u.diag η ξ * (crossOrient (1 - η) u.cross (-p.1) * crossOrient (1 - η) u.cross (-p.2) *
          ∑ l ∈ ({0, 1} : Finset (Fin 6)), Q η (msSlice l p.1 p.2 ξ)).im +
        u.diag η p.1 * (crossOrient (1 - η) u.cross ξ * crossOrient (1 - η) u.cross (-p.2) *
          ∑ l ∈ ({2, 3, 4, 5} : Finset (Fin 6)), Q η (msSlice l p.1 p.2 ξ)).im) =
      fun p ↦ ∑ l ∈ ({0, 1} : Finset (Fin 6)), u.diag η ξ *
          (Q η (msSlice l p.1 p.2 ξ) * conj (crossOrient η u.cross (-p.1)) *
            conj (crossOrient η u.cross (-p.2))).im +
        ∑ l ∈ ({2, 3, 4, 5} : Finset (Fin 6)),
          (conj (crossOrient η u.cross ξ) * Q η (msSlice l p.1 p.2 ξ) * (u.diag η p.1 : ℂ) *
            conj (crossOrient η u.cross (-p.2))).im := by
    funext p
    simp only [crossOrient_one_sub, Finset.mul_sum, Complex.im_sum]
    congr 1
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring_nf
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Complex.im_ofReal_mul]
      ring_nf
  have hsplit : ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
      (u.diag η ξ * (crossOrient (1 - η) u.cross (-p.1) * crossOrient (1 - η) u.cross (-p.2) *
          ∑ l ∈ ({0, 1} : Finset (Fin 6)), Q η (msSlice l p.1 p.2 ξ)).im +
        u.diag η p.1 * (crossOrient (1 - η) u.cross ξ * crossOrient (1 - η) u.cross (-p.2) *
          ∑ l ∈ ({2, 3, 4, 5} : Finset (Fin 6)), Q η (msSlice l p.1 p.2 ξ)).im) =
      ∑ l ∈ ({0, 1} : Finset (Fin 6)), u.diag η ξ * (∫ p : (Fin d → ℝ) × (Fin d → ℝ),
          (Q η (msSlice l p.1 p.2 ξ) * conj (crossOrient η u.cross (-p.1)) *
            conj (crossOrient η u.cross (-p.2))).im) +
        ∑ l ∈ ({2, 3, 4, 5} : Finset (Fin 6)), ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
          (conj (crossOrient η u.cross ξ) * Q η (msSlice l p.1 p.2 ξ) * (u.diag η p.1 : ℂ) *
            conj (crossOrient η u.cross (-p.2))).im := by
    rw [hint, integral_add (integrable_finsetSum _ fun l _ ↦ hA l)
        (integrable_finsetSum _ fun l _ ↦ hB l),
      integral_finsetSum _ fun l _ ↦ hA l, integral_finsetSum _ fun l _ ↦ hB l]
    simp only [integral_const_mul]
  have hre : msDiagField Q η (fun x ↦ (u.diag η x : ℂ)) (crossOrient η u.cross) ξ =
      (((2 : ℝ) * (∑ l ∈ ({0, 1} : Finset (Fin 6)), u.diag η ξ *
          (∫ p : (Fin d → ℝ) × (Fin d → ℝ),
            (Q η (msSlice l p.1 p.2 ξ) * conj (crossOrient η u.cross (-p.1)) *
              conj (crossOrient η u.cross (-p.2))).im) +
        ∑ l ∈ ({2, 3, 4, 5} : Finset (Fin 6)), ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
          (conj (crossOrient η u.cross ξ) * Q η (msSlice l p.1 p.2 ξ) * (u.diag η p.1 : ℂ) *
            conj (crossOrient η u.cross (-p.2))).im) : ℝ) : ℂ) := by
    simp only [msDiagField, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sum,
      Complex.ofReal_ofNat]
  unfold effB
  rw [hsplit, hre, Complex.ofReal_re]
  ring

/-- `𝓑^×(u,u,u)(ξ) = (2π)^{-2d} F^×(u⁰, u¹, u^×)(ξ)`, with the library's cross field
`msCrossField` evaluated at the complexified components `u⁰, u¹`. -/
theorem effBx_self_eq (Q : Fin 2 → Multiplier d) (u : EffTriple d)
    (h0 : Integrable (u.diag 0)) (h1 : Integrable (u.diag 1)) (hx : Integrable u.cross)
    (ξ : Fin d → ℝ) :
    effBx Q u u u ξ = ((((2 * π) ^ (2 * d))⁻¹ : ℝ) : ℂ) *
      msCrossField Q (fun x ↦ (u.diag 0 x : ℂ)) (fun x ↦ (u.diag 1 x : ℂ)) u.cross ξ := by
  have hc : Integrable fun x ↦ conj (u.cross (-x)) := integrable_conj_comp_neg hx
  have hr0 : Integrable fun x ↦ (u.diag 0 x : ℂ) := h0.ofReal
  have hr1 : Integrable fun x ↦ (u.diag 1 x : ℂ) := h1.ofReal
  have hA : ∀ l : Fin 6, Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ u.cross ξ *
      ((Q 0 (msSlice l p.1 p.2 ξ) - conj (Q 1 (msSlice l p.1 p.2 ξ))) *
        conj (u.cross (-p.1)) * conj (u.cross (-p.2)))) := fun l ↦
    (integrable_sliceInt_integrand (measurable_sub_conj_bcf (Q 0) (Q 1))
      (norm_sub_conj_bcf_le (Q 0) (Q 1)) l hc hc ξ).const_mul _
  have hB : ∀ l : Fin 6, Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
      ((u.diag 1 ξ : ℂ) * Q 0 (msSlice l p.1 p.2 ξ) * (u.diag 0 p.1 : ℂ) -
        (u.diag 0 ξ : ℂ) * conj (Q 1 (msSlice l p.1 p.2 ξ)) * (u.diag 1 p.1 : ℂ)) *
        conj (u.cross (-p.2))) := fun l ↦ by
    have i0 := (integrable_sliceInt_integrand_bcf (Q 0) l hr0 hc ξ).const_mul (u.diag 1 ξ : ℂ)
    have i1 := (integrable_sliceInt_integrand (measurable_conj_bcf (Q 1))
      (norm_conj_bcf_le (Q 1)) l hr1 hc ξ).const_mul (u.diag 0 ξ : ℂ)
    refine (i0.sub i1).congr (Eventually.of_forall fun p ↦ ?_)
    simp only [Pi.sub_apply]
    ring
  have hint : (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ conj (u.cross (-p.2)) *
      (u.cross ξ * conj (u.cross (-p.1)) *
          ∑ l ∈ ({0, 1} : Finset (Fin 6)),
            (Q 0 (msSlice l p.1 p.2 ξ) - conj (Q 1 (msSlice l p.1 p.2 ξ))) +
        (u.diag 1 ξ : ℂ) * (u.diag 0 p.1 : ℂ) *
          ∑ l ∈ ({2, 3, 4, 5} : Finset (Fin 6)), Q 0 (msSlice l p.1 p.2 ξ) -
        (u.diag 0 ξ : ℂ) * (u.diag 1 p.1 : ℂ) *
          ∑ l ∈ ({2, 3, 4, 5} : Finset (Fin 6)), conj (Q 1 (msSlice l p.1 p.2 ξ)))) =
      fun p ↦ ∑ l ∈ ({0, 1} : Finset (Fin 6)), u.cross ξ *
          ((Q 0 (msSlice l p.1 p.2 ξ) - conj (Q 1 (msSlice l p.1 p.2 ξ))) *
            conj (u.cross (-p.1)) * conj (u.cross (-p.2))) +
        ∑ l ∈ ({2, 3, 4, 5} : Finset (Fin 6)),
          ((u.diag 1 ξ : ℂ) * Q 0 (msSlice l p.1 p.2 ξ) * (u.diag 0 p.1 : ℂ) -
            (u.diag 0 ξ : ℂ) * conj (Q 1 (msSlice l p.1 p.2 ξ)) * (u.diag 1 p.1 : ℂ)) *
            conj (u.cross (-p.2)) := by
    funext p
    simp only [sum_fin6_01, sum_fin6_2345]
    ring
  have hsplit : ∫ p : (Fin d → ℝ) × (Fin d → ℝ), conj (u.cross (-p.2)) *
      (u.cross ξ * conj (u.cross (-p.1)) *
          ∑ l ∈ ({0, 1} : Finset (Fin 6)),
            (Q 0 (msSlice l p.1 p.2 ξ) - conj (Q 1 (msSlice l p.1 p.2 ξ))) +
        (u.diag 1 ξ : ℂ) * (u.diag 0 p.1 : ℂ) *
          ∑ l ∈ ({2, 3, 4, 5} : Finset (Fin 6)), Q 0 (msSlice l p.1 p.2 ξ) -
        (u.diag 0 ξ : ℂ) * (u.diag 1 p.1 : ℂ) *
          ∑ l ∈ ({2, 3, 4, 5} : Finset (Fin 6)), conj (Q 1 (msSlice l p.1 p.2 ξ))) =
      ∑ l ∈ ({0, 1} : Finset (Fin 6)), u.cross ξ * (∫ p : (Fin d → ℝ) × (Fin d → ℝ),
          (Q 0 (msSlice l p.1 p.2 ξ) - conj (Q 1 (msSlice l p.1 p.2 ξ))) *
            conj (u.cross (-p.1)) * conj (u.cross (-p.2))) +
        ∑ l ∈ ({2, 3, 4, 5} : Finset (Fin 6)), ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
          ((u.diag 1 ξ : ℂ) * Q 0 (msSlice l p.1 p.2 ξ) * (u.diag 0 p.1 : ℂ) -
            (u.diag 0 ξ : ℂ) * conj (Q 1 (msSlice l p.1 p.2 ξ)) * (u.diag 1 p.1 : ℂ)) *
            conj (u.cross (-p.2)) := by
    rw [hint, integral_add (integrable_finsetSum _ fun l _ ↦ hA l)
        (integrable_finsetSum _ fun l _ ↦ hB l),
      integral_finsetSum _ fun l _ ↦ hA l, integral_finsetSum _ fun l _ ↦ hB l]
    simp only [integral_const_mul]
  unfold effBx msCrossField
  rw [hsplit, Complex.ofReal_inv, div_eq_mul_inv]
  ring

theorem ne_zero_of_sq_eq_two_pi_pow {b : ℝ} (hb2 : b ^ 2 = (2 * π) ^ (2 * d)) : b ≠ 0 := by
  rintro rfl
  have h2 : (0 : ℝ) < (2 * π) ^ (2 * d) := by positivity
  rw [zero_pow two_ne_zero] at hb2
  exact h2.ne' hb2.symm

/-- **The paper's diagonal field on a rescaled triple.** If `u^η = b ρ^η` (complexified),
`u^× = b ρ^×`, `b² = (2π)^{2d}` and `c a = 1`, then
`𝓑^η(u,u,u)(ξ) = b a Re F^η_{cQ}(ρ^η, ρ^{×,η})(ξ)`, with `F_{cQ}` the library's (MS) field for
the coefficient `c Q`. -/
theorem effB_eq_of_scaled (Q : Fin 2 → Multiplier d) (η : Fin 2) {a b c : ℝ}
    (hca : c * a = 1) (hb2 : b ^ 2 = (2 * π) ^ (2 * d)) (u : EffTriple d)
    (ρη ρx : (Fin d → ℝ) → ℂ) (hdiag : (fun x ↦ (u.diag η x : ℂ)) = b • ρη)
    (hcross : u.cross = b • ρx) (hd : Integrable (u.diag η)) (hx : Integrable u.cross)
    (ξ : Fin d → ℝ) :
    effB Q η u u u ξ =
      b * a * (msDiagField (fun η ↦ c • Q η) η ρη (crossOrient η ρx) ξ).re := by
  have hb : b ≠ 0 := ne_zero_of_sq_eq_two_pi_pow hb2
  have key : ((2 * π) ^ (2 * d))⁻¹ * b ^ 3 = b * a * c := by
    rw [← hb2, mul_assoc b a c, mul_comm a c, hca]
    field_simp
  rw [effB_self_eq Q η u hd hx ξ, hdiag, hcross, crossOrient_real_smul,
    msDiagField_real_smul_right, msDiagField_real_smul_left, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul]
  linear_combination (msDiagField Q η ρη (crossOrient η ρx) ξ).re * key

/-- **The paper's cross field on a rescaled triple** (same hypotheses as
`effB_eq_of_scaled`): `𝓑^×(u,u,u)(ξ) = b a F^×_{cQ}(ρ⁰, ρ¹, ρ^×)(ξ)`. -/
theorem effBx_eq_of_scaled (Q : Fin 2 → Multiplier d) {a b c : ℝ}
    (hca : c * a = 1) (hb2 : b ^ 2 = (2 * π) ^ (2 * d)) (u : EffTriple d)
    (ρ0 ρ1 ρx : (Fin d → ℝ) → ℂ) (hdiag0 : (fun x ↦ (u.diag 0 x : ℂ)) = b • ρ0)
    (hdiag1 : (fun x ↦ (u.diag 1 x : ℂ)) = b • ρ1) (hcross : u.cross = b • ρx)
    (h0 : Integrable (u.diag 0)) (h1 : Integrable (u.diag 1)) (hx : Integrable u.cross)
    (ξ : Fin d → ℝ) :
    effBx Q u u u ξ = ((b * a : ℝ) : ℂ) * msCrossField (fun η ↦ c • Q η) ρ0 ρ1 ρx ξ := by
  have hb : b ≠ 0 := ne_zero_of_sq_eq_two_pi_pow hb2
  have key : ((2 * π) ^ (2 * d))⁻¹ * b ^ 3 = b * a * c := by
    rw [← hb2, mul_assoc b a c, mul_comm a c, hca]
    field_simp
  rw [effBx_self_eq Q u h0 h1 hx ξ, hdiag0, hdiag1, hcross, msCrossField_real_smul_right,
    msCrossField_real_smul_left, ← mul_assoc, ← Complex.ofReal_mul, key]
  push_cast
  ring

/-! ### Solutions of (MS): the paper's notion against the library's -/

/-- **(MS), from the library's convention to the paper's.** If `(ρ', ρ^×')` solves the library's
(MS) for the coefficients `c Q` and the covariance `b⁻¹ M` on `[0, δ']`, with `M^{η,η}` real,
`c a = 1`, `a > 0` and `b² = (2π)^{2d}`, then `ρ(t) = (b Re ρ'(a t), b ρ^×'(a t))` solves the
paper's (MS) for `Q`, `M` on `[0, c δ']`. -/
theorem isMSSolution_of_isMSSolutionLib {Q : Fin 2 → Multiplier d}
    {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ} {a b c δ' : ℝ} (ha : 0 < a) (hca : c * a = 1)
    (hb2 : b ^ 2 = (2 * π) ^ (2 * d)) (hMr : ∀ η ξ, (M η η ξ).im = 0)
    {ρ' : Fin 2 → ℝ → (Fin d → ℝ) → ℂ} {ρx' : ℝ → (Fin d → ℝ) → ℂ}
    (h : IsMSSolutionLib (fun η ↦ c • Q η) (fun η η' ↦ b⁻¹ • M η η') δ' ρ' ρx') :
    IsMSSolution Q M (c * δ')
      (fun t ↦ ⟨fun η ξ ↦ b * (ρ' η (a * t) ξ).re, b • ρx' (a * t)⟩) := by
  have hb : b ≠ 0 := ne_zero_of_sq_eq_two_pi_pow hb2
  have hmaps : MapsTo (fun t ↦ a * t) (Icc 0 (c * δ')) (Icc 0 δ') := mapsTo_mul_Icc ha hca
  have hreal := h.im_eq_zero fun η ξ ↦ by simp [hMr]
  have hre : ∀ t ∈ Icc 0 (c * δ'), ∀ η,
      (fun ξ ↦ ((b * (ρ' η (a * t) ξ).re : ℝ) : ℂ)) = b • ρ' η (a * t) := by
    intro t ht η
    funext ξ
    apply Complex.ext <;> simp [hreal (a * t) (hmaps ht) η ξ]
  have hdint : ∀ t ∈ Icc 0 (c * δ'), ∀ η, Integrable fun ξ ↦ b * (ρ' η (a * t) ξ).re := by
    intro t ht η
    simpa using ((IsContinuousW1InfW11Path.integrable (h.continuous_diag η)
      (hmaps ht)).re).const_mul b
  have hxint : ∀ t ∈ Icc 0 (c * δ'), Integrable (b • ρx' (a * t)) := fun t ht ↦
    (IsContinuousW1InfW11Path.integrable h.continuous_cross (hmaps ht)).smul b
  have hlin : ∀ t, HasDerivWithinAt (fun τ : ℝ ↦ a * τ) a (Icc 0 (c * δ')) t := fun t ↦ by
    simpa using ((hasDerivAt_id' t).const_mul a).hasDerivWithinAt
  refine ⟨fun η ↦ ?_, ?_, fun η ξ ↦ ?_, ?_, fun η ξ t ht ↦ ?_, fun ξ t ht ↦ ?_⟩
  · exact IsContinuousW1InfW11Path.congr
      (IsContinuousW1InfW11Path.comp_smul (h.continuous_diag η) b hmaps) fun t ht ↦ hre t ht η
  · exact IsContinuousW1InfW11Path.comp_smul h.continuous_cross b hmaps
  · change ((b * (ρ' η (a * 0) ξ).re : ℝ) : ℂ) = M η η ξ
    rw [mul_zero, h.initial_diag η]
    apply Complex.ext <;> simp [hb, hMr]
  · change b • ρx' (a * 0) = M 0 1
    rw [mul_zero, h.initial_cross, smul_smul, mul_inv_cancel₀ hb, one_smul]
  · have hD := (h.hasDerivWithinAt_diag η ξ (a * t) (hmaps ht)).scomp t (hlin t) hmaps
    have hR := ((Complex.reCLM.hasFDerivAt (x := ρ' η (a * t) ξ)).comp_hasDerivWithinAt t
      hD).const_mul b
    convert hR using 1
    · funext τ
      simp [Function.comp_def]
    · rw [effB_eq_of_scaled Q η hca hb2 _ (ρ' η (a * t)) (ρx' (a * t)) (hre t ht η) rfl
        (hdint t ht η) (hxint t ht) ξ]
      simp [Complex.reCLM_apply]
      ring
  · have hX := ((h.hasDerivWithinAt_cross ξ (a * t) (hmaps ht)).scomp t (hlin t)
      hmaps).const_smul b
    convert hX using 1
    · funext τ
      simp [Function.comp_def]
    · rw [effBx_eq_of_scaled Q hca hb2 _ (ρ' 0 (a * t)) (ρ' 1 (a * t)) (ρx' (a * t))
        (hre t ht 0) (hre t ht 1) rfl (hdint t ht 0) (hdint t ht 1) (hxint t ht) ξ]
      simp [Complex.real_smul]
      ring

/-- **(MS), from the paper's convention to the library's** (the inverse rescaling): if `ρ` solves
the paper's (MS) for `Q`, `M` on `[0, δ]`, then `(b⁻¹ ρ(c ·), b⁻¹ ρ^×(c ·))` solves the library's
(MS) for `c Q`, `b⁻¹ M` on `[0, a δ]`. -/
theorem isMSSolutionLib_of_isMSSolution {Q : Fin 2 → Multiplier d}
    {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ} {a b c δ : ℝ} (ha : 0 < a) (hca : c * a = 1)
    (hb2 : b ^ 2 = (2 * π) ^ (2 * d)) {ρ : ℝ → EffTriple d} (h : IsMSSolution Q M δ ρ) :
    IsMSSolutionLib (fun η ↦ c • Q η) (fun η η' ↦ b⁻¹ • M η η') (a * δ)
      (fun η s ↦ b⁻¹ • fun ξ ↦ ((ρ (c * s)).diag η ξ : ℂ))
      (fun s ↦ b⁻¹ • (ρ (c * s)).cross) := by
  have hb : b ≠ 0 := ne_zero_of_sq_eq_two_pi_pow hb2
  have hc : 0 < c := by nlinarith
  have hmaps : MapsTo (fun s ↦ c * s) (Icc 0 (a * δ)) (Icc 0 δ) :=
    mapsTo_mul_Icc hc (by rw [mul_comm]; exact hca)
  have hdiag : ∀ s η, (fun x ↦ ((ρ (c * s)).diag η x : ℂ)) =
      b • b⁻¹ • fun ξ ↦ ((ρ (c * s)).diag η ξ : ℂ) := fun s η ↦ by
    rw [smul_smul, mul_inv_cancel₀ hb, one_smul]
  have hcross : ∀ s, (ρ (c * s)).cross = b • b⁻¹ • (ρ (c * s)).cross := fun s ↦ by
    rw [smul_smul, mul_inv_cancel₀ hb, one_smul]
  have hdint : ∀ s ∈ Icc 0 (a * δ), ∀ η, Integrable ((ρ (c * s)).diag η) := by
    intro s hs η
    simpa using (IsContinuousW1InfW11Path.integrable (h.continuous_diag η) (hmaps hs)).re
  have hxint : ∀ s ∈ Icc 0 (a * δ), Integrable (ρ (c * s)).cross := fun s hs ↦
    IsContinuousW1InfW11Path.integrable h.continuous_cross (hmaps hs)
  have hlin : ∀ s, HasDerivWithinAt (fun τ : ℝ ↦ c * τ) c (Icc 0 (a * δ)) s := fun s ↦ by
    simpa using ((hasDerivAt_id' s).const_mul c).hasDerivWithinAt
  have hcoef : b⁻¹ * c * b * a = 1 := by
    calc b⁻¹ * c * b * a = (b⁻¹ * b) * (c * a) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ hb, hca, one_mul]
  have hcoef' : b⁻¹ * c * (b * a) = 1 := by rw [← mul_assoc]; exact hcoef
  refine ⟨fun η ↦ ?_, ?_, fun η ↦ ?_, ?_, fun η ξ s hs ↦ ?_, fun ξ s hs ↦ ?_⟩
  · exact IsContinuousW1InfW11Path.comp_smul (h.continuous_diag η) b⁻¹ hmaps
  · exact IsContinuousW1InfW11Path.comp_smul h.continuous_cross b⁻¹ hmaps
  · funext ξ
    simp only [mul_zero, Pi.smul_apply]
    rw [h.initial_diag η ξ]
  · simp only [mul_zero, h.initial_cross]
  · have hD := (((h.hasDerivWithinAt_diag η ξ (c * s) (hmaps hs)).scomp s (hlin s)
      hmaps).ofReal_comp).const_smul b⁻¹
    convert hD using 1
    · funext τ
      simp
    · rw [effB_eq_of_scaled Q η hca hb2 _ _ _ (hdiag s η) (hcross s) (hdint s hs η)
        (hxint s hs) ξ]
      have him : (msDiagField (fun η ↦ c • Q η) η (b⁻¹ • fun ξ ↦ ((ρ (c * s)).diag η ξ : ℂ))
          (crossOrient η (b⁻¹ • (ρ (c * s)).cross)) ξ).im = 0 := by
        rw [im_msDiagField]
        simp
      apply Complex.ext
      · simp only [Complex.smul_re, Complex.ofReal_re, smul_eq_mul]
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hcoef, one_mul]
      · simp [him]
  · have hX := ((h.hasDerivWithinAt_cross ξ (c * s) (hmaps hs)).scomp s (hlin s)
      hmaps).const_smul b⁻¹
    convert hX using 1
    · funext τ
      simp [Function.comp_def]
    · rw [effBx_eq_of_scaled Q hca hb2 _ _ _ _ (hdiag s 0) (hdiag s 1) (hcross s)
        (hdint s hs 0) (hdint s hs 1) (hxint s hs) ξ]
      simp only [Complex.real_smul, ← mul_assoc]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hcoef', Complex.ofReal_one, one_mul]


end WaveTurbulence
