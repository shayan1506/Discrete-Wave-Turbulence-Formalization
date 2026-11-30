/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.DysonSobolevTime

/-!
# Joint measurability of the Fourier modes of the Dyson coefficients

This file provides the measurability needed to apply Tonelli's theorem in `(t, ω)` in the
library's proof of Corollary 3.17 (Dyson Sobolev bounds) of the paper.

On the event where the modes outside `B_R` vanish (full measure), for all times `s ≥ 0` the
Fourier coefficients of the Dyson coefficients and of the integrand of the recursion are given by
polynomials of the modes whose coefficients are continuous in `s`. Hence:

* `continuous_detTerm`, `continuous_polyF`: joint continuity of the polynomial representation;
* `fourierHat_signedDysonCoeff_eq_polyF`: the representation on the good event, for all `s ≥ 0`;
* `aemeasurable_modeT_sq`, `aemeasurable_modeD_sq`: `(ω, t) ↦ |F̂_r(ε^{-1}t,k)|²` and
  `(ω, t) ↦ |∂_t F̂_{n+1}(ε^{-1}t,k)|²` are a.e.-measurable for `P ⊗ dt|_{(0,δ]}`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open MeasureTheory ProbabilityTheory Finset Torus LabelledTree WienerAlgebra Hyper
open scoped ENNReal

variable {d : ℕ}

/-! ### Continuity in time of the polynomial representation -/

theorem continuous_detTerm (L : ℝ) (Q : Fin 2 → Multiplier d) (T : LabelledTree)
    (κ : Decoration d T) : Continuous fun s ↦ detTerm L Q T s κ := by
  have h := continuous_timeIntegral T (g := fun v ↦ nodePhase L T κ v)
    (fun v ↦ continuous_nodePhase T κ v) (fun v s ↦ (norm_nodePhase T κ v s).le)
  exact continuous_const.mul h

variable {L : ℝ} [hL : Fact (0 < L)]

omit hL in
theorem continuous_signedLin (R : ℝ) (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ) :
    Continuous fun x ↦ signedLin L R η ι k x :=
  (continuous_polyBounded_of_mem (signedLin_mem L R η ι k)).1

theorem continuous_polyF (ε R : ℝ) (Q : Fin 2 → Multiplier d) (r : ℕ) (η : Fin 2) (ι : ℤˣ)
    (k : Fin d → ℤ) :
    Continuous fun p : ℝ × (Fin (nModes L R d) → ℝ) ↦ polyF ε L R Q r η ι p.1 k p.2 := by
  unfold polyF
  refine continuous_finsetSum _ fun T _ ↦ continuous_const.mul ?_
  refine continuous_finsetSum _ fun κ _ ↦ ?_
  exact ((continuous_detTerm L Q T.1 κ).comp continuous_fst).mul
    (continuous_finsetProd _ fun l _ ↦ (continuous_signedLin R _ _ _).comp continuous_snd)

/-! ### The representation on the good event -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ}

/-- The real coordinates of the modes of the data at `ω`. -/
abbrev modeVec (R : ℝ) (fIni : Ω → Fin 2 → WienerAlgebra d L) (ω : Ω) :
    Fin (nModes L R d) → ℝ :=
  fun i ↦ modeFamily L R (fun k η ω ↦ fourierHat (fIni ω η) k) i ω

theorem fourierHat_signedDysonCoeff_eq_polyF (ε : ℝ) (Q : Fin 2 → Multiplier d) {R : ℝ}
    (hR : 0 < R) (fIni : Ω → Fin 2 → WienerAlgebra d L) (ω : Ω)
    (hzero : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode (fIni ω) η ι k = 0)
    (r : ℕ) (η : Fin 2) (ι : ℤˣ) {s : ℝ} (hs : 0 ≤ s) (k : Fin d → ℤ) :
    fourierHat (signedDysonCoeff ε Q (fIni ω) r η ι s) k =
      polyF ε L R Q r η ι s k (modeVec R fIni ω) := by
  rw [fourierHat_signedDysonCoeff_eq_sum ε Q (fIni ω) hzero r η ι hs k]
  unfold polyF
  refine sum_congr rfl fun T _ ↦ congrArg (treeConst (d := d) (L := L) ε r T.1 * ·) ?_
  refine sum_congr rfl fun κ hκ ↦ ?_
  rw [decoratedTerm_eq_detTerm_mul]
  refine congrArg (detTerm L Q T.1 s κ * ·) ?_
  unfold leafProd
  refine prod_congr rfl fun l _ ↦ ?_
  exact (signedLin_family hL.out hR.le ((mem_decoFinset.mp hκ).1 l) _ _ ω).symm

/-! ### Joint measurability -/

/-- The Fourier mode `t ↦ \widehat{F_r^η}(ε^{-1}t, k)` of the data at `ω`. -/
abbrev modeT (ε : ℝ) (Q : Fin 2 → Multiplier d) (fIni : Ω → Fin 2 → WienerAlgebra d L) (r : ℕ)
    (η : Fin 2) (k : Fin d → ℤ) (ω : Ω) (t : ℝ) : ℂ :=
  fourierHat (dysonCoeff ε Q (fIni ω) r η (ε⁻¹ * t)) k

theorem aemeasurable_modeT_sq (ε : ℝ) (hε : 0 < ε) (Q : Fin 2 → Multiplier d) {R : ℝ}
    (hR : 0 < R) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M) (r : ℕ)
    (η : Fin 2) (k : Fin d → ℤ) (δ : ℝ) :
    AEMeasurable (fun p : Ω × ℝ ↦ ENNReal.ofReal (‖modeT ε Q fIni r η k p.1 p.2‖ ^ 2))
      (P.prod (volume.restrict (Set.Ioc 0 δ))) := by
  set ν : Measure ℝ := volume.restrict (Set.Ioc 0 δ)
  have hXm : AEMeasurable (modeVec R fIni) P := (hdata.hasGaussianLaw_modeFamily R).aemeasurable
  have hpair : AEMeasurable (fun p : Ω × ℝ ↦ (ε⁻¹ * p.2, modeVec R fIni p.1)) (P.prod ν) :=
    (measurable_snd.const_mul _).aemeasurable.prodMk
      (hXm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
  have hG : AEMeasurable (fun p : Ω × ℝ ↦
      ENNReal.ofReal (‖polyF ε L R Q r η 1 (ε⁻¹ * p.2) k (modeVec R fIni p.1)‖ ^ 2))
      (P.prod ν) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((((continuous_polyF ε R Q r η 1 k).measurable.comp_aemeasurable hpair).norm).pow_const 2)
  refine hG.congr ?_
  have hgood := hdata.ae_signedMode_eq_zero hL.out hR.le hM
  have h1 := Measure.quasiMeasurePreserving_fst (μ := P) (ν := ν) |>.ae hgood
  have h2 : ∀ᵐ p ∂(P.prod ν), p.2 ∈ Set.Ioc 0 δ :=
    Measure.quasiMeasurePreserving_snd (μ := P) (ν := ν) |>.ae
      (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [h1, h2] with p hp1 hp2
  have hzero : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode (fIni p.1) η ι k = 0 := fun η ι k hk ↦ hp1 η ι k hk
  have hs : 0 ≤ ε⁻¹ * p.2 := mul_nonneg (inv_nonneg.mpr hε.le) hp2.1.le
  have := fourierHat_signedDysonCoeff_eq_polyF ε Q hR fIni p.1 hzero r η 1 hs k
  rw [signedDysonCoeff, signConjugate_one] at this
  simp only [modeT, this]

/-- The time derivative `t ↦ ∂_t \widehat{F_{n+1}^η}(ε^{-1}t, k)` of the data at `ω`. -/
abbrev modeD (ε : ℝ) (Q : Fin 2 → Multiplier d) (fIni : Ω → Fin 2 → WienerAlgebra d L) (n : ℕ)
    (η : Fin 2) (k : Fin d → ℤ) (ω : Ω) (t : ℝ) : ℂ :=
  ε⁻¹ • fourierHat (dysonIntegrand ε Q (fIni ω) n η (ε⁻¹ * t)) k

/-- The polynomial summand of the recursion. -/
def summandP (ε R : ℝ) (Q : Fin 2 → Multiplier d) (η : Fin 2) (k : Fin d → ℤ)
    (m : Fin 5 → ℕ) (p : Fin 5 → Fin d → ℤ) (s : ℝ) (x : Fin (nModes L R d) → ℝ) : ℂ :=
  Complex.exp (Complex.I * (((1 : ℤˣ) : ℤ) : ℂ) * s *
      resonanceFactor (freq L k) fun i ↦ freq L (p i)) *
    signedMultiplier (Q η) 1 (fun i ↦ freq L (p i)) *
      ∏ i, polyF ε L R Q (m i) (childColour η i) (childSign 1 i) s (p i) x

theorem continuous_summandP (ε R : ℝ) (Q : Fin 2 → Multiplier d) (η : Fin 2) (k : Fin d → ℤ)
    (m : Fin 5 → ℕ) (p : Fin 5 → Fin d → ℤ) :
    Continuous fun q : ℝ × (Fin (nModes L R d) → ℝ) ↦ summandP ε R Q η k m p q.1 q.2 := by
  unfold summandP
  refine (Continuous.mul ?_ continuous_const).mul
    (continuous_finsetProd _ fun i _ ↦ continuous_polyF (L := L) ε R Q _ _ _ _)
  exact Complex.continuous_exp.comp (by fun_prop)

theorem aemeasurable_modeD_sq (ε : ℝ) (hε : 0 < ε) (Q : Fin 2 → Multiplier d) {R : ℝ}
    (hR : 0 < R) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M) (n : ℕ)
    (η : Fin 2) (k : Fin d → ℤ) (δ : ℝ) :
    AEMeasurable (fun p : Ω × ℝ ↦ ENNReal.ofReal (‖modeD ε Q fIni n η k p.1 p.2‖ ^ 2))
      (P.prod (volume.restrict (Set.Ioc 0 δ))) := by
  set ν : Measure ℝ := volume.restrict (Set.Ioc 0 δ)
  set G : ℝ × (Fin (nModes L R d) → ℝ) → ℂ := fun q ↦ ε⁻¹ • ∑ m ∈ Nat.antidiagonalTuple 5 n,
      -(Complex.I * (((1 : ℤˣ) : ℤ) : ℂ) * ε) / (L : ℂ) ^ (2 * d) *
        ∑ p ∈ Pset ⌈R * L⌉ m k, summandP (L := L) ε R Q η k m p q.1 q.2 with hGdef
  have hGc : Continuous G := by
    exact (continuous_finsetSum _ fun m _ ↦ continuous_const.mul
      (continuous_finsetSum _ fun p _ ↦ continuous_summandP (L := L) ε R Q η k m p)).const_smul ε⁻¹
  have hXm : AEMeasurable (modeVec R fIni) P := (hdata.hasGaussianLaw_modeFamily R).aemeasurable
  have hpair : AEMeasurable (fun p : Ω × ℝ ↦ (ε⁻¹ * p.2, modeVec R fIni p.1)) (P.prod ν) :=
    (measurable_snd.const_mul _).aemeasurable.prodMk
      (hXm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
  have hG : AEMeasurable (fun p : Ω × ℝ ↦
      ENNReal.ofReal (‖G (ε⁻¹ * p.2, modeVec R fIni p.1)‖ ^ 2)) (P.prod ν) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (((hGc.measurable.comp_aemeasurable hpair).norm).pow_const 2)
  refine hG.congr ?_
  have hgood := hdata.ae_signedMode_eq_zero hL.out hR.le hM
  have h1 := Measure.quasiMeasurePreserving_fst (μ := P) (ν := ν) |>.ae hgood
  have h2 : ∀ᵐ p ∂(P.prod ν), p.2 ∈ Set.Ioc 0 δ :=
    Measure.quasiMeasurePreserving_snd (μ := P) (ν := ν) |>.ae
      (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [h1, h2] with p hp1 hp2
  have hzero : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode (fIni p.1) η ι k = 0 := fun η ι k hk ↦ hp1 η ι k hk
  have hs : 0 ≤ ε⁻¹ * p.2 := mul_nonneg (inv_nonneg.mpr hε.le) hp2.1.le
  have hrep : fourierHat (dysonIntegrand ε Q (fIni p.1) n η (ε⁻¹ * p.2)) k =
      ∑ m ∈ Nat.antidiagonalTuple 5 n,
        -(Complex.I * (((1 : ℤˣ) : ℤ) : ℂ) * ε) / (L : ℂ) ^ (2 * d) *
          ∑ q ∈ Pset ⌈R * L⌉ m k, summandP ε R Q η k m q (ε⁻¹ * p.2) (modeVec R fIni p.1) := by
    rw [fourierHat_dysonIntegrand_eq_finite ε Q (fIni p.1) hzero n η hs k]
    refine sum_congr rfl fun m _ ↦ congrArg _ (sum_congr rfl fun q _ ↦ ?_)
    unfold signedOperatorSummand summandP
    congr 1
    refine prod_congr rfl fun i _ ↦ ?_
    exact fourierHat_signedDysonCoeff_eq_polyF ε Q hR fIni p.1 hzero _ _ _ hs _
  simp only [modeD, hrep, hGdef]

end WaveTurbulence
