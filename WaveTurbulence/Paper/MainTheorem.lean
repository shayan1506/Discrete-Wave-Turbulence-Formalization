/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.Paper.Statement
public import WaveTurbulence.Paper.Bridge
public import WaveTurbulence.Paper.MainTheoremLib

/-!
# Theorem 1.1 (the main theorem) in the paper's convention

`mainTheorem` is Theorem 1.1 of the paper (Section 1.2.3), stated exactly in the paper's
convention through the definitions of `WaveTurbulence.Paper.Statement`. The statement
`WaveTurbulence.Frozen.main_theorem` of `WaveTurbulence/Frozen/MainTheorem.lean` is proved by it.

`mainTheorem` is proved from `mainTheoremLib`, the corresponding theorem in the library's convention
(the torus `(ℝ/2πLℤ)^d`, frequencies `n/L`, spatial measure `(2π)^{-d}` times Lebesgue measure), by
an exact rescaling at the library box `L' = L / (2π)`:

* `mainTheoremLib` is applied to `Q' = (2π)^{-1/β} Q` and `M' = (2π)^{-d} M`
  (`WaveTurbulence.Paper.Bridge`);
* (qNLS): `IsQNLSSolution (L'^{-1/β}) Q' = IsQNLSSolution (L^{-1/β}) Q` and
  `δ' L'^{1/β} = δ L^{1/β}` with `δ = (2π)^{-1/β} δ'`;
* the modes `fourierHatL = (2π)^{d/2} fourierHat` have the covariance `M` iff the library modes
  have `M'`;
* (MS): `ρ(t) = (2π)^d ρ'((2π)^{1/β} t)` (real part on the diagonal), with uniqueness through the
  inverse rescaling;
* rates: with the constants `ν'`, `Λ'`, `L₀'` of `mainTheoremLib`, `ν(A) = ν'(A + 1)`,
  `Λ = (2π)^{d+1} max(Λ', 0)` and `L₀(A) = max(1, 2π L₀'(A + 1), (2π)^{A+1})`, so that
  `L'^{-(A+1)} ≤ L^{-A}` and `(2π)^d L'^{-ν} ≤ (2π)^{d+1} L^{-ν}` (`ν ≤ 1`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal ComplexConjugate Real
open MeasureTheory Filter Topology Set

set_option autoImplicit false

namespace WaveTurbulence

open Torus

/-- `(L/(2π))^{-ν} ≤ 2π L^{-ν}` for `ν ≤ 1`. -/
theorem rpow_div_two_pi_neg_le {L ν : ℝ} (hL : 0 < L) (hν1 : ν ≤ 1) :
    (L / (2 * π)) ^ (-ν) ≤ 2 * π * L ^ (-ν) := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have h2π1 : (1 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
  rw [Real.div_rpow hL.le h2π.le, Real.rpow_neg h2π.le, div_inv_eq_mul, mul_comm]
  gcongr
  calc (2 * π) ^ ν ≤ (2 * π) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2π1 hν1
    _ = 2 * π := Real.rpow_one _

/-- The rate constant: `b Λ' (L/(2π))^{-ν} ≤ 2π b max(Λ', 0) L^{-ν}` for `b ≥ 0`, `ν ≤ 1`. -/
theorem mul_rpow_div_two_pi_neg_le {b Λ' L ν : ℝ} (hb : 0 ≤ b) (hL : 0 < L) (hν1 : ν ≤ 1) :
    b * (Λ' * (L / (2 * π)) ^ (-ν)) ≤ b * (2 * π) * max Λ' 0 * L ^ (-ν) := by
  have h1 := rpow_div_two_pi_neg_le hL hν1
  have h0 : 0 ≤ (L / (2 * π)) ^ (-ν) := Real.rpow_nonneg (by positivity) _
  calc b * (Λ' * (L / (2 * π)) ^ (-ν)) ≤ b * (max Λ' 0 * (L / (2 * π)) ^ (-ν)) := by
        gcongr
        exact le_max_left _ _
    _ ≤ b * (max Λ' 0 * (2 * π * L ^ (-ν))) := by gcongr
    _ = b * (2 * π) * max Λ' 0 * L ^ (-ν) := by ring

/-- The probability bound: `(L/(2π))^{-(A+1)} ≤ L^{-A}` when `(2π)^{A+1} ≤ L`. -/
theorem rpow_div_two_pi_neg_succ_le {L A : ℝ} (hL : 0 < L) (hLA : (2 * π) ^ (A + 1) ≤ L) :
    (L / (2 * π)) ^ (-(A + 1)) ≤ L ^ (-A) := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have heq : (L / (2 * π)) ^ (-(A + 1)) = L ^ (-A) * ((2 * π) ^ (A + 1) / L) := by
    rw [Real.div_rpow hL.le h2π.le, Real.rpow_neg h2π.le, div_inv_eq_mul,
      show -(A + 1) = -A + -1 by ring, Real.rpow_add hL, Real.rpow_neg_one]
    field_simp
  rw [heq]
  calc L ^ (-A) * ((2 * π) ^ (A + 1) / L) ≤ L ^ (-A) * 1 := by
        gcongr
        exact (div_le_one hL).2 hLA
    _ = L ^ (-A) := mul_one _

/-- **Theorem 1.1 (main result)**, in the paper's convention. It proves
`WaveTurbulence.Frozen.main_theorem`. -/
theorem mainTheorem {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β) :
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
  obtain ⟨ν', hν', H⟩ := mainTheoremLib (d := d) (by omega) hβ
  have hdA : ∀ A : ℝ, 2 * (d : ℝ) < A → 0 < A + 1 := fun A hA ↦ by
    have : (0 : ℝ) ≤ 2 * d := by positivity
    linarith
  refine ⟨fun A ↦ ν' (A + 1), fun A hA ↦ (hν' (A + 1) (hdA A hA)).1, ?_⟩
  intro s hs Q hQint hQlip M hMB hMr R hR hM
  have h2π : (0 : ℝ) < 2 * π := by positivity
  -- the constants of the rescaling
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = (2 * π) ^ (1 / β) := ⟨_, rfl⟩
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = (2 * π) ^ (-1 / β) := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b : ℝ, b = (2 * π) ^ d := ⟨_, rfl⟩
  have ha : 0 < a := ha_def ▸ Real.rpow_pos_of_pos h2π _
  have hc : 0 < c := hc_def ▸ Real.rpow_pos_of_pos h2π _
  have hb : 0 < b := hb_def ▸ pow_pos h2π d
  have hca : c * a = 1 := by
    rw [hc_def, ha_def, ← Real.rpow_add h2π, show -1 / β + 1 / β = 0 by ring, Real.rpow_zero]
  have hb2 : b ^ 2 = (2 * π) ^ (2 * d) := by rw [hb_def, ← pow_mul, mul_comm d 2]
  have hsq : ((2 * π) ^ ((d : ℝ) / 2)) ^ 2 = b := by
    rw [sq, ← Real.rpow_add h2π, add_halves, Real.rpow_natCast, hb_def]
  -- the data of `mainTheoremLib`: `Q' = c Q`, `M' = b⁻¹ M`
  have hQ'int : ∀ η, Integrable fun p ↦ (c • Q η) p := fun η ↦
    ((hQint η).smul c).congr (Eventually.of_forall fun p ↦ by simp)
  have hQ'lip : ∀ η, ∃ K, LipschitzWith K fun p ↦ (c • Q η) p := fun η ↦ by
    obtain ⟨K, hK⟩ := hQlip η
    refine ⟨‖c‖₊ * K, ?_⟩
    have h1 := (lipschitzWith_smul c).comp hK
    convert h1 using 1
    funext p
    simp
  have hM'B : ∀ η η', MemW1InfW11 (b⁻¹ • M η η') := fun η η' ↦ (hMB η η').const_smul b⁻¹
  have hM'R : ∀ η η' ξ, R ^ 2 < sqNorm ξ → (b⁻¹ • M η η') ξ = 0 := fun η η' ξ hξ ↦ by
    simp [hM η η' ξ hξ]
  obtain ⟨δ', hδ', Λ', ρ', ρx', ⟨hMS, hMSu⟩, H2⟩ :=
    H s hs (fun η ↦ c • Q η) hQ'int hQ'lip (fun η η' ↦ b⁻¹ • M η η') hM'B R hR hM'R
  refine ⟨c * δ', mul_pos hc hδ', (2 * π) ^ (d + 1) * max Λ' 0,
    fun t ↦ ⟨fun η ξ ↦ b * (ρ' η (a * t) ξ).re, b • ρx' (a * t)⟩,
    ⟨isMSSolution_of_isMSSolutionLib ha hca hb2 hMr hMS, ?_⟩, ?_⟩
  · -- (ii), uniqueness: the inverse rescaling and the uniqueness in `mainTheoremLib`
    intro ρ₂ hρ₂ t ht
    have h₂ := isMSSolutionLib_of_isMSSolution ha hca hb2 hρ₂
    have hδ : a * (c * δ') = δ' := by rw [← mul_assoc, mul_comm a c, hca, one_mul]
    rw [hδ] at h₂
    obtain ⟨hd2, hx2⟩ := hMSu _ _ h₂ (a * t) (mapsTo_mul_Icc ha hca ht)
    have hcat : c * (a * t) = t := by rw [← mul_assoc, hca, one_mul]
    simp only [hcat] at hd2 hx2
    refine EffTriple.ext (funext fun η ↦ funext fun ξ ↦ ?_) ?_
    · have h3 := congrFun (hd2 η) ξ
      simp only [Pi.smul_apply, Complex.real_smul] at h3
      change (ρ₂ t).diag η ξ = b * (ρ' η (a * t) ξ).re
      rw [← h3, Complex.re_ofReal_mul, Complex.ofReal_re, ← mul_assoc, mul_inv_cancel₀ hb.ne',
        one_mul]
    · change (ρ₂ t).cross = b • ρx' (a * t)
      rw [← hx2, smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
  · intro A hA
    have hA0 := hdA A hA
    obtain ⟨-, hν1⟩ := hν' (A + 1) hA0
    obtain ⟨L₀', -, H3⟩ := H2 (A + 1) hA0
    refine ⟨max 1 (max (2 * π * L₀') ((2 * π) ^ (A + 1))), le_max_left _ _, ?_⟩
    intro L hL _ Ω _ P fIni hG
    have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
    have hL0 : 0 < L := by linarith
    have hLL' : L / (2 * π) ≥ L₀' := by
      rw [ge_iff_le, le_div_iff₀ h2π]
      have h1 := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
      linarith
    have hLA : (2 * π) ^ (A + 1) ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
    -- the Gaussian data in the library's convention
    have hG' : IsGaussianInitialData P (L / (2 * π)) (fun k η ω ↦ fourierHat (fIni ω η) k)
        (fun η η' ↦ b⁻¹ • M η η') := by
      refine IsGaussianInitialData.of_real_smul hG ((2 * π) ^ ((d : ℝ) / 2))⁻¹
        (fun k η ω ↦ ?_) (fun η η' ξ ↦ ?_)
      · rw [fourierHatL_eq, ← mul_assoc, ← Complex.ofReal_mul,
          inv_mul_cancel₀ (Real.rpow_pos_of_pos h2π _).ne', Complex.ofReal_one, one_mul]
      · rw [Pi.smul_apply, Complex.real_smul, inv_pow, hsq]
    obtain ⟨E, f, hE, hPE, hq, hiii⟩ := H3 (L / (2 * π)) hLL' P fIni hG'
    refine ⟨E, f, hE, ?_, ?_, ?_⟩
    · -- (i), the probability of the event
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) hPE
      have h1 := rpow_div_two_pi_neg_succ_le hL0 hLA
      linarith
    · -- (i), (qNLS): the same equation, with `ε = L^{-1/β}` and the horizon `δ L^{1/β}`
      intro ω hω
      obtain ⟨h1, h2⟩ := hq ω hω
      have hε : (L / (2 * π)) ^ (-1 / β) * c = L ^ (-1 / β) := by
        rw [Real.div_rpow hL0.le h2π.le, ← hc_def, div_mul_cancel₀ _ hc.ne']
      have hT : δ' * (L / (2 * π)) ^ (1 / β) = c * δ' * L ^ (1 / β) := by
        rw [Real.div_rpow hL0.le h2π.le, ← ha_def, eq_inv_of_mul_eq_one_left hca,
          div_eq_mul_inv]
        ring
      rw [hT, isQNLSSolution_real_smul, hε] at h1
      refine ⟨h1, fun g hg ↦ ?_⟩
      have h3 := h2 g (by rw [hT, isQNLSSolution_real_smul, hε]; exact hg)
      rwa [hT] at h3
    · -- (iii)
      intro t ht n
      obtain ⟨hdiag, hxint, hxbd⟩ := hiii (a * t) (mapsTo_mul_Icc ha hca ht) n
      have htime : (L / (2 * π)) ^ (1 / β) * (a * t) = L ^ (1 / β) * t := by
        rw [Real.div_rpow hL0.le h2π.le, ← ha_def]
        field_simp
      simp only [htime] at hdiag hxint hxbd
      have hsc : ∀ u : Sobolev d (L / (2 * π)) s hs,
          ‖fourierHatL L u n‖ ^ 2 = b * ‖fourierHat u n‖ ^ 2 := fun u ↦ by
        rw [fourierHatL_eq, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg h2π.le _), mul_pow, hsq]
      have hscx : ∀ u v : Sobolev d (L / (2 * π)) s hs,
          fourierHatL L u n * conj (fourierHatL L v n) =
            (b : ℂ) * (fourierHat u n * conj (fourierHat v n)) := fun u v ↦ by
        rw [fourierHatL_eq, fourierHatL_eq, map_mul, Complex.conj_ofReal, ← hsq]
        push_cast
        ring
      have hrate : b * (Λ' * (L / (2 * π)) ^ (-ν' (A + 1))) ≤
          (2 * π) ^ (d + 1) * max Λ' 0 * L ^ (-ν' (A + 1)) := by
        calc b * (Λ' * (L / (2 * π)) ^ (-ν' (A + 1)))
            ≤ b * (2 * π) * max Λ' 0 * L ^ (-ν' (A + 1)) :=
              mul_rpow_div_two_pi_neg_le hb.le hL0 hν1
          _ = (2 * π) ^ (d + 1) * max Λ' 0 * L ^ (-ν' (A + 1)) := by rw [hb_def, pow_succ]
      have hw : 0 ≤ (1 + sqNorm (freq (L / (2 * π)) n)) ^ s :=
        Real.rpow_nonneg (one_add_sqNorm_pos _).le _
      have hfun : ∀ η ω,
          E.indicator (fun ω ↦ ‖fourierHatL L (f ω η (L ^ (1 / β) * t)) n‖ ^ 2) ω =
            b * E.indicator (fun ω ↦ ‖fourierHat (f ω η (L ^ (1 / β) * t)) n‖ ^ 2) ω := by
        intro η ω
        by_cases hω : ω ∈ E <;> simp [hω, hsc]
      have hfunx : ∀ ω,
          E.indicator (fun ω ↦ fourierHatL L (f ω 0 (L ^ (1 / β) * t)) n *
              conj (fourierHatL L (f ω 1 (L ^ (1 / β) * t)) n)) ω =
            (b : ℂ) * E.indicator (fun ω ↦ fourierHat (f ω 0 (L ^ (1 / β) * t)) n *
              conj (fourierHat (f ω 1 (L ^ (1 / β) * t)) n)) ω := by
        intro ω
        by_cases hω : ω ∈ E <;> simp [hω, hscx]
      refine ⟨fun η ↦ ⟨?_, ?_⟩, ?_, ?_⟩
      · exact ((hdiag η).1.const_mul b).congr (Eventually.of_forall fun ω ↦ (hfun η ω).symm)
      · obtain ⟨-, hbd⟩ := hdiag η
        simp only [hfun η, integral_const_mul]
        have key : ∀ (I : ℝ) (z : ℂ), |b * I - b * z.re| ≤ b * ‖(I : ℂ) - z‖ := by
          intro I z
          rw [← mul_sub, abs_mul, abs_of_pos hb]
          gcongr
          calc |I - z.re| = |((I : ℂ) - z).re| := by simp
            _ ≤ ‖(I : ℂ) - z‖ := Complex.abs_re_le_norm _
        refine le_trans ?_ hrate
        refine le_trans (mul_le_mul_of_nonneg_left (key _ _) hw) ?_
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left hbd hb.le
      · exact (hxint.const_mul (b : ℂ)).congr (Eventually.of_forall fun ω ↦ (hfunx ω).symm)
      · simp only [hfunx, integral_const_mul]
        rw [Pi.smul_apply, Complex.real_smul, ← mul_sub, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hb.le, mul_left_comm]
        exact le_trans (mul_le_mul_of_nonneg_left hxbd hb.le) hrate

end WaveTurbulence
