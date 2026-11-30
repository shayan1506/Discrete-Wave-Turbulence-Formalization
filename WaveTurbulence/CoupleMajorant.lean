/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.CutRankDichotomy
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The contour majorant of the ordered couple terms

The bounds (3.9) and (3.35) on the ordered couple terms `J_C^{<'}` of eq. (3.8), used in the proof
of Proposition 3.16, with explicit constants.

With `ν = n/δ`, the integrand of `J_C^{<'}` has norm
`|ν - iξ|^{-1} ∏_𝔫 |Q_𝔫| / |ν - i(ξ + ε^{-1} ω_𝔫(<'))| = |ν - iξ|^{-1} ∏_𝔫 A_𝔫(κ, ξ)`.
For `0 ≤ t ≤ δ` this gives the following bound (`norm_orderedCoupleTerm_le`): if
`∫⁻ ∑_{κ ∈ 𝒟_{k,R}} |ν - iξ|^{-1} ∏_𝔫 A_𝔫(κ, ξ) dξ ≤ B₀`, then
`|J_C^{<'}(ε^{-1}t, k)| ≤ (e^n / 2π) B_M^{2n+1} L^{-2nd} B₀`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree Finset Torus MeasureTheory

namespace Couple

variable (C : Couple) {d : ℕ}

/-- The integrand `|ν - iξ|^{-1} ∏_𝔫 A_𝔫(κ, ξ)` of the contour majorant. -/
def majorant (e : Fin (Fintype.card C.Node) ≃ C.Node) (L ε ν : ℝ) (Q : Fin 2 → Multiplier d)
    (κ : C.Decoration d) (ξ : ℝ) : ℝ :=
  ‖(ν : ℂ) - Complex.I * (ξ : ℂ)‖⁻¹ * ∏ w, C.nodeFactor e L ε ν ξ Q (C.vtxWave κ) w

variable {C}

theorem majorant_nonneg (e : Fin (Fintype.card C.Node) ≃ C.Node) (L ε ν : ℝ)
    (Q : Fin 2 → Multiplier d) (κ : C.Decoration d) (ξ : ℝ) : 0 ≤ C.majorant e L ε ν Q κ ξ :=
  mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
    (prod_nonneg fun _ _ ↦ nodeFactor_nonneg _ _ _ _ _ _ _)

theorem continuous_majorant (e : Fin (Fintype.card C.Node) ≃ C.Node) (L ε : ℝ) {ν : ℝ}
    (hν : 0 < ν) (Q : Fin 2 → Multiplier d) (κ : C.Decoration d) :
    Continuous (C.majorant e L ε ν Q κ) := by
  unfold majorant nodeFactor
  refine Continuous.mul ?_ (continuous_finsetProd _ fun _ _ ↦ ?_)
  · exact Continuous.inv₀
      (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).norm
      fun ξ ↦ (norm_resolvent_pos hν ξ).ne'
  · exact continuous_const.div
      (continuous_const.sub (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.add continuous_const)))).norm
      fun ξ ↦ (norm_resolvent_pos hν _).ne'

/-- **The contour majorant** (eqs. (3.9) and (3.35)). -/
theorem norm_orderedCoupleTerm_le (e : Fin (Fintype.card C.Node) ≃ C.Node) {δ : ℝ} (hδ : 0 < δ)
    {t : ℝ} (ht : t ≤ δ) {L : ℝ} (hL : 0 < L) {R : ℝ} (hR : 0 ≤ R) {BM : ℝ}
    {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ} (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) (ε : ℝ) (Q : Fin 2 → Multiplier d)
    (k : Fin d → ℤ) (hn : 1 ≤ Fintype.card C.Node) {B₀ : ℝ} (hB₀0 : 0 ≤ B₀)
    (hB₀ : ∫⁻ ξ, ∑ κ ∈ C.boundedDecos L R k,
      ENNReal.ofReal (C.majorant e L ε (Fintype.card C.Node / δ) Q κ.1 ξ) ≤ ENNReal.ofReal B₀) :
    ‖C.orderedCoupleTerm ε L δ Q M t k e‖ ≤
      Real.exp (Fintype.card C.Node) / (2 * Real.pi) * BM ^ (2 * Fintype.card C.Node + 1) *
        ((L ^ (2 * Fintype.card C.Node * d))⁻¹ * B₀) := by
  have hBM : 0 ≤ BM := (norm_nonneg _).trans (hMb 0 0 0)
  have hν : (0 : ℝ) < Fintype.card C.Node / δ := div_pos (by exact_mod_cast hn) hδ
  set f : C.Decorations d k → ℂ := fun κ ↦ (∏ v : C.Node, C.nodeWeight L Q κ.1 v) *
      (∫ ξ : ℝ, Complex.exp (-Complex.I * ξ * t) / (((Fintype.card C.Node / δ : ℝ) : ℂ) -
          Complex.I * ξ) *
        ∏ v, 1 / (((Fintype.card C.Node / δ : ℝ) : ℂ) -
          Complex.I * (ξ + (ε⁻¹ : ℝ) * C.tailPhase L κ.1 e v))) *
      ∏ l : C.PosLeaf, M (C.leafColour l.1) (C.leafColour (C.σ l.1)) (freq L (κ.1 l))
  have hzero : ∀ κ ∉ C.boundedDecos L R k, f κ = 0 := by
    intro κ hκ
    rw [Couple.boundedDecos, mem_subtype, Fintype.mem_piFinset] at hκ
    simp only [not_forall] at hκ
    obtain ⟨l, hl⟩ := hκ
    refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ l) (hM _ _ _ ?_))
    rw [mem_ballFinset hL hR] at hl
    exact lt_of_not_ge hl
  have hterm : C.orderedCoupleTerm ε L δ Q M t k e =
      (-Complex.I / (L : ℂ) ^ (2 * d)) ^ Fintype.card C.Node *
        ((Real.exp (Fintype.card C.Node * t / δ) / (2 * Real.pi) : ℝ) : ℂ) *
        (∏ v : C.Node, ((C.nodeSign v : ℤ) : ℂ)) * ∑ κ ∈ C.boundedDecos L R k, f κ := by
    rw [orderedCoupleTerm]
    congr 1
    exact tsum_eq_sum (s := C.boundedDecos L R k) fun κ hκ ↦ hzero κ hκ
  have hpre : ‖(-Complex.I / (L : ℂ) ^ (2 * d)) ^ Fintype.card C.Node‖ =
      (L ^ (2 * Fintype.card C.Node * d))⁻¹ := by
    rw [norm_pow, norm_div, norm_neg, Complex.norm_I, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hL.le, one_div, inv_pow, ← pow_mul]
    congr 2
    ring
  have hsign : ‖∏ v : C.Node, ((C.nodeSign v : ℤ) : ℂ)‖ = 1 := by
    rw [norm_prod]
    exact prod_eq_one fun v _ ↦ norm_units_int_cast _
  have hexp : ‖((Real.exp (Fintype.card C.Node * t / δ) / (2 * Real.pi) : ℝ) : ℂ)‖ ≤
      Real.exp (Fintype.card C.Node) / (2 * Real.pi) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
    rw [mul_div_assoc]
    have : t / δ ≤ 1 := (div_le_one hδ).mpr ht
    have h0 : (0 : ℝ) ≤ Fintype.card C.Node := Nat.cast_nonneg _
    nlinarith
  -- each summand
  have hpt : ∀ κ : C.Decorations d k, ∀ ξ : ℝ,
      ‖∏ v : C.Node, C.nodeWeight L Q κ.1 v‖ *
        ‖Complex.exp (-Complex.I * ξ * t) / (((Fintype.card C.Node / δ : ℝ) : ℂ) - Complex.I * ξ) *
          ∏ v, 1 / (((Fintype.card C.Node / δ : ℝ) : ℂ) -
            Complex.I * (ξ + (ε⁻¹ : ℝ) * C.tailPhase L κ.1 e v))‖ =
        C.majorant e L ε (Fintype.card C.Node / δ) Q κ.1 ξ := by
    intro κ ξ
    have hexpI : ‖Complex.exp (-Complex.I * ξ * t)‖ = 1 := by
      rw [show -Complex.I * ξ * t = ((-(ξ * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_div, hexpI, norm_prod, norm_prod, majorant, one_div]
    have hfac : ∀ v, ‖C.nodeWeight L Q κ.1 v‖ * ‖1 / (((Fintype.card C.Node / δ : ℝ) : ℂ) -
        Complex.I * (ξ + (ε⁻¹ : ℝ) * C.tailPhase L κ.1 e v))‖ =
        C.nodeFactor e L ε (Fintype.card C.Node / δ) ξ Q (C.vtxWave κ.1) v := by
      intro v
      rw [nodeFactor, coordWeight_vtxWave, coordTail_vtxWave, norm_div, norm_one, div_eq_mul_inv,
        one_mul]
      congr 3
      push_cast
      ring
    rw [← prod_congr rfl fun v _ ↦ hfac v, prod_mul_distrib]
    ring
  have hnormf : ∀ κ : C.Decorations d k, ‖f κ‖ ≤
      BM ^ (2 * Fintype.card C.Node + 1) *
        ∫ ξ, C.majorant e L ε (Fintype.card C.Node / δ) Q κ.1 ξ := by
    intro κ
    simp only [f]
    rw [norm_mul, norm_mul]
    have hM' : ‖∏ l : C.PosLeaf, M (C.leafColour l.1) (C.leafColour (C.σ l.1)) (freq L (κ.1 l))‖ ≤
        BM ^ (2 * Fintype.card C.Node + 1) := by
      rw [norm_prod, ← C.card_posLeaf, ← card_univ, ← prod_const]
      exact prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun l _ ↦ hMb _ _ _
    have hI := norm_integral_le_integral_norm (μ := volume) (fun ξ : ℝ ↦
      Complex.exp (-Complex.I * ξ * t) / (((Fintype.card C.Node / δ : ℝ) : ℂ) - Complex.I * ξ) *
        ∏ v, 1 / (((Fintype.card C.Node / δ : ℝ) : ℂ) -
          Complex.I * (ξ + (ε⁻¹ : ℝ) * C.tailPhase L κ.1 e v)))
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hI (norm_nonneg _)) hM' (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _))).trans (le_of_eq ?_)
    rw [← integral_const_mul, mul_comm _ (BM ^ (2 * Fintype.card C.Node + 1))]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ hpt κ ξ)
  -- from integrals to the lintegral bound
  have hlint : ∀ κ ∈ C.boundedDecos L R k, (∫⁻ ξ,
      ENNReal.ofReal (C.majorant e L ε (Fintype.card C.Node / δ) Q κ.1 ξ)) ≤ ENNReal.ofReal B₀ := by
    intro κ hκ
    refine le_trans (lintegral_mono fun ξ ↦ ?_) hB₀
    exact single_le_sum (s := C.boundedDecos L R k) (f := fun κ' : C.Decorations d k ↦
      ENNReal.ofReal (C.majorant e L ε (Fintype.card C.Node / δ) Q κ'.1 ξ)) (fun _ _ ↦ bot_le) hκ
  have hint_eq : ∀ κ : C.Decorations d k,
      (∫ ξ, C.majorant e L ε (Fintype.card C.Node / δ) Q κ.1 ξ) =
      (∫⁻ ξ, ENNReal.ofReal (C.majorant e L ε (Fintype.card C.Node / δ) Q κ.1 ξ)).toReal := by
    intro κ
    exact integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun ξ ↦ majorant_nonneg e L ε _ Q κ.1 ξ)
      (continuous_majorant e L ε hν Q κ.1).aestronglyMeasurable
  have hsumint : (∑ κ ∈ C.boundedDecos L R k,
      ∫ ξ, C.majorant e L ε (Fintype.card C.Node / δ) Q κ.1 ξ) ≤ B₀ := by
    simp_rw [hint_eq]
    rw [← ENNReal.toReal_sum fun κ hκ ↦ ((hlint κ hκ).trans_lt ENNReal.ofReal_lt_top).ne]
    rw [← lintegral_finsetSum (C.boundedDecos L R k) (f := fun (κ : C.Decorations d k) ξ ↦
      ENNReal.ofReal (C.majorant e L ε (Fintype.card C.Node / δ) Q κ.1 ξ))
      fun κ _ ↦ ENNReal.measurable_ofReal.comp (continuous_majorant e L ε hν Q κ.1).measurable]
    exact ENNReal.toReal_le_of_le_ofReal hB₀0 hB₀
  rw [hterm]
  rw [norm_mul, norm_mul, norm_mul, hpre, hsign, mul_one]
  have hsumf : ‖∑ κ ∈ C.boundedDecos L R k, f κ‖ ≤ BM ^ (2 * Fintype.card C.Node + 1) * B₀ := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ κ ∈ C.boundedDecos L R k, ‖f κ‖
        ≤ ∑ κ ∈ C.boundedDecos L R k, BM ^ (2 * Fintype.card C.Node + 1) *
          ∫ ξ, C.majorant e L ε (Fintype.card C.Node / δ) Q κ.1 ξ :=
          sum_le_sum fun κ _ ↦ hnormf κ
      _ = BM ^ (2 * Fintype.card C.Node + 1) * ∑ κ ∈ C.boundedDecos L R k,
          ∫ ξ, C.majorant e L ε (Fintype.card C.Node / δ) Q κ.1 ξ := by
          rw [mul_sum]
      _ ≤ BM ^ (2 * Fintype.card C.Node + 1) * B₀ :=
          mul_le_mul_of_nonneg_left hsumint (by positivity)
  calc (L ^ (2 * Fintype.card C.Node * d))⁻¹ *
        ‖((Real.exp (Fintype.card C.Node * t / δ) / (2 * Real.pi) : ℝ) : ℂ)‖ *
          ‖∑ κ ∈ C.boundedDecos L R k, f κ‖
      ≤ (L ^ (2 * Fintype.card C.Node * d))⁻¹ * (Real.exp (Fintype.card C.Node) / (2 * Real.pi)) *
          (BM ^ (2 * Fintype.card C.Node + 1) * B₀) := by
        gcongr
    _ = _ := by ring

end Couple

end WaveTurbulence
