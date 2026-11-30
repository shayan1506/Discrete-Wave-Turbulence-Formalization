/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.EffectiveBSpaceComplete
public import WaveTurbulence.EffectiveSlice
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Solutions of the effective system are supported in `B_R`

`IsMSSolutionLib.eq_zero_of_sq_lt`: if the initial covariances vanish outside `B_R`, so does every
solution of (MS) on `[0,δ]`. This is the support property of Proposition 4.1
(`supp ρ_n^⋆(t) ⊆ B_R(0)`), proved here directly for the solution. At a fixed
output frequency `ξ` every term of the (MS) right-hand side carries a factor `ρ^η(t,ξ)`,
`ρ^×(t,ξ)` or `conj ρ^×(t,ξ)`; the remaining slice integrals are bounded by
`‖Q‖ ‖·‖₁ ‖·‖₁`, and the `L¹` norms are bounded on `[0,δ]` (compactness and the `B`-lift of the
paths). So `f(t) = (ρ⁰(t,ξ), ρ¹(t,ξ), ρ^×(t,ξ))` satisfies `‖f'‖ ≤ K ‖f‖` on `[0,δ]` with
`f(0) = 0`, and Mathlib's Gronwall bound gives `f = 0`. Only boundedness of `Q` is used.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal ComplexConjugate BoundedContinuousFunction
open MeasureTheory Filter Topology Set

set_option autoImplicit false

namespace WaveTurbulence

variable {d : ℕ}

/-! ### Helpers -/

/-- A product-kernel bound: `‖∫∫ F‖ ≤ C (∫ α)(∫ β)` when `‖F(p)‖ ≤ C α(p₁) β(p₂)` with
`α, β ∈ L¹` (no measurability of `F` needed). -/
theorem supAux_norm_integral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : (Fin d → ℝ) × (Fin d → ℝ) → E} {α β : (Fin d → ℝ) → ℝ} (hα : Integrable α)
    (hβ : Integrable β) {C : ℝ} (hF : ∀ p, ‖F p‖ ≤ C * (α p.1 * β p.2)) :
    ‖∫ p, F p‖ ≤ C * ((∫ x, α x) * ∫ x, β x) := by
  calc ‖∫ p, F p‖ ≤ ∫ p, ‖F p‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ p : (Fin d → ℝ) × (Fin d → ℝ), C * (α p.1 * β p.2) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          ((hα.mul_prod hβ).const_mul C) (ae_of_all _ hF)
    _ = C * ((∫ x, α x) * ∫ x, β x) := by
        rw [integral_const_mul, Measure.volume_eq_prod, integral_prod_mul α β]

theorem supAux_norm_crossOrient (η : Fin 2) (w : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    ‖crossOrient η w x‖ = ‖w x‖ := by
  unfold crossOrient
  split_ifs <;> simp

/-- Pointwise bound for the diagonal field of (MS):
`‖F^η(u, w)(ξ)‖ ≤ 12 ‖Q^η‖ B² max(|u(ξ)|,|w(ξ)|)` when `‖u‖₁, ‖w‖₁ ≤ B`. -/
theorem supAux_norm_msDiagField_le (Q : Fin 2 → Multiplier d) (η : Fin 2)
    {u w : (Fin d → ℝ) → ℂ} (hu : Integrable u) (hw : Integrable w) {B : ℝ}
    (huB : ∫ x, ‖u x‖ ≤ B) (hwB : ∫ x, ‖w x‖ ≤ B) (ξ : Fin d → ℝ) :
    ‖msDiagField Q η u (crossOrient η w) ξ‖ ≤ 12 * (‖Q η‖ * B ^ 2) * max ‖u ξ‖ ‖w ξ‖ := by
  have hm0 : 0 ≤ max ‖u ξ‖ ‖w ξ‖ := (norm_nonneg _).trans (le_max_left _ _)
  have hAu : 0 ≤ ∫ x, ‖u x‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have hAw : 0 ≤ ∫ x, ‖w x‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have hQ0 : 0 ≤ ‖Q η‖ := norm_nonneg _
  have hwn : Integrable fun x ↦ ‖w (-x)‖ := hw.comp_neg.norm
  have hwn' : ∫ x, ‖w (-x)‖ = ∫ x, ‖w x‖ := integral_norm_comp_neg w
  have hB2 : (∫ x, ‖w x‖) * (∫ x, ‖w x‖) ≤ B ^ 2 := by nlinarith
  have hB2' : (∫ x, ‖u x‖) * (∫ x, ‖w x‖) ≤ B ^ 2 := by nlinarith
  have h1 : ∀ l : Fin 6, ‖u ξ * ((∫ p : (Fin d → ℝ) × (Fin d → ℝ),
      (Q η (msSlice l p.1 p.2 ξ) * conj (crossOrient η w (-p.1)) *
        conj (crossOrient η w (-p.2))).im : ℝ) : ℂ)‖ ≤ ‖Q η‖ * B ^ 2 * max ‖u ξ‖ ‖w ξ‖ := by
    intro l
    have hI := supAux_norm_integral_le (C := ‖Q η‖) (F := fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
      (Q η (msSlice l p.1 p.2 ξ) * conj (crossOrient η w (-p.1)) *
        conj (crossOrient η w (-p.2))).im) hwn hwn fun p ↦ by
      rw [Real.norm_eq_abs]
      refine (Complex.abs_im_le_norm _).trans ?_
      rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj, supAux_norm_crossOrient,
        supAux_norm_crossOrient, mul_assoc]
      exact mul_le_mul_of_nonneg_right ((Q η).norm_coe_le_norm _) (by positivity)
    rw [hwn'] at hI
    rw [norm_mul, Complex.norm_real]
    exact (mul_le_mul (le_max_left _ _) (hI.trans (mul_le_mul_of_nonneg_left hB2 hQ0))
      (norm_nonneg _) hm0).trans_eq (by ring)
  have h2 : ∀ l : Fin 6, ‖((∫ p : (Fin d → ℝ) × (Fin d → ℝ),
      (conj (crossOrient η w ξ) * Q η (msSlice l p.1 p.2 ξ) * u p.1 *
        conj (crossOrient η w (-p.2))).im : ℝ) : ℂ)‖ ≤ ‖Q η‖ * B ^ 2 * max ‖u ξ‖ ‖w ξ‖ := by
    intro l
    have hI := supAux_norm_integral_le (C := max ‖u ξ‖ ‖w ξ‖ * ‖Q η‖)
      (F := fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
        (conj (crossOrient η w ξ) * Q η (msSlice l p.1 p.2 ξ) * u p.1 *
          conj (crossOrient η w (-p.2))).im) hu.norm hwn fun p ↦ by
      rw [Real.norm_eq_abs]
      refine (Complex.abs_im_le_norm _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj,
        supAux_norm_crossOrient, supAux_norm_crossOrient]
      calc ‖w ξ‖ * ‖Q η (msSlice l p.1 p.2 ξ)‖ * ‖u p.1‖ * ‖w (-p.2)‖
          = (‖w ξ‖ * ‖Q η (msSlice l p.1 p.2 ξ)‖) * (‖u p.1‖ * ‖w (-p.2)‖) := by ring
        _ ≤ (max ‖u ξ‖ ‖w ξ‖ * ‖Q η‖) * (‖u p.1‖ * ‖w (-p.2)‖) :=
            mul_le_mul_of_nonneg_right (mul_le_mul (le_max_right _ _)
              ((Q η).norm_coe_le_norm _) (norm_nonneg _) hm0) (by positivity)
    rw [hwn'] at hI
    rw [Complex.norm_real]
    exact (hI.trans (mul_le_mul_of_nonneg_left hB2' (by positivity))).trans_eq (by ring)
  have hc2 : ({0, 1} : Finset (Fin 6)).card = 2 := rfl
  have hc4 : ({2, 3, 4, 5} : Finset (Fin 6)).card = 4 := rfl
  have hsum : ∀ {a b : ℂ}, ‖a‖ ≤ 2 * (‖Q η‖ * B ^ 2 * max ‖u ξ‖ ‖w ξ‖) →
      ‖b‖ ≤ 4 * (‖Q η‖ * B ^ 2 * max ‖u ξ‖ ‖w ξ‖) →
      ‖(2 : ℂ) * (a + b)‖ ≤ 12 * (‖Q η‖ * B ^ 2) * max ‖u ξ‖ ‖w ξ‖ := fun ha hb ↦ by
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have := (norm_add_le _ _).trans (add_le_add ha hb)
    nlinarith
  unfold msDiagField
  apply hsum
  · exact (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun l _ ↦ h1 l).trans_eq
      (by rw [hc2, nsmul_eq_mul]; norm_num))
  · exact (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun l _ ↦ h2 l).trans_eq
      (by rw [hc4, nsmul_eq_mul]; norm_num))

/-- Pointwise bound for the cross field of (MS):
`‖F^×(u⁰, u¹, w)(ξ)‖ ≤ 12 (‖Q⁰‖ + ‖Q¹‖) B² max(|u⁰(ξ)|, |u¹(ξ)|, |w(ξ)|)` when the three
`L¹` norms are `≤ B`. -/
theorem supAux_norm_msCrossField_le (Q : Fin 2 → Multiplier d)
    {u0 u1 w : (Fin d → ℝ) → ℂ} (hu0 : Integrable u0) (hu1 : Integrable u1)
    (hw : Integrable w) {B : ℝ} (hu0B : ∫ x, ‖u0 x‖ ≤ B) (hu1B : ∫ x, ‖u1 x‖ ≤ B)
    (hwB : ∫ x, ‖w x‖ ≤ B) (ξ : Fin d → ℝ) :
    ‖msCrossField Q u0 u1 w ξ‖ ≤
      12 * ((‖Q 0‖ + ‖Q 1‖) * B ^ 2) * max ‖u0 ξ‖ (max ‖u1 ξ‖ ‖w ξ‖) := by
  set m := max ‖u0 ξ‖ (max ‖u1 ξ‖ ‖w ξ‖) with hm
  set CQ := ‖Q 0‖ + ‖Q 1‖ with hCQ
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (le_max_left _ _)
  have hmu0 : ‖u0 ξ‖ ≤ m := le_max_left _ _
  have hmu1 : ‖u1 ξ‖ ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hmw : ‖w ξ‖ ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hCQ0 : 0 ≤ CQ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hA0 : 0 ≤ ∫ x, ‖u0 x‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have hA1 : 0 ≤ ∫ x, ‖u1 x‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have hAw : 0 ≤ ∫ x, ‖w x‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have hwn : Integrable fun x ↦ ‖w (-x)‖ := hw.comp_neg.norm
  have hwn' : ∫ x, ‖w (-x)‖ = ∫ x, ‖w x‖ := integral_norm_comp_neg w
  have hB2 : (∫ x, ‖w x‖) * (∫ x, ‖w x‖) ≤ B ^ 2 := by nlinarith
  have hB2' : ((∫ x, ‖u0 x‖) + ∫ x, ‖u1 x‖) * (∫ x, ‖w x‖) ≤ 2 * B ^ 2 := by nlinarith
  have h1 : ∀ l : Fin 6, ‖w ξ * ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
      (Q 0 (msSlice l p.1 p.2 ξ) - conj (Q 1 (msSlice l p.1 p.2 ξ))) *
        conj (w (-p.1)) * conj (w (-p.2))‖ ≤ CQ * B ^ 2 * m := by
    intro l
    have hI := supAux_norm_integral_le (C := CQ) (F := fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
      (Q 0 (msSlice l p.1 p.2 ξ) - conj (Q 1 (msSlice l p.1 p.2 ξ))) *
        conj (w (-p.1)) * conj (w (-p.2))) hwn hwn fun p ↦ by
      rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj, mul_assoc]
      exact mul_le_mul_of_nonneg_right (norm_sub_conj_bcf_le (Q 0) (Q 1) _) (by positivity)
    rw [hwn'] at hI
    rw [norm_mul]
    exact (mul_le_mul hmw (hI.trans (mul_le_mul_of_nonneg_left hB2 hCQ0))
      (norm_nonneg _) hm0).trans_eq (by ring)
  have h2 : ∀ l : Fin 6, ‖∫ p : (Fin d → ℝ) × (Fin d → ℝ),
      (u1 ξ * Q 0 (msSlice l p.1 p.2 ξ) * u0 p.1 -
        u0 ξ * conj (Q 1 (msSlice l p.1 p.2 ξ)) * u1 p.1) * conj (w (-p.2))‖ ≤
        2 * (CQ * B ^ 2 * m) := by
    intro l
    have hI := supAux_norm_integral_le (C := m * CQ) (α := fun x ↦ ‖u0 x‖ + ‖u1 x‖)
      (F := fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
      (u1 ξ * Q 0 (msSlice l p.1 p.2 ξ) * u0 p.1 -
        u0 ξ * conj (Q 1 (msSlice l p.1 p.2 ξ)) * u1 p.1) * conj (w (-p.2)))
      (hu0.norm.add hu1.norm) hwn fun p ↦ by
      have hQ0s : ‖Q 0 (msSlice l p.1 p.2 ξ)‖ ≤ CQ :=
        ((Q 0).norm_coe_le_norm _).trans (le_add_of_nonneg_right (norm_nonneg _))
      have hQ1s : ‖conj (Q 1 (msSlice l p.1 p.2 ξ))‖ ≤ CQ :=
        (norm_conj_bcf_le (Q 1) _).trans (le_add_of_nonneg_left (norm_nonneg _))
      have ha : ‖u1 ξ * Q 0 (msSlice l p.1 p.2 ξ) * u0 p.1‖ ≤ m * CQ * ‖u0 p.1‖ := by
        rw [norm_mul, norm_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul hmu1 hQ0s (norm_nonneg _) hm0)
          (norm_nonneg _)
      have hb : ‖u0 ξ * conj (Q 1 (msSlice l p.1 p.2 ξ)) * u1 p.1‖ ≤ m * CQ * ‖u1 p.1‖ := by
        rw [norm_mul, norm_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul hmu0 hQ1s (norm_nonneg _) hm0)
          (norm_nonneg _)
      rw [norm_mul, RCLike.norm_conj]
      calc ‖u1 ξ * Q 0 (msSlice l p.1 p.2 ξ) * u0 p.1 -
            u0 ξ * conj (Q 1 (msSlice l p.1 p.2 ξ)) * u1 p.1‖ * ‖w (-p.2)‖
          ≤ (‖u1 ξ * Q 0 (msSlice l p.1 p.2 ξ) * u0 p.1‖ +
            ‖u0 ξ * conj (Q 1 (msSlice l p.1 p.2 ξ)) * u1 p.1‖) * ‖w (-p.2)‖ :=
            mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
        _ ≤ (m * CQ * ‖u0 p.1‖ + m * CQ * ‖u1 p.1‖) * ‖w (-p.2)‖ :=
            mul_le_mul_of_nonneg_right (add_le_add ha hb) (norm_nonneg _)
        _ = m * CQ * ((‖u0 p.1‖ + ‖u1 p.1‖) * ‖w (-p.2)‖) := by ring
    rw [hwn', integral_add hu0.norm hu1.norm] at hI
    exact (hI.trans (mul_le_mul_of_nonneg_left hB2' (by positivity))).trans_eq (by ring)
  have hc2 : ({0, 1} : Finset (Fin 6)).card = 2 := rfl
  have hc4 : ({2, 3, 4, 5} : Finset (Fin 6)).card = 4 := rfl
  have hsum : ∀ {a b : ℂ}, ‖a‖ ≤ 2 * (CQ * B ^ 2 * m) → ‖b‖ ≤ 4 * (2 * (CQ * B ^ 2 * m)) →
      ‖-Complex.I * (a + b)‖ ≤ 12 * (CQ * B ^ 2) * m := fun ha hb ↦ by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
    have := (norm_add_le _ _).trans (add_le_add ha hb)
    have hX : 0 ≤ CQ * B ^ 2 * m := by positivity
    nlinarith
  unfold msCrossField
  apply hsum
  · exact (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun l _ ↦ h1 l).trans_eq
      (by rw [hc2, nsmul_eq_mul]; norm_num))
  · exact (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun l _ ↦ h2 l).trans_eq
      (by rw [hc4, nsmul_eq_mul]; norm_num))

/-- Uniform `L¹` bound on `[0,δ]` for a `C([0,δ], B)` path (compactness of `[0,δ]` and the
norm-continuous `B`-lift). -/
theorem supAux_exists_integral_norm_le {δ : ℝ} {ρ : ℝ → (Fin d → ℝ) → ℂ}
    (h : IsContinuousW1InfW11Path δ ρ) :
    ∃ B, ∀ s ∈ Icc 0 δ, Integrable (ρ s) ∧ ∫ x, ‖ρ s x‖ ≤ B := by
  obtain ⟨u, hu, huρ⟩ := BSpace.exists_continuousOn_of_isContinuousW1InfW11Path h
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  refine ⟨C, fun s hs ↦ ?_⟩
  rw [← huρ s hs]
  have hi : Integrable ⇑(u s) :=
    memLp_one_iff_integrable.1 (isW1InfW11Grad_partials (u s).memW1InfW11).memLp_one
  refine ⟨hi, ?_⟩
  calc ∫ x, ‖u s x‖ = (eLpNorm (⇑(u s)) 1 volume).toReal := by
        rw [integral_norm_eq_lintegral_enorm hi.aestronglyMeasurable,
          eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable]
    _ ≤ (ENNReal.ofReal ‖u s‖).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (BSpace.eLpNorm_one_le _)
    _ = ‖u s‖ := ENNReal.toReal_ofReal (norm_nonneg _)
    _ ≤ C := hC s hs

/-! ### Support in `B_R` -/

/-- **Support in `B_R`**, for every solution of (MS): each `ℬ`-term carries the output factor
`w(ξ)`, so at fixed `|ξ| > R` the triple `ρ(·,ξ)` solves a linear ODE with zero data (pointwise
Gronwall). -/
theorem IsMSSolutionLib.eq_zero_of_sq_lt {Q : Fin 2 → Multiplier d}
    {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ} {δ : ℝ}
    {ρ : Fin 2 → ℝ → (Fin d → ℝ) → ℂ} {ρx : ℝ → (Fin d → ℝ) → ℂ}
    (h : IsMSSolutionLib Q M δ ρ ρx) {R : ℝ}
    (hM : ∀ ξ, R ^ 2 < sqNorm ξ → (∀ η, M η η ξ = 0) ∧ M 0 1 ξ = 0) :
    ∀ t ∈ Icc 0 δ, ∀ ξ, R ^ 2 < sqNorm ξ → (∀ η, ρ η t ξ = 0) ∧ ρx t ξ = 0 := by
  intro t ht ξ hξ
  obtain ⟨hMd, hMx⟩ := hM ξ hξ
  -- uniform `L¹` bounds on `[0,δ]`
  obtain ⟨B0, hB0⟩ := supAux_exists_integral_norm_le (h.continuous_diag 0)
  obtain ⟨B1, hB1⟩ := supAux_exists_integral_norm_le (h.continuous_diag 1)
  obtain ⟨Bx, hBx⟩ := supAux_exists_integral_norm_le h.continuous_cross
  set B := max B0 (max B1 Bx) with hB
  have hB0' : ∀ s ∈ Icc 0 δ, ∫ x, ‖ρ 0 s x‖ ≤ B := fun s hs ↦
    (hB0 s hs).2.trans (le_max_left _ _)
  have hB1' : ∀ s ∈ Icc 0 δ, ∫ x, ‖ρ 1 s x‖ ≤ B := fun s hs ↦
    (hB1 s hs).2.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hBx' : ∀ s ∈ Icc 0 δ, ∫ x, ‖ρx s x‖ ≤ B := fun s hs ↦
    (hBx s hs).2.trans ((le_max_right _ _).trans (le_max_right _ _))
  -- the triple at the fixed frequency `ξ`
  set f : ℝ → ℂ × ℂ × ℂ := fun s ↦ (ρ 0 s ξ, ρ 1 s ξ, ρx s ξ) with hf
  set f' : ℝ → ℂ × ℂ × ℂ := fun s ↦
    (msDiagField Q 0 (ρ 0 s) (crossOrient 0 (ρx s)) ξ,
      msDiagField Q 1 (ρ 1 s) (crossOrient 1 (ρx s)) ξ,
      msCrossField Q (ρ 0 s) (ρ 1 s) (ρx s) ξ) with hf'
  have hderiv : ∀ s ∈ Icc 0 δ, HasDerivWithinAt f (f' s) (Icc 0 δ) s := fun s hs ↦
    (h.hasDerivWithinAt_diag 0 ξ s hs).prodMk
      ((h.hasDerivWithinAt_diag 1 ξ s hs).prodMk (h.hasDerivWithinAt_cross ξ s hs))
  have hcont : ContinuousOn f (Icc 0 δ) := fun s hs ↦ (hderiv s hs).continuousWithinAt
  set K := 12 * ((‖Q 0‖ + ‖Q 1‖) * B ^ 2) with hK
  have hK0 : 0 ≤ K := by positivity
  have hbound : ∀ s ∈ Ico 0 δ, ‖f' s‖ ≤ K * ‖f s‖ + 0 := by
    intro s hs
    have hs' : s ∈ Icc 0 δ := Ico_subset_Icc_self hs
    have hn0 : ‖ρ 0 s ξ‖ ≤ ‖f s‖ := norm_fst_le (f s)
    have hn1 : ‖ρ 1 s ξ‖ ≤ ‖f s‖ := (norm_fst_le (f s).2).trans (norm_snd_le (f s))
    have hnx : ‖ρx s ξ‖ ≤ ‖f s‖ := (norm_snd_le (f s).2).trans (norm_snd_le (f s))
    have hdiag : ∀ η : Fin 2, ‖msDiagField Q η (ρ η s) (crossOrient η (ρx s)) ξ‖ ≤ K * ‖f s‖ := by
      intro η
      have hiη : Integrable (ρ η s) ∧ ∫ x, ‖ρ η s x‖ ≤ B := by
        fin_cases η
        · exact ⟨(hB0 s hs').1, hB0' s hs'⟩
        · exact ⟨(hB1 s hs').1, hB1' s hs'⟩
      refine (supAux_norm_msDiagField_le Q η hiη.1 (hBx s hs').1 hiη.2 (hBx' s hs') ξ).trans ?_
      have hQη : ‖Q η‖ ≤ ‖Q 0‖ + ‖Q 1‖ := by
        fin_cases η
        · exact le_add_of_nonneg_right (norm_nonneg _)
        · exact le_add_of_nonneg_left (norm_nonneg _)
      have hmax : max ‖ρ η s ξ‖ ‖ρx s ξ‖ ≤ ‖f s‖ := by
        refine max_le ?_ hnx
        fin_cases η
        · exact hn0
        · exact hn1
      exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQη (sq_nonneg _))
        (by norm_num)) hmax ((norm_nonneg _).trans (le_max_left _ _)) hK0
    have hcross : ‖msCrossField Q (ρ 0 s) (ρ 1 s) (ρx s) ξ‖ ≤ K * ‖f s‖ :=
      (supAux_norm_msCrossField_le Q (hB0 s hs').1 (hB1 s hs').1 (hBx s hs').1 (hB0' s hs')
        (hB1' s hs') (hBx' s hs') ξ).trans
        (mul_le_mul_of_nonneg_left (max_le hn0 (max_le hn1 hnx)) hK0)
    rw [add_zero]
    exact norm_prod_le_iff.2 ⟨hdiag 0, norm_prod_le_iff.2 ⟨hdiag 1, hcross⟩⟩
  have h0 : ‖f 0‖ ≤ 0 := by
    simp [hf, h.initial_diag, h.initial_cross, hMd, hMx]
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hcont
    (fun s hs ↦ (hderiv s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs)) h0 hbound t ht
  rw [gronwallBound_ε0_δ0] at hgr
  have hft : f t = 0 := norm_le_zero_iff.1 hgr
  simp only [hf, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at hft
  refine ⟨fun η ↦ ?_, hft.2.2⟩
  fin_cases η
  · exact hft.1
  · exact hft.2.1

end WaveTurbulence

