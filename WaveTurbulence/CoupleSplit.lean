/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.CoupleMajorant
public import WaveTurbulence.XiIntegrals
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The ordered couple terms after splitting the contour

A step of the proof of Proposition 3.16: the integral in eq. (3.35) is split into `|ξ| ≤ X` and
`|ξ| > X` (the paper takes `X = ε^{-2}`; the two regions give (3.36) and (3.37)).

`norm_orderedCoupleTerm_le_split`: let `F_{C,<'}(ξ, k) ≤ F_c` for all `ξ`, and let
`|ε^{-1} ω_𝔫(<')| ≤ X/2` on the supported decorations. Then for `0 ≤ t ≤ δ`
`|J_C^{<'}(ε^{-1}t, k)| ≤ (e^n/2π) B_M^{2n+1}
  (4 F_c log(1 + X) + (2R+3)^{2nd} (2B_Q)^n 2X^{-n}/n)`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree Finset Torus MeasureTheory Set

namespace Couple

variable {C : Couple} {d : ℕ}

theorem one_add_abs_le_two_mul_norm {ν : ℝ} (hν : 1 ≤ ν) (ξ : ℝ) :
    1 + |ξ| ≤ 2 * ‖(ν : ℂ) - Complex.I * (ξ : ℂ)‖ := by
  have h1 := le_norm_resolvent ν ξ
  have h2 := abs_le_norm_resolvent ν ξ
  linarith

/-- **The split contour bound** for one ordered couple term. -/
theorem norm_orderedCoupleTerm_le_split (e : Fin (Fintype.card C.Node) ≃ C.Node) {δ : ℝ}
    (hδ : 0 < δ) (hδn : δ ≤ Fintype.card C.Node) {t : ℝ} (ht : t ≤ δ) {L : ℝ} (hL : 1 ≤ L)
    {R : ℝ} (hR : 0 ≤ R) {BM : ℝ} {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ}
    (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (ε : ℝ) {Q : Fin 2 → Multiplier d} {BQ : ℝ} (hBQ : ∀ η, ‖Q η‖ ≤ BQ) (k : Fin d → ℤ)
    (hn : 1 ≤ Fintype.card C.Node) {X : ℝ} (hX : 0 < X) {Fc : ℝ} (hFc0 : 0 ≤ Fc)
    (hFc : ∀ ξ, (L ^ (2 * Fintype.card C.Node * d))⁻¹ * ∑ κ ∈ C.boundedDecos L R k,
      ∏ w, C.nodeFactor e L ε (Fintype.card C.Node / δ) ξ Q (C.vtxWave κ.1) w ≤ Fc)
    (htail : ∀ κ ∈ C.boundedDecos L R k, ∀ w, |ε⁻¹ * C.tailPhase L κ.1 e w| ≤ X / 2) :
    ‖C.orderedCoupleTerm ε L δ Q M t k e‖ ≤
      Real.exp (Fintype.card C.Node) / (2 * Real.pi) * BM ^ (2 * Fintype.card C.Node + 1) *
        (4 * Fc * Real.log (1 + X) + (2 * R + 3) ^ (2 * Fintype.card C.Node * d) *
          (2 * BQ) ^ Fintype.card C.Node * (2 * (X ^ (-(Fintype.card C.Node : ℝ)) /
            Fintype.card C.Node))) := by
  have hL0 : 0 < L := by linarith
  have hBQ0 : 0 ≤ BQ := (norm_nonneg _).trans (hBQ 0)
  have hν1 : (1 : ℝ) ≤ Fintype.card C.Node / δ := (one_le_div hδ).mpr hδn
  have hν : (0 : ℝ) < Fintype.card C.Node / δ := by linarith
  set B := C.boundedDecos L R k
  have hLn : 0 < L ^ (2 * Fintype.card C.Node * d) := by positivity
  have hcard : (L ^ (2 * Fintype.card C.Node * d))⁻¹ * B.card ≤
      (2 * R + 3) ^ (2 * Fintype.card C.Node * d) := by
    have h2 : (B.card : ℝ) ≤ ((ballFinset L R d).card : ℝ) ^ (2 * Fintype.card C.Node) := by
      exact_mod_cast C.card_boundedDecos_le L R k
    have h3 : ((ballFinset L R d).card : ℝ) ≤ ((2 * R + 3) * L) ^ d := card_ballFinset_le hL hR
    rw [inv_mul_le_iff₀ hLn]
    calc (B.card : ℝ) ≤ (((2 * R + 3) * L) ^ d) ^ (2 * Fintype.card C.Node) :=
          h2.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) h3 _)
      _ = L ^ (2 * Fintype.card C.Node * d) * (2 * R + 3) ^ (2 * Fintype.card C.Node * d) := by
          rw [← pow_mul, mul_pow, mul_comm d (2 * Fintype.card C.Node)]
          ring
  -- the two regions
  set G : ℝ → ENNReal := fun ξ ↦ ∑ κ ∈ B,
    ENNReal.ofReal (C.majorant e L ε (Fintype.card C.Node / δ) Q κ.1 ξ)
  have hGmeas : Measurable G := Finset.measurable_sum _ fun κ _ ↦
    ENNReal.measurable_ofReal.comp (continuous_majorant e L ε hν Q κ.1).measurable
  have hcentral : ∀ ξ ∈ Icc (-X) X, G ξ ≤
      ENNReal.ofReal (2 * L ^ (2 * Fintype.card C.Node * d) * Fc) *
        ENNReal.ofReal ((1 + |ξ|)⁻¹) := by
    intro ξ _
    simp only [G]
    rw [← ENNReal.ofReal_sum_of_nonneg fun κ _ ↦ majorant_nonneg _ _ _ _ _ _ _,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [majorant]
    rw [← mul_sum]
    have h1 : ‖((Fintype.card C.Node / δ : ℝ) : ℂ) - Complex.I * (ξ : ℂ)‖⁻¹ ≤ 2 * (1 + |ξ|)⁻¹ := by
      have := one_add_abs_le_two_mul_norm hν1 ξ
      rw [inv_le_comm₀ (norm_resolvent_pos hν ξ) (by positivity), mul_inv, inv_inv]
      linarith
    have h2 : ∑ κ ∈ B, ∏ w, C.nodeFactor e L ε (Fintype.card C.Node / δ) ξ Q (C.vtxWave κ.1) w ≤
        L ^ (2 * Fintype.card C.Node * d) * Fc := by
      have := hFc ξ
      rw [inv_mul_le_iff₀ hLn] at this
      exact this
    calc ‖((Fintype.card C.Node / δ : ℝ) : ℂ) - Complex.I * (ξ : ℂ)‖⁻¹ *
          ∑ κ ∈ B, ∏ w, C.nodeFactor e L ε (Fintype.card C.Node / δ) ξ Q (C.vtxWave κ.1) w
        ≤ 2 * (1 + |ξ|)⁻¹ * (L ^ (2 * Fintype.card C.Node * d) * Fc) :=
          mul_le_mul h1 h2 (sum_nonneg fun κ _ ↦ prod_nonneg fun w _ ↦
            nodeFactor_nonneg _ _ _ _ _ _ _) (by positivity)
      _ = 2 * L ^ (2 * Fintype.card C.Node * d) * Fc * (1 + |ξ|)⁻¹ := by ring
  have hhigh : ∀ ξ ∈ (Icc (-X) X)ᶜ, G ξ ≤
      (B.card : ENNReal) * ENNReal.ofReal ((2 * BQ) ^ Fintype.card C.Node *
        |ξ| ^ (-((Fintype.card C.Node : ℝ) + 1))) := by
    intro ξ hξ
    have hξX : X < |ξ| := by
      simp only [mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hξ
      rcases hξ with h | h
      · rw [abs_of_neg (by linarith)]
        linarith
      · rw [abs_of_pos (by linarith)]
        exact h
    have hξ0 : 0 < |ξ| := hX.trans hξX
    simp only [G]
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun κ hκ ↦ ENNReal.ofReal_le_ofReal ?_
    simp only [majorant]
    have h1 : ‖((Fintype.card C.Node / δ : ℝ) : ℂ) - Complex.I * (ξ : ℂ)‖⁻¹ ≤ |ξ|⁻¹ :=
      inv_anti₀ hξ0 (abs_le_norm_resolvent _ ξ)
    have h2 : ∀ w, C.nodeFactor e L ε (Fintype.card C.Node / δ) ξ Q (C.vtxWave κ.1) w ≤
        2 * BQ * |ξ|⁻¹ := by
      intro w
      have hω := htail κ hκ w
      have hlow : |ξ| / 2 ≤ |ξ + ε⁻¹ * C.coordTail (C.edgeEnum e) L (C.vtxWave κ.1) e w| := by
        rw [coordTail_vtxWave]
        have := abs_add_le (ξ + ε⁻¹ * C.tailPhase L κ.1 e w) (-(ε⁻¹ * C.tailPhase L κ.1 e w))
        rw [add_neg_cancel_right, abs_neg] at this
        linarith
      have hpos : 0 < |ξ| / 2 := by positivity
      unfold nodeFactor
      calc ‖C.coordWeight (C.edgeEnum e) L Q (C.vtxWave κ.1) w‖ /
            ‖((Fintype.card C.Node / δ : ℝ) : ℂ) - Complex.I *
              ((ξ + ε⁻¹ * C.coordTail (C.edgeEnum e) L (C.vtxWave κ.1) e w : ℝ) : ℂ)‖
          ≤ BQ / (|ξ| / 2) :=
            div_le_div₀ hBQ0 (norm_coordWeight_le L hBQ _ w) hpos
              (hlow.trans (abs_le_norm_resolvent _ _))
        _ = 2 * BQ * |ξ|⁻¹ := by field_simp
    have h3 : ∏ w, C.nodeFactor e L ε (Fintype.card C.Node / δ) ξ Q (C.vtxWave κ.1) w ≤
        (2 * BQ * |ξ|⁻¹) ^ Fintype.card C.Node := by
      rw [← card_univ, ← prod_const]
      exact prod_le_prod₀ (fun w _ ↦ nodeFactor_nonneg _ _ _ _ _ _ _) fun w _ ↦ h2 w
    calc ‖((Fintype.card C.Node / δ : ℝ) : ℂ) - Complex.I * (ξ : ℂ)‖⁻¹ *
          ∏ w, C.nodeFactor e L ε (Fintype.card C.Node / δ) ξ Q (C.vtxWave κ.1) w
        ≤ |ξ|⁻¹ * (2 * BQ * |ξ|⁻¹) ^ Fintype.card C.Node :=
          mul_le_mul h1 h3 (prod_nonneg fun w _ ↦ nodeFactor_nonneg _ _ _ _ _ _ _)
            (inv_nonneg.mpr hξ0.le)
      _ = (2 * BQ) ^ Fintype.card C.Node * |ξ| ^ (-((Fintype.card C.Node : ℝ) + 1)) := by
          rw [Real.rpow_neg hξ0.le, Real.rpow_add hξ0, Real.rpow_natCast, Real.rpow_one, mul_pow,
            inv_pow]
          field_simp
  have hint : ∫⁻ ξ, G ξ ≤
      ENNReal.ofReal (4 * L ^ (2 * Fintype.card C.Node * d) * Fc * Real.log (1 + X) +
        B.card * (2 * BQ) ^ Fintype.card C.Node *
          (2 * (X ^ (-(Fintype.card C.Node : ℝ)) / Fintype.card C.Node))) := by
    rw [← lintegral_add_compl _ (measurableSet_Icc : MeasurableSet (Icc (-X) X))]
    have hc : ∫⁻ ξ in Icc (-X) X, G ξ ≤
        ENNReal.ofReal (4 * L ^ (2 * Fintype.card C.Node * d) * Fc * Real.log (1 + X)) := by
      calc ∫⁻ ξ in Icc (-X) X, G ξ
          ≤ ∫⁻ ξ in Icc (-X) X, ENNReal.ofReal (2 * L ^ (2 * Fintype.card C.Node * d) * Fc) *
              ENNReal.ofReal ((1 + |ξ|)⁻¹) := setLIntegral_mono' measurableSet_Icc hcentral
        _ = ENNReal.ofReal (2 * L ^ (2 * Fintype.card C.Node * d) * Fc) *
              ∫⁻ ξ in Icc (-X) X, ENNReal.ofReal ((1 + |ξ|)⁻¹) := by
            rw [lintegral_const_mul]
            exact ENNReal.measurable_ofReal.comp
              ((measurable_const.add continuous_abs.measurable).inv)
        _ ≤ ENNReal.ofReal (2 * L ^ (2 * Fintype.card C.Node * d) * Fc) *
              ENNReal.ofReal (2 * Real.log (1 + X)) := by
            gcongr
            exact lintegral_central_le hX.le
        _ = ENNReal.ofReal (4 * L ^ (2 * Fintype.card C.Node * d) * Fc * Real.log (1 + X)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            ring
    have hh : ∫⁻ ξ in (Icc (-X) X)ᶜ, G ξ ≤
        ENNReal.ofReal (B.card * (2 * BQ) ^ Fintype.card C.Node *
          (2 * (X ^ (-(Fintype.card C.Node : ℝ)) / Fintype.card C.Node))) := by
      calc ∫⁻ ξ in (Icc (-X) X)ᶜ, G ξ
          ≤ ∫⁻ ξ in (Icc (-X) X)ᶜ, (B.card : ENNReal) *
              ENNReal.ofReal ((2 * BQ) ^ Fintype.card C.Node *
                |ξ| ^ (-((Fintype.card C.Node : ℝ) + 1))) :=
            setLIntegral_mono' measurableSet_Icc.compl hhigh
        _ = (B.card : ENNReal) * (ENNReal.ofReal ((2 * BQ) ^ Fintype.card C.Node) *
              ∫⁻ ξ in (Icc (-X) X)ᶜ,
                ENNReal.ofReal (|ξ| ^ (-((Fintype.card C.Node : ℝ) + 1)))) := by
            have hfun : ∀ ξ : ℝ, (B.card : ENNReal) *
                ENNReal.ofReal ((2 * BQ) ^ Fintype.card C.Node *
                  |ξ| ^ (-((Fintype.card C.Node : ℝ) + 1))) =
                ((B.card : ENNReal) * ENNReal.ofReal ((2 * BQ) ^ Fintype.card C.Node)) *
                  ENNReal.ofReal (|ξ| ^ (-((Fintype.card C.Node : ℝ) + 1))) := by
              intro ξ
              rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
            simp_rw [hfun]
            rw [lintegral_const_mul (f := fun ξ : ℝ ↦
              ENNReal.ofReal (|ξ| ^ (-((Fintype.card C.Node : ℝ) + 1)))) _
              (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.pow_const _)), mul_assoc]
        _ ≤ (B.card : ENNReal) * (ENNReal.ofReal ((2 * BQ) ^ Fintype.card C.Node) *
              ENNReal.ofReal (2 * (X ^ (-(Fintype.card C.Node : ℝ)) / Fintype.card C.Node))) := by
            gcongr
            exact lintegral_tail_le hX hn
        _ = ENNReal.ofReal (B.card * (2 * BQ) ^ Fintype.card C.Node *
              (2 * (X ^ (-(Fintype.card C.Node : ℝ)) / Fintype.card C.Node))) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            ring
    calc (∫⁻ ξ in Icc (-X) X, G ξ) + ∫⁻ ξ in (Icc (-X) X)ᶜ, G ξ
        ≤ ENNReal.ofReal (4 * L ^ (2 * Fintype.card C.Node * d) * Fc * Real.log (1 + X)) +
            ENNReal.ofReal (B.card * (2 * BQ) ^ Fintype.card C.Node *
              (2 * (X ^ (-(Fintype.card C.Node : ℝ)) / Fintype.card C.Node))) :=
          add_le_add hc hh
      _ = _ := by
          have hlog : 0 ≤ Real.log (1 + X) := Real.log_nonneg (by linarith)
          rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) hlog) (by positivity)]
  have hB0 : 0 ≤ 4 * L ^ (2 * Fintype.card C.Node * d) * Fc * Real.log (1 + X) +
      B.card * (2 * BQ) ^ Fintype.card C.Node *
        (2 * (X ^ (-(Fintype.card C.Node : ℝ)) / Fintype.card C.Node)) := by
    have : 0 ≤ Real.log (1 + X) := Real.log_nonneg (by linarith)
    positivity
  have hmain := norm_orderedCoupleTerm_le e hδ ht hL0 hR hMb hM ε Q k hn hB0 hint
  refine hmain.trans ?_
  have hBM : 0 ≤ BM := (norm_nonneg _).trans (hMb 0 0 0)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_add]
  have e1 : (L ^ (2 * Fintype.card C.Node * d))⁻¹ *
      (4 * L ^ (2 * Fintype.card C.Node * d) * Fc * Real.log (1 + X)) =
      4 * Fc * Real.log (1 + X) := by
    rw [show 4 * L ^ (2 * Fintype.card C.Node * d) * Fc * Real.log (1 + X) =
      L ^ (2 * Fintype.card C.Node * d) * (4 * Fc * Real.log (1 + X)) by ring,
      inv_mul_cancel_left₀ hLn.ne']
  rw [e1]
  refine add_le_add le_rfl ?_
  calc (L ^ (2 * Fintype.card C.Node * d))⁻¹ * (B.card * (2 * BQ) ^ Fintype.card C.Node *
        (2 * (X ^ (-(Fintype.card C.Node : ℝ)) / Fintype.card C.Node)))
      = ((L ^ (2 * Fintype.card C.Node * d))⁻¹ * B.card) * ((2 * BQ) ^ Fintype.card C.Node *
          (2 * (X ^ (-(Fintype.card C.Node : ℝ)) / Fintype.card C.Node))) := by ring
    _ ≤ (2 * R + 3) ^ (2 * Fintype.card C.Node * d) * ((2 * BQ) ^ Fintype.card C.Node *
          (2 * (X ^ (-(Fintype.card C.Node : ℝ)) / Fintype.card C.Node))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

end Couple

end WaveTurbulence
