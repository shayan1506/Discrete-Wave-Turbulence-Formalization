/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.CoupleExpectation
public import WaveTurbulence.OrderedCoupleTerm
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The second moment of a Dyson coefficient as a sum of ordered couple terms

The last step of the proof of Proposition 3.16 (summed couple estimate) of the paper, eq. (3.39):
by eq. (2.12) of Proposition 2.12 with `n₁ = n₂ = j`, `η₁ = η₂ = η`, `ι₁ = +`, `ι₂ = -`,
`E|\widehat{F_j^η}(ε^{-1}t, k)|² = ∑_{C ∈ 𝒞_{j,j}^{η,η,+,-}} J_C(ε^{-1}t, k)`, and
`J_C = ∑_{<'} J_C^{<'}` (eq. (3.7)).

* `fourierHat_signed_mul_eq`: `\widehat{F_j^{η,+}}(s,k) \widehat{F_j^{η,-}}(s,-k) =
  |\widehat{F_j^η}(s,k)|²`;
* `integrable_fourierHat_signed_mul`: the product of two signed Dyson coefficients is
  integrable (it is almost surely a finite sum of integrable leaf products);
* `dyson_second_moment_le`: `|F̂_j^η(ε^{-1}t,k)|²` is integrable and
  `E|F̂_j^η(ε^{-1}t,k)|² ≤ ∑_{C ∈ 𝒞_{j,j}^{η,η,+,-}} ∑_{<'} |J_C^{<'}(ε^{-1}t,k)|`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open MeasureTheory Finset Torus LabelledTree WienerAlgebra
open scoped ComplexConjugate

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {L : ℝ} [hL : Fact (0 < L)]

/-- `\widehat{F_j^{η,+}}(s,k) \widehat{F_j^{η,-}}(s,-k) = |\widehat{F_j^η}(s,k)|²`. -/
theorem fourierHat_signed_mul_eq (ε : ℝ) (Q : Fin 2 → Multiplier d)
    (fIni : Fin 2 → WienerAlgebra d L) (j : ℕ) (η : Fin 2) (s : ℝ) (k : Fin d → ℤ) :
    fourierHat (signedDysonCoeff ε Q fIni j η 1 s) k *
        fourierHat (signedDysonCoeff ε Q fIni j η (-1) s) (-k) =
      ((‖fourierHat (dysonCoeff ε Q fIni j η s) k‖ ^ 2 : ℝ) : ℂ) := by
  rw [signedDysonCoeff, signedDysonCoeff, signConjugate_one, signConjugate_neg_one,
    WienerAlgebra.fourierHat_conj, neg_neg, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- The product of two signed Dyson coefficients is integrable. -/
theorem integrable_fourierHat_signed_mul (ε : ℝ) (Q : Fin 2 → Multiplier d) {R : ℝ}
    (hR : 0 < R) {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ}
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M)
    (η₁ η₂ : Fin 2) (ι₁ ι₂ : ℤˣ) (n₁ n₂ : ℕ) {s : ℝ} (hs : 0 ≤ s) (k : Fin d → ℤ) :
    Integrable (fun ω ↦ fourierHat (signedDysonCoeff ε Q (fIni ω) n₁ η₁ ι₁ s) k *
        fourierHat (signedDysonCoeff ε Q (fIni ω) n₂ η₂ ι₂ s) (-k)) P := by
  set μ : (Fin d → ℤ) → Fin 2 → Ω → ℂ := fun k η ω ↦ fourierHat (fIni ω η) k with hμ
  have hG := hdata.ae_signedMode_eq_zero hL.out hR.le hM
  have hpt : ∀ᵐ ω ∂P, fourierHat (signedDysonCoeff ε Q (fIni ω) n₁ η₁ ι₁ s) k *
      fourierHat (signedDysonCoeff ε Q (fIni ω) n₂ η₂ ι₂ s) (-k) =
      ∑ T₁ : trees n₁ ι₁ η₁, ∑ T₂ : trees n₂ ι₂ η₂,
        treeConst (d := d) (L := L) ε n₁ T₁.1 * treeConst (d := d) (L := L) ε n₂ T₂.1 *
          ∑ κ₁ ∈ decoFinset L R T₁.1 k, ∑ κ₂ ∈ decoFinset L R T₂.1 (-k),
            detTerm L Q T₁.1 s κ₁ * detTerm L Q T₂.1 s κ₂ *
              (leafProd μ T₁.1 κ₁ ω * leafProd μ T₂.1 κ₂ ω) := by
    filter_upwards [hG] with ω hω
    have hzero : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
        initialMode (fIni ω) η ι k = 0 := fun η ι k hk ↦ hω η ι k hk
    rw [fourierHat_signedDysonCoeff_eq_sum ε Q (fIni ω) hzero n₁ η₁ ι₁ hs k,
      fourierHat_signedDysonCoeff_eq_sum ε Q (fIni ω) hzero n₂ η₂ ι₂ hs (-k), sum_mul_sum]
    refine sum_congr rfl fun T₁ _ ↦ sum_congr rfl fun T₂ _ ↦ ?_
    rw [mul_mul_mul_comm, sum_mul_sum]
    congr 1
    refine sum_congr rfl fun κ₁ _ ↦ sum_congr rfl fun κ₂ _ ↦ ?_
    rw [decoratedTerm_eq_detTerm_mul, decoratedTerm_eq_detTerm_mul]
    ring
  refine Integrable.congr ?_ (hpt.mono fun ω h ↦ h.symm)
  exact integrable_finsetSum _ fun T₁ _ ↦ integrable_finsetSum _ fun T₂ _ ↦
    (integrable_finsetSum _ fun κ₁ _ ↦ integrable_finsetSum _ fun κ₂ _ ↦
      (hdata.integrable_leafProd_mul T₁.1 T₂.1 κ₁ κ₂).const_mul _).const_mul _

/-- **The second moment of a Dyson coefficient** is integrable and bounded by the sum of the
ordered couple terms of the class `𝒞_{j,j}^{η,η,+,-}`. -/
theorem dyson_second_moment_le {ε : ℝ} (hε : 0 < ε) (Q : Fin 2 → Multiplier d)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {R : ℝ} (hR : 0 < R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M) {j : ℕ}
    (hj : 1 ≤ j) (η : Fin 2) {t : ℝ} (ht : 0 ≤ t) (k : Fin d → ℤ) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun ω ↦ ‖fourierHat (dysonCoeff ε Q (fIni ω) j η (ε⁻¹ * t)) k‖ ^ 2) P ∧
      ∫ ω, ‖fourierHat (dysonCoeff ε Q (fIni ω) j η (ε⁻¹ * t)) k‖ ^ 2 ∂P ≤
        ∑ C ∈ coupleFinset j j η η 1 (-1), ∑ e ∈ C.compatibleOrders,
          ‖C.orderedCoupleTerm ε L δ Q M t k e‖ := by
  have hs : 0 ≤ ε⁻¹ * t := mul_nonneg (inv_nonneg.mpr hε.le) ht
  have hw := integrable_fourierHat_signed_mul ε Q hR hM fIni hdata η η 1 (-1) j j hs k
  have heq : (fun ω ↦ ‖fourierHat (dysonCoeff ε Q (fIni ω) j η (ε⁻¹ * t)) k‖ ^ 2) =
      fun ω ↦ RCLike.re (fourierHat (signedDysonCoeff ε Q (fIni ω) j η 1 (ε⁻¹ * t)) k *
        fourierHat (signedDysonCoeff ε Q (fIni ω) j η (-1) (ε⁻¹ * t)) (-k)) := by
    funext ω
    rw [fourierHat_signed_mul_eq, RCLike.re_to_complex, Complex.ofReal_re]
  refine ⟨heq ▸ hw.re, ?_⟩
  rw [heq, integral_re hw, RCLike.re_to_complex,
    couple_expectation_identity hε Q M hR hM fIni hdata η η 1 (-1) j j ht k]
  calc (∑ C ∈ coupleFinset j j η η 1 (-1), C.coupleTerm ε L Q M t k).re
      ≤ ‖∑ C ∈ coupleFinset j j η η 1 (-1), C.coupleTerm ε L Q M t k‖ := Complex.re_le_norm _
    _ ≤ ∑ C ∈ coupleFinset j j η η 1 (-1), ‖C.coupleTerm ε L Q M t k‖ := norm_sum_le _ _
    _ ≤ _ := sum_le_sum fun C hC ↦ by
        obtain ⟨hT, hT'⟩ := mem_coupleFinset.mp hC
        have hcard : Fintype.card C.Node = j + j := by
          rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, card_nodeSet, card_nodeSet,
            IsTree.numNodes_eq hT, IsTree.numNodes_eq hT']
        have hn : 1 ≤ Fintype.card C.Node := by omega
        rw [C.coupleTerm_eq_sum_orderedCoupleTerm hn hδ hL.out hR.le ε Q hM ht k]
        exact norm_sum_le _ _

end WaveTurbulence
