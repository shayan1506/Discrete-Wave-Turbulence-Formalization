/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.ContourRepresentation
public import WaveTurbulence.ElementaryCoupleBound
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The ordered couple terms `J_C^{<'}`

This file formalizes eqs. (3.7) and (3.8) of the paper, which follow Corollary 3.4 (contour
representation).

For a couple with `n = n(C) ≥ 1` nodes and a compatible order `<'` with enumeration `e`, the
ordered couple term `J_C^{<'}(ε^{-1}t, k)` is `Couple.orderedCoupleTerm`:
`(-i/L^{2d})^n e^{nt/δ}/(2π) ∏_𝔫 ι_𝔫 ∑_{κ ∈ 𝒟_k(C)} ∏_𝔫 Q_𝔫
  ∫_ℝ e^{-iξt}/(nδ^{-1} - iξ) ∏_𝔫 1/(nδ^{-1} - i(ξ + ε^{-1} ω_𝔫(<'))) dξ
  ∏_{𝔩 ∈ ℒ(C)_+} M^{η_𝔩, η_{σ(𝔩)}}(κ(𝔩))`.

**Decomposition** (`coupleTerm_eq_sum_orderedCoupleTerm`): if the `M^{η,η'}` vanish outside
`B_R`, then `J_C(ε^{-1}t, k) = ∑_{<' ∈ 𝕄(𝒩(C))} J_C^{<'}(ε^{-1}t, k)` for `t ≥ 0` and `δ > 0`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open Finset MeasureTheory Torus

namespace Couple

variable (C : Couple) {d : ℕ}

/-- The ordered couple term `J_C^{<'}(ε^{-1}t, k)`, eq. (3.8). -/
def orderedCoupleTerm (ε L δ : ℝ) (Q : Fin 2 → Multiplier d)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) (t : ℝ) (k : Fin d → ℤ)
    (e : Fin (Fintype.card C.Node) ≃ C.Node) : ℂ :=
  (-Complex.I / (L : ℂ) ^ (2 * d)) ^ Fintype.card C.Node *
    ((Real.exp (Fintype.card C.Node * t / δ) / (2 * Real.pi) : ℝ) : ℂ) *
    (∏ v : C.Node, ((C.nodeSign v : ℤ) : ℂ)) *
    ∑' κ : C.Decorations d k,
      (∏ v : C.Node, C.nodeWeight L Q κ.1 v) *
        (∫ ξ : ℝ, Complex.exp (-Complex.I * ξ * t) /
            (((Fintype.card C.Node / δ : ℝ) : ℂ) - Complex.I * ξ) *
          ∏ v, 1 / (((Fintype.card C.Node / δ : ℝ) : ℂ) -
            Complex.I * (ξ + (ε⁻¹ : ℝ) * C.tailPhase L κ.1 e v))) *
        ∏ l : C.PosLeaf, M (C.leafColour l.1) (C.leafColour (C.σ l.1)) (freq L (κ.1 l))

/-- **Eq. (3.7)**: `J_C = ∑_{<'} J_C^{<'}`. -/
theorem coupleTerm_eq_sum_orderedCoupleTerm (hn : 1 ≤ Fintype.card C.Node) {δ : ℝ}
    (hδ : 0 < δ) {L R : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (ε : ℝ) (Q : Fin 2 → Multiplier d)
    {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ} (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    {t : ℝ} (ht : 0 ≤ t) (k : Fin d → ℤ) :
    C.coupleTerm ε L Q M t k =
      ∑ e ∈ C.compatibleOrders, C.orderedCoupleTerm ε L δ Q M t k e := by
  set n := Fintype.card C.Node
  set B := C.boundedDecos L R k
  set Mκ : C.Decorations d k → ℂ := fun κ ↦
    ∏ l : C.PosLeaf, M (C.leafColour l.1) (C.leafColour (C.σ l.1)) (freq L (κ.1 l))
  have hMκ : ∀ κ ∉ B, Mκ κ = 0 := by
    intro κ hκ
    change κ ∉ C.boundedDecos L R k at hκ
    simp only [Couple.boundedDecos, mem_subtype, Fintype.mem_piFinset, not_forall] at hκ
    obtain ⟨l, hl⟩ := hκ
    refine prod_eq_zero (mem_univ l) (hM _ _ _ ?_)
    rw [mem_ballFinset hL hR] at hl
    exact lt_of_not_ge hl
  set I : C.Decorations d k → (Fin n ≃ C.Node) → ℂ := fun κ e ↦
    ∫ ξ : ℝ, Complex.exp (-Complex.I * ξ * t) / (((n / δ : ℝ) : ℂ) - Complex.I * ξ) *
      ∏ v, 1 / (((n / δ : ℝ) : ℂ) - Complex.I * (ξ + (ε⁻¹ : ℝ) * C.tailPhase L κ.1 e v))
  set c : ℂ := ((Real.exp (n * t / δ) / (2 * Real.pi) : ℝ) : ℂ)
  have hcontour : ∀ κ : C.Decorations d k,
      (∫ τ in C.timeDomain t, ∏ v : C.Node,
        Complex.exp (Complex.I * ((C.nodeSign v : ℤ) : ℂ) * (ε⁻¹ : ℂ) *
          (C.nodeResonance L κ.1 v : ℂ) * τ v)) = c * ∑ e ∈ C.compatibleOrders, I κ e :=
    fun κ ↦ C.contour_representation hn hδ ht ε L κ.1
  have hleft : C.coupleTerm ε L Q M t k =
      (-Complex.I / (L : ℂ) ^ (2 * d)) ^ n * (∏ v : C.Node, ((C.nodeSign v : ℤ) : ℂ)) *
        ∑ κ ∈ B, (∏ v : C.Node, C.nodeWeight L Q κ.1 v) *
          (c * ∑ e ∈ C.compatibleOrders, I κ e) * Mκ κ := by
    rw [Couple.coupleTerm]
    congr 1
    rw [tsum_eq_sum (s := B) fun κ hκ ↦ by
      have := hMκ κ hκ
      simp only [Mκ] at this
      rw [this, mul_zero]]
    exact sum_congr rfl fun κ _ ↦ by rw [hcontour κ]
  have hright : ∀ e, C.orderedCoupleTerm ε L δ Q M t k e =
      (-Complex.I / (L : ℂ) ^ (2 * d)) ^ n * c * (∏ v : C.Node, ((C.nodeSign v : ℤ) : ℂ)) *
        ∑ κ ∈ B, (∏ v : C.Node, C.nodeWeight L Q κ.1 v) * I κ e * Mκ κ := by
    intro e
    rw [orderedCoupleTerm]
    congr 1
    exact tsum_eq_sum (s := B) fun κ hκ ↦ by
      have := hMκ κ hκ
      simp only [Mκ] at this
      rw [this, mul_zero]
  rw [hleft, sum_congr rfl fun e _ ↦ hright e]
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e _ ↦ sum_congr rfl fun κ _ ↦ ?_
  ring

end Couple

end WaveTurbulence
