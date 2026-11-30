/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.FlowerCutRankPinned
public import WaveTurbulence.ElementaryCoupleBound
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The ordered flower-couple kernels `𝒢_C^{ρ₀,ρ₁}` and their majorant

The decomposition of the flower-couple kernels `𝒢_C` of eq. (3.59) by the orders of the times, in
the library's proof of Proposition 3.24 (flower-kernel estimate), and the resolvent majorant of
each ordered kernel; the same for the differentiated kernels `𝒢'_C`. The library orders the times
of each tree separately (`(ρ₀, ρ₁) ∈ 𝕄(𝒩(T₀)) × 𝕄(𝒩(T₁))`, four time blocks); the paper's proof
of Proposition 3.24 orders all nodes of the couple (`<' ∈ 𝓜_𝔣(Node(C))`, two time blocks).

## Definitions

* `FlowerCouple.pinnedPiece`, `FlowerCouple.rootPinnedPiece`: the `(ρ₀,ρ₁)`-piece of `I_C(t,t_𝔣)`,
  resp. `I'_C(t,t_𝔣)` (product of the `ρ_i`-simplices of the two trees).
* `FlowerCouple.orderedKernel` (`𝒢_C^{ρ₀,ρ₁}`): `FlowerCouple.kernel` with `I_C`
  restricted to the `(ρ₀,ρ₁)`-piece; `FlowerCouple.orderedDerivKernel` (`𝒢'^{ρ₀,ρ₁}_C`): the same
  for `FlowerCouple.derivKernel` (`0` if some `P(𝔣_i) = r_{T_i}`).
* `FlowerMajorant.blockIntegrand ν B ω q ξ = |ν - iξ|^{-1} ∏_{𝔫 ∈ B} q_𝔫/|ν - i(ξ + ω_𝔫)|`,
  `FlowerMajorant.blockMass` (`(2π)^{-1} ∫_ℝ blockIntegrand`, `1` for an empty block),
  `FlowerMajorant.pieceMass` (upper and lower block of one tree, dampings `n^≶_ρ/δ`, tails
  `ε^{-1} segPhase`), `FlowerCouple.pinnedMass`, `FlowerCouple.rootPinnedMass` (four blocks).
* `FlowerCouple.flowerBoundedDecos`: `{κ ∈ 𝒟_{k,k_𝔣}(C) : κ(ℒ(C)_+ ∖ {𝔣₀,𝔣₁}) ⊆ B_R(0)}`.

## Main statements

* `kernel_eq_sum_orderedKernel`, `derivKernel_eq_sum_orderedDerivKernel` (the order
  decomposition): `𝒢_C = ∑_{ρ₀ ∈ 𝕄(𝒩(T₀))} ∑_{ρ₁ ∈ 𝕄(𝒩(T₁))} 𝒢_C^{ρ₀,ρ₁}` for `0 ≤ t_𝔣 ≤ t` (and
  the same for `𝒢'_C`), if the `M^{η,η'}` vanish outside `B_R`.
* `norm_orderedKernel_le_sum_piece`, `norm_orderedDerivKernel_le_sum_piece` (time-domain form):
  `|𝒢_C^{ρ₀,ρ₁}| ≤ ε² L^{-2d(n-1)} B B_M^{2n} ∑_κ ∏_i (|piece integral of T_i| ∏ |Q_𝔫|)`.
* `norm_orderedKernel_le`, `norm_orderedDerivKernel_le` (resolvent form): for `δ > 0`,
  `0 ≤ t_𝔣 ≤ t ≤ δ`,
  `|𝒢_C^{ρ₀,ρ₁}| ≤ ε² L^{-2d(n-1)} e^{n-2} B B_M^{2n} ∑_κ m_C^{ρ₀,ρ₁}(κ)` and
  `|𝒢'^{ρ₀,ρ₁}_C| ≤ ε² L^{-2d(n-1)} e^{n-4} B B_M^{2n} ∑_κ |Q_{r_{T₀}}| |Q_{r_{T₁}}|
  m'^{ρ₀,ρ₁}_C(κ)`;
  `norm_orderedKernel_le_of_mass_le`, `norm_orderedDerivKernel_le_of_mass_le` (the forms with a
  bound on the summed masses).
  Here `B ≥ 0` is any bound on `|Q_{P(𝔣₀)}(κ)| |Q_{P(𝔣₁)}(κ)|` over `𝒟_{k,k_𝔣}(C)` (as in the
  core lemma `flowerKernel_pinned_bound`), `n = n(C)`, and `B_M` bounds the covariances.

## Constants

* `(2π)^{-1}` per nonempty block (no factor for an empty block);
  `e^{ν^>(t - t_𝔣) + ν^< t_𝔣} ≤ e^{n^> + n^<} = e^{n(T_i) - 1}` for `ν^≶ = n^≶/δ` and `t ≤ δ`, so
  `e^{n-2}` for `𝒢_C` and `e^{n-4}` for `𝒢'_C` (blocks of total size `n - 4`). These factors, `B`
  and `B_M^{2n}` are absorbed into the constant `Λ^{n+1}` of the summed bound.
* `|ℒ(C)_+ ∖ {𝔣₀,𝔣₁}| = 2n` (`card_pairedLeaf`).
* For `𝒢'_C`, the two root coefficients are kept inside the decoration sum.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Complex
open scoped Real

namespace WaveTurbulence

open Torus

/-! ## Tree level: the integral over `I_T(t,t_ñ)` resp. `I'_T(t,t_𝔣)` as a sum of pieces -/

namespace LabelledTree

open PinnedSimplex

variable (T : LabelledTree) (ñ : ↥T.nodeSet)

/-- `∫_{I_T(t,t_ñ)} = ∑_{ρ ∈ 𝕄(𝒩(T))} ∫_{ρ-piece}` for the phase integrands. -/
theorem ordAux_integral_pinned_eq_sum_piece (a : ↥T.nodeSet → ℝ) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) :
    ∫ τ in T.pinnedTimeDomain ñ t s, ∏ v : {v : ↥T.nodeSet // v ≠ ñ},
        Complex.exp (Complex.I * a v * τ v) =
      ∑ e ∈ linExt T.nodeLE, ∫ τ in piece ñ (· ≠ ñ) e t s,
        ∏ v : {v : ↥T.nodeSet // v ≠ ñ}, Complex.exp (Complex.I * a v * τ v) :=
  integral_region_eq_sum (T.pinHyp_pinned ñ) hs hst _ (integrableOn_region_phase a t s)

/-- `∫_{I'_T(t,t_𝔣)} = ∑_{ρ ∈ 𝕄(𝒩(T))} ∫_{ρ-piece}` for the phase integrands. -/
theorem ordAux_integral_rootPinned_eq_sum_piece (a : ↥T.nodeSet → ℝ) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) :
    ∫ τ in T.rootPinnedTimeDomain ñ t s, ∏ v : {v : ↥T.nodeSet // v ≠ ñ ∧ v.1 ≠ []},
        Complex.exp (Complex.I * a v * τ v) =
      ∑ e ∈ linExt T.nodeLE, ∫ τ in piece ñ (fun v ↦ v ≠ ñ ∧ v.1 ≠ []) e t s,
        ∏ v : {v : ↥T.nodeSet // v ≠ ñ ∧ v.1 ≠ []}, Complex.exp (Complex.I * a v * τ v) :=
  integral_region_eq_sum (T.pinHyp_rootPinned ñ) hs hst _ (integrableOn_region_phase a t s)

end LabelledTree

/-! ## Generic level: the block majorant -/

namespace FlowerMajorant

open PinnedSimplex

variable {ι : Type*}

/-- The majorant integrand of one time block:
`|ν - iξ|^{-1} ∏_{𝔫 ∈ B} q_𝔫 / |ν - i(ξ + ω_𝔫)|`. -/
def blockIntegrand (ν : ℝ) (B : Finset ι) (ω q : ι → ℝ) (ξ : ℝ) : ℝ :=
  ‖(ν : ℂ) - Complex.I * (ξ : ℂ)‖⁻¹ *
    ∏ v ∈ B, q v / ‖(ν : ℂ) - Complex.I * ((ξ + ω v : ℝ) : ℂ)‖

/-- The mass of one time block: `(2π)^{-1} ∫_ℝ |ν - iξ|^{-1} ∏_{𝔫 ∈ B} q_𝔫/|ν - i(ξ + ω_𝔫)| dξ`
for a nonempty block, and `1` for an empty one (an empty block has no Fourier variable, no
integral, no denominators and no factor `(2π)^{-1}`). -/
def blockMass (ν : ℝ) (B : Finset ι) (ω q : ι → ℝ) : ENNReal :=
  if B.Nonempty then
    ENNReal.ofReal (2 * π)⁻¹ * ∫⁻ ξ, ENNReal.ofReal (blockIntegrand ν B ω q ξ)
  else 1

/-- **Majorant of one block factor**: `|F_B| ∏_{𝔫 ∈ B} q_𝔫 ≤ e^{νt} · m_B`, where `F_B` is the
block factor of the pinned resolvent formula and `m_B` the block mass (no integrability
assumption is needed). -/
theorem norm_blockFactor_mul_prod_le {ν t : ℝ} (hνt : 0 ≤ ν * t) (B : Finset ι)
    (ω : ι → ℝ) {q : ι → ℝ} (hq : ∀ v ∈ B, 0 ≤ q v) :
    ‖blockFactor ν t B ω‖ * ∏ v ∈ B, q v ≤ Real.exp (ν * t) * (blockMass ν B ω q).toReal := by
  unfold blockFactor blockMass
  split_ifs with hB
  · set f : ℝ → ℂ := fun ξ ↦ Complex.exp (-I * ξ * t) / ((ν : ℂ) - I * ξ) *
      ∏ v ∈ B, 1 / ((ν : ℂ) - I * (ξ + ω v)) with hf
    have hq0 : 0 ≤ ∏ v ∈ B, q v := Finset.prod_nonneg hq
    have hpt : ∀ ξ : ℝ, ‖f ξ‖ * ∏ v ∈ B, q v = blockIntegrand ν B ω q ξ := by
      intro ξ
      have hexp : ‖Complex.exp (-I * ξ * t)‖ = 1 := by
        rw [show -I * (ξ : ℂ) * t = ((-(ξ * t) : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      have hden : ∀ v, ‖(ν : ℂ) - I * (ξ + ω v)‖ = ‖(ν : ℂ) - I * ((ξ + ω v : ℝ) : ℂ)‖ := by
        intro v
        push_cast
        rfl
      rw [hf, blockIntegrand, norm_mul, norm_div, hexp, norm_prod, one_div, mul_assoc,
        ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [norm_div, norm_one, hden, div_eq_mul_inv, div_eq_mul_inv, one_mul, mul_comm]
    have hint : ‖∫ ξ, f ξ‖ * ∏ v ∈ B, q v ≤
        (∫⁻ ξ, ENNReal.ofReal (blockIntegrand ν B ω q ξ)).toReal := by
      calc ‖∫ ξ, f ξ‖ * ∏ v ∈ B, q v
          ≤ (∫⁻ ξ, ENNReal.ofReal ‖f ξ‖).toReal * ∏ v ∈ B, q v :=
            mul_le_mul_of_nonneg_right (norm_integral_le_lintegral_norm f) hq0
        _ = (∫⁻ ξ, ENNReal.ofReal ‖f ξ‖ * ENNReal.ofReal (∏ v ∈ B, q v)).toReal := by
            rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
              ENNReal.toReal_ofReal hq0]
        _ = (∫⁻ ξ, ENNReal.ofReal (blockIntegrand ν B ω q ξ)).toReal := by
            congr 1
            refine lintegral_congr fun ξ ↦ ?_
            rw [← ENNReal.ofReal_mul (norm_nonneg _), hpt]
    have hc : 0 ≤ Real.exp (ν * t) / (2 * π) := by positivity
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    calc Real.exp (ν * t) / (2 * π) * ‖∫ ξ, f ξ‖ * ∏ v ∈ B, q v
        = Real.exp (ν * t) / (2 * π) * (‖∫ ξ, f ξ‖ * ∏ v ∈ B, q v) := by ring
      _ ≤ Real.exp (ν * t) / (2 * π) * (∫⁻ ξ, ENNReal.ofReal (blockIntegrand ν B ω q ξ)).toReal :=
          mul_le_mul_of_nonneg_left hint hc
      _ = Real.exp (ν * t) * ((2 * π)⁻¹ *
            (∫⁻ ξ, ENNReal.ofReal (blockIntegrand ν B ω q ξ)).toReal) := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hB, Finset.prod_empty, norm_one,
      ENNReal.toReal_one, mul_one, mul_one]
    exact Real.one_le_exp hνt

theorem blockMass_congr {ν : ℝ} {B : Finset ι} {ω ω' q q' : ι → ℝ} (hω : ∀ v ∈ B, ω v = ω' v)
    (hq : ∀ v ∈ B, q v = q' v) : blockMass ν B ω q = blockMass ν B ω' q' := by
  unfold blockMass blockIntegrand
  split_ifs
  · congr 1
    refine lintegral_congr fun ξ ↦ ?_
    congr 2
    exact Finset.prod_congr rfl fun v hv ↦ by rw [hω v hv, hq v hv]
  · rfl

/-- Block masses are invariant under relabelling the nodes. -/
theorem blockMass_map {κ' : Type*} (f : ι ↪ κ') (ν : ℝ) (B : Finset ι) (ω q : κ' → ℝ) :
    blockMass ν (B.map f) ω q = blockMass ν B (fun v ↦ ω (f v)) (fun v ↦ q (f v)) := by
  simp only [blockMass, blockIntegrand, Finset.map_nonempty, Finset.prod_map]

variable [Fintype ι] {ñ : ι} {P : ι → Prop} [DecidablePred P]

/-- `∏_{integrated 𝔫} q_𝔫 = ∏_{𝒩^{>_ρ}} q_𝔫 · ∏_{𝒩^{<_ρ}} q_𝔫`. -/
theorem prod_eq_prod_upperBlock_mul_prod_lowerBlock (hñ : ¬ P ñ)
    (e : Fin (Fintype.card ι) ≃ ι) {M : Type*} [CommMonoid M] (q : ι → M) :
    ∏ v : {v // P v}, q v = (∏ v ∈ upperBlock ñ P e, q v) * ∏ v ∈ lowerBlock ñ P e, q v := by
  classical
  rw [← Finset.prod_subtype (Finset.univ.filter P) (by simp), ← Finset.prod_union]
  · congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, upperBlock, lowerBlock,
      Finset.mem_union]
    constructor
    · intro hv
      have hne : e.symm v ≠ e.symm ñ := fun h ↦ hñ (e.symm.injective h ▸ hv)
      rcases hne.lt_or_gt with h | h
      · exact Or.inr ⟨hv, h⟩
      · exact Or.inl ⟨hv, h⟩
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
  · refine Finset.disjoint_left.mpr fun v hv hv' ↦ ?_
    simp only [upperBlock, lowerBlock, Finset.mem_filter] at hv hv'
    exact absurd (hv.2.2.trans hv'.2.2) (lt_irrefl _)

variable (ñ P) in
/-- The mass of the two blocks of one tree for the order `e`, with the dampings
`ν^≶_ρ = δ^{-1} n^≶_ρ` and the tails `c ω^ρ_𝔫` (`c = ε^{-1}`, `ω^ρ_𝔫` the segmented phases of the
phases `b_𝔫 = ι_𝔫 Ω_𝔫`). -/
def pieceMass (δ : ℝ) (e : Fin (Fintype.card ι) ≃ ι) (c : ℝ) (b q : ι → ℝ) : ENNReal :=
  blockMass ((upperBlock ñ P e).card / δ) (upperBlock ñ P e) (fun v ↦ c * segPhase ñ P e b v) q *
    blockMass ((lowerBlock ñ P e).card / δ) (lowerBlock ñ P e)
      (fun v ↦ c * segPhase ñ P e b v) q

/-- **Majorant of one ordered summand** (one tree, the pinned resolvent formula):
for `δ > 0`, `0 ≤ s ≤ t ≤ δ` and weights `q ≥ 0`,
`|e^{iω_𝔣 s} F^>_ρ(t-s) F^<_ρ(s)| ∏_{integrated 𝔫} q_𝔫 ≤ e^{n^< + n^>} m^>_ρ m^<_ρ`, using
`e^{ν^>_ρ(t - s) + ν^<_ρ s} ≤ e^{n^>_ρ + n^<_ρ}`. -/
theorem norm_orderedTerm_mul_prod_le (hñ : ¬ P ñ) (e : Fin (Fintype.card ι) ≃ ι) (c : ℝ)
    (b : ι → ℝ) {q : ι → ℝ} (hq : ∀ v, 0 ≤ q v) {δ s t : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s)
    (hst : s ≤ t) (htδ : t ≤ δ) :
    ‖orderedTerm ñ P δ t s e (fun w ↦ c * b w)‖ * ∏ v : {v // P v}, q v ≤
      Real.exp (Fintype.card {v // P v}) * (pieceMass ñ P δ e c b q).toReal := by
  set nu := (upperBlock ñ P e).card
  set nl := (lowerBlock ñ P e).card
  have hup : (nu : ℝ) / δ * (t - s) ≤ nu := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hδ]
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hlo : (nl : ℝ) / δ * s ≤ nl := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hδ]
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have h1 := norm_blockFactor_mul_prod_le (ν := (nu : ℝ) / δ) (t := t - s)
    (mul_nonneg (by positivity) (by linarith)) (upperBlock ñ P e)
    (fun v ↦ c * segPhase ñ P e b v) (q := q) fun v _ ↦ hq v
  have h2 := norm_blockFactor_mul_prod_le (ν := (nl : ℝ) / δ) (t := s)
    (mul_nonneg (by positivity) hs) (lowerBlock ñ P e)
    (fun v ↦ c * segPhase ñ P e b v) (q := q) fun v _ ↦ hq v
  have hcard : (Fintype.card {v // P v} : ℝ) = nu + nl := by
    rw [← card_lowerBlock_add_card_upperBlock hñ e]
    push_cast
    ring
  rw [orderedTerm_mul, norm_mul, norm_mul, norm_exp_I_mul, one_mul,
    prod_eq_prod_upperBlock_mul_prod_lowerBlock hñ e, pieceMass, ENNReal.toReal_mul, hcard]
  calc ‖blockFactor (nu / δ) (t - s) (upperBlock ñ P e) fun v ↦ c * segPhase ñ P e b v‖ *
        ‖blockFactor (nl / δ) s (lowerBlock ñ P e) fun v ↦ c * segPhase ñ P e b v‖ *
        ((∏ v ∈ upperBlock ñ P e, q v) * ∏ v ∈ lowerBlock ñ P e, q v)
      = (‖blockFactor (nu / δ) (t - s) (upperBlock ñ P e) fun v ↦ c * segPhase ñ P e b v‖ *
          ∏ v ∈ upperBlock ñ P e, q v) *
        (‖blockFactor (nl / δ) s (lowerBlock ñ P e) fun v ↦ c * segPhase ñ P e b v‖ *
          ∏ v ∈ lowerBlock ñ P e, q v) := by ring
    _ ≤ (Real.exp (nu / δ * (t - s)) * (blockMass (nu / δ) (upperBlock ñ P e)
          (fun v ↦ c * segPhase ñ P e b v) q).toReal) *
        (Real.exp (nl / δ * s) * (blockMass (nl / δ) (lowerBlock ñ P e)
          (fun v ↦ c * segPhase ñ P e b v) q).toReal) :=
        mul_le_mul h1 h2 (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun v _ ↦ hq v))
          (mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg)
    _ ≤ (Real.exp nu * (blockMass (nu / δ) (upperBlock ñ P e)
          (fun v ↦ c * segPhase ñ P e b v) q).toReal) *
        (Real.exp nl * (blockMass (nl / δ) (lowerBlock ñ P e)
          (fun v ↦ c * segPhase ñ P e b v) q).toReal) := by
        gcongr
    _ = Real.exp (nu + nl) * ((blockMass (nu / δ) (upperBlock ñ P e)
          (fun v ↦ c * segPhase ñ P e b v) q).toReal *
        (blockMass (nl / δ) (lowerBlock ñ P e) (fun v ↦ c * segPhase ñ P e b v) q).toReal) := by
        rw [Real.exp_add]
        ring

/-- **Majorant of one piece integral**, in the form used for the kernels: the integral of the
phases `e^{i c b_𝔫 t_𝔫}` over the `ρ`-piece. -/
theorem norm_integral_piece_mul_prod_le (hñ : ¬ P ñ) (e : Fin (Fintype.card ι) ≃ ι) (c : ℝ)
    (b : ι → ℝ) {q : ι → ℝ} (hq : ∀ v, 0 ≤ q v) {δ s t : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s)
    (hst : s ≤ t) (htδ : t ≤ δ) :
    ‖∫ τ in piece ñ P e t s, ∏ v : {v // P v}, Complex.exp (Complex.I * (c * b v : ℝ) * τ v)‖ *
        ∏ v : {v // P v}, q v ≤
      Real.exp (Fintype.card {v // P v}) * (pieceMass ñ P δ e c b q).toReal := by
  have h := orderedTerm_eq_integral_piece hñ e (fun w ↦ c * b w) hδ hs hst
  rw [← h]
  exact norm_orderedTerm_mul_prod_le hñ e c b hq hδ hs hst htδ

end FlowerMajorant

/-! ## Couple level: the ordered kernels and the decompositions -/

namespace FlowerCouple

open PinnedSimplex FlowerMajorant

variable {N m₁ m₂ : ℕ} {η η' : Fin 2} {ι : ℤˣ} (C : FlowerCouple N m₁ m₂ η η' ι) {d : ℕ}

/-- The `(ρ₀, ρ₁)`-piece of `I_C(t, t_𝔣) = I_{T₀}(t, t_𝔣) × I_{T₁}(t, t_𝔣)`: the `ρ₀`-simplex
of `I_{T₀}(t,t_𝔣)` times the `ρ₁`-simplex of `I_{T₁}(t,t_𝔣)`. -/
def pinnedPiece (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (ρ₀ : Fin (Fintype.card ↥C.T₀.toTree.nodeSet) ≃ ↥C.T₀.toTree.nodeSet)
    (ρ₁ : Fin (Fintype.card ↥C.T₁.toTree.nodeSet) ≃ ↥C.T₁.toTree.nodeSet) (t s : ℝ) :
    Set (C.PinnedNode hm₁ hm₂ → ℝ) :=
  {τ | (fun v ↦ τ (Sum.inl v)) ∈
      piece (C.T₀.flowerParent hm₁) (· ≠ C.T₀.flowerParent hm₁) ρ₀ t s ∧
    (fun v ↦ τ (Sum.inr v)) ∈ piece (C.T₁.flowerParent hm₂) (· ≠ C.T₁.flowerParent hm₂) ρ₁ t s}

/-- The `(ρ₀, ρ₁)`-piece of `I'_C(t, t_𝔣) = I'_{T₀}(t, t_𝔣) × I'_{T₁}(t, t_𝔣)`. -/
def rootPinnedPiece (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (ρ₀ : Fin (Fintype.card ↥C.T₀.toTree.nodeSet) ≃ ↥C.T₀.toTree.nodeSet)
    (ρ₁ : Fin (Fintype.card ↥C.T₁.toTree.nodeSet) ≃ ↥C.T₁.toTree.nodeSet) (t s : ℝ) :
    Set (C.RootPinnedNode hm₁ hm₂ → ℝ) :=
  {τ | (fun v ↦ τ (Sum.inl v)) ∈
      piece (C.T₀.flowerParent hm₁) (fun v ↦ v ≠ C.T₀.flowerParent hm₁ ∧ v.1 ≠ []) ρ₀ t s ∧
    (fun v ↦ τ (Sum.inr v)) ∈
      piece (C.T₁.flowerParent hm₂) (fun v ↦ v ≠ C.T₁.flowerParent hm₂ ∧ v.1 ≠ []) ρ₁ t s}

/-- **The ordered flower-couple kernel** `𝒢_C^{ρ₀,ρ₁}(ε^{-1}t, ε^{-1}t_𝔣, k, k_𝔣)`: the
contribution to eq. (3.59) (`FlowerCouple.kernel`) obtained by restricting `I_{T_i}(t,t_𝔣)` to the
`ρ_i`-simplex, `i = 0, 1`. Every other factor is that of `FlowerCouple.kernel`. Defined for every
pair of enumerations; only `ρ_i ∈ 𝕄(𝒩(T_i))` enter the order decomposition
(`kernel_eq_sum_orderedKernel`). -/
def orderedKernel (ε L : ℝ) (Q : Fin 2 → Multiplier d) (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ)
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (_hσ : C.σ (Sum.inl C.T₀.flowerLeaf) = Sum.inr C.T₁.flowerLeaf)
    (ρ₀ : Fin (Fintype.card ↥C.T₀.toTree.nodeSet) ≃ ↥C.T₀.toTree.nodeSet)
    (ρ₁ : Fin (Fintype.card ↥C.T₁.toTree.nodeSet) ≃ ↥C.T₁.toTree.nodeSet)
    (t s : ℝ) (k k𝔣 : Fin d → ℤ) : ℂ :=
  (ε : ℂ) ^ 2 * (-Complex.I) ^ Fintype.card C.toCouple.Node /
      (L : ℂ) ^ (2 * d * (Fintype.card C.toCouple.Node - 1)) *
    (∏ v : C.toCouple.Node, ((C.toCouple.nodeSign v : ℤ) : ℂ)) *
    ∑' κ : C.Decorations d k k𝔣,
      (∏ v : C.toCouple.Node, C.toCouple.nodeWeight L Q κ.1.1 v) *
        Complex.exp (Complex.I * (ε⁻¹ : ℂ) * s *
          (((C.toCouple.nodeSign (Sum.inl (C.T₀.flowerParent hm₁)) : ℤ) : ℂ) *
              (C.toCouple.nodeResonance L κ.1.1 (Sum.inl (C.T₀.flowerParent hm₁)) : ℂ) +
            ((C.toCouple.nodeSign (Sum.inr (C.T₁.flowerParent hm₂)) : ℤ) : ℂ) *
              (C.toCouple.nodeResonance L κ.1.1 (Sum.inr (C.T₁.flowerParent hm₂)) : ℂ))) *
        (∫ τ in C.pinnedPiece hm₁ hm₂ ρ₀ ρ₁ t s, ∏ v : C.PinnedNode hm₁ hm₂,
          Complex.exp (Complex.I * ((C.toCouple.nodeSign (C.pinnedNodeVal v) : ℤ) : ℂ) *
            (ε⁻¹ : ℂ) * (C.toCouple.nodeResonance L κ.1.1 (C.pinnedNodeVal v) : ℂ) * τ v)) *
        ∏ l : C.PairedLeaf,
          M (C.toCouple.leafColour l.1.1) (C.toCouple.leafColour (C.toCouple.σ l.1.1))
            (freq L (κ.1.1 l.1))

/-- **The ordered differentiated kernel** `𝒢'^{ρ₀,ρ₁}_C`: `0` if `P(𝔣_i) = r_{T_i}` for some `i`
(as `FlowerCouple.derivKernel`); otherwise `FlowerCouple.derivKernel` with `I'_{T_i}(t,t_𝔣)`
restricted to the `ρ_i`-simplex (blocks `𝒩^{<_{ρ_i}}` and `𝒩^{>_{ρ_i}} ∖ {r_{T_i}}`). -/
def orderedDerivKernel (ε L : ℝ) (Q : Fin 2 → Multiplier d)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (_hσ : C.σ (Sum.inl C.T₀.flowerLeaf) = Sum.inr C.T₁.flowerLeaf)
    (ρ₀ : Fin (Fintype.card ↥C.T₀.toTree.nodeSet) ≃ ↥C.T₀.toTree.nodeSet)
    (ρ₁ : Fin (Fintype.card ↥C.T₁.toTree.nodeSet) ≃ ↥C.T₁.toTree.nodeSet)
    (t s : ℝ) (k k𝔣 : Fin d → ℤ) : ℂ :=
  if C.T₀.flowerParent hm₁ = C.T₀.rootNode hm₁ ∨ C.T₁.flowerParent hm₂ = C.T₁.rootNode hm₂ then 0
  else
  (ε : ℂ) ^ 2 * (-Complex.I) ^ Fintype.card C.toCouple.Node /
      (L : ℂ) ^ (2 * d * (Fintype.card C.toCouple.Node - 1)) *
    (∏ v : C.toCouple.Node, ((C.toCouple.nodeSign v : ℤ) : ℂ)) *
    ∑' κ : C.Decorations d k k𝔣,
      (∏ v : C.toCouple.Node, C.toCouple.nodeWeight L Q κ.1.1 v) *
        Complex.exp (Complex.I * (ε⁻¹ : ℂ) * s *
          (((C.toCouple.nodeSign (Sum.inl (C.T₀.flowerParent hm₁)) : ℤ) : ℂ) *
              (C.toCouple.nodeResonance L κ.1.1 (Sum.inl (C.T₀.flowerParent hm₁)) : ℂ) +
            ((C.toCouple.nodeSign (Sum.inr (C.T₁.flowerParent hm₂)) : ℤ) : ℂ) *
              (C.toCouple.nodeResonance L κ.1.1 (Sum.inr (C.T₁.flowerParent hm₂)) : ℂ))) *
        (Complex.exp (Complex.I * (ε⁻¹ : ℂ) * t *
          (((C.toCouple.nodeSign (Sum.inl (C.T₀.rootNode hm₁)) : ℤ) : ℂ) *
              (C.toCouple.nodeResonance L κ.1.1 (Sum.inl (C.T₀.rootNode hm₁)) : ℂ) +
            ((C.toCouple.nodeSign (Sum.inr (C.T₁.rootNode hm₂)) : ℤ) : ℂ) *
              (C.toCouple.nodeResonance L κ.1.1 (Sum.inr (C.T₁.rootNode hm₂)) : ℂ))) *
          ∫ τ in C.rootPinnedPiece hm₁ hm₂ ρ₀ ρ₁ t s, ∏ v : C.RootPinnedNode hm₁ hm₂,
            Complex.exp (Complex.I * ((C.toCouple.nodeSign (C.rootPinnedNodeVal v) : ℤ) : ℂ) *
              (ε⁻¹ : ℂ) * (C.toCouple.nodeResonance L κ.1.1 (C.rootPinnedNodeVal v) : ℂ) *
                τ v)) *
        ∏ l : C.PairedLeaf,
          M (C.toCouple.leafColour l.1.1) (C.toCouple.leafColour (C.toCouple.σ l.1.1))
            (freq L (κ.1.1 l.1))

/-! ### The time factors as sums over the pieces -/

/-- `∫_{I_C(t,t_𝔣)} = ∑_{ρ₀, ρ₁} ∫_{(ρ₀,ρ₁)-piece}` for the phase integrands, `0 ≤ t_𝔣 ≤ t`. -/
theorem ordAux_integral_pinnedTimeDomain_eq_sum (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (a : C.toCouple.Node → ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫ τ in C.pinnedTimeDomain hm₁ hm₂ t s, ∏ v : C.PinnedNode hm₁ hm₂,
        Complex.exp (Complex.I * a (C.pinnedNodeVal v) * τ v) =
      ∑ ρ₀ ∈ linExt C.T₀.toTree.nodeLE, ∑ ρ₁ ∈ linExt C.T₁.toTree.nodeLE,
        ∫ τ in C.pinnedPiece hm₁ hm₂ ρ₀ ρ₁ t s, ∏ v : C.PinnedNode hm₁ hm₂,
          Complex.exp (Complex.I * a (C.pinnedNodeVal v) * τ v) := by
  rw [C.integral_pinnedTimeDomain_eq_mul hm₁ hm₂ a t s,
    C.T₀.toTree.ordAux_integral_pinned_eq_sum_piece _ (fun v ↦ a (Sum.inl v)) hs hst,
    C.T₁.toTree.ordAux_integral_pinned_eq_sum_piece _ (fun v ↦ a (Sum.inr v)) hs hst,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun ρ₀ _ ↦ Finset.sum_congr rfl fun ρ₁ _ ↦ ?_
  rw [pinnedPiece, ← pinAux_integral_sum_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  beta_reduce
  rw [Fintype.prod_sum_type]
  rfl

/-- `∫_{I'_C(t,t_𝔣)} = ∑_{ρ₀, ρ₁} ∫_{(ρ₀,ρ₁)-piece}` for the phase integrands, `0 ≤ t_𝔣 ≤ t`. -/
theorem ordAux_integral_rootPinnedTimeDomain_eq_sum (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (a : C.toCouple.Node → ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫ τ in C.rootPinnedTimeDomain hm₁ hm₂ t s, ∏ v : C.RootPinnedNode hm₁ hm₂,
        Complex.exp (Complex.I * a (C.rootPinnedNodeVal v) * τ v) =
      ∑ ρ₀ ∈ linExt C.T₀.toTree.nodeLE, ∑ ρ₁ ∈ linExt C.T₁.toTree.nodeLE,
        ∫ τ in C.rootPinnedPiece hm₁ hm₂ ρ₀ ρ₁ t s, ∏ v : C.RootPinnedNode hm₁ hm₂,
          Complex.exp (Complex.I * a (C.rootPinnedNodeVal v) * τ v) := by
  rw [C.integral_rootPinnedTimeDomain_eq_mul hm₁ hm₂ a t s,
    C.T₀.toTree.ordAux_integral_rootPinned_eq_sum_piece _ (fun v ↦ a (Sum.inl v)) hs hst,
    C.T₁.toTree.ordAux_integral_rootPinned_eq_sum_piece _ (fun v ↦ a (Sum.inr v)) hs hst,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun ρ₀ _ ↦ Finset.sum_congr rfl fun ρ₁ _ ↦ ?_
  rw [rootPinnedPiece, ← pinAux_integral_sum_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  beta_reduce
  rw [Fintype.prod_sum_type]
  rfl

/-- The kernel phase `e^{i ι_𝔫 ε^{-1} Ω_𝔫 τ}` in the form `e^{i a_𝔫 τ}` with
`a_𝔫 = ε^{-1}(ι_𝔫 Ω_𝔫)`. -/
theorem ordAux_exp_phase (ε L : ℝ) (κ : C.toCouple.Decoration d) (w : C.toCouple.Node) (x : ℝ) :
    Complex.exp (Complex.I * ((C.toCouple.nodeSign w : ℤ) : ℂ) * (ε⁻¹ : ℂ) *
        (C.toCouple.nodeResonance L κ w : ℂ) * x) =
      Complex.exp (Complex.I *
        ((ε⁻¹ * (((C.toCouple.nodeSign w : ℤ) : ℝ) * C.toCouple.nodeResonance L κ w) : ℝ) : ℂ) *
          x) := by
  congr 1
  push_cast
  ring

/-- Swapping a decoration series with a double finite sum. -/
theorem ordAux_mul_tsum_sum_sum {α β γ : Type*} (s : Finset β) (s' : Finset γ) (c : ℂ)
    (f : β → γ → α → ℂ) (hf : ∀ i ∈ s, ∀ j ∈ s', Summable (f i j)) :
    c * ∑' κ, ∑ i ∈ s, ∑ j ∈ s', f i j κ = ∑ i ∈ s, ∑ j ∈ s', c * ∑' κ, f i j κ := by
  rw [Summable.tsum_finsetSum fun i hi ↦ summable_sum fun j hj ↦ hf i hi j hj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Summable.tsum_finsetSum fun j hj ↦ hf i hi j hj, Finset.mul_sum]

/-- **The order decomposition**: if the `M^{η,η'}` vanish outside `B_R` and
`0 ≤ t_𝔣 ≤ t`, then `𝒢_C = ∑_{ρ₀ ∈ 𝕄(𝒩(T₀))} ∑_{ρ₁ ∈ 𝕄(𝒩(T₁))} 𝒢_C^{ρ₀,ρ₁}`. -/
theorem kernel_eq_sum_orderedKernel {L : ℝ} [Fact (0 < L)] (ε : ℝ) (Q : Fin 2 → Multiplier d)
    {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hσ : C.σ (Sum.inl C.T₀.flowerLeaf) = Sum.inr C.T₁.flowerLeaf) {t s : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (k k𝔣 : Fin d → ℤ) :
    C.kernel ε L Q M hm₁ hm₂ hσ t s k k𝔣 =
      ∑ ρ₀ ∈ linExt C.T₀.toTree.nodeLE, ∑ ρ₁ ∈ linExt C.T₁.toTree.nodeLE,
        C.orderedKernel ε L Q M hm₁ hm₂ hσ ρ₀ ρ₁ t s k k𝔣 := by
  have htime : ∀ κ : C.Decorations d k k𝔣,
      (∫ τ in C.pinnedTimeDomain hm₁ hm₂ t s, ∏ v : C.PinnedNode hm₁ hm₂,
          Complex.exp (Complex.I * ((C.toCouple.nodeSign (C.pinnedNodeVal v) : ℤ) : ℂ) *
            (ε⁻¹ : ℂ) * (C.toCouple.nodeResonance L κ.1.1 (C.pinnedNodeVal v) : ℂ) * τ v)) =
        ∑ ρ₀ ∈ linExt C.T₀.toTree.nodeLE, ∑ ρ₁ ∈ linExt C.T₁.toTree.nodeLE,
          ∫ τ in C.pinnedPiece hm₁ hm₂ ρ₀ ρ₁ t s, ∏ v : C.PinnedNode hm₁ hm₂,
            Complex.exp (Complex.I * ((C.toCouple.nodeSign (C.pinnedNodeVal v) : ℤ) : ℂ) *
              (ε⁻¹ : ℂ) * (C.toCouple.nodeResonance L κ.1.1 (C.pinnedNodeVal v) : ℂ) * τ v) := by
    intro κ
    simp only [C.ordAux_exp_phase ε L κ.1.1]
    exact C.ordAux_integral_pinnedTimeDomain_eq_sum hm₁ hm₂
      (fun w ↦ ε⁻¹ * (((C.toCouple.nodeSign w : ℤ) : ℝ) * C.toCouple.nodeResonance L κ.1.1 w))
      hs hst
  unfold kernel orderedKernel
  simp only [htime, Finset.mul_sum, Finset.sum_mul]
  exact ordAux_mul_tsum_sum_sum _ _ _ _ fun ρ₀ _ ρ₁ _ ↦
    summable_of_hasFiniteSupport (C.finite_support_mul_prod_M hR hM hσ k k𝔣 _)

/-- **Order decomposition of `𝒢'_C`**: if the `M^{η,η'}` vanish outside `B_R` and
`0 ≤ t_𝔣 ≤ t`, then `𝒢'_C = ∑_{ρ₀ ∈ 𝕄(𝒩(T₀))} ∑_{ρ₁ ∈ 𝕄(𝒩(T₁))} 𝒢'^{ρ₀,ρ₁}_C`. -/
theorem derivKernel_eq_sum_orderedDerivKernel {L : ℝ} [Fact (0 < L)] (ε : ℝ)
    (Q : Fin 2 → Multiplier d) {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hσ : C.σ (Sum.inl C.T₀.flowerLeaf) = Sum.inr C.T₁.flowerLeaf) {t s : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (k k𝔣 : Fin d → ℤ) :
    C.derivKernel ε L Q M hm₁ hm₂ hσ t s k k𝔣 =
      ∑ ρ₀ ∈ linExt C.T₀.toTree.nodeLE, ∑ ρ₁ ∈ linExt C.T₁.toTree.nodeLE,
        C.orderedDerivKernel ε L Q M hm₁ hm₂ hσ ρ₀ ρ₁ t s k k𝔣 := by
  by_cases hc : C.T₀.flowerParent hm₁ = C.T₀.rootNode hm₁ ∨
      C.T₁.flowerParent hm₂ = C.T₁.rootNode hm₂
  · simp only [derivKernel, orderedDerivKernel, hc, ite_true, Finset.sum_const_zero]
  have htime : ∀ κ : C.Decorations d k k𝔣,
      (∫ τ in C.rootPinnedTimeDomain hm₁ hm₂ t s, ∏ v : C.RootPinnedNode hm₁ hm₂,
          Complex.exp (Complex.I * ((C.toCouple.nodeSign (C.rootPinnedNodeVal v) : ℤ) : ℂ) *
            (ε⁻¹ : ℂ) * (C.toCouple.nodeResonance L κ.1.1 (C.rootPinnedNodeVal v) : ℂ) * τ v)) =
        ∑ ρ₀ ∈ linExt C.T₀.toTree.nodeLE, ∑ ρ₁ ∈ linExt C.T₁.toTree.nodeLE,
          ∫ τ in C.rootPinnedPiece hm₁ hm₂ ρ₀ ρ₁ t s, ∏ v : C.RootPinnedNode hm₁ hm₂,
            Complex.exp (Complex.I * ((C.toCouple.nodeSign (C.rootPinnedNodeVal v) : ℤ) : ℂ) *
              (ε⁻¹ : ℂ) * (C.toCouple.nodeResonance L κ.1.1 (C.rootPinnedNodeVal v) : ℂ) *
                τ v) := by
    intro κ
    simp only [C.ordAux_exp_phase ε L κ.1.1]
    exact C.ordAux_integral_rootPinnedTimeDomain_eq_sum hm₁ hm₂
      (fun w ↦ ε⁻¹ * (((C.toCouple.nodeSign w : ℤ) : ℝ) * C.toCouple.nodeResonance L κ.1.1 w))
      hs hst
  rw [derivKernel, ite_eq_right hc]
  simp only [orderedDerivKernel, ite_eq_right hc]
  simp only [htime, Finset.mul_sum, Finset.sum_mul]
  exact ordAux_mul_tsum_sum_sum _ _ _ _ fun ρ₀ _ ρ₁ _ ↦
    summable_of_hasFiniteSupport (C.finite_support_mul_prod_M hR hM hσ k k𝔣 _)

/-! ### The supported decorations and the counting facts -/

/-- `{κ ∈ 𝒟_{k,k_𝔣}(C) : κ(ℒ(C)_+ ∖ {𝔣₀,𝔣₁}) ⊆ B_R(0)}`, the set `𝒟_{k,k_𝔣,R}(C)` of the proof of
Proposition 3.24 (only the Gaussian leaves are restricted; the flower momenta are `± k_𝔣`). -/
def flowerBoundedDecos (L R : ℝ) (k k𝔣 : Fin d → ℤ) : Finset (C.Decorations d k k𝔣) :=
  (((Fintype.piFinset fun _ : C.toCouple.PosLeaf ↦
      insert k𝔣 (insert (-k𝔣) (ballFinset L R d))).subtype
        fun κ ↦ C.toCouple.nodeWaveLeft κ [] = k).subtype
      fun κ ↦ C.toCouple.leafWave κ.1 (Sum.inl C.T₀.flowerLeaf) = k𝔣).filter
    fun κ ↦ ∀ l : C.PairedLeaf, κ.1.1 l.1 ∈ ballFinset L R d

theorem mem_flowerBoundedDecos (hσ : C.σ (Sum.inl C.T₀.flowerLeaf) = Sum.inr C.T₁.flowerLeaf)
    {L R : ℝ} {k k𝔣 : Fin d → ℤ} {κ : C.Decorations d k k𝔣} :
    κ ∈ C.flowerBoundedDecos L R k k𝔣 ↔ ∀ l : C.PairedLeaf, κ.1.1 l.1 ∈ ballFinset L R d := by
  simp only [flowerBoundedDecos, Finset.mem_filter, Finset.mem_subtype, Fintype.mem_piFinset,
    and_iff_right_iff_imp]
  intro h l
  by_cases h0 : l.1 = C.flowerLeaf₀
  · have : κ.1.1 l = k𝔣 := by
      rw [← C.toCouple.leafWave_pos κ.1.1 l, h0]
      exact κ.2
    rw [this]
    exact Finset.mem_insert_self _ _
  by_cases h1 : l.1 = C.flowerLeaf₁
  · have : κ.1.1 l = -k𝔣 := by
      rw [← C.toCouple.leafWave_pos κ.1.1 l, h1]
      exact C.leafWave_flower₁_of_σ hσ κ
    rw [this]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (h ⟨l, h0, h1⟩))

/-- Outside the supported decorations the covariance product vanishes. -/
theorem prod_M_eq_zero_of_not_mem {L : ℝ} (hL : 0 < L) {R : ℝ} (hR : 0 ≤ R)
    {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ} (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (hσ : C.σ (Sum.inl C.T₀.flowerLeaf) = Sum.inr C.T₁.flowerLeaf) {k k𝔣 : Fin d → ℤ}
    {κ : C.Decorations d k k𝔣} (hκ : κ ∉ C.flowerBoundedDecos L R k k𝔣) :
    ∏ l : C.PairedLeaf,
      M (C.toCouple.leafColour l.1.1) (C.toCouple.leafColour (C.toCouple.σ l.1.1))
        (freq L (κ.1.1 l.1)) = 0 := by
  rw [C.mem_flowerBoundedDecos hσ] at hκ
  push Not at hκ
  obtain ⟨l, hl⟩ := hκ
  refine Finset.prod_eq_zero (Finset.mem_univ l) (hM _ _ _ ?_)
  rw [mem_ballFinset hL hR] at hl
  exact lt_of_not_ge hl

/-- `|ℒ(C)_+ ∖ {𝔣₀, 𝔣₁}| = 2n(C)`: exactly one of the paired flowers is positive. -/
theorem card_pairedLeaf (hσ : C.σ (Sum.inl C.T₀.flowerLeaf) = Sum.inr C.T₁.flowerLeaf) :
    Fintype.card C.PairedLeaf = 2 * Fintype.card C.toCouple.Node := by
  have hσ' : C.toCouple.σ C.flowerLeaf₀ = C.flowerLeaf₁ := hσ
  obtain ⟨p, hp⟩ : ∃ p : C.toCouple.PosLeaf, ∀ l : C.toCouple.PosLeaf,
      (l.1 ≠ C.flowerLeaf₀ ∧ l.1 ≠ C.flowerLeaf₁) ↔ l ≠ p := by
    rcases C.toCouple.sign_eq_one_or_neg_one C.flowerLeaf₀ with h0 | h0
    · have h1 : coupleLeafSign C.flowerLeaf₁ = -1 := hσ' ▸ C.toCouple.sign_σ_of_pos h0
      refine ⟨⟨_, h0⟩, fun l ↦ ⟨fun h he ↦ h.1 (by rw [he]), fun h ↦ ⟨fun he ↦ h
        (Subtype.ext he), fun he ↦ ?_⟩⟩⟩
      have := l.2
      rw [he, h1] at this
      exact absurd this (by decide)
    · have h1 : coupleLeafSign C.flowerLeaf₁ = 1 := hσ' ▸ C.toCouple.sign_σ_of_neg h0
      refine ⟨⟨_, h1⟩, fun l ↦ ⟨fun h he ↦ h.2 (by rw [he]), fun h ↦ ⟨fun he ↦ ?_, fun he ↦ h
        (Subtype.ext he)⟩⟩⟩
      have := l.2
      rw [he, h0] at this
      exact absurd this (by decide)
  rw [Fintype.card_congr (Equiv.subtypeEquivRight hp)]
  have h : Fintype.card {x : C.toCouple.PosLeaf // x ≠ p} = Fintype.card C.toCouple.PosLeaf - 1 :=
    Set.card_ne_eq p
  rw [h, C.toCouple.card_posLeaf]
  omega

/-! ### Products of node weights and of phases -/

set_option linter.unusedDecidableInType false in
/-- `∏_𝔫 f(𝔫) = f(a) f(b) ∏_{𝔫 ∉ {a, b}} f(𝔫)`. -/
theorem ordAux_prod_eq_mul_mul_prod {α M : Type*} [Fintype α] [DecidableEq α] [CommMonoid M]
    (f : α → M) {a b : α} (hab : a ≠ b) (P : α → Prop) [DecidablePred P]
    (hP : ∀ v, P v ↔ v ≠ a ∧ v ≠ b) : ∏ v, f v = f a * f b * ∏ v : {v // P v}, f v := by
  have h2 : Finset.univ.filter (fun v ↦ ¬ P v) = {a, b} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hP, Finset.mem_insert,
      Finset.mem_singleton]
    tauto
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ P, h2, Finset.prod_pair hab,
    Finset.prod_subtype (p := P) (Finset.univ.filter P) (by simp) f]
  exact mul_comm _ _

set_option linter.unusedDecidableInType false in
theorem ordAux_card_add_two {α : Type*} [Fintype α] [DecidableEq α] {a b : α} (hab : a ≠ b)
    (P : α → Prop) [DecidablePred P] (hP : ∀ v, P v ↔ v ≠ a ∧ v ≠ b) :
    Fintype.card {v // P v} + 2 = Fintype.card α := by
  have h2 : Finset.univ.filter (fun v ↦ ¬ P v) = {a, b} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hP, Finset.mem_insert,
      Finset.mem_singleton]
    tauto
  rw [Fintype.card_subtype, ← Finset.card_pair hab, ← h2,
    Finset.card_filter_add_card_filter_not, Finset.card_univ]

theorem ordAux_card_ne_add_one {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {v // v ≠ a} + 1 = Fintype.card α := by
  have h := Set.card_ne_eq a
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
  have h' : Fintype.card {v // v ≠ a} = Fintype.card α - 1 := h
  omega

/-- `ι_𝔫 Ω_𝔫(κ)`, the phase of the node `𝔫` before the rescaling by `ε^{-1}`. -/
def signedRes (L : ℝ) (κ : C.toCouple.Decoration d) (w : C.toCouple.Node) : ℝ :=
  ((C.toCouple.nodeSign w : ℤ) : ℝ) * C.toCouple.nodeResonance L κ w

theorem ordAux_exp_signedRes (ε L : ℝ) (κ : C.toCouple.Decoration d) (w : C.toCouple.Node)
    (x : ℝ) :
    Complex.exp (Complex.I * ((C.toCouple.nodeSign w : ℤ) : ℂ) * (ε⁻¹ : ℂ) *
        (C.toCouple.nodeResonance L κ w : ℂ) * x) =
      Complex.exp (Complex.I * ((ε⁻¹ * C.signedRes L κ w : ℝ) : ℂ) * x) :=
  C.ordAux_exp_phase ε L κ w x

/-- The modulus of a prescribed-time phase `exp(i ε^{-1} x (ι Ω + ι' Ω'))` is `1`. -/
theorem ordAux_norm_exp_two (ε x : ℝ) (σ σ' : ℤˣ) (Ω Ω' : ℝ) :
    ‖Complex.exp (Complex.I * (ε⁻¹ : ℂ) * x *
      (((σ : ℤ) : ℂ) * (Ω : ℂ) + ((σ' : ℤ) : ℂ) * (Ω' : ℂ)))‖ = 1 := by
  rw [show Complex.I * (ε⁻¹ : ℂ) * x * (((σ : ℤ) : ℂ) * (Ω : ℂ) + ((σ' : ℤ) : ℂ) * (Ω' : ℂ)) =
      ((ε⁻¹ * x * ((σ : ℤ) * Ω + (σ' : ℤ) * Ω') : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- The norm of the prefactor `ε² (-i)^{n} L^{-m} ∏_𝔫 ι_𝔫`. -/
theorem ordAux_norm_prefactor (ε : ℝ) {L : ℝ} (hL : 0 < L) (n m : ℕ) :
    ‖(ε : ℂ) ^ 2 * (-Complex.I) ^ n / (L : ℂ) ^ m *
        (∏ v : C.toCouple.Node, ((C.toCouple.nodeSign v : ℤ) : ℂ))‖ = ε ^ 2 * (L ^ m)⁻¹ := by
  have hsign : ‖∏ v : C.toCouple.Node, ((C.toCouple.nodeSign v : ℤ) : ℂ)‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun v _ ↦ norm_units_int_cast _
  rw [norm_mul, hsign, mul_one, norm_div, norm_mul, norm_pow, norm_pow, norm_pow, norm_neg,
    Complex.norm_I, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Complex.norm_real, Real.norm_of_nonneg hL.le, div_eq_mul_inv]

/-- The covariance factors: `|∏_{𝔩 ∈ ℒ(C)_+ ∖ {𝔣₀,𝔣₁}} M(κ(𝔩))| ≤ B_M^{2n}`. -/
theorem ordAux_norm_prod_M_le (hσ : C.σ (Sum.inl C.T₀.flowerLeaf) = Sum.inr C.T₁.flowerLeaf)
    {L BM : ℝ} {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ} (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM)
    (κ : C.toCouple.Decoration d) :
    ‖∏ l : C.PairedLeaf,
      M (C.toCouple.leafColour l.1.1) (C.toCouple.leafColour (C.toCouple.σ l.1.1))
        (freq L (κ l.1))‖ ≤ BM ^ (2 * Fintype.card C.toCouple.Node) := by
  rw [norm_prod, ← C.card_pairedLeaf hσ, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun l _ ↦ hMb _ _ _

/-- The node weights split into the two pinned ones and the integrated ones. -/
theorem ordAux_norm_prod_nodeWeight (L : ℝ) (Q : Fin 2 → Multiplier d)
    (κ : C.toCouple.Decoration d) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    ‖∏ v : C.toCouple.Node, C.toCouple.nodeWeight L Q κ v‖ =
      ‖C.toCouple.nodeWeight L Q κ (Sum.inl (C.T₀.flowerParent hm₁))‖ *
          ‖C.toCouple.nodeWeight L Q κ (Sum.inr (C.T₁.flowerParent hm₂))‖ *
        ((∏ v : {v : ↥C.T₀.toTree.nodeSet // v ≠ C.T₀.flowerParent hm₁},
            ‖C.toCouple.nodeWeight L Q κ (Sum.inl v.1)‖) *
          ∏ v : {v : ↥C.T₁.toTree.nodeSet // v ≠ C.T₁.flowerParent hm₂},
            ‖C.toCouple.nodeWeight L Q κ (Sum.inr v.1)‖) := by
  have h0 : ∏ v : ↥C.toCouple.T.nodeSet, ‖C.toCouple.nodeWeight L Q κ (Sum.inl v)‖ =
      ‖C.toCouple.nodeWeight L Q κ (Sum.inl (C.T₀.flowerParent hm₁))‖ *
        ∏ v : {v : ↥C.T₀.toTree.nodeSet // v ≠ C.T₀.flowerParent hm₁},
          ‖C.toCouple.nodeWeight L Q κ (Sum.inl v.1)‖ :=
    Fintype.prod_eq_mul_prod_subtype_ne (fun v ↦ ‖C.toCouple.nodeWeight L Q κ (Sum.inl v)‖)
      (C.T₀.flowerParent hm₁)
  have h1 : ∏ v : ↥C.toCouple.T'.nodeSet, ‖C.toCouple.nodeWeight L Q κ (Sum.inr v)‖ =
      ‖C.toCouple.nodeWeight L Q κ (Sum.inr (C.T₁.flowerParent hm₂))‖ *
        ∏ v : {v : ↥C.T₁.toTree.nodeSet // v ≠ C.T₁.flowerParent hm₂},
          ‖C.toCouple.nodeWeight L Q κ (Sum.inr v.1)‖ :=
    Fintype.prod_eq_mul_prod_subtype_ne (fun v ↦ ‖C.toCouple.nodeWeight L Q κ (Sum.inr v)‖)
      (C.T₁.flowerParent hm₂)
  rw [norm_prod, Fintype.prod_sum_type, h0, h1]
  ring

/-- The `(ρ₀,ρ₁)`-piece integral of `𝒢_C^{ρ₀,ρ₁}` is the product of the two tree piece integrals. -/
theorem ordAux_integral_pinnedPiece_eq_mul (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (a : C.toCouple.Node → ℝ)
    (ρ₀ : Fin (Fintype.card ↥C.T₀.toTree.nodeSet) ≃ ↥C.T₀.toTree.nodeSet)
    (ρ₁ : Fin (Fintype.card ↥C.T₁.toTree.nodeSet) ≃ ↥C.T₁.toTree.nodeSet) (t s : ℝ) :
    ∫ τ in C.pinnedPiece hm₁ hm₂ ρ₀ ρ₁ t s, ∏ v : C.PinnedNode hm₁ hm₂,
        Complex.exp (Complex.I * a (C.pinnedNodeVal v) * τ v) =
      (∫ τ in piece (C.T₀.flowerParent hm₁) (· ≠ C.T₀.flowerParent hm₁) ρ₀ t s,
          ∏ v : {v : ↥C.T₀.toTree.nodeSet // v ≠ C.T₀.flowerParent hm₁},
            Complex.exp (Complex.I * a (Sum.inl v.1) * τ v)) *
        ∫ τ in piece (C.T₁.flowerParent hm₂) (· ≠ C.T₁.flowerParent hm₂) ρ₁ t s,
          ∏ v : {v : ↥C.T₁.toTree.nodeSet // v ≠ C.T₁.flowerParent hm₂},
            Complex.exp (Complex.I * a (Sum.inr v.1) * τ v) := by
  rw [pinnedPiece, ← pinAux_integral_sum_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  exact Fintype.prod_sum_type _

/-- The `(ρ₀,ρ₁)`-piece integral of `𝒢'^{ρ₀,ρ₁}_C` is the product of the two tree piece
integrals. -/
theorem ordAux_integral_rootPinnedPiece_eq_mul (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (a : C.toCouple.Node → ℝ)
    (ρ₀ : Fin (Fintype.card ↥C.T₀.toTree.nodeSet) ≃ ↥C.T₀.toTree.nodeSet)
    (ρ₁ : Fin (Fintype.card ↥C.T₁.toTree.nodeSet) ≃ ↥C.T₁.toTree.nodeSet) (t s : ℝ) :
    ∫ τ in C.rootPinnedPiece hm₁ hm₂ ρ₀ ρ₁ t s, ∏ v : C.RootPinnedNode hm₁ hm₂,
        Complex.exp (Complex.I * a (C.rootPinnedNodeVal v) * τ v) =
      (∫ τ in piece (C.T₀.flowerParent hm₁) (fun v ↦ v ≠ C.T₀.flowerParent hm₁ ∧ v.1 ≠ []) ρ₀ t s,
          ∏ v : {v : ↥C.T₀.toTree.nodeSet // v ≠ C.T₀.flowerParent hm₁ ∧ v.1 ≠ []},
            Complex.exp (Complex.I * a (Sum.inl v.1) * τ v)) *
        ∫ τ in piece (C.T₁.flowerParent hm₂) (fun v ↦ v ≠ C.T₁.flowerParent hm₂ ∧ v.1 ≠ []) ρ₁ t s,
          ∏ v : {v : ↥C.T₁.toTree.nodeSet // v ≠ C.T₁.flowerParent hm₂ ∧ v.1 ≠ []},
            Complex.exp (Complex.I * a (Sum.inr v.1) * τ v) := by
  rw [rootPinnedPiece, ← pinAux_integral_sum_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  exact Fintype.prod_sum_type _

/-! ### The masses `A_C^{ρ₀,ρ₁}` of the ordered kernels -/

/-- The four-block mass of a decoration `κ` for `𝒢_C^{ρ₀,ρ₁}` (the summand of `A_C^{ρ₀,ρ₁}`: the
resolvent factors integrated against the outer resolvents): the product over the blocks
`𝒩^{>_{ρ_i}}(T_i)`, `𝒩^{<_{ρ_i}}(T_i)`, `i = 0, 1`, of the block masses
`(2π)^{-1} ∫ |ν - iξ|^{-1} ∏_{𝔫 ∈ block} |Q_𝔫(κ)| / |ν - i(ξ + ε^{-1} ω^{ρ_i}_𝔫(κ))| dξ`
with `ν = (block size)/δ` and the segmented phases `ω^{ρ_i}_𝔫 = segPhase` of `ι_𝔫 Ω_𝔫(κ)`
(`1` for an empty block). -/
def pinnedMass (ε L δ : ℝ) (Q : Fin 2 → Multiplier d) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (ρ₀ : Fin (Fintype.card ↥C.T₀.toTree.nodeSet) ≃ ↥C.T₀.toTree.nodeSet)
    (ρ₁ : Fin (Fintype.card ↥C.T₁.toTree.nodeSet) ≃ ↥C.T₁.toTree.nodeSet)
    (κ : C.toCouple.Decoration d) : ENNReal :=
  pieceMass (C.T₀.flowerParent hm₁) (· ≠ C.T₀.flowerParent hm₁) δ ρ₀ ε⁻¹
      (fun v ↦ C.signedRes L κ (Sum.inl v)) (fun v ↦ ‖C.toCouple.nodeWeight L Q κ (Sum.inl v)‖) *
    pieceMass (C.T₁.flowerParent hm₂) (· ≠ C.T₁.flowerParent hm₂) δ ρ₁ ε⁻¹
      (fun v ↦ C.signedRes L κ (Sum.inr v)) (fun v ↦ ‖C.toCouple.nodeWeight L Q κ (Sum.inr v)‖)

/-- The four-block mass of a decoration `κ` for `𝒢'^{ρ₀,ρ₁}_C`: the blocks are
`𝒩^{<_{ρ_i}}(T_i)` and `𝒩^{>_{ρ_i}}(T_i) ∖ {r_{T_i}}`, and the tails are the segmented phases
inside these blocks, i.e. `ω^{pin}_𝔫` (the root term removed). -/
def rootPinnedMass (ε L δ : ℝ) (Q : Fin 2 → Multiplier d) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (ρ₀ : Fin (Fintype.card ↥C.T₀.toTree.nodeSet) ≃ ↥C.T₀.toTree.nodeSet)
    (ρ₁ : Fin (Fintype.card ↥C.T₁.toTree.nodeSet) ≃ ↥C.T₁.toTree.nodeSet)
    (κ : C.toCouple.Decoration d) : ENNReal :=
  pieceMass (C.T₀.flowerParent hm₁) (fun v ↦ v ≠ C.T₀.flowerParent hm₁ ∧ v.1 ≠ []) δ ρ₀ ε⁻¹
      (fun v ↦ C.signedRes L κ (Sum.inl v)) (fun v ↦ ‖C.toCouple.nodeWeight L Q κ (Sum.inl v)‖) *
    pieceMass (C.T₁.flowerParent hm₂) (fun v ↦ v ≠ C.T₁.flowerParent hm₂ ∧ v.1 ≠ []) δ ρ₁ ε⁻¹
      (fun v ↦ C.signedRes L κ (Sum.inr v)) (fun v ↦ ‖C.toCouple.nodeWeight L Q κ (Sum.inr v)‖)

/-! ### The majorant of `𝒢_C^{ρ₀,ρ₁}` -/

/-- The decoration summand of `𝒢_C^{ρ₀,ρ₁}` (`orderedKernel_eq_tsum`). -/
def orderedKernelSummand (ε L : ℝ) (Q : Fin 2 → Multiplier d)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (ρ₀ : Fin (Fintype.card ↥C.T₀.toTree.nodeSet) ≃ ↥C.T₀.toTree.nodeSet)
    (ρ₁ : Fin (Fintype.card ↥C.T₁.toTree.nodeSet) ≃ ↥C.T₁.toTree.nodeSet) (t s : ℝ)
    (κ : C.toCouple.Decoration d) : ℂ :=
  (∏ v : C.toCouple.Node, C.toCouple.nodeWeight L Q κ v) *
    Complex.exp (Complex.I * (ε⁻¹ : ℂ) * s *
      (((C.toCouple.nodeSign (Sum.inl (C.T₀.flowerParent hm₁)) : ℤ) : ℂ) *
          (C.toCouple.nodeResonance L κ (Sum.inl (C.T₀.flowerParent hm₁)) : ℂ) +
        ((C.toCouple.nodeSign (Sum.inr (C.T₁.flowerParent hm₂)) : ℤ) : ℂ) *
          (C.toCouple.nodeResonance L κ (Sum.inr (C.T₁.flowerParent hm₂)) : ℂ))) *
    (∫ τ in C.pinnedPiece hm₁ hm₂ ρ₀ ρ₁ t s, ∏ v : C.PinnedNode hm₁ hm₂,
      Complex.exp (Complex.I * ((C.toCouple.nodeSign (C.pinnedNodeVal v) : ℤ) : ℂ) *
        (ε⁻¹ : ℂ) * (C.toCouple.nodeResonance L κ (C.pinnedNodeVal v) : ℂ) * τ v)) *
    ∏ l : C.PairedLeaf,
      M (C.toCouple.leafColour l.1.1) (C.toCouple.leafColour (C.toCouple.σ l.1.1))
        (freq L (κ l.1))

theorem orderedKernel_eq_tsum (ε L : ℝ) (Q : Fin 2 → Multiplier d)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hσ : C.σ (Sum.inl C.T₀.flowerLeaf) = Sum.inr C.T₁.flowerLeaf)
    (ρ₀ : Fin (Fintype.card ↥C.T₀.toTree.nodeSet) ≃ ↥C.T₀.toTree.nodeSet)
    (ρ₁ : Fin (Fintype.card ↥C.T₁.toTree.nodeSet) ≃ ↥C.T₁.toTree.nodeSet) (t s : ℝ)
    (k k𝔣 : Fin d → ℤ) :
    C.orderedKernel ε L Q M hm₁ hm₂ hσ ρ₀ ρ₁ t s k k𝔣 =
      (ε : ℂ) ^ 2 * (-Complex.I) ^ Fintype.card C.toCouple.Node /
          (L : ℂ) ^ (2 * d * (Fintype.card C.toCouple.Node - 1)) *
        (∏ v : C.toCouple.Node, ((C.toCouple.nodeSign v : ℤ) : ℂ)) *
        ∑' κ : C.Decorations d k k𝔣, C.orderedKernelSummand ε L Q M hm₁ hm₂ ρ₀ ρ₁ t s κ.1.1 :=
  rfl

/-- One decoration summand of `𝒢_C^{ρ₀,ρ₁}`: the pinned weights are bounded by `B`, the
prescribed-time phase has modulus `1`, the covariances by `B_M^{2n}`, and the time factor splits
into the two tree piece integrals. -/
theorem ordAux_norm_kernelSummand_le {L : ℝ} (ε : ℝ) (Q : Fin 2 → Multiplier d)
    {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ} {BM : ℝ} (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM)
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hσ : C.σ (Sum.inl C.T₀.flowerLeaf) = Sum.inr C.T₁.flowerLeaf)
    (ρ₀ : Fin (Fintype.card ↥C.T₀.toTree.nodeSet) ≃ ↥C.T₀.toTree.nodeSet)
    (ρ₁ : Fin (Fintype.card ↥C.T₁.toTree.nodeSet) ≃ ↥C.T₁.toTree.nodeSet) (t s : ℝ)
    (κ : C.toCouple.Decoration d) {B : ℝ}
    (hBκ : ‖C.toCouple.nodeWeight L Q κ (Sum.inl (C.T₀.flowerParent hm₁))‖ *
      ‖C.toCouple.nodeWeight L Q κ (Sum.inr (C.T₁.flowerParent hm₂))‖ ≤ B) :
    ‖C.orderedKernelSummand ε L Q M hm₁ hm₂ ρ₀ ρ₁ t s κ‖ ≤
      B * BM ^ (2 * Fintype.card C.toCouple.Node) *
        ((‖∫ τ in piece (C.T₀.flowerParent hm₁) (· ≠ C.T₀.flowerParent hm₁) ρ₀ t s,
              ∏ v : {v : ↥C.T₀.toTree.nodeSet // v ≠ C.T₀.flowerParent hm₁},
                Complex.exp (Complex.I * ((ε⁻¹ * C.signedRes L κ (Sum.inl v.1) : ℝ) : ℂ) *
                  τ v)‖ *
            ∏ v : {v : ↥C.T₀.toTree.nodeSet // v ≠ C.T₀.flowerParent hm₁},
              ‖C.toCouple.nodeWeight L Q κ (Sum.inl v.1)‖) *
          (‖∫ τ in piece (C.T₁.flowerParent hm₂) (· ≠ C.T₁.flowerParent hm₂) ρ₁ t s,
              ∏ v : {v : ↥C.T₁.toTree.nodeSet // v ≠ C.T₁.flowerParent hm₂},
                Complex.exp (Complex.I * ((ε⁻¹ * C.signedRes L κ (Sum.inr v.1) : ℝ) : ℂ) *
                  τ v)‖ *
            ∏ v : {v : ↥C.T₁.toTree.nodeSet // v ≠ C.T₁.flowerParent hm₂},
              ‖C.toCouple.nodeWeight L Q κ (Sum.inr v.1)‖)) := by
  have hX : (∫ τ in C.pinnedPiece hm₁ hm₂ ρ₀ ρ₁ t s, ∏ v : C.PinnedNode hm₁ hm₂,
      Complex.exp (Complex.I * ((C.toCouple.nodeSign (C.pinnedNodeVal v) : ℤ) : ℂ) *
        (ε⁻¹ : ℂ) * (C.toCouple.nodeResonance L κ (C.pinnedNodeVal v) : ℂ) * τ v)) =
      (∫ τ in piece (C.T₀.flowerParent hm₁) (· ≠ C.T₀.flowerParent hm₁) ρ₀ t s,
          ∏ v : {v : ↥C.T₀.toTree.nodeSet // v ≠ C.T₀.flowerParent hm₁},
            Complex.exp (Complex.I * ((ε⁻¹ * C.signedRes L κ (Sum.inl v.1) : ℝ) : ℂ) * τ v)) *
        ∫ τ in piece (C.T₁.flowerParent hm₂) (· ≠ C.T₁.flowerParent hm₂) ρ₁ t s,
          ∏ v : {v : ↥C.T₁.toTree.nodeSet // v ≠ C.T₁.flowerParent hm₂},
            Complex.exp (Complex.I * ((ε⁻¹ * C.signedRes L κ (Sum.inr v.1) : ℝ) : ℂ) * τ v) := by
    simp only [C.ordAux_exp_signedRes ε L κ]
    exact C.ordAux_integral_pinnedPiece_eq_mul hm₁ hm₂ (fun w ↦ ε⁻¹ * C.signedRes L κ w) ρ₀ ρ₁ t s
  have hM := C.ordAux_norm_prod_M_le hσ (L := L) hMb κ
  rw [orderedKernelSummand, norm_mul, norm_mul, norm_mul,
    C.ordAux_norm_prod_nodeWeight L Q κ hm₁ hm₂,
    ordAux_norm_exp_two, mul_one, hX, norm_mul]
  have hB0 : 0 ≤ B := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hBκ
  calc _ = (‖C.toCouple.nodeWeight L Q κ (Sum.inl (C.T₀.flowerParent hm₁))‖ *
          ‖C.toCouple.nodeWeight L Q κ (Sum.inr (C.T₁.flowerParent hm₂))‖) *
        ‖∏ l : C.PairedLeaf,
          M (C.toCouple.leafColour l.1.1) (C.toCouple.leafColour (C.toCouple.σ l.1.1))
            (freq L (κ l.1))‖ *
        ((‖∫ τ in piece (C.T₀.flowerParent hm₁) (· ≠ C.T₀.flowerParent hm₁) ρ₀ t s,
              ∏ v : {v : ↥C.T₀.toTree.nodeSet // v ≠ C.T₀.flowerParent hm₁},
                Complex.exp (Complex.I * ((ε⁻¹ * C.signedRes L κ (Sum.inl v.1) : ℝ) : ℂ) *
                  τ v)‖ *
            ∏ v : {v : ↥C.T₀.toTree.nodeSet // v ≠ C.T₀.flowerParent hm₁},
              ‖C.toCouple.nodeWeight L Q κ (Sum.inl v.1)‖) *
          (‖∫ τ in piece (C.T₁.flowerParent hm₂) (· ≠ C.T₁.flowerParent hm₂) ρ₁ t s,
              ∏ v : {v : ↥C.T₁.toTree.nodeSet // v ≠ C.T₁.flowerParent hm₂},
                Complex.exp (Complex.I * ((ε⁻¹ * C.signedRes L κ (Sum.inr v.1) : ℝ) : ℂ) *
                  τ v)‖ *
            ∏ v : {v : ↥C.T₁.toTree.nodeSet // v ≠ C.T₁.flowerParent hm₂},
              ‖C.toCouple.nodeWeight L Q κ (Sum.inr v.1)‖)) := by ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul hBκ hM (norm_nonneg _) hB0) ?_
      positivity

/-- **The majorant of `𝒢_C^{ρ₀,ρ₁}`, time-domain form**: for every `t, t_𝔣` and every bound `B` on
the two pinned weights,
`|𝒢_C^{ρ₀,ρ₁}| ≤ ε² L^{-2d(n-1)} B B_M^{2n}
  ∑_{κ} ∏_{i=0,1} |∫_{ρ_i-simplex} ∏ e^{iε^{-1}ι_𝔫Ω_𝔫 t_𝔫}|
∏_{𝔫 ∈ 𝒩(T_i) ∖ {P(𝔣_i)}} |Q_𝔫(κ)|`, the sum over `κ ∈ 𝒟_{k,k_𝔣}(C)` with
`κ(ℒ(C)_+ ∖ {𝔣₀,𝔣₁}) ⊆ B_R(0)`. Each tree factor is then bounded by the resolvent form
(`FlowerMajorant.norm_integral_piece_mul_prod_le`). -/
theorem norm_orderedKernel_le_sum_piece {L : ℝ} [hL : Fact (0 < L)] (ε : ℝ)
    (Q : Fin 2 → Multiplier d) {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ} {R BM : ℝ} (hR : 0 ≤ R)
    (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hσ : C.σ (Sum.inl C.T₀.flowerLeaf) = Sum.inr C.T₁.flowerLeaf)
    (ρ₀ : Fin (Fintype.card ↥C.T₀.toTree.nodeSet) ≃ ↥C.T₀.toTree.nodeSet)
    (ρ₁ : Fin (Fintype.card ↥C.T₁.toTree.nodeSet) ≃ ↥C.T₁.toTree.nodeSet) (t s : ℝ)
    (k k𝔣 : Fin d → ℤ) {B : ℝ}
    (hB : ∀ κ : C.Decorations d k k𝔣,
      ‖C.toCouple.nodeWeight L Q κ.1.1 (Sum.inl (C.T₀.flowerParent hm₁))‖ *
        ‖C.toCouple.nodeWeight L Q κ.1.1 (Sum.inr (C.T₁.flowerParent hm₂))‖ ≤ B) :
    ‖C.orderedKernel ε L Q M hm₁ hm₂ hσ ρ₀ ρ₁ t s k k𝔣‖ ≤
      ε ^ 2 * (L ^ (2 * d * (Fintype.card C.toCouple.Node - 1)))⁻¹ * B *
        BM ^ (2 * Fintype.card C.toCouple.Node) *
        ∑ κ ∈ C.flowerBoundedDecos L R k k𝔣,
          (‖∫ τ in piece (C.T₀.flowerParent hm₁) (· ≠ C.T₀.flowerParent hm₁) ρ₀ t s,
              ∏ v : {v : ↥C.T₀.toTree.nodeSet // v ≠ C.T₀.flowerParent hm₁},
                Complex.exp (Complex.I * ((ε⁻¹ * C.signedRes L κ.1.1 (Sum.inl v.1) : ℝ) : ℂ) *
                  τ v)‖ *
            ∏ v : {v : ↥C.T₀.toTree.nodeSet // v ≠ C.T₀.flowerParent hm₁},
              ‖C.toCouple.nodeWeight L Q κ.1.1 (Sum.inl v.1)‖) *
          (‖∫ τ in piece (C.T₁.flowerParent hm₂) (· ≠ C.T₁.flowerParent hm₂) ρ₁ t s,
              ∏ v : {v : ↥C.T₁.toTree.nodeSet // v ≠ C.T₁.flowerParent hm₂},
                Complex.exp (Complex.I * ((ε⁻¹ * C.signedRes L κ.1.1 (Sum.inr v.1) : ℝ) : ℂ) *
                  τ v)‖ *
            ∏ v : {v : ↥C.T₁.toTree.nodeSet // v ≠ C.T₁.flowerParent hm₂},
              ‖C.toCouple.nodeWeight L Q κ.1.1 (Sum.inr v.1)‖) := by
  rw [orderedKernel_eq_tsum, tsum_eq_sum (s := C.flowerBoundedDecos L R k k𝔣) fun κ hκ ↦ by
      rw [orderedKernelSummand, C.prod_M_eq_zero_of_not_mem hL.out hR hM hσ hκ, mul_zero],
    norm_mul, C.ordAux_norm_prefactor ε hL.out]
  have hc : 0 ≤ ε ^ 2 * (L ^ (2 * d * (Fintype.card C.toCouple.Node - 1)))⁻¹ :=
    mul_nonneg (sq_nonneg ε) (inv_nonneg.mpr (pow_nonneg hL.out.le _))
  have key := fun κ : C.Decorations d k k𝔣 ↦
    C.ordAux_norm_kernelSummand_le ε Q hMb hm₁ hm₂ hσ ρ₀ ρ₁ t s κ.1.1 (hB κ)
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hc).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun κ _ ↦ key κ) hc).trans ?_
  rw [← Finset.mul_sum, ← mul_assoc, ← mul_assoc]

theorem ordAux_card_pinned_add (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    (Fintype.card {v : ↥C.T₀.toTree.nodeSet // v ≠ C.T₀.flowerParent hm₁} : ℝ) +
      Fintype.card {v : ↥C.T₁.toTree.nodeSet // v ≠ C.T₁.flowerParent hm₂} =
      (Fintype.card C.toCouple.Node : ℝ) - 2 := by
  have h0 : (Fintype.card {v : ↥C.T₀.toTree.nodeSet // v ≠ C.T₀.flowerParent hm₁} : ℝ) + 1 =
      Fintype.card ↥C.T₀.toTree.nodeSet := by
    exact_mod_cast ordAux_card_ne_add_one (C.T₀.flowerParent hm₁)
  have h1 : (Fintype.card {v : ↥C.T₁.toTree.nodeSet // v ≠ C.T₁.flowerParent hm₂} : ℝ) + 1 =
      Fintype.card ↥C.T₁.toTree.nodeSet := by
    exact_mod_cast ordAux_card_ne_add_one (C.T₁.flowerParent hm₂)
  have hn : (Fintype.card C.toCouple.Node : ℝ) =
      Fintype.card ↥C.T₀.toTree.nodeSet + Fintype.card ↥C.T₁.toTree.nodeSet := by
    exact_mod_cast Fintype.card_sum
  linarith

/-- **The majorant of `𝒢_C^{ρ₀,ρ₁}`** (resolvent form): for `δ > 0`, `0 ≤ t_𝔣 ≤ t ≤ δ` and any
bound `B ≥ 0` on `|Q_{P(𝔣₀)}(κ)| |Q_{P(𝔣₁)}(κ)|` over `𝒟_{k,k_𝔣}(C)`,
`|𝒢_C^{ρ₀,ρ₁}(ε^{-1}t, ε^{-1}t_𝔣, k, k_𝔣)| ≤ ε² L^{-2d(n-1)} e^{n-2} B B_M^{2n}
  ∑_{κ ∈ 𝒟_{k,k_𝔣}(C), κ(ℒ(C)_+ ∖ {𝔣₀,𝔣₁}) ⊆ B_R(0)} m_C^{ρ₀,ρ₁}(κ)`,
where `m_C^{ρ₀,ρ₁}(κ) = ∏_{blocks} (2π)^{-1} ∫ |ν - iξ|^{-1} ∏_{𝔫 ∈ block} |Q_𝔫(κ)| /
|ν - i(ξ + ε^{-1} ω^{ρ_i}_𝔫(κ))| dξ` (`pinnedMass`; empty blocks contribute `1`). The factor
`e^{n-2}` bounds `e^{ν^>(t - t_𝔣) + ν^< t_𝔣}` over the four blocks (`n(T_i) - 1` per tree). -/
theorem norm_orderedKernel_le {L : ℝ} [hL : Fact (0 < L)] (ε : ℝ) (Q : Fin 2 → Multiplier d)
    {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ} {R BM : ℝ} (hR : 0 ≤ R)
    (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hσ : C.σ (Sum.inl C.T₀.flowerLeaf) = Sum.inr C.T₁.flowerLeaf)
    (ρ₀ : Fin (Fintype.card ↥C.T₀.toTree.nodeSet) ≃ ↥C.T₀.toTree.nodeSet)
    (ρ₁ : Fin (Fintype.card ↥C.T₁.toTree.nodeSet) ≃ ↥C.T₁.toTree.nodeSet) {δ t s : ℝ}
    (hδ : 0 < δ) (hs : 0 ≤ s) (hst : s ≤ t) (htδ : t ≤ δ) (k k𝔣 : Fin d → ℤ) {B : ℝ}
    (hB0 : 0 ≤ B)
    (hB : ∀ κ : C.Decorations d k k𝔣,
      ‖C.toCouple.nodeWeight L Q κ.1.1 (Sum.inl (C.T₀.flowerParent hm₁))‖ *
        ‖C.toCouple.nodeWeight L Q κ.1.1 (Sum.inr (C.T₁.flowerParent hm₂))‖ ≤ B) :
    ‖C.orderedKernel ε L Q M hm₁ hm₂ hσ ρ₀ ρ₁ t s k k𝔣‖ ≤
      ε ^ 2 * (L ^ (2 * d * (Fintype.card C.toCouple.Node - 1)))⁻¹ *
        Real.exp ((Fintype.card C.toCouple.Node : ℝ) - 2) * B *
        BM ^ (2 * Fintype.card C.toCouple.Node) *
        ∑ κ ∈ C.flowerBoundedDecos L R k k𝔣, (C.pinnedMass ε L δ Q hm₁ hm₂ ρ₀ ρ₁ κ.1.1).toReal := by
  refine (C.norm_orderedKernel_le_sum_piece ε Q hR hMb hM hm₁ hm₂ hσ ρ₀ ρ₁ t s k k𝔣 hB).trans ?_
  have hBM : 0 ≤ BM := (norm_nonneg _).trans (hMb 0 0 0)
  have hfac : 0 ≤ ε ^ 2 * (L ^ (2 * d * (Fintype.card C.toCouple.Node - 1)))⁻¹ * B *
      BM ^ (2 * Fintype.card C.toCouple.Node) :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg ε) (inv_nonneg.mpr (pow_nonneg hL.out.le _)))
      hB0) (pow_nonneg hBM _)
  calc _ ≤ ε ^ 2 * (L ^ (2 * d * (Fintype.card C.toCouple.Node - 1)))⁻¹ * B *
        BM ^ (2 * Fintype.card C.toCouple.Node) *
        ∑ κ ∈ C.flowerBoundedDecos L R k k𝔣, Real.exp ((Fintype.card C.toCouple.Node : ℝ) - 2) *
          (C.pinnedMass ε L δ Q hm₁ hm₂ ρ₀ ρ₁ κ.1.1).toReal := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun κ _ ↦ ?_) hfac
        have h0 := norm_integral_piece_mul_prod_le (P := (· ≠ C.T₀.flowerParent hm₁))
          (fun h ↦ h rfl) ρ₀ ε⁻¹ (fun v ↦ C.signedRes L κ.1.1 (Sum.inl v))
          (q := fun v ↦ ‖C.toCouple.nodeWeight L Q κ.1.1 (Sum.inl v)‖) (fun v ↦ norm_nonneg _)
          hδ hs hst htδ
        have h1 := norm_integral_piece_mul_prod_le (P := (· ≠ C.T₁.flowerParent hm₂))
          (fun h ↦ h rfl) ρ₁ ε⁻¹ (fun v ↦ C.signedRes L κ.1.1 (Sum.inr v))
          (q := fun v ↦ ‖C.toCouple.nodeWeight L Q κ.1.1 (Sum.inr v)‖) (fun v ↦ norm_nonneg _)
          hδ hs hst htδ
        refine (mul_le_mul h0 h1 (by positivity)
          (mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg)).trans (le_of_eq ?_)
        rw [pinnedMass, ENNReal.toReal_mul, ← C.ordAux_card_pinned_add hm₁ hm₂, Real.exp_add]
        ring
    _ = _ := by
        rw [← Finset.mul_sum]
        ring

/-- **The majorant with a bound on the summed masses**: if `∑_κ m_C^{ρ₀,ρ₁}(κ) ≤ B₀` (in `[0,∞]`),
then
`|𝒢_C^{ρ₀,ρ₁}| ≤ ε² L^{-2d(n-1)} e^{n-2} B B_M^{2n} B₀`. -/
theorem norm_orderedKernel_le_of_mass_le {L : ℝ} [hL : Fact (0 < L)] (ε : ℝ)
    (Q : Fin 2 → Multiplier d) {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ} {R BM : ℝ} (hR : 0 ≤ R)
    (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hσ : C.σ (Sum.inl C.T₀.flowerLeaf) = Sum.inr C.T₁.flowerLeaf)
    (ρ₀ : Fin (Fintype.card ↥C.T₀.toTree.nodeSet) ≃ ↥C.T₀.toTree.nodeSet)
    (ρ₁ : Fin (Fintype.card ↥C.T₁.toTree.nodeSet) ≃ ↥C.T₁.toTree.nodeSet) {δ t s : ℝ}
    (hδ : 0 < δ) (hs : 0 ≤ s) (hst : s ≤ t) (htδ : t ≤ δ) (k k𝔣 : Fin d → ℤ) {B : ℝ}
    (hB0 : 0 ≤ B)
    (hB : ∀ κ : C.Decorations d k k𝔣,
      ‖C.toCouple.nodeWeight L Q κ.1.1 (Sum.inl (C.T₀.flowerParent hm₁))‖ *
        ‖C.toCouple.nodeWeight L Q κ.1.1 (Sum.inr (C.T₁.flowerParent hm₂))‖ ≤ B)
    {B₀ : ℝ} (hB₀ : 0 ≤ B₀)
    (hA : ∑ κ ∈ C.flowerBoundedDecos L R k k𝔣, C.pinnedMass ε L δ Q hm₁ hm₂ ρ₀ ρ₁ κ.1.1 ≤
      ENNReal.ofReal B₀) :
    ‖C.orderedKernel ε L Q M hm₁ hm₂ hσ ρ₀ ρ₁ t s k k𝔣‖ ≤
      ε ^ 2 * (L ^ (2 * d * (Fintype.card C.toCouple.Node - 1)))⁻¹ *
        Real.exp ((Fintype.card C.toCouple.Node : ℝ) - 2) * B *
        BM ^ (2 * Fintype.card C.toCouple.Node) * B₀ := by
  refine (C.norm_orderedKernel_le ε Q hR hMb hM hm₁ hm₂ hσ ρ₀ ρ₁ hδ hs hst htδ k k𝔣 hB0
    hB).trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · rw [← ENNReal.toReal_sum fun κ hκ ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((Finset.single_le_sum (fun _ _ ↦ zero_le) hκ).trans hA)]
    exact ENNReal.toReal_le_of_le_ofReal hB₀ hA
  · have hBM : 0 ≤ BM := (norm_nonneg _).trans (hMb 0 0 0)
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg ε)
      (inv_nonneg.mpr (pow_nonneg hL.out.le _))) (Real.exp_pos _).le) hB0) (pow_nonneg hBM _)

/-! ### The majorant of `𝒢'^{ρ₀,ρ₁}_C` -/

theorem ordAux_ne_nil_iff {n : ℕ} {ι' : ℤˣ} {η'' : Fin 2} (F : FlowerTree N n ι' η'') (hn : 1 ≤ n)
    (v : ↥F.toTree.nodeSet) : v.1 ≠ [] ↔ v ≠ F.rootNode hn := by
  rw [ne_eq, ne_eq, not_iff_not, FlowerTree.rootNode, Subtype.ext_iff]

/-- The decoration summand of `𝒢'^{ρ₀,ρ₁}_C` in the non-degenerate case
(`orderedDerivKernel_eq_tsum`). -/
def orderedDerivKernelSummand (ε L : ℝ) (Q : Fin 2 → Multiplier d)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (ρ₀ : Fin (Fintype.card ↥C.T₀.toTree.nodeSet) ≃ ↥C.T₀.toTree.nodeSet)
    (ρ₁ : Fin (Fintype.card ↥C.T₁.toTree.nodeSet) ≃ ↥C.T₁.toTree.nodeSet) (t s : ℝ)
    (κ : C.toCouple.Decoration d) : ℂ :=
  (∏ v : C.toCouple.Node, C.toCouple.nodeWeight L Q κ v) *
    Complex.exp (Complex.I * (ε⁻¹ : ℂ) * s *
      (((C.toCouple.nodeSign (Sum.inl (C.T₀.flowerParent hm₁)) : ℤ) : ℂ) *
          (C.toCouple.nodeResonance L κ (Sum.inl (C.T₀.flowerParent hm₁)) : ℂ) +
        ((C.toCouple.nodeSign (Sum.inr (C.T₁.flowerParent hm₂)) : ℤ) : ℂ) *
          (C.toCouple.nodeResonance L κ (Sum.inr (C.T₁.flowerParent hm₂)) : ℂ))) *
    (Complex.exp (Complex.I * (ε⁻¹ : ℂ) * t *
      (((C.toCouple.nodeSign (Sum.inl (C.T₀.rootNode hm₁)) : ℤ) : ℂ) *
          (C.toCouple.nodeResonance L κ (Sum.inl (C.T₀.rootNode hm₁)) : ℂ) +
        ((C.toCouple.nodeSign (Sum.inr (C.T₁.rootNode hm₂)) : ℤ) : ℂ) *
          (C.toCouple.nodeResonance L κ (Sum.inr (C.T₁.rootNode hm₂)) : ℂ))) *
      ∫ τ in C.rootPinnedPiece hm₁ hm₂ ρ₀ ρ₁ t s, ∏ v : C.RootPinnedNode hm₁ hm₂,
        Complex.exp (Complex.I * ((C.toCouple.nodeSign (C.rootPinnedNodeVal v) : ℤ) : ℂ) *
          (ε⁻¹ : ℂ) * (C.toCouple.nodeResonance L κ (C.rootPinnedNodeVal v) : ℂ) * τ v)) *
    ∏ l : C.PairedLeaf,
      M (C.toCouple.leafColour l.1.1) (C.toCouple.leafColour (C.toCouple.σ l.1.1))
        (freq L (κ l.1))

theorem orderedDerivKernel_eq_tsum (ε L : ℝ) (Q : Fin 2 → Multiplier d)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hσ : C.σ (Sum.inl C.T₀.flowerLeaf) = Sum.inr C.T₁.flowerLeaf)
    (ρ₀ : Fin (Fintype.card ↥C.T₀.toTree.nodeSet) ≃ ↥C.T₀.toTree.nodeSet)
    (ρ₁ : Fin (Fintype.card ↥C.T₁.toTree.nodeSet) ≃ ↥C.T₁.toTree.nodeSet) (t s : ℝ)
    (k k𝔣 : Fin d → ℤ)
    (hc : ¬ (C.T₀.flowerParent hm₁ = C.T₀.rootNode hm₁ ∨
      C.T₁.flowerParent hm₂ = C.T₁.rootNode hm₂)) :
    C.orderedDerivKernel ε L Q M hm₁ hm₂ hσ ρ₀ ρ₁ t s k k𝔣 =
      (ε : ℂ) ^ 2 * (-Complex.I) ^ Fintype.card C.toCouple.Node /
          (L : ℂ) ^ (2 * d * (Fintype.card C.toCouple.Node - 1)) *
        (∏ v : C.toCouple.Node, ((C.toCouple.nodeSign v : ℤ) : ℂ)) *
        ∑' κ : C.Decorations d k k𝔣,
          C.orderedDerivKernelSummand ε L Q M hm₁ hm₂ ρ₀ ρ₁ t s κ.1.1 := by
  rw [orderedDerivKernel, ite_eq_right hc]
  rfl

/-- The node weights of `𝒢'_C` split into the two flower-parent weights, the two root weights
and the integrated ones. -/
theorem ordAux_norm_prod_nodeWeight_root (L : ℝ) (Q : Fin 2 → Multiplier d)
    (κ : C.toCouple.Decoration d) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (h0 : C.T₀.flowerParent hm₁ ≠ C.T₀.rootNode hm₁)
    (h1 : C.T₁.flowerParent hm₂ ≠ C.T₁.rootNode hm₂) :
    ‖∏ v : C.toCouple.Node, C.toCouple.nodeWeight L Q κ v‖ =
      ‖C.toCouple.nodeWeight L Q κ (Sum.inl (C.T₀.flowerParent hm₁))‖ *
          ‖C.toCouple.nodeWeight L Q κ (Sum.inr (C.T₁.flowerParent hm₂))‖ *
        (‖C.toCouple.nodeWeight L Q κ (Sum.inl (C.T₀.rootNode hm₁))‖ *
            ‖C.toCouple.nodeWeight L Q κ (Sum.inr (C.T₁.rootNode hm₂))‖ *
          ((∏ v : {v : ↥C.T₀.toTree.nodeSet // v ≠ C.T₀.flowerParent hm₁ ∧ v.1 ≠ []},
              ‖C.toCouple.nodeWeight L Q κ (Sum.inl v.1)‖) *
            ∏ v : {v : ↥C.T₁.toTree.nodeSet // v ≠ C.T₁.flowerParent hm₂ ∧ v.1 ≠ []},
              ‖C.toCouple.nodeWeight L Q κ (Sum.inr v.1)‖)) := by
  have e0 : ∏ v : ↥C.toCouple.T.nodeSet, ‖C.toCouple.nodeWeight L Q κ (Sum.inl v)‖ =
      ‖C.toCouple.nodeWeight L Q κ (Sum.inl (C.T₀.flowerParent hm₁))‖ *
        ‖C.toCouple.nodeWeight L Q κ (Sum.inl (C.T₀.rootNode hm₁))‖ *
        ∏ v : {v : ↥C.T₀.toTree.nodeSet // v ≠ C.T₀.flowerParent hm₁ ∧ v.1 ≠ []},
          ‖C.toCouple.nodeWeight L Q κ (Sum.inl v.1)‖ :=
    ordAux_prod_eq_mul_mul_prod
      (fun v : ↥C.T₀.toTree.nodeSet ↦ ‖C.toCouple.nodeWeight L Q κ (Sum.inl v)‖) h0
      (fun v ↦ v ≠ C.T₀.flowerParent hm₁ ∧ v.1 ≠ [])
      fun v ↦ and_congr_right fun _ ↦ ordAux_ne_nil_iff C.T₀ hm₁ v
  have e1 : ∏ v : ↥C.toCouple.T'.nodeSet, ‖C.toCouple.nodeWeight L Q κ (Sum.inr v)‖ =
      ‖C.toCouple.nodeWeight L Q κ (Sum.inr (C.T₁.flowerParent hm₂))‖ *
        ‖C.toCouple.nodeWeight L Q κ (Sum.inr (C.T₁.rootNode hm₂))‖ *
        ∏ v : {v : ↥C.T₁.toTree.nodeSet // v ≠ C.T₁.flowerParent hm₂ ∧ v.1 ≠ []},
          ‖C.toCouple.nodeWeight L Q κ (Sum.inr v.1)‖ :=
    ordAux_prod_eq_mul_mul_prod
      (fun v : ↥C.T₁.toTree.nodeSet ↦ ‖C.toCouple.nodeWeight L Q κ (Sum.inr v)‖) h1
      (fun v ↦ v ≠ C.T₁.flowerParent hm₂ ∧ v.1 ≠ [])
      fun v ↦ and_congr_right fun _ ↦ ordAux_ne_nil_iff C.T₁ hm₂ v
  rw [norm_prod, Fintype.prod_sum_type, e0, e1]
  ring

theorem ordAux_deriv_arith {w r p₀ p₁ x₀ x₁ m B BM : ℝ} (hw : w ≤ B) (hm : m ≤ BM)
    (hm0 : 0 ≤ m) (hB0 : 0 ≤ B) (hr : 0 ≤ r) (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hx₀ : 0 ≤ x₀)
    (hx₁ : 0 ≤ x₁) :
    w * (r * (p₀ * p₁)) * 1 * (1 * (x₀ * x₁)) * m ≤ B * BM * (r * ((x₀ * p₀) * (x₁ * p₁))) := by
  have hZ : 0 ≤ r * ((x₀ * p₀) * (x₁ * p₁)) := by positivity
  calc w * (r * (p₀ * p₁)) * 1 * (1 * (x₀ * x₁)) * m = (w * m) * (r * ((x₀ * p₀) * (x₁ * p₁))) := by
        ring
    _ ≤ (B * BM) * (r * ((x₀ * p₀) * (x₁ * p₁))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hw hm hm0 hB0) hZ

/-- One decoration summand of `𝒢'^{ρ₀,ρ₁}_C` (non-degenerate case): the flower-parent weights are
bounded by `B`, the two prescribed-time phases have modulus `1`, the covariances by `B_M^{2n}`;
the root weights are kept, and the time factor splits into the two tree piece integrals. -/
theorem ordAux_norm_derivSummand_le {L : ℝ} (ε : ℝ) (Q : Fin 2 → Multiplier d)
    {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ} {BM : ℝ} (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM)
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hσ : C.σ (Sum.inl C.T₀.flowerLeaf) = Sum.inr C.T₁.flowerLeaf)
    (h0 : C.T₀.flowerParent hm₁ ≠ C.T₀.rootNode hm₁)
    (h1 : C.T₁.flowerParent hm₂ ≠ C.T₁.rootNode hm₂)
    (ρ₀ : Fin (Fintype.card ↥C.T₀.toTree.nodeSet) ≃ ↥C.T₀.toTree.nodeSet)
    (ρ₁ : Fin (Fintype.card ↥C.T₁.toTree.nodeSet) ≃ ↥C.T₁.toTree.nodeSet) (t s : ℝ)
    (κ : C.toCouple.Decoration d) {B : ℝ}
    (hBκ : ‖C.toCouple.nodeWeight L Q κ (Sum.inl (C.T₀.flowerParent hm₁))‖ *
      ‖C.toCouple.nodeWeight L Q κ (Sum.inr (C.T₁.flowerParent hm₂))‖ ≤ B) :
    ‖C.orderedDerivKernelSummand ε L Q M hm₁ hm₂ ρ₀ ρ₁ t s κ‖ ≤
      B * BM ^ (2 * Fintype.card C.toCouple.Node) *
        (‖C.toCouple.nodeWeight L Q κ (Sum.inl (C.T₀.rootNode hm₁))‖ *
            ‖C.toCouple.nodeWeight L Q κ (Sum.inr (C.T₁.rootNode hm₂))‖ *
          ((‖∫ τ in piece (C.T₀.flowerParent hm₁)
                (fun v ↦ v ≠ C.T₀.flowerParent hm₁ ∧ v.1 ≠ []) ρ₀ t s,
              ∏ v : {v : ↥C.T₀.toTree.nodeSet // v ≠ C.T₀.flowerParent hm₁ ∧ v.1 ≠ []},
                Complex.exp (Complex.I * ((ε⁻¹ * C.signedRes L κ (Sum.inl v.1) : ℝ) : ℂ) *
                  τ v)‖ *
            ∏ v : {v : ↥C.T₀.toTree.nodeSet // v ≠ C.T₀.flowerParent hm₁ ∧ v.1 ≠ []},
              ‖C.toCouple.nodeWeight L Q κ (Sum.inl v.1)‖) *
            (‖∫ τ in piece (C.T₁.flowerParent hm₂)
                (fun v ↦ v ≠ C.T₁.flowerParent hm₂ ∧ v.1 ≠ []) ρ₁ t s,
              ∏ v : {v : ↥C.T₁.toTree.nodeSet // v ≠ C.T₁.flowerParent hm₂ ∧ v.1 ≠ []},
                Complex.exp (Complex.I * ((ε⁻¹ * C.signedRes L κ (Sum.inr v.1) : ℝ) : ℂ) *
                  τ v)‖ *
            ∏ v : {v : ↥C.T₁.toTree.nodeSet // v ≠ C.T₁.flowerParent hm₂ ∧ v.1 ≠ []},
              ‖C.toCouple.nodeWeight L Q κ (Sum.inr v.1)‖))) := by
  have hX : (∫ τ in C.rootPinnedPiece hm₁ hm₂ ρ₀ ρ₁ t s, ∏ v : C.RootPinnedNode hm₁ hm₂,
      Complex.exp (Complex.I * ((C.toCouple.nodeSign (C.rootPinnedNodeVal v) : ℤ) : ℂ) *
        (ε⁻¹ : ℂ) * (C.toCouple.nodeResonance L κ (C.rootPinnedNodeVal v) : ℂ) * τ v)) =
      (∫ τ in piece (C.T₀.flowerParent hm₁) (fun v ↦ v ≠ C.T₀.flowerParent hm₁ ∧ v.1 ≠ []) ρ₀ t s,
          ∏ v : {v : ↥C.T₀.toTree.nodeSet // v ≠ C.T₀.flowerParent hm₁ ∧ v.1 ≠ []},
            Complex.exp (Complex.I * ((ε⁻¹ * C.signedRes L κ (Sum.inl v.1) : ℝ) : ℂ) * τ v)) *
        ∫ τ in piece (C.T₁.flowerParent hm₂) (fun v ↦ v ≠ C.T₁.flowerParent hm₂ ∧ v.1 ≠ []) ρ₁ t s,
          ∏ v : {v : ↥C.T₁.toTree.nodeSet // v ≠ C.T₁.flowerParent hm₂ ∧ v.1 ≠ []},
            Complex.exp (Complex.I * ((ε⁻¹ * C.signedRes L κ (Sum.inr v.1) : ℝ) : ℂ) * τ v) := by
    simp only [C.ordAux_exp_signedRes ε L κ]
    exact C.ordAux_integral_rootPinnedPiece_eq_mul hm₁ hm₂ (fun w ↦ ε⁻¹ * C.signedRes L κ w) ρ₀ ρ₁
      t s
  have hM := C.ordAux_norm_prod_M_le hσ (L := L) hMb κ
  have hB0 : 0 ≤ B := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hBκ
  rw [orderedDerivKernelSummand, hX]
  simp only [norm_mul]
  rw [C.ordAux_norm_prod_nodeWeight_root L Q κ hm₁ hm₂ h0 h1,
    ordAux_norm_exp_two, ordAux_norm_exp_two]
  refine ordAux_deriv_arith hBκ hM ?_ hB0 ?_ ?_ ?_ ?_ ?_ <;> positivity

/-- **The majorant of `𝒢'^{ρ₀,ρ₁}_C`, time-domain form**: as `norm_orderedKernel_le_sum_piece`,
with the doubly pinned pieces (blocks `𝒩^{<_{ρ_i}}`, `𝒩^{>_{ρ_i}} ∖ {r_{T_i}}`) and the two
root weights `|Q_{r_{T_i}}(κ)|` kept in the decoration sum. -/
theorem norm_orderedDerivKernel_le_sum_piece {L : ℝ} [hL : Fact (0 < L)] (ε : ℝ)
    (Q : Fin 2 → Multiplier d) {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ} {R BM : ℝ} (hR : 0 ≤ R)
    (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hσ : C.σ (Sum.inl C.T₀.flowerLeaf) = Sum.inr C.T₁.flowerLeaf)
    (ρ₀ : Fin (Fintype.card ↥C.T₀.toTree.nodeSet) ≃ ↥C.T₀.toTree.nodeSet)
    (ρ₁ : Fin (Fintype.card ↥C.T₁.toTree.nodeSet) ≃ ↥C.T₁.toTree.nodeSet) (t s : ℝ)
    (k k𝔣 : Fin d → ℤ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ κ : C.Decorations d k k𝔣,
      ‖C.toCouple.nodeWeight L Q κ.1.1 (Sum.inl (C.T₀.flowerParent hm₁))‖ *
        ‖C.toCouple.nodeWeight L Q κ.1.1 (Sum.inr (C.T₁.flowerParent hm₂))‖ ≤ B) :
    ‖C.orderedDerivKernel ε L Q M hm₁ hm₂ hσ ρ₀ ρ₁ t s k k𝔣‖ ≤
      ε ^ 2 * (L ^ (2 * d * (Fintype.card C.toCouple.Node - 1)))⁻¹ * B *
        BM ^ (2 * Fintype.card C.toCouple.Node) *
        ∑ κ ∈ C.flowerBoundedDecos L R k k𝔣,
          ‖C.toCouple.nodeWeight L Q κ.1.1 (Sum.inl (C.T₀.rootNode hm₁))‖ *
            ‖C.toCouple.nodeWeight L Q κ.1.1 (Sum.inr (C.T₁.rootNode hm₂))‖ *
          ((‖∫ τ in piece (C.T₀.flowerParent hm₁)
                (fun v ↦ v ≠ C.T₀.flowerParent hm₁ ∧ v.1 ≠ []) ρ₀ t s,
              ∏ v : {v : ↥C.T₀.toTree.nodeSet // v ≠ C.T₀.flowerParent hm₁ ∧ v.1 ≠ []},
                Complex.exp (Complex.I * ((ε⁻¹ * C.signedRes L κ.1.1 (Sum.inl v.1) : ℝ) : ℂ) *
                  τ v)‖ *
            ∏ v : {v : ↥C.T₀.toTree.nodeSet // v ≠ C.T₀.flowerParent hm₁ ∧ v.1 ≠ []},
              ‖C.toCouple.nodeWeight L Q κ.1.1 (Sum.inl v.1)‖) *
            (‖∫ τ in piece (C.T₁.flowerParent hm₂)
                (fun v ↦ v ≠ C.T₁.flowerParent hm₂ ∧ v.1 ≠ []) ρ₁ t s,
              ∏ v : {v : ↥C.T₁.toTree.nodeSet // v ≠ C.T₁.flowerParent hm₂ ∧ v.1 ≠ []},
                Complex.exp (Complex.I * ((ε⁻¹ * C.signedRes L κ.1.1 (Sum.inr v.1) : ℝ) : ℂ) *
                  τ v)‖ *
            ∏ v : {v : ↥C.T₁.toTree.nodeSet // v ≠ C.T₁.flowerParent hm₂ ∧ v.1 ≠ []},
              ‖C.toCouple.nodeWeight L Q κ.1.1 (Sum.inr v.1)‖)) := by
  have hBM : 0 ≤ BM := (norm_nonneg _).trans (hMb 0 0 0)
  have hc0 : 0 ≤ ε ^ 2 * (L ^ (2 * d * (Fintype.card C.toCouple.Node - 1)))⁻¹ :=
    mul_nonneg (sq_nonneg ε) (inv_nonneg.mpr (pow_nonneg hL.out.le _))
  by_cases hc : C.T₀.flowerParent hm₁ = C.T₀.rootNode hm₁ ∨
      C.T₁.flowerParent hm₂ = C.T₁.rootNode hm₂
  · rw [orderedDerivKernel, ite_eq_left hc, norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hc0 hB0) (pow_nonneg hBM _))
      (Finset.sum_nonneg fun κ _ ↦ by positivity)
  have h0 : C.T₀.flowerParent hm₁ ≠ C.T₀.rootNode hm₁ := fun h ↦ hc (Or.inl h)
  have h1 : C.T₁.flowerParent hm₂ ≠ C.T₁.rootNode hm₂ := fun h ↦ hc (Or.inr h)
  rw [C.orderedDerivKernel_eq_tsum ε L Q M hm₁ hm₂ hσ ρ₀ ρ₁ t s k k𝔣 hc,
    tsum_eq_sum (s := C.flowerBoundedDecos L R k k𝔣) fun κ hκ ↦ by
      rw [orderedDerivKernelSummand, C.prod_M_eq_zero_of_not_mem hL.out hR hM hσ hκ, mul_zero],
    norm_mul, C.ordAux_norm_prefactor ε hL.out]
  have key := fun κ : C.Decorations d k k𝔣 ↦
    C.ordAux_norm_derivSummand_le ε Q hMb hm₁ hm₂ hσ h0 h1 ρ₀ ρ₁ t s κ.1.1 (hB κ)
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hc0).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun κ _ ↦ key κ) hc0).trans ?_
  rw [← Finset.mul_sum, ← mul_assoc, ← mul_assoc]

theorem ordAux_card_rootPinned_add (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (h0 : C.T₀.flowerParent hm₁ ≠ C.T₀.rootNode hm₁)
    (h1 : C.T₁.flowerParent hm₂ ≠ C.T₁.rootNode hm₂) :
    (Fintype.card {v : ↥C.T₀.toTree.nodeSet // v ≠ C.T₀.flowerParent hm₁ ∧ v.1 ≠ []} : ℝ) +
      Fintype.card {v : ↥C.T₁.toTree.nodeSet // v ≠ C.T₁.flowerParent hm₂ ∧ v.1 ≠ []} =
      (Fintype.card C.toCouple.Node : ℝ) - 4 := by
  have e0 : (Fintype.card {v : ↥C.T₀.toTree.nodeSet // v ≠ C.T₀.flowerParent hm₁ ∧ v.1 ≠ []} :
      ℝ) + 2 = Fintype.card ↥C.T₀.toTree.nodeSet := by
    exact_mod_cast ordAux_card_add_two h0 (fun v ↦ v ≠ C.T₀.flowerParent hm₁ ∧ v.1 ≠ [])
      fun v ↦ and_congr_right fun _ ↦ ordAux_ne_nil_iff C.T₀ hm₁ v
  have e1 : (Fintype.card {v : ↥C.T₁.toTree.nodeSet // v ≠ C.T₁.flowerParent hm₂ ∧ v.1 ≠ []} :
      ℝ) + 2 = Fintype.card ↥C.T₁.toTree.nodeSet := by
    exact_mod_cast ordAux_card_add_two h1 (fun v ↦ v ≠ C.T₁.flowerParent hm₂ ∧ v.1 ≠ [])
      fun v ↦ and_congr_right fun _ ↦ ordAux_ne_nil_iff C.T₁ hm₂ v
  have hn : (Fintype.card C.toCouple.Node : ℝ) =
      Fintype.card ↥C.T₀.toTree.nodeSet + Fintype.card ↥C.T₁.toTree.nodeSet := by
    exact_mod_cast Fintype.card_sum
  linarith

/-- **The majorant of `𝒢'^{ρ₀,ρ₁}_C`** (resolvent form): for `δ > 0`, `0 ≤ t_𝔣 ≤ t ≤ δ` and any
bound `B ≥ 0` on `|Q_{P(𝔣₀)}| |Q_{P(𝔣₁)}|`,
`|𝒢'^{ρ₀,ρ₁}_C| ≤ ε² L^{-2d(n-1)} e^{n-4} B B_M^{2n}
  ∑_κ |Q_{r_{T₀}}(κ)| |Q_{r_{T₁}}(κ)| m'^{ρ₀,ρ₁}_C(κ)` (`rootPinnedMass`: blocks `𝒩^{<_{ρ_i}}`,
`𝒩^{>_{ρ_i}} ∖ {r_{T_i}}`, tails `ω^{pin}`). In the degenerate case `P(𝔣_i) = r_{T_i}` the left side
is `0`. -/
theorem norm_orderedDerivKernel_le {L : ℝ} [hL : Fact (0 < L)] (ε : ℝ)
    (Q : Fin 2 → Multiplier d) {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ} {R BM : ℝ} (hR : 0 ≤ R)
    (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hσ : C.σ (Sum.inl C.T₀.flowerLeaf) = Sum.inr C.T₁.flowerLeaf)
    (ρ₀ : Fin (Fintype.card ↥C.T₀.toTree.nodeSet) ≃ ↥C.T₀.toTree.nodeSet)
    (ρ₁ : Fin (Fintype.card ↥C.T₁.toTree.nodeSet) ≃ ↥C.T₁.toTree.nodeSet) {δ t s : ℝ}
    (hδ : 0 < δ) (hs : 0 ≤ s) (hst : s ≤ t) (htδ : t ≤ δ) (k k𝔣 : Fin d → ℤ) {B : ℝ}
    (hB0 : 0 ≤ B)
    (hB : ∀ κ : C.Decorations d k k𝔣,
      ‖C.toCouple.nodeWeight L Q κ.1.1 (Sum.inl (C.T₀.flowerParent hm₁))‖ *
        ‖C.toCouple.nodeWeight L Q κ.1.1 (Sum.inr (C.T₁.flowerParent hm₂))‖ ≤ B) :
    ‖C.orderedDerivKernel ε L Q M hm₁ hm₂ hσ ρ₀ ρ₁ t s k k𝔣‖ ≤
      ε ^ 2 * (L ^ (2 * d * (Fintype.card C.toCouple.Node - 1)))⁻¹ *
        Real.exp ((Fintype.card C.toCouple.Node : ℝ) - 4) * B *
        BM ^ (2 * Fintype.card C.toCouple.Node) *
        ∑ κ ∈ C.flowerBoundedDecos L R k k𝔣,
          ‖C.toCouple.nodeWeight L Q κ.1.1 (Sum.inl (C.T₀.rootNode hm₁))‖ *
            ‖C.toCouple.nodeWeight L Q κ.1.1 (Sum.inr (C.T₁.rootNode hm₂))‖ *
          (C.rootPinnedMass ε L δ Q hm₁ hm₂ ρ₀ ρ₁ κ.1.1).toReal := by
  have hBM : 0 ≤ BM := (norm_nonneg _).trans (hMb 0 0 0)
  have hfac : 0 ≤ ε ^ 2 * (L ^ (2 * d * (Fintype.card C.toCouple.Node - 1)))⁻¹ * B *
      BM ^ (2 * Fintype.card C.toCouple.Node) :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg ε) (inv_nonneg.mpr (pow_nonneg hL.out.le _)))
      hB0) (pow_nonneg hBM _)
  by_cases hc : C.T₀.flowerParent hm₁ = C.T₀.rootNode hm₁ ∨
      C.T₁.flowerParent hm₂ = C.T₁.rootNode hm₂
  · rw [orderedDerivKernel, ite_eq_left hc, norm_zero]
    refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg ε)
      (inv_nonneg.mpr (pow_nonneg hL.out.le _))) (Real.exp_pos _).le) hB0) (pow_nonneg hBM _))
      (Finset.sum_nonneg fun κ _ ↦ ?_)
    exact mul_nonneg (by positivity) ENNReal.toReal_nonneg
  have h0 : C.T₀.flowerParent hm₁ ≠ C.T₀.rootNode hm₁ := fun h ↦ hc (Or.inl h)
  have h1 : C.T₁.flowerParent hm₂ ≠ C.T₁.rootNode hm₂ := fun h ↦ hc (Or.inr h)
  refine (C.norm_orderedDerivKernel_le_sum_piece ε Q hR hMb hM hm₁ hm₂ hσ ρ₀ ρ₁ t s k k𝔣 hB0
    hB).trans ?_
  calc _ ≤ ε ^ 2 * (L ^ (2 * d * (Fintype.card C.toCouple.Node - 1)))⁻¹ * B *
        BM ^ (2 * Fintype.card C.toCouple.Node) *
        ∑ κ ∈ C.flowerBoundedDecos L R k k𝔣, Real.exp ((Fintype.card C.toCouple.Node : ℝ) - 4) *
          (‖C.toCouple.nodeWeight L Q κ.1.1 (Sum.inl (C.T₀.rootNode hm₁))‖ *
            ‖C.toCouple.nodeWeight L Q κ.1.1 (Sum.inr (C.T₁.rootNode hm₂))‖ *
          (C.rootPinnedMass ε L δ Q hm₁ hm₂ ρ₀ ρ₁ κ.1.1).toReal) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun κ _ ↦ ?_) hfac
        have e0 := norm_integral_piece_mul_prod_le
          (P := fun v ↦ v ≠ C.T₀.flowerParent hm₁ ∧ v.1 ≠ [])
          (fun h ↦ h.1 rfl) ρ₀ ε⁻¹ (fun v ↦ C.signedRes L κ.1.1 (Sum.inl v))
          (q := fun v ↦ ‖C.toCouple.nodeWeight L Q κ.1.1 (Sum.inl v)‖) (fun v ↦ norm_nonneg _)
          hδ hs hst htδ
        have e1 := norm_integral_piece_mul_prod_le
          (P := fun v ↦ v ≠ C.T₁.flowerParent hm₂ ∧ v.1 ≠ [])
          (fun h ↦ h.1 rfl) ρ₁ ε⁻¹ (fun v ↦ C.signedRes L κ.1.1 (Sum.inr v))
          (q := fun v ↦ ‖C.toCouple.nodeWeight L Q κ.1.1 (Sum.inr v)‖) (fun v ↦ norm_nonneg _)
          hδ hs hst htδ
        have key := mul_le_mul e0 e1 (by positivity)
          (mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg)
        refine le_trans (mul_le_mul_of_nonneg_left key ?_) (le_of_eq ?_)
        · positivity
        rw [rootPinnedMass, ENNReal.toReal_mul, ← C.ordAux_card_rootPinned_add hm₁ hm₂ h0 h1,
          Real.exp_add]
        ring
    _ = _ := by
        rw [← Finset.mul_sum]
        ring

/-- **The majorant of `𝒢'^{ρ₀,ρ₁}_C` with a bound on the summed masses**: if
`∑_κ |Q_{r_{T₀}}(κ)| |Q_{r_{T₁}}(κ)| m'^{ρ₀,ρ₁}_C(κ) ≤ B₀` (in `[0,∞]`), then
`|𝒢'^{ρ₀,ρ₁}_C| ≤ ε² L^{-2d(n-1)} e^{n-4} B B_M^{2n} B₀`. -/
theorem norm_orderedDerivKernel_le_of_mass_le {L : ℝ} [hL : Fact (0 < L)] (ε : ℝ)
    (Q : Fin 2 → Multiplier d) {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ} {R BM : ℝ} (hR : 0 ≤ R)
    (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hσ : C.σ (Sum.inl C.T₀.flowerLeaf) = Sum.inr C.T₁.flowerLeaf)
    (ρ₀ : Fin (Fintype.card ↥C.T₀.toTree.nodeSet) ≃ ↥C.T₀.toTree.nodeSet)
    (ρ₁ : Fin (Fintype.card ↥C.T₁.toTree.nodeSet) ≃ ↥C.T₁.toTree.nodeSet) {δ t s : ℝ}
    (hδ : 0 < δ) (hs : 0 ≤ s) (hst : s ≤ t) (htδ : t ≤ δ) (k k𝔣 : Fin d → ℤ) {B : ℝ}
    (hB0 : 0 ≤ B)
    (hB : ∀ κ : C.Decorations d k k𝔣,
      ‖C.toCouple.nodeWeight L Q κ.1.1 (Sum.inl (C.T₀.flowerParent hm₁))‖ *
        ‖C.toCouple.nodeWeight L Q κ.1.1 (Sum.inr (C.T₁.flowerParent hm₂))‖ ≤ B)
    {B₀ : ℝ} (hB₀ : 0 ≤ B₀)
    (hA : ∑ κ ∈ C.flowerBoundedDecos L R k k𝔣,
      ENNReal.ofReal (‖C.toCouple.nodeWeight L Q κ.1.1 (Sum.inl (C.T₀.rootNode hm₁))‖ *
          ‖C.toCouple.nodeWeight L Q κ.1.1 (Sum.inr (C.T₁.rootNode hm₂))‖) *
        C.rootPinnedMass ε L δ Q hm₁ hm₂ ρ₀ ρ₁ κ.1.1 ≤ ENNReal.ofReal B₀) :
    ‖C.orderedDerivKernel ε L Q M hm₁ hm₂ hσ ρ₀ ρ₁ t s k k𝔣‖ ≤
      ε ^ 2 * (L ^ (2 * d * (Fintype.card C.toCouple.Node - 1)))⁻¹ *
        Real.exp ((Fintype.card C.toCouple.Node : ℝ) - 4) * B *
        BM ^ (2 * Fintype.card C.toCouple.Node) * B₀ := by
  refine (C.norm_orderedDerivKernel_le ε Q hR hMb hM hm₁ hm₂ hσ ρ₀ ρ₁ hδ hs hst htδ k k𝔣 hB0
    hB).trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · have hterm : ∀ κ : C.Decorations d k k𝔣,
        ‖C.toCouple.nodeWeight L Q κ.1.1 (Sum.inl (C.T₀.rootNode hm₁))‖ *
            ‖C.toCouple.nodeWeight L Q κ.1.1 (Sum.inr (C.T₁.rootNode hm₂))‖ *
          (C.rootPinnedMass ε L δ Q hm₁ hm₂ ρ₀ ρ₁ κ.1.1).toReal =
        (ENNReal.ofReal (‖C.toCouple.nodeWeight L Q κ.1.1 (Sum.inl (C.T₀.rootNode hm₁))‖ *
            ‖C.toCouple.nodeWeight L Q κ.1.1 (Sum.inr (C.T₁.rootNode hm₂))‖) *
          C.rootPinnedMass ε L δ Q hm₁ hm₂ ρ₀ ρ₁ κ.1.1).toReal := fun κ ↦ by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    rw [Finset.sum_congr rfl fun κ _ ↦ hterm κ,
      ← ENNReal.toReal_sum fun κ hκ ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        ((Finset.single_le_sum (fun _ _ ↦ zero_le) hκ).trans hA)]
    exact ENNReal.toReal_le_of_le_ofReal hB₀ hA
  · have hBM : 0 ≤ BM := (norm_nonneg _).trans (hMb 0 0 0)
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg ε)
      (inv_nonneg.mpr (pow_nonneg hL.out.le _))) (Real.exp_pos _).le) hB0) (pow_nonneg hBM _)

end FlowerCouple

end WaveTurbulence
