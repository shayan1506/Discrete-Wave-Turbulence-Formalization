/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.CutRankRealRank
public import WaveTurbulence.DysonSobolev
public import WaveTurbulence.Paper.Section3Nodes
public import WaveTurbulence.ResonantEquivalent

/-!
# Lemmas 3.12–3.14 and Corollary 3.15: resolvent bounds, pairing count, fully resonant couples

Statements of Section 3.2 of the paper, in the library's convention (the torus `(ℝ/2πLℤ)^d`,
frequencies `n/L`, spatial measure `(2π)^{-d}` times Lebesgue measure), with the paper's formulas
verbatim (`ε = L^{-1/β}`, the window `n ≤ |ln ε|³`, powers of `L`):

* `local_resolvent_bounds`: Lemma 3.12 (local resolvent bounds; `P = 6d + 2`, the gain
  `ε^{(j_𝔫/16) min{1,2β}}`, balls with arbitrary centres);
* `weighted_cut_rank_estimate`: Lemma 3.13 (global resolvent bound; `θ = min{1,2β}/(32P)`,
  `P = 6d + 2`);
* `pairing_count_by_rank`: Lemma 3.14 (counting of pairings);
* `fully_resonant_criterion`: Corollary 3.15 (characterization of fully resonant couples; both
  directions), with the resonant nodes `IsResonantNode` of Definition 3.6
  (`WaveTurbulence.Paper.Section3Nodes`; the first part of `resonant_node_definition` relates it
  to the library's `Couple.IsResonant`).

Helpers: `good_node_bound_at` and `good_node_boundE_at` are `Couple.good_node_bound` and
`Couple.good_node_boundE` (proofs copied) with an arbitrary base point `X₀` of the free coordinates
in place of `assemble e (update x a 0) k`; this gives the balls with arbitrary centres of the
second bound of Lemma 3.12.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree Finset Torus MeasureTheory Couple
open scoped NNReal

section GoodNode

variable {C : Couple} {d : ℕ} {e : Fin (Fintype.card C.Node) ≃ C.Node}

/-- **Good node estimate at an arbitrary base point**: the statement of `Couple.good_node_bound`
for the group variables `X₀ + grpVec 𝔫 z` with an arbitrary base point `X₀` (the proof is that of
`Couple.good_node_bound`). -/
theorem good_node_bound_at (he : e ∈ C.compatibleOrders) (hd : 0 < d) {L ε ν ξ : ℝ}
    (hL : 1 ≤ L) (hε : 0 < ε) (hν : 0 < ν) {P : ℕ} (hP : 2 ≤ P) {Q : Fin 2 → Multiplier d}
    {BQ : ℝ} (hBQ : ∀ η, ‖Q η‖ ≤ BQ) {M : ℤ} (hM : 0 ≤ M) (a : Fin (Fintype.card C.Node))
    (X₀ : C.Vtx → Fin d → ℤ) :
    ∑ z ∈ C.groupSet e M a,
        (if C.IsNeutral e L ε (X₀ + C.grpVec (e a) z) (e a) then 0 else
          C.nodeFactor e L ε ν ξ Q (X₀ + C.grpVec (e a) z) (e a) ^ P) ≤
      BQ ^ P * (2 ^ (P + 1) * (((4 * M + 1 : ℤ) : ℝ) ^ (C.groupDeg e a * d - 1) *
        (4 * L * Real.sqrt (ν * ε) + ν * L * Real.sqrt ε + 2)) / ν ^ P) := by
  classical
  set w := e a
  set N := C.freeSet (C.edgeEnum e)
  set j := C.groupDeg e a
  have hL0 : 0 < L := by linarith
  have hBQ0 : 0 ≤ BQ := (norm_nonneg _).trans (hBQ 0)
  set φ : (Fin 5 → Fin d → ℤ) → ℝ := fun z ↦
    C.coordTail (C.edgeEnum e) L (X₀ + C.grpVec w z) e w + ε * ξ
  have hRHS0 : 0 ≤ BQ ^ P * (2 ^ (P + 1) * (((4 * M + 1 : ℤ) : ℝ) ^ (j * d - 1) *
      (4 * L * Real.sqrt (ν * ε) + ν * L * Real.sqrt ε + 2)) / ν ^ P) := by
    have : (0 : ℝ) ≤ ((4 * M + 1 : ℤ) : ℝ) := by
      have : (0 : ℤ) ≤ 4 * M + 1 := by omega
      exact_mod_cast this
    positivity
  by_cases hneu : C.IsNeutral e L ε X₀ w
  · -- every point is neutral
    refine le_trans (le_of_eq ?_) hRHS0
    refine sum_eq_zero fun z _ ↦ ?_
    have hz : C.IsNeutral e L ε (X₀ + C.grpVec w z) w := by
      rw [isNeutral_add_grpVec he]
      exact hneu
    simp [hz]
  -- a direction with the per-line count
  obtain ⟨Δ, i₀, c₀, hi₀, hΔ, hΔ01, hΔT, hline⟩ : ∃ Δ : Fin 5 → Fin d → ℤ, ∃ i₀ c₀,
      C.child w i₀ ∈ N ∧ Δ i₀ c₀ = 1 ∧ (∀ i c, Δ i c = 0 ∨ Δ i c = 1) ∧
      (∀ i, C.child w i ∉ N → Δ i = 0) ∧
      ∀ (Y : Fin 5 → Fin d → ℤ) (u : ℝ), 0 ≤ u →
        (((Icc (-M) M).filter fun m ↦ |φ (Y + m • Δ)| ≤ u).card : ℝ) ≤ lineBound L ε u := by
    have hφline : ∀ (Δ Y : Fin 5 → Fin d → ℤ) (m : ℤ), φ (Y + m • Δ) =
        C.lineH e w Δ * ((m : ℝ) / L) ^ 2 + C.lineB e L w Δ (X₀ + C.grpVec w Y) * ((m : ℝ) / L) +
          (C.coordTail (C.edgeEnum e) L (X₀ + C.grpVec w Y) e w + ε * ξ) := by
      intro Δ Y m
      simp only [φ]
      rw [grpVec_add, ← add_assoc, coordTail_line e L he w _ Δ m hL0.ne']
      ring
    by_cases hdeg : C.IsDeg e w
    · -- the slope case
      have hbig : ∃ i₀, C.child w i₀ ∈ N ∧
          ∃ c₀, Real.sqrt ε ≤ |(C.mismatch e X₀ w i₀ c₀ : ℝ) / L| := by
        by_contra hcon
        push Not at hcon
        exact hneu ⟨hdeg, fun i hi c ↦ hcon i hi c⟩
      obtain ⟨i₀, hi₀, c₀, hc₀⟩ := hbig
      refine ⟨unitDir i₀ c₀, i₀, c₀, hi₀, by simp [unitDir], fun i c ↦ ?_, fun i hi ↦ ?_,
        fun Y u hu ↦ ?_⟩
      · rw [unitDir_apply]
        split_ifs <;> simp
      · have : i ≠ i₀ := fun h ↦ hi (h ▸ hi₀)
        funext c
        rw [unitDir_apply]
        simp [this]
      · set b := C.lineB e L w (unitDir i₀ c₀) (X₀ + C.grpVec w Y)
        have hb : b = -2 * ((C.vtxSign (C.child w i₀) : ℤ) : ℝ) *
            ((C.mismatch e X₀ w i₀ c₀ : ℝ) / L) := by
          simp only [b]
          rw [lineB_unitDir_of_deg he L hdeg hi₀, mismatch_add_grpVec he hdeg hi₀]
        have hbabs : 2 * Real.sqrt ε ≤ |b| := by
          rw [hb, abs_mul, abs_mul, abs_neg, abs_two, abs_units_cast]
          linarith
        have hsε : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
        have hb0 : b ≠ 0 := fun h ↦ by rw [h, abs_zero] at hbabs; linarith
        have hfilt : ((Icc (-M) M).filter fun m ↦ |φ (Y + m • unitDir i₀ c₀)| ≤ u) =
            (Icc (-M) M).filter fun m : ℤ ↦ |b * ((m : ℝ) / L) +
              (C.coordTail (C.edgeEnum e) L (X₀ + C.grpVec w Y) e w + ε * ξ)| ≤ u := by
          refine filter_congr fun m _ ↦ ?_
          rw [hφline, lineH_unitDir_of_deg he hdeg hi₀]
          simp only [zero_mul, zero_add]
          exact Iff.rfl
        rw [hfilt]
        refine (card_linear_sublevel_le _ hb0 hL0 hu).trans ?_
        have h1 : 2 * u * L / |b| ≤ u * L / Real.sqrt ε := by
          rw [div_le_div_iff₀ (by positivity) hsε]
          have : 0 ≤ u * L := by positivity
          nlinarith
        simp only [lineBound]
        have : 0 ≤ 2 * L * Real.sqrt (2 * u) := by positivity
        linarith
    · -- the quadratic case
      obtain ⟨Δ, i₀, c₀, hi₀, hΔ, hΔ01, hΔT, hH⟩ := exists_quadDir he hd hdeg
      refine ⟨Δ, i₀, c₀, hi₀, hΔ, hΔ01, hΔT, fun Y u _ ↦ ?_⟩
      have hfilt : ((Icc (-M) M).filter fun m ↦ |φ (Y + m • Δ)| ≤ u) =
          (Icc (-M) M).filter fun m : ℤ ↦ |C.lineH e w Δ * ((m : ℝ) / L) ^ 2 +
            C.lineB e L w Δ (X₀ + C.grpVec w Y) * ((m : ℝ) / L) +
            (C.coordTail (C.edgeEnum e) L (X₀ + C.grpVec w Y) e w + ε * ξ)| ≤ u :=
        filter_congr fun m _ ↦ by rw [hφline]
      rw [hfilt]
      refine (card_quadratic_sublevel_le _ hH hL0).trans ?_
      simp only [lineBound]
      have : 0 ≤ u * L / Real.sqrt ε := by
        have : 0 ≤ u := by assumption
        positivity
      linarith
  -- the dyadic counts
  have hjd : 1 ≤ j * d := by
    have hj : 1 ≤ j := by
      simp only [j, groupDeg]
      exact card_pos.mpr ⟨i₀, mem_filter.mpr ⟨mem_univ _, hi₀⟩⟩
    nlinarith
  have h4M : (0 : ℝ) < ((4 * M + 1 : ℤ) : ℝ) := by
    have : (0 : ℤ) < 4 * M + 1 := by omega
    exact_mod_cast this
  set Bc := ((4 * M + 1 : ℤ) : ℝ) ^ (j * d - 1) *
    (4 * L * Real.sqrt (ν * ε) + ν * L * Real.sqrt ε + 2)
  have hcount : ∀ k' : ℕ, (((C.groupSet e M a).filter fun z ↦
      |φ z| ≤ 2 ^ k' * (ν * ε)).card : ℝ) ≤ 2 ^ k' * Bc := by
    intro k'
    have hl := card_filter_le_lines (fun i ↦ C.child (e a) i ∈ C.freeSet (C.edgeEnum e)) hM
      hi₀ hΔ hΔ01 hΔT (fun z ↦ |φ z| ≤ 2 ^ k' * (ν * ε))
      (fun Y ↦ hline Y _ (by positivity))
    have hpow : ((4 * M + 1 : ℤ) : ℝ) ^ (j * d) =
        ((4 * M + 1 : ℤ) : ℝ) ^ (j * d - 1) * ((4 * M + 1 : ℤ) : ℝ) := by
      rw [← pow_succ]
      congr 1
      omega
    have hc : ((4 * M + 1 : ℤ) : ℝ) = 4 * (M : ℝ) + 1 := by push_cast; ring
    have hl2 : (((C.groupSet e M a).filter fun z ↦ |φ z| ≤ 2 ^ k' * (ν * ε)).card : ℝ) *
        ((4 * M + 1 : ℤ) : ℝ) ≤ ((4 * M + 1 : ℤ) : ℝ) ^ (j * d) *
          lineBound L ε (2 ^ k' * (ν * ε)) := by
      have := hl
      rw [← hc] at this
      exact this
    have key : (((C.groupSet e M a).filter fun z ↦ |φ z| ≤ 2 ^ k' * (ν * ε)).card : ℝ) *
        ((4 * M + 1 : ℤ) : ℝ) ≤ (((4 * M + 1 : ℤ) : ℝ) ^ (j * d - 1) *
          lineBound L ε (2 ^ k' * (ν * ε))) * ((4 * M + 1 : ℤ) : ℝ) := by
      refine hl2.trans (le_of_eq ?_)
      rw [hpow]
      ring
    have hl'' := le_of_mul_le_mul_right key h4M
    refine hl''.trans ?_
    calc ((4 * M + 1 : ℤ) : ℝ) ^ (j * d - 1) * lineBound L ε (2 ^ k' * (ν * ε))
        ≤ ((4 * M + 1 : ℤ) : ℝ) ^ (j * d - 1) *
            (2 ^ k' * (4 * L * Real.sqrt (ν * ε) + ν * L * Real.sqrt ε + 2)) :=
          mul_le_mul_of_nonneg_left (lineBound_le (ν := ν) hL0 hε k') (by positivity)
      _ = 2 ^ k' * Bc := by ring
  have hdy := sum_inv_norm_resolvent_pow_le (C.groupSet e M a) φ hν hε hP hcount
  -- pointwise comparison
  have hpt : ∀ z ∈ C.groupSet e M a,
      (if C.IsNeutral e L ε (X₀ + C.grpVec (e a) z) (e a) then 0 else
        C.nodeFactor e L ε ν ξ Q (X₀ + C.grpVec (e a) z) (e a) ^ P) ≤
      BQ ^ P * (‖(ν : ℂ) - Complex.I * ((φ z / ε : ℝ) : ℂ)‖ ^ P)⁻¹ := by
    intro z _
    split_ifs
    · positivity
    · have hden : ‖(ν : ℂ) - Complex.I *
          ((ξ + ε⁻¹ * C.coordTail (C.edgeEnum e) L (X₀ + C.grpVec w z) e w : ℝ) : ℂ)‖ =
          ‖(ν : ℂ) - Complex.I * ((φ z / ε : ℝ) : ℂ)‖ := by
        congr 3
        simp only [φ]
        field_simp
        ring_nf
      calc C.nodeFactor e L ε ν ξ Q (X₀ + C.grpVec w z) w ^ P
          = ‖C.coordWeight (C.edgeEnum e) L Q (X₀ + C.grpVec w z) w‖ ^ P *
              (‖(ν : ℂ) - Complex.I * ((φ z / ε : ℝ) : ℂ)‖ ^ P)⁻¹ := by
            rw [nodeFactor, hden, div_pow, div_eq_mul_inv]
        _ ≤ BQ ^ P * (‖(ν : ℂ) - Complex.I * ((φ z / ε : ℝ) : ℂ)‖ ^ P)⁻¹ :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) (norm_coordWeight_le L hBQ _ _) P)
              (by positivity)
  calc _ ≤ ∑ z ∈ C.groupSet e M a, BQ ^ P * (‖(ν : ℂ) - Complex.I * ((φ z / ε : ℝ) : ℂ)‖ ^ P)⁻¹ :=
        sum_le_sum hpt
    _ = BQ ^ P * ∑ z ∈ C.groupSet e M a, (‖(ν : ℂ) - Complex.I * ((φ z / ε : ℝ) : ℂ)‖ ^ P)⁻¹ := by
        rw [mul_sum]
    _ ≤ BQ ^ P * (2 ^ (P + 1) * Bc / ν ^ P) := mul_le_mul_of_nonneg_left hdy (by positivity)

/-- **Good node estimate at an arbitrary base point, Euclidean classification**: the statement of
`Couple.good_node_boundE` for the group variables `X₀ + grpVec 𝔫 z` (the proof is that of
`Couple.good_node_boundE`, from `good_node_bound_at`). -/
theorem good_node_boundE_at (he : e ∈ C.compatibleOrders) (hd : 0 < d) {L ε ν ξ : ℝ}
    (hL : 1 ≤ L) (hε : 0 < ε) (hν : 0 < ν) {P : ℕ} (hP : 2 ≤ P) {Q : Fin 2 → Multiplier d}
    {BQ : ℝ} (hBQ : ∀ η, ‖Q η‖ ≤ BQ) {M : ℤ} (hM : 0 ≤ M) (a : Fin (Fintype.card C.Node))
    (X₀ : C.Vtx → Fin d → ℤ) :
    ∑ z ∈ C.groupSet e M a,
        (if C.IsNeutralAt e L ε (X₀ + C.grpVec (e a) z) (e a) then 0 else
          C.nodeFactor e L ε ν ξ Q (X₀ + C.grpVec (e a) z) (e a) ^ P) ≤
      BQ ^ P * (2 ^ (P + 1) * (((4 * M + 1 : ℤ) : ℝ) ^ (C.groupDeg e a * d - 1) *
        (4 * L * Real.sqrt (ν * ε) + Real.sqrt (5 * d) * ν * L * Real.sqrt ε + 2)) / ν ^ P) := by
  set c : ℝ := 5 * d with hcdef
  have hc : 0 < c := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  have hcε : 0 < ε / c := div_pos hε hc
  have hcν : 0 < c * ν := mul_pos hc hν
  have hpt : ∀ z, (if C.IsNeutralAt e L ε (X₀ + C.grpVec (e a) z) (e a) then 0
      else C.nodeFactor e L ε ν ξ Q (X₀ + C.grpVec (e a) z) (e a) ^ P) ≤
      c ^ P * (if C.IsNeutral e L (ε / c) (X₀ + C.grpVec (e a) z) (e a) then 0
        else C.nodeFactor e L (ε / c) (c * ν) (c * ξ) Q (X₀ + C.grpVec (e a) z) (e a) ^ P) := by
    intro z
    by_cases hN : C.IsNeutralAt e L ε (X₀ + C.grpVec (e a) z) (e a)
    · simp only [hN, ↓reduceIte]
      split_ifs
      · simp
      · exact mul_nonneg (by positivity) (pow_nonneg (nodeFactor_nonneg _ _ _ _ _ _ _) _)
    · have hN' : ¬C.IsNeutral e L (ε / c) (X₀ + C.grpVec (e a) z) (e a) :=
        fun h' ↦ hN (isNeutralAt_of_isNeutral he hd h')
      simp only [hN, hN', ↓reduceIte]
      rw [nodeFactor_rescale hc hε.ne', mul_pow]
  have hgood := good_node_bound_at (ξ := c * ξ) (P := P) he hd hL hcε hcν hP hBQ hM a X₀
  calc _ ≤ ∑ z ∈ C.groupSet e M a, c ^ P * (if C.IsNeutral e L (ε / c)
          (X₀ + C.grpVec (e a) z) (e a) then 0
        else C.nodeFactor e L (ε / c) (c * ν) (c * ξ) Q (X₀ + C.grpVec (e a) z) (e a) ^ P) :=
        sum_le_sum fun z _ ↦ hpt z
    _ = c ^ P * ∑ z ∈ C.groupSet e M a, (if C.IsNeutral e L (ε / c)
          (X₀ + C.grpVec (e a) z) (e a) then 0
        else C.nodeFactor e L (ε / c) (c * ν) (c * ξ) Q (X₀ + C.grpVec (e a) z) (e a) ^ P) := by
        rw [mul_sum]
    _ ≤ c ^ P * (BQ ^ P * (2 ^ (P + 1) * (((4 * M + 1 : ℤ) : ℝ) ^ (C.groupDeg e a * d - 1) *
          (4 * L * Real.sqrt (c * ν * (ε / c)) + c * ν * L * Real.sqrt (ε / c) + 2)) /
            (c * ν) ^ P)) := mul_le_mul_of_nonneg_left hgood (by positivity)
    _ = _ := by
        have h1 : c * ν * (ε / c) = ν * ε := by field_simp
        have h2 : c * ν * L * Real.sqrt (ε / c) = Real.sqrt c * ν * L * Real.sqrt ε := by
          rw [Real.sqrt_div' _ hc.le]
          have hsc : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
          have hsc0 : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
          field_simp
          rw [hsc]
        rw [h1, h2, mul_pow]
        field_simp
        rw [hcdef]
        ring

/-- The wave numbers of the decoration `κ = I⁻¹(X)` with free coordinates `X`. -/
theorem coordWave_vtxWave_coordMapInv (X : C.Vtx → Fin d → ℤ) (v : C.Vtx) :
    C.coordWave (C.edgeEnum e) (C.vtxWave (C.coordMapInv e fun g ↦ X g.1)) v =
      C.coordWave (C.edgeEnum e) X v := by
  refine C.coordWave_congr _ fun g hg _ ↦ ?_
  have := congrFun (C.coordMap_coordMapInv (e := e) fun g ↦ X g.1) ⟨g, hg⟩
  simpa [coordMap] using this

/-- The node factor of the decoration `κ = I⁻¹(X)` with free coordinates `X` is the coordinate
node factor at `X` with `ν = n/δ`. -/
theorem resolventFactor_coordMapInv (L ε δ ξ : ℝ) (Q : Fin 2 → Multiplier d)
    (X : C.Vtx → Fin d → ℤ) (w : C.Node) :
    C.resolventFactor e L ε δ ξ Q (C.coordMapInv e fun g ↦ X g.1) w =
      C.nodeFactor e L ε ((Fintype.card C.Node : ℝ) / δ) ξ Q X w := by
  rw [resolventFactor_eq]
  exact nodeFactor_congr_wave (fun v ↦ coordWave_vtxWave_coordMapInv X v) w

/-- `|z_{ij}| ≤ ∑_{z' ∈ S} ∑_{i'} ∑_{j'} |z'_{i'j'}|` for `z ∈ S`. -/
theorem abs_le_sum_sum_sum (S : Finset (Fin 5 → Fin d → ℤ)) {z : Fin 5 → Fin d → ℤ}
    (hz : z ∈ S) (i : Fin 5) (j : Fin d) : |z i j| ≤ ∑ z' ∈ S, ∑ i', ∑ j', |z' i' j'| := by
  have h1 : |z i j| ≤ ∑ j', |z i j'| :=
    Finset.single_le_sum (f := fun j' ↦ |z i j'|) (fun _ _ ↦ abs_nonneg _) (mem_univ j)
  have h2 : ∑ j', |z i j'| ≤ ∑ i', ∑ j', |z i' j'| :=
    Finset.single_le_sum (f := fun i' ↦ ∑ j', |z i' j'|)
      (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (mem_univ i)
  have h3 : ∑ i', ∑ j', |z i' j'| ≤ ∑ z' ∈ S, ∑ i', ∑ j', |z' i' j'| :=
    Finset.single_le_sum (f := fun z' : Fin 5 → Fin d → ℤ ↦ ∑ i', ∑ j', |z' i' j'|)
      (fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) hz
  omega

/-- The group set at a node contains every finite set of group variables vanishing at the kept
children: the box of half-width `∑_z ∑_i ∑_j |z_{ij}|`. -/
theorem exists_subset_groupSet (a : Fin (Fintype.card C.Node)) (S : Finset (Fin 5 → Fin d → ℤ))
    (hS : ∀ z ∈ S, ∀ i, C.child (e a) i ∉ C.freeSet (C.edgeEnum e) → z i = 0) :
    ∃ M : ℤ, 0 ≤ M ∧ S ⊆ C.groupSet e M a := by
  refine ⟨∑ z' ∈ S, ∑ i', ∑ j', |z' i' j'|, sum_nonneg fun z' _ ↦ sum_nonneg fun i' _ ↦
    sum_nonneg fun j' _ ↦ abs_nonneg _, fun z hz ↦ ?_⟩
  rw [groupSet, Fintype.mem_piFinset]
  intro i
  by_cases hi : C.child (e a) i ∈ C.freeSet (C.edgeEnum e)
  · simp only [hi, ↓reduceIte]
    rw [box, Fintype.mem_piFinset]
    intro j
    rw [mem_Icc, ← abs_le]
    exact abs_le_sum_sum_sum S hz i j
  · simp only [hi, ↓reduceIte]
    exact mem_singleton.mpr (hS z hz i hi)

end GoodNode

/-! ### Lemma 3.12 (local resolvent bounds) -/


section LocalResolvent

variable {C : Couple} {d : ℕ} {e : Fin (Fintype.card C.Node) ≃ C.Node}

/-- The first local resolvent bound for one couple, for box sizes `L ≥ L₀ > 0` (the trace bound
`neutral_node_bound_of_le`). -/
theorem local_resolvent_first {L₀ L : ℝ} (hL₀ : 0 < L₀) (hL : L₀ ≤ L) {ε δ ξ : ℝ} (hδ : 0 < δ)
    {P : ℕ} (hP : 5 * d + 1 ≤ P) {Q : Fin 2 → Multiplier d} {BQ I : ℝ} {K : ℝ≥0}
    (hBQ : ∀ η, ‖Q η‖ ≤ BQ) (hK : ∀ η, LipschitzWith K fun p ↦ Q η p)
    (hQint : ∀ η, Integrable fun p ↦ Q η p) (hI : ∀ η ι, ∫ p, ‖signedMultiplier (Q η) ι p‖ ≤ I)
    (a : Fin (Fintype.card C.Node)) (x : Fin (Fintype.card C.Node) → Fin 5 → Fin d → ℤ)
    (k : Fin d → ℤ) (S : Finset (Fin 5 → Fin d → ℤ))
    (hS : ∀ z ∈ S, ∀ i, C.child (e a) i ∉ C.freeSet (C.edgeEnum e) → z i = 0) :
    (L ^ (C.nodeDeg e (e a) * d))⁻¹ * ∑ z ∈ S,
        C.resolventFactor e L ε δ ξ Q
          (C.coordMapInv e fun g ↦ C.assemble e (Function.update x a z) k g.1) (e a) ^ P ≤
      traceConstAt L₀ d P BQ K I * (δ / Fintype.card C.Node) ^ P := by
  have hL0 : 0 < L := hL₀.trans_le hL
  have hBQ0 : 0 ≤ BQ := (norm_nonneg _).trans (hBQ 0)
  have hn : (0 : ℝ) < Fintype.card C.Node := by exact_mod_cast Fin.pos a
  have hν : (0 : ℝ) < Fintype.card C.Node / δ := div_pos hn hδ
  simp only [resolventFactor_coordMapInv]
  obtain ⟨M, -, hSM⟩ := exists_subset_groupSet a S hS
  have h1 := sum_le_sum_of_subset_of_nonneg hSM (f := fun z ↦
    C.nodeFactor e L ε ((Fintype.card C.Node : ℝ) / δ) ξ Q
      (C.assemble e (Function.update x a z) k) (e a) ^ P)
    (fun z _ _ ↦ pow_nonneg (nodeFactor_nonneg _ _ _ _ _ _ _) _)
  have h2 := neutral_node_bound_of_le (C := C) (e := e) (ε := ε) (ξ := ξ) hL₀ hL hν hP hBQ
    (K := fun _ ↦ K) hK hQint M x a k
  have h3 : traceConstAt L₀ d P BQ K
      (∫ p, ‖signedMultiplier (Q (C.nodeColour (e a))) (C.nodeSign (e a)) p‖) ≤
      traceConstAt L₀ d P BQ K I := traceConstAt_mono hL₀ hBQ0 K (hI _ _)
  have hLj : 0 < L ^ (C.nodeDeg e (e a) * d) := by positivity
  have hinv : (((Fintype.card C.Node : ℝ) / δ) ^ P)⁻¹ = (δ / Fintype.card C.Node) ^ P := by
    rw [← inv_pow, inv_div]
  calc (L ^ (C.nodeDeg e (e a) * d))⁻¹ * ∑ z ∈ S,
        C.nodeFactor e L ε ((Fintype.card C.Node : ℝ) / δ) ξ Q
          (C.assemble e (Function.update x a z) k) (e a) ^ P
      ≤ (L ^ (C.nodeDeg e (e a) * d))⁻¹ * (L ^ (C.groupDeg e a * d) *
          traceConstAt L₀ d P BQ K
            (∫ p, ‖signedMultiplier (Q (C.nodeColour (e a))) (C.nodeSign (e a)) p‖) /
          ((Fintype.card C.Node : ℝ) / δ) ^ P) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.mpr hLj.le)
    _ = traceConstAt L₀ d P BQ K
            (∫ p, ‖signedMultiplier (Q (C.nodeColour (e a))) (C.nodeSign (e a)) p‖) *
          (δ / Fintype.card C.Node) ^ P := by
        rw [← hinv, groupDeg_eq_nodeDeg]
        field_simp
    _ ≤ traceConstAt L₀ d P BQ K I * (δ / Fintype.card C.Node) ^ P :=
        mul_le_mul_of_nonneg_right h3 (by positivity)

/-- `min 1 (2β) = 2 min (1/2) β`. -/
theorem min_one_two_mul (β : ℝ) : min 1 (2 * β) = 2 * min (1 / 2) β := by
  rcases le_total (1 / 2) β with h | h
  · rw [min_eq_left h, min_eq_left (by linarith)]
    norm_num
  · rw [min_eq_right h, min_eq_right (by linarith)]

/-- **The arithmetic of the good-node bound** (eq. (3.23), last line): with
`ε = L^{-1/β}`, `ν = n/δ`, the box half-width `M = ⌈ρnL⌉ + 1`, `1 ≤ j ≤ 4` and `n ≤ |ln ε|³`,
the constant of `good_node_boundE_at`, divided by `L^{jd}`, is at most `(δ/n)^P ε^{(j/16)min{1,2β}}`
once `ε` satisfies the smallness condition `hsmall`. -/
theorem local_good_arith {d j P : ℕ} (hd : 0 < d) (hj1 : 1 ≤ j) (hj4 : j ≤ 4)
    {L β δ ρ BQ : ℝ} (hL : 1 ≤ L) (hβ : 0 < β) (hδ : 0 < δ) (hρ : 0 < ρ) (hBQ : 0 ≤ BQ)
    {N : ℝ} (hN1 : 1 ≤ N) (hNl : N ≤ (|Real.log (L ^ (-1 / β))| + 1) ^ 3)
    (hsmall : BQ ^ P * 2 ^ (P + 1) * (4 * ρ + 9) ^ (4 * d) * (6 + Real.sqrt (5 * d)) *
        max 1 δ⁻¹ * (|Real.log (L ^ (-1 / β))| + 1) ^ (12 * d + 3) *
        (L ^ (-1 / β)) ^ (min (1 / 2) β / 2) ≤ 1) :
    (L ^ (j * d))⁻¹ * (BQ ^ P * (2 ^ (P + 1) *
        (((4 * (⌈ρ * N * L⌉ + 1) + 1 : ℤ) : ℝ) ^ (j * d - 1) *
        (4 * L * Real.sqrt (N / δ * L ^ (-1 / β)) +
          Real.sqrt (5 * d) * (N / δ) * L * Real.sqrt (L ^ (-1 / β)) + 2)) / (N / δ) ^ P)) ≤
      (δ / N) ^ P * (L ^ (-1 / β)) ^ ((j : ℝ) / 16 * min 1 (2 * β)) := by
  have hL0 : 0 < L := by linarith
  set ε : ℝ := L ^ (-1 / β) with hεdef
  have hε : 0 < ε := Real.rpow_pos_of_pos hL0 _
  have hε1 : ε ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hL (div_nonpos_of_nonpos_of_nonneg (by norm_num) hβ.le)
  have hεβ : ε ^ β = L⁻¹ := by
    rw [hεdef, ← Real.rpow_mul hL0.le, show -1 / β * β = -1 by field_simp, Real.rpow_neg_one]
  set m : ℝ := min (1 / 2) β with hmdef
  have hm0 : 0 < m := lt_min (by norm_num) hβ
  have hsqrt : Real.sqrt ε ≤ ε ^ m := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε1 (min_le_left _ _)
  have hεm : ε ^ β ≤ ε ^ m := Real.rpow_le_rpow_of_exponent_ge hε hε1 (min_le_right _ _)
  have hεm0 : 0 ≤ ε ^ m := by positivity
  set D : ℝ := max 1 δ⁻¹ with hDdef
  have hD1 : 1 ≤ D := le_max_left _ _
  have hN0 : 0 < N := by linarith
  have hND1 : 1 ≤ N * D := one_le_mul_of_one_le_of_one_le hN1 hD1
  have hν0 : 0 < N / δ := div_pos hN0 hδ
  have hνD : N / δ ≤ N * D := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hN0.le
  set ℓ : ℝ := |Real.log ε| + 1 with hℓdef
  have hℓ1 : 1 ≤ ℓ := by linarith [abs_nonneg (Real.log ε)]
  have hjd : 1 ≤ j * d := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  -- the box factor
  set A : ℝ := ((4 * (⌈ρ * N * L⌉ + 1) + 1 : ℤ) : ℝ) with hAdef
  have hceil0 : (0 : ℝ) ≤ ⌈ρ * N * L⌉ := by exact_mod_cast Int.ceil_nonneg (by positivity)
  have hceil : (⌈ρ * N * L⌉ : ℝ) ≤ ρ * N * L + 1 := (Int.ceil_lt_add_one _).le
  have hA0 : 0 ≤ A := by rw [hAdef]; push_cast; positivity
  have hAL : A / L ≤ (4 * ρ + 9) * N := by
    rw [div_le_iff₀ hL0, hAdef]
    push_cast
    have h9 : (9 : ℝ) ≤ 9 * N * L := by nlinarith
    nlinarith
  have hX1 : 1 ≤ (4 * ρ + 9) * N := by nlinarith
  have hj4d : j * d ≤ 4 * d := Nat.mul_le_mul_right d hj4
  have hApow : (A / L) ^ (j * d - 1) ≤ ((4 * ρ + 9) * N) ^ (4 * d) :=
    (pow_le_pow_left₀ (div_nonneg hA0 hL0.le) hAL _).trans
      (pow_le_pow_right₀ hX1 (by omega))
  -- the line factor
  have hsν : Real.sqrt (N / δ) ≤ N * D := by
    rw [show N * D = Real.sqrt ((N * D) ^ 2) by rw [Real.sqrt_sq (by linarith)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hB : (4 * L * Real.sqrt (N / δ * ε) + Real.sqrt (5 * d) * (N / δ) * L * Real.sqrt ε + 2) /
      L ≤ (6 + Real.sqrt (5 * d)) * (N * D) * ε ^ m := by
    rw [div_le_iff₀ hL0]
    have h1 : Real.sqrt (N / δ * ε) ≤ N * D * ε ^ m := by
      rw [Real.sqrt_mul hν0.le]
      exact mul_le_mul hsν hsqrt (Real.sqrt_nonneg _) (by linarith)
    have h2 : Real.sqrt (5 * d) * (N / δ) * Real.sqrt ε ≤ Real.sqrt (5 * d) * (N * D) * ε ^ m :=
      mul_le_mul (mul_le_mul_of_nonneg_left hνD (Real.sqrt_nonneg _)) hsqrt
        (Real.sqrt_nonneg _) (by positivity)
    have hmL : 1 ≤ ε ^ m * L := by
      have h' : ε ^ β * L = 1 := by rw [hεβ]; field_simp
      calc (1 : ℝ) = ε ^ β * L := h'.symm
        _ ≤ ε ^ m * L := mul_le_mul_of_nonneg_right hεm hL0.le
    have h3 : 2 ≤ 2 * (N * D) * ε ^ m * L := by
      have h' : 1 ≤ (N * D) * (ε ^ m * L) := one_le_mul_of_one_le_of_one_le hND1 hmL
      calc (2 : ℝ) = 2 * 1 := by ring
        _ ≤ 2 * ((N * D) * (ε ^ m * L)) := by gcongr
        _ = 2 * (N * D) * ε ^ m * L := by ring
    have e1 : 4 * L * Real.sqrt (N / δ * ε) ≤ 4 * L * (N * D * ε ^ m) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have e2 : Real.sqrt (5 * d) * (N / δ) * L * Real.sqrt ε ≤
        Real.sqrt (5 * d) * (N * D) * ε ^ m * L := by
      calc Real.sqrt (5 * d) * (N / δ) * L * Real.sqrt ε =
            (Real.sqrt (5 * d) * (N / δ) * Real.sqrt ε) * L := by ring
        _ ≤ (Real.sqrt (5 * d) * (N * D) * ε ^ m) * L := mul_le_mul_of_nonneg_right h2 hL0.le
    calc 4 * L * Real.sqrt (N / δ * ε) + Real.sqrt (5 * d) * (N / δ) * L * Real.sqrt ε + 2
        ≤ 4 * L * (N * D * ε ^ m) + Real.sqrt (5 * d) * (N * D) * ε ^ m * L +
            2 * (N * D) * ε ^ m * L := add_le_add (add_le_add e1 e2) h3
      _ = (6 + Real.sqrt (5 * d)) * (N * D) * ε ^ m * L := by ring
  -- the combination
  have hrw : (L ^ (j * d))⁻¹ * (BQ ^ P * (2 ^ (P + 1) * (A ^ (j * d - 1) *
      (4 * L * Real.sqrt (N / δ * ε) + Real.sqrt (5 * d) * (N / δ) * L * Real.sqrt ε + 2)) /
      (N / δ) ^ P)) = BQ ^ P * 2 ^ (P + 1) * (A / L) ^ (j * d - 1) *
        ((4 * L * Real.sqrt (N / δ * ε) + Real.sqrt (5 * d) * (N / δ) * L * Real.sqrt ε + 2) /
          L) * (δ / N) ^ P := by
    have hLjd : L ^ (j * d) = L ^ (j * d - 1) * L := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hLjd, div_pow A L, div_pow N δ, div_pow δ N]
    field_simp
  have hNpow : N ^ (4 * d + 1) ≤ ℓ ^ (12 * d + 3) := by
    calc N ^ (4 * d + 1) ≤ (ℓ ^ 3) ^ (4 * d + 1) := pow_le_pow_left₀ hN0.le hNl _
      _ = ℓ ^ (12 * d + 3) := by rw [← pow_mul]; ring_nf
  have hsplit : ε ^ m = ε ^ (m / 2) * ε ^ (m / 2) := by
    rw [← Real.rpow_add hε]
    ring_nf
  have hgain : ε ^ (m / 2) ≤ ε ^ ((j : ℝ) / 16 * min 1 (2 * β)) := by
    refine Real.rpow_le_rpow_of_exponent_ge hε hε1 ?_
    rw [min_one_two_mul, ← hmdef]
    have : (j : ℝ) ≤ 4 := by exact_mod_cast hj4
    nlinarith
  have hδN : 0 ≤ (δ / N) ^ P := by positivity
  set K₀ : ℝ := BQ ^ P * 2 ^ (P + 1) * (4 * ρ + 9) ^ (4 * d) * (6 + Real.sqrt (5 * d)) * D
    with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  have hsmall' : K₀ * ℓ ^ (12 * d + 3) * ε ^ (m / 2) ≤ 1 := hsmall
  have hεm2 : 0 ≤ ε ^ (m / 2) := by positivity
  rw [hrw]
  calc BQ ^ P * 2 ^ (P + 1) * (A / L) ^ (j * d - 1) *
        ((4 * L * Real.sqrt (N / δ * ε) + Real.sqrt (5 * d) * (N / δ) * L * Real.sqrt ε + 2) /
          L) * (δ / N) ^ P
      ≤ BQ ^ P * 2 ^ (P + 1) * ((4 * ρ + 9) * N) ^ (4 * d) *
          ((6 + Real.sqrt (5 * d)) * (N * D) * ε ^ m) * (δ / N) ^ P := by gcongr
    _ = K₀ * N ^ (4 * d + 1) * ε ^ m * (δ / N) ^ P := by
        rw [hK₀, mul_pow, pow_succ]
        ring
    _ ≤ K₀ * ℓ ^ (12 * d + 3) * ε ^ m * (δ / N) ^ P := by gcongr
    _ = (K₀ * ℓ ^ (12 * d + 3) * ε ^ (m / 2)) * ε ^ (m / 2) * (δ / N) ^ P := by
        rw [hsplit]
        ring
    _ ≤ 1 * ε ^ (m / 2) * (δ / N) ^ P := by gcongr
    _ ≤ 1 * ε ^ ((j : ℝ) / 16 * min 1 (2 * β)) * (δ / N) ^ P := by gcongr
    _ = (δ / N) ^ P * ε ^ ((j : ℝ) / 16 * min 1 (2 * β)) := by ring

/-- Neutrality of `e(a)` does not depend on the group variable of `e(a)`. -/
theorem isNeutralAt_assemble_update_iff (he : e ∈ C.compatibleOrders) {L ε : ℝ}
    (a : Fin (Fintype.card C.Node)) (x : Fin (Fintype.card C.Node) → Fin 5 → Fin d → ℤ)
    (k : Fin d → ℤ) (z : Fin 5 → Fin d → ℤ) :
    C.IsNeutralAt e L ε (C.assemble e (Function.update x a z) k) (e a) ↔
      C.IsNeutralAt e L ε (C.assemble e x k) (e a) := by
  have hx : C.assemble e x k = C.assemble e (Function.update x a 0) k + C.grpVec (e a) (x a) := by
    rw [← assemble_update, Function.update_eq_self]
  rw [assemble_update, hx, isNeutralAt_add_grpVec he, isNeutralAt_add_grpVec he]

/-- **The second local resolvent bound for one couple**, eq. (3.19), under
the smallness condition `hsmall` on `ε = L^{-1/β}` (with constant `1`). -/
theorem local_resolvent_good (he : e ∈ C.compatibleOrders) (hd : 0 < d) {L β δ ρ ξ : ℝ}
    (hL : 1 ≤ L) (hβ : 0 < β) (hδ : 0 < δ) (hρ : 0 < ρ) {Q : Fin 2 → Multiplier d} {BQ : ℝ}
    (hBQ : ∀ η, ‖Q η‖ ≤ BQ) (hn : 1 ≤ Fintype.card C.Node)
    (hnl : (Fintype.card C.Node : ℝ) ≤ |Real.log (L ^ (-1 / β))| ^ 3)
    (hsmall : BQ ^ (6 * d + 2) * 2 ^ (6 * d + 2 + 1) * (4 * ρ + 9) ^ (4 * d) *
        (6 + Real.sqrt (5 * d)) * max 1 δ⁻¹ * (|Real.log (L ^ (-1 / β))| + 1) ^ (12 * d + 3) *
        (L ^ (-1 / β)) ^ (min (1 / 2) β / 2) ≤ 1)
    (a : Fin (Fintype.card C.Node)) (x : Fin (Fintype.card C.Node) → Fin 5 → Fin d → ℤ)
    (k : Fin d → ℤ)
    (hgood : C.IsGoodAt e L (L ^ (-1 / β))
      (C.vtxWave (C.coordMapInv e fun g ↦ C.assemble e x k g.1)) (e a))
    (zc : Fin 5 → Fin d → ℝ) (S : Finset (Fin 5 → Fin d → ℤ))
    (hS : ∀ z ∈ S, ∀ i, (C.child (e a) i ∉ C.freeSet (C.edgeEnum e) → z i = 0) ∧
      (C.child (e a) i ∈ C.freeSet (C.edgeEnum e) →
        sqNorm (freq L (z i) - zc i) ≤ (ρ * Fintype.card C.Node) ^ 2)) :
    (L ^ (C.nodeDeg e (e a) * d))⁻¹ * ∑ z ∈ S,
        C.resolventFactor e L (L ^ (-1 / β)) δ ξ Q
          (C.coordMapInv e fun g ↦ C.assemble e (Function.update x a z) k g.1) (e a) ^
            (6 * d + 2) ≤
      (δ / Fintype.card C.Node) ^ (6 * d + 2) *
        (L ^ (-1 / β)) ^ ((C.nodeDeg e (e a) : ℝ) / 16 * min 1 (2 * β)) := by
  classical
  have hL0 : 0 < L := by linarith
  set ε : ℝ := L ^ (-1 / β) with hεdef
  have hε : 0 < ε := Real.rpow_pos_of_pos hL0 _
  set N : ℝ := (Fintype.card C.Node : ℝ) with hNdef
  have hN1 : (1 : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast hn
  have hν : 0 < N / δ := div_pos (by linarith) hδ
  have hBQ0 : 0 ≤ BQ := (norm_nonneg _).trans (hBQ 0)
  have hNl : N ≤ (|Real.log ε| + 1) ^ 3 :=
    (add_one_le_of_le_log_cube hnl).trans' (by linarith)
  -- the node is good at every group variable
  have hgood' : ¬C.IsNeutralAt e L ε (C.assemble e x k) (e a) := by
    intro h
    exact (isNeutralAt_congr_wave he (fun v ↦ coordWave_vtxWave_coordMapInv _ v) (e a)).mpr h hgood
  have hj1 : 1 ≤ C.nodeDeg e (e a) := hgood.1
  have hj4 : C.nodeDeg e (e a) ≤ 4 := by
    rw [← groupDeg_eq_nodeDeg]
    exact groupDeg_le_four he a
  -- the centre and the box
  set c : Fin 5 → Fin d → ℤ := fun i ↦
    if C.child (e a) i ∈ C.freeSet (C.edgeEnum e) then fun j ↦ ⌊L * zc i j⌋ else 0 with hcdef
  set M : ℤ := ⌈ρ * N * L⌉ + 1 with hMdef
  have hM0 : 0 ≤ M := by
    have : 0 ≤ ⌈ρ * N * L⌉ := Int.ceil_nonneg (by positivity)
    omega
  set X₀ : C.Vtx → Fin d → ℤ := C.assemble e (Function.update x a c) k with hX₀
  have hX : ∀ y, C.assemble e (Function.update x a (c + y)) k = X₀ + C.grpVec (e a) y := by
    intro y
    rw [hX₀, assemble_update x a (c + y), assemble_update x a c, grpVec_add, add_assoc]
  have hnn : ∀ y, ¬C.IsNeutralAt e L ε (X₀ + C.grpVec (e a) y) (e a) := by
    intro y hy
    rw [← hX, isNeutralAt_assemble_update_iff he] at hy
    exact hgood' hy
  -- the shifted sum
  have hinj : Set.InjOn (fun z ↦ z - c) (S : Set (Fin 5 → Fin d → ℤ)) :=
    fun z _ z' _ h ↦ sub_left_injective h
  have himg : S.image (fun z ↦ z - c) ⊆ C.groupSet e M a := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    rw [groupSet, Fintype.mem_piFinset]
    intro i
    obtain ⟨h0, hb⟩ := hS z hz i
    by_cases hi : C.child (e a) i ∈ C.freeSet (C.edgeEnum e)
    · simp only [hi, ↓reduceIte]
      rw [box, Fintype.mem_piFinset]
      intro j
      have hcoord : ((z i j : ℝ) / L - zc i j) ^ 2 ≤ (ρ * N) ^ 2 :=
        (sq_le_sqNorm (freq L (z i) - zc i) j).trans (hb hi)
      have habs : |(z i j : ℝ) / L - zc i j| ≤ ρ * N :=
        abs_le_of_sq_le_sq hcoord (by positivity)
      have habs' : |(z i j : ℝ) - L * zc i j| ≤ ρ * N * L := by
        have e1 : (z i j : ℝ) - L * zc i j = L * ((z i j : ℝ) / L - zc i j) := by field_simp
        rw [e1, abs_mul, abs_of_pos hL0]
        nlinarith [abs_nonneg ((z i j : ℝ) / L - zc i j)]
      have hfl1 : (⌊L * zc i j⌋ : ℝ) ≤ L * zc i j := Int.floor_le _
      have hfl2 : L * zc i j < ⌊L * zc i j⌋ + 1 := Int.lt_floor_add_one _
      have hce : ρ * N * L ≤ ⌈ρ * N * L⌉ := Int.le_ceil _
      have hval : (z - c) i j = z i j - ⌊L * zc i j⌋ := by
        simp only [Pi.sub_apply, hcdef, hi, ↓reduceIte]
      rw [hval, mem_Icc]
      rw [abs_le] at habs'
      constructor
      · have : ((-M : ℤ) : ℝ) ≤ ((z i j - ⌊L * zc i j⌋ : ℤ) : ℝ) := by
          push_cast
          rw [hMdef]
          push_cast
          linarith [habs'.1]
        exact_mod_cast this
      · have : ((z i j - ⌊L * zc i j⌋ : ℤ) : ℝ) ≤ ((M : ℤ) : ℝ) := by
          push_cast
          rw [hMdef]
          push_cast
          linarith [habs'.2]
        exact_mod_cast this
    · simp only [hi, ↓reduceIte]
      rw [mem_singleton]
      funext j
      simp only [Pi.sub_apply, hcdef, hi, ↓reduceIte, h0 hi, Pi.zero_apply, sub_zero]
  simp only [resolventFactor_coordMapInv]
  have hsum : ∑ z ∈ S, C.nodeFactor e L ε (N / δ) ξ Q
        (C.assemble e (Function.update x a z) k) (e a) ^ (6 * d + 2) =
      ∑ y ∈ S.image (fun z ↦ z - c), C.nodeFactor e L ε (N / δ) ξ Q
        (C.assemble e (Function.update x a (c + y)) k) (e a) ^ (6 * d + 2) := by
    rw [sum_image hinj]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [add_sub_cancel]
  have hle : ∑ y ∈ S.image (fun z ↦ z - c), C.nodeFactor e L ε (N / δ) ξ Q
        (C.assemble e (Function.update x a (c + y)) k) (e a) ^ (6 * d + 2) ≤
      ∑ y ∈ C.groupSet e M a, (if C.IsNeutralAt e L ε (X₀ + C.grpVec (e a) y) (e a) then 0 else
        C.nodeFactor e L ε (N / δ) ξ Q (X₀ + C.grpVec (e a) y) (e a) ^ (6 * d + 2)) := by
    refine (sum_le_sum fun y _ ↦ le_of_eq ?_).trans (sum_le_sum_of_subset_of_nonneg himg ?_)
    · simp only [hnn y, ↓reduceIte, hX]
    · intro y _ _
      split_ifs
      · exact le_rfl
      · exact pow_nonneg (nodeFactor_nonneg _ _ _ _ _ _ _) _
  have hbound := good_node_boundE_at (ξ := ξ) he hd hL hε hν (by omega : 2 ≤ 6 * d + 2) hBQ
    hM0 a X₀
  have harith := local_good_arith (P := 6 * d + 2) hd hj1 hj4 hL hβ hδ hρ hBQ0 hN1 hNl hsmall
  have hLj : 0 ≤ (L ^ (C.nodeDeg e (e a) * d))⁻¹ := by positivity
  rw [hsum]
  calc (L ^ (C.nodeDeg e (e a) * d))⁻¹ * ∑ y ∈ S.image (fun z ↦ z - c),
        C.nodeFactor e L ε (N / δ) ξ Q
          (C.assemble e (Function.update x a (c + y)) k) (e a) ^ (6 * d + 2)
      ≤ (L ^ (C.nodeDeg e (e a) * d))⁻¹ * (BQ ^ (6 * d + 2) * (2 ^ (6 * d + 2 + 1) *
          (((4 * M + 1 : ℤ) : ℝ) ^ (C.groupDeg e a * d - 1) *
          (4 * L * Real.sqrt (N / δ * ε) + Real.sqrt (5 * d) * (N / δ) * L * Real.sqrt ε + 2)) /
            (N / δ) ^ (6 * d + 2))) :=
        mul_le_mul_of_nonneg_left (hle.trans hbound) hLj
    _ ≤ (δ / N) ^ (6 * d + 2) * ε ^ ((C.nodeDeg e (e a) : ℝ) / 16 * min 1 (2 * β)) := by
        rw [groupDeg_eq_nodeDeg, hMdef]
        exact harith

end LocalResolvent

/-- **Lemma 3.12 (local resolvent bounds).**

Let `C` be a couple (`C.T ∈ 𝒯_{n₁}^{ι₁,η₁}`, `C.T' ∈ 𝒯_{n₂}^{ι₂,η₂}`) with `n` nodes, `<'` a
compatible order (enumeration `e`), `I` the coordinate map of `<_f` (`C.coordMapInv e` is `I⁻¹`;
the group variable `x_𝔫` of the node `𝔫 = e(a)` is `z : Fin 5 → ℤ^d`, with entries at the free
children `B_𝔫` and `0` at the other children; frequencies `freq L z = z/L` in the library's
convention), and
`A_𝔫(κ,ξ) = |Q_𝔫(κ)| / |nδ⁻¹ - i(ξ + ε⁻¹ω_𝔫(<'))|` (`Couple.resolventFactor`), `ε = L^{-1/β}`,
`P = 6d + 2`. There is `Λ`, depending only on `d`, `β` and the bounds `‖Q^η‖_∞ ≤ B_Q`,
`Lip(Q^η) ≤ K`, `‖Q_ι^η‖_{L¹} ≤ I`, such that:

1. for every box size `L ≥ 1` of the paper, i.e. `1 ≤ 2πL` at the library's box `L`, and every
   `δ > 0`, uniformly in the fixed coordinates `x_μ` (`μ ≠ 𝔫`), `k` and `ξ`, with `κ = I⁻¹(𝐱, k)`,
   `L^{-j_𝔫 d} ∑_{x_𝔫 ∈ ℤ_L^{j_𝔫 d}} A_𝔫(κ,ξ)^P ≤ Λ(δ/n)^P` (the sum of nonnegative terms over the
   lattice, stated as the bound for every finite set of group variables);
2. eq. (3.19): if `1 ≤ n ≤ |ln ε|³` and `𝔫` is good (`Couple.IsGoodAt`, the classification of
   Definition 3.9: `H_𝔫 ≠ 0` or `|ℓ_𝔫| ≥ ε^{1/2}`), then for fixed `δ > 0` and sufficiently large
   `L`, uniformly in the centres `(z_v)_{v ∈ B_𝔫}` and in `ξ`, with
   `𝓑 = ∏_{v ∈ B_𝔫} (B_{ρn}(z_v) ∩ ℤ_L^d)`,
   `L^{-j_𝔫 d} ∑_{x_𝔫 ∈ 𝓑} A_𝔫(κ,ξ)^P ≤ Λ(δ/n)^P ε^{(j_𝔫/16) min{1,2β}}`.

The radius constant of the balls `B_{Λn}(z_v)` is read as a fixed constant (`≥ 3R` in the proof
of Lemma 3.13), not the `Λ` of the bound. It is written `ρ` and quantified universally after `Λ`,
so the bound also holds with `ρ = Λ`; the threshold `L₀` depends on `ρ` and `δ`. The balls are
closed. -/
theorem local_resolvent_bounds {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β) (BQ I : ℝ)
    (K : ℝ≥0) :
    ∃ Λ > (0 : ℝ),
      (∀ L : ℝ, 1 ≤ 2 * Real.pi * L → ∀ δ : ℝ, 0 < δ →
        ∀ Q : Fin 2 → Multiplier d, (∀ η, ‖Q η‖ ≤ BQ) → (∀ η, LipschitzWith K fun p ↦ Q η p) →
          (∀ η, Integrable fun p ↦ Q η p) → (∀ η ι, ∫ p, ‖signedMultiplier (Q η) ι p‖ ≤ I) →
        ∀ (C : Couple) {n₁ n₂ : ℕ} {ι₁ ι₂ : ℤˣ} {η₁ η₂ : Fin 2}, C.T ∈ trees n₁ ι₁ η₁ →
          C.T' ∈ trees n₂ ι₂ η₂ → ∀ e ∈ C.compatibleOrders,
        ∀ (a : Fin (Fintype.card C.Node)) (x : Fin (Fintype.card C.Node) → Fin 5 → Fin d → ℤ)
          (k : Fin d → ℤ) (ξ : ℝ) (S : Finset (Fin 5 → Fin d → ℤ)),
          (∀ z ∈ S, ∀ i, C.child (e a) i ∉ C.freeSet (C.edgeEnum e) → z i = 0) →
          (L ^ (C.nodeDeg e (e a) * d))⁻¹ * ∑ z ∈ S,
              C.resolventFactor e L (L ^ (-1 / β)) δ ξ Q
                (C.coordMapInv e fun g ↦ C.assemble e (Function.update x a z) k g.1) (e a) ^
                  (6 * d + 2) ≤
            Λ * (δ / Fintype.card C.Node) ^ (6 * d + 2)) ∧
      (∀ ρ : ℝ, 0 < ρ → ∀ δ : ℝ, 0 < δ → ∃ L₀ > (0 : ℝ), ∀ L : ℝ, L₀ ≤ L →
        ∀ Q : Fin 2 → Multiplier d, (∀ η, ‖Q η‖ ≤ BQ) → (∀ η, LipschitzWith K fun p ↦ Q η p) →
          (∀ η, Integrable fun p ↦ Q η p) → (∀ η ι, ∫ p, ‖signedMultiplier (Q η) ι p‖ ≤ I) →
        ∀ (C : Couple) {n₁ n₂ : ℕ} {ι₁ ι₂ : ℤˣ} {η₁ η₂ : Fin 2}, C.T ∈ trees n₁ ι₁ η₁ →
          C.T' ∈ trees n₂ ι₂ η₂ → 1 ≤ Fintype.card C.Node →
          (Fintype.card C.Node : ℝ) ≤ |Real.log (L ^ (-1 / β))| ^ 3 →
          ∀ e ∈ C.compatibleOrders,
        ∀ (a : Fin (Fintype.card C.Node)) (x : Fin (Fintype.card C.Node) → Fin 5 → Fin d → ℤ)
          (k : Fin d → ℤ),
          C.IsGoodAt e L (L ^ (-1 / β))
            (C.vtxWave (C.coordMapInv e fun g ↦ C.assemble e x k g.1)) (e a) →
        ∀ (ξ : ℝ) (zc : Fin 5 → Fin d → ℝ) (S : Finset (Fin 5 → Fin d → ℤ)),
          (∀ z ∈ S, ∀ i, (C.child (e a) i ∉ C.freeSet (C.edgeEnum e) → z i = 0) ∧
            (C.child (e a) i ∈ C.freeSet (C.edgeEnum e) →
              sqNorm (freq L (z i) - zc i) ≤ (ρ * Fintype.card C.Node) ^ 2)) →
          (L ^ (C.nodeDeg e (e a) * d))⁻¹ * ∑ z ∈ S,
              C.resolventFactor e L (L ^ (-1 / β)) δ ξ Q
                (C.coordMapInv e fun g ↦ C.assemble e (Function.update x a z) k g.1) (e a) ^
                  (6 * d + 2) ≤
            Λ * (δ / Fintype.card C.Node) ^ (6 * d + 2) *
              (L ^ (-1 / β)) ^ ((C.nodeDeg e (e a) : ℝ) / 16 * min 1 (2 * β))) := by
  refine ⟨max (traceConstAt (1 / (2 * Real.pi)) d (6 * d + 2) BQ K I) 1,
    lt_of_lt_of_le one_pos (le_max_right _ _), ?_, ?_⟩
  · intro L hL δ hδ Q hBQ hK hQint hI C n₁ n₂ ι₁ ι₂ η₁ η₂ _ _ e _ a x k ξ S hS
    have hL₀ : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
    have hLL : 1 / (2 * Real.pi) ≤ L := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    refine (local_resolvent_first hL₀ hLL hδ (by omega) hBQ hK hQint hI a x k S hS).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · intro ρ hρ δ hδ
    obtain ⟨ε₀, hε₀, -, hsmall⟩ := exists_poly_log_mul_rpow_le
      (max BQ 0 ^ (6 * d + 2) * 2 ^ (6 * d + 2 + 1) * (4 * ρ + 9) ^ (4 * d) *
        (6 + Real.sqrt (5 * d)) * max 1 δ⁻¹) (12 * d + 3) (c := min (1 / 2) β / 2)
      (by have := lt_min (show (0 : ℝ) < 1 / 2 by norm_num) hβ; positivity)
    refine ⟨max 1 (ε₀ ^ (-β)), by positivity, fun L hL Q hBQ _ _ _ C n₁ n₂ ι₁ ι₂ η₁ η₂ _ _ hn hnl
      e he a x k hgood ξ zc S hS ↦ ?_⟩
    have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
    have hL0 : 0 < L := by linarith
    have hε : 0 < L ^ (-1 / β) := Real.rpow_pos_of_pos hL0 _
    have hεε₀ : L ^ (-1 / β) ≤ ε₀ := by
      have hneg : -1 / β ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hβ.le
      have h1 : ε₀ ^ (-β) ≤ L := (le_max_right _ _).trans hL
      calc L ^ (-1 / β) ≤ (ε₀ ^ (-β)) ^ (-1 / β) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h1 hneg
        _ = ε₀ := by
            rw [← Real.rpow_mul hε₀.le, show -β * (-1 / β) = 1 by field_simp, Real.rpow_one]
    have hBQ0 : 0 ≤ BQ := (norm_nonneg _).trans (hBQ 0)
    have hs := hsmall _ hε hεε₀
    rw [max_eq_left hBQ0] at hs
    refine (local_resolvent_good he hd hL1 hβ hδ hρ hBQ hn hnl hs a x k hgood zc S hS).trans ?_
    have h0 : 0 ≤ (δ / Fintype.card C.Node) ^ (6 * d + 2) *
        (L ^ (-1 / β)) ^ ((C.nodeDeg e (e a) : ℝ) / 16 * min 1 (2 * β)) := by positivity
    calc (δ / Fintype.card C.Node) ^ (6 * d + 2) *
          (L ^ (-1 / β)) ^ ((C.nodeDeg e (e a) : ℝ) / 16 * min 1 (2 * β))
        = 1 * ((δ / Fintype.card C.Node) ^ (6 * d + 2) *
            (L ^ (-1 / β)) ^ ((C.nodeDeg e (e a) : ℝ) / 16 * min 1 (2 * β))) := (one_mul _).symm
      _ ≤ max (traceConstAt (1 / (2 * Real.pi)) d (6 * d + 2) BQ K I) 1 *
            ((δ / Fintype.card C.Node) ^ (6 * d + 2) *
              (L ^ (-1 / β)) ^ ((C.nodeDeg e (e a) : ℝ) / 16 * min 1 (2 * β))) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) h0
      _ = _ := by ring

/-! ### Lemma 3.13 (global resolvent bound) -/

section CutRank

variable {C : Couple} {d : ℕ} {e : Fin (Fintype.card C.Node) ≃ C.Node}

/-- For `0 < δ' ≤ δ`, `A_𝔫` with `δ` is at most `δ/δ'` times `A_𝔫` with `δ'`: the real part
`n/δ` of the resolvent denominator is `δ'/δ` times `n/δ'`. -/
theorem resolventFactor_le_of_le {L ε δ δ' ξ : ℝ} (hδ' : 0 < δ') (hδδ' : δ' ≤ δ)
    (Q : Fin 2 → Multiplier d) (κ : C.Decoration d) (w : C.Node) :
    C.resolventFactor e L ε δ ξ Q κ w ≤ δ / δ' * C.resolventFactor e L ε δ' ξ Q κ w := by
  have hδ : 0 < δ := hδ'.trans_le hδδ'
  set y : ℝ := ξ + ε⁻¹ * C.tailPhase L κ e w
  set n : ℝ := (Fintype.card C.Node : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hsq : ∀ a : ℝ, ‖(a : ℂ) - Complex.I * (y : ℂ)‖ = Real.sqrt (a ^ 2 + y ^ 2) := by
    intro a
    rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
    congr 1
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, Complex.sub_im, Complex.mul_im]
    ring
  unfold resolventFactor
  rw [hsq, hsq]
  set D : ℝ := Real.sqrt ((n * δ⁻¹) ^ 2 + y ^ 2)
  set D' : ℝ := Real.sqrt ((n * δ'⁻¹) ^ 2 + y ^ 2)
  have hcomp : δ' / δ * D' ≤ D := by
    rw [Real.le_sqrt (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    have hr : (δ' / δ) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (by positivity)]
      exact pow_le_pow_left₀ hδ'.le hδδ' 2
    have e1 : (δ' / δ) ^ 2 * ((n * δ'⁻¹) ^ 2 + y ^ 2) =
        (n * δ⁻¹) ^ 2 + (δ' / δ) ^ 2 * y ^ 2 := by
      field_simp
    rw [e1]
    nlinarith [sq_nonneg y]
  by_cases hD' : D' = 0
  · have hy : y = 0 ∧ n * δ'⁻¹ = 0 := by
      have h0 : (n * δ'⁻¹) ^ 2 + y ^ 2 = 0 := by
        have := Real.sqrt_eq_zero (by positivity) |>.mp hD'
        exact this
      constructor <;> nlinarith [sq_nonneg y, sq_nonneg (n * δ'⁻¹)]
    have hn0 : n = 0 := by
      rcases mul_eq_zero.mp hy.2 with h | h
      · exact h
      · exact absurd h (inv_ne_zero hδ'.ne')
    have hD : D = 0 := by simp [D, hn0, hy.1]
    rw [hD, div_zero]
    exact mul_nonneg (div_nonneg hδ.le hδ'.le) (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
  · have hD'0 : 0 < D' := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hD')
    have hpos : 0 < δ' / δ * D' := by positivity
    calc ‖C.nodeWeight L Q κ w‖ / D ≤ ‖C.nodeWeight L Q κ w‖ / (δ' / δ * D') :=
          div_le_div_of_nonneg_left (norm_nonneg _) hpos hcomp
      _ = δ / δ' * (‖C.nodeWeight L Q κ w‖ / D') := by
          field_simp

/-- **Lemma 3.13 (global resolvent bound)**, eq. (3.24).

Let `C` be a couple with `n` nodes and `1 ≤ n ≤ |ln ε|³`, `ε = L^{-1/β}`, `<'` a compatible order
(enumeration `e`), `b` a good/neutral classification (`b 𝔫 = true` for neutral), `P = 6d + 2`,
`θ = min{1,2β}/(32P)`. Then, for every `δ > 0` and sufficiently large `L`, uniformly in
`k ∈ ℤ_L^d` and `ξ ∈ ℝ`,
`L^{-2nd} ∑_{κ ∈ 𝒟^b_{k,R}(C)} ∏_𝔫 A_𝔫(κ,ξ) ≤ Λ^{n+1} (δ/n)^n ε^{θ(g+r)}`, with `g` the good
degree and `r` the rank of the real linear momentum maps `∑_{𝔩 ∈ S} K_C(𝔩)`, `S ∈ 𝒮_b(C)`
(`Couple.realCutRank`). `Λ` depends only on `d`, `β`, `R` and the bounds `‖Q^η‖_∞ ≤ B_Q`,
`Lip(Q^η) ≤ K`, `‖Q_ι^η‖_{L¹} ≤ I`.

The paper asks for sufficiently small `δ > 0` and sufficiently large `L`; here the bound holds for
every `δ > 0` (`∀ δ > 0, ∃ L₀`), which is stronger. The threshold `L₀(δ)` comes from the good-node
bound (3.19) of Lemma 3.12. -/
theorem weighted_cut_rank_estimate {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β) {R : ℝ}
    (hR : 0 < R) (BQ I : ℝ) (K : ℝ≥0) :
    ∃ Λ > (0 : ℝ), ∀ δ : ℝ, 0 < δ → ∃ L₀ > (0 : ℝ), ∀ L : ℝ, L₀ ≤ L →
      ∀ Q : Fin 2 → Multiplier d, (∀ η, ‖Q η‖ ≤ BQ) → (∀ η, LipschitzWith K fun p ↦ Q η p) →
        (∀ η, Integrable fun p ↦ Q η p) → (∀ η ι, ∫ p, ‖signedMultiplier (Q η) ι p‖ ≤ I) →
      ∀ (C : Couple) {n₁ n₂ : ℕ} {ι₁ ι₂ : ℤˣ} {η₁ η₂ : Fin 2}, C.T ∈ trees n₁ ι₁ η₁ →
        C.T' ∈ trees n₂ ι₂ η₂ → 1 ≤ Fintype.card C.Node →
        (Fintype.card C.Node : ℝ) ≤ |Real.log (L ^ (-1 / β))| ^ 3 →
      ∀ e ∈ C.compatibleOrders, ∀ (b : C.Node → Bool) (k : Fin d → ℤ) (ξ : ℝ),
        (L ^ (2 * Fintype.card C.Node * d))⁻¹ *
            ∑ κ ∈ C.pieceE e L (L ^ (-1 / β)) R k b,
              ∏ w, C.resolventFactor e L (L ^ (-1 / β)) δ ξ Q κ.1 w ≤
          Λ ^ (Fintype.card C.Node + 1) * (δ / Fintype.card C.Node) ^ Fintype.card C.Node *
            (L ^ (-1 / β)) ^ (min 1 (2 * β) / (32 * ((6 * d + 2 : ℕ) : ℝ)) *
              ((C.goodDeg e b + C.realCutRank d e b : ℕ) : ℝ)) := by
  obtain ⟨-, -, Λ, hΛ, H⟩ := WaveTurbulence.weighted_cut_rank_estimate_real hd hβ hR BQ I K
  refine ⟨Λ, hΛ, fun δ hδ ↦ ?_⟩
  set δ' : ℝ := min δ 1 with hδ'def
  have hδ' : 0 < δ' := lt_min hδ one_pos
  have hδδ' : δ' ≤ δ := min_le_left _ _
  obtain ⟨L₀, -, H⟩ := H δ' hδ' (min_le_right _ _)
  refine ⟨max L₀ 1, lt_of_lt_of_le one_pos (le_max_right _ _),
    fun L hL Q hBQ hK hQint hI C n₁ n₂ ι₁ ι₂ η₁ η₂ hT hT' hn hnl e he b k ξ ↦ ?_⟩
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have hL0 : 0 < L := by linarith
  have h := H L ((le_max_left _ _).trans hL) Q hBQ hK hQint hI C hT hT' hn hnl e he b k ξ
  set ε : ℝ := L ^ (-1 / β) with hεdef
  have hε : 0 < ε := Real.rpow_pos_of_pos hL0 _
  have hε1 : ε ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hL1 (div_nonpos_of_nonpos_of_nonneg (by norm_num) hβ.le)
  have hn0 : (0 : ℝ) < Fintype.card C.Node := by exact_mod_cast hn
  have hprod : ∀ κ : C.Decorations d k, ∏ w, C.resolventFactor e L ε δ ξ Q κ.1 w ≤
      (δ / δ') ^ Fintype.card C.Node * ∏ w, C.resolventFactor e L ε δ' ξ Q κ.1 w := by
    intro κ
    calc ∏ w, C.resolventFactor e L ε δ ξ Q κ.1 w
        ≤ ∏ w, (δ / δ' * C.resolventFactor e L ε δ' ξ Q κ.1 w) :=
          prod_le_prod₀ (fun w _ ↦ div_nonneg (norm_nonneg _) (norm_nonneg _))
            (fun w _ ↦ resolventFactor_le_of_le hδ' hδδ' Q κ.1 w)
      _ = (δ / δ') ^ Fintype.card C.Node * ∏ w, C.resolventFactor e L ε δ' ξ Q κ.1 w := by
          rw [prod_mul_distrib, prod_const, card_univ]
  set h₀ : ℝ := ((C.goodDeg e b + C.realCutRank d e b : ℕ) : ℝ) with hh₀
  have hexp : min 1 (2 * β) / (32 * ((6 * d + 2 : ℕ) : ℝ)) * h₀ ≤
      min 1 (2 * β) * (32 * ((5 * d + 2 : ℕ) : ℝ))⁻¹ * h₀ := by
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [← div_eq_mul_inv]
    refine div_le_div_of_nonneg_left (le_min zero_le_one (by linarith)) (by positivity) ?_
    have : ((5 * d + 2 : ℕ) : ℝ) ≤ ((6 * d + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    linarith
  have hgain := Real.rpow_le_rpow_of_exponent_ge hε hε1 hexp
  set S₁ : ℝ := ∑ κ ∈ C.pieceE e L ε R k b, ∏ w, C.resolventFactor e L ε δ' ξ Q κ.1 w
    with hS₁
  set X₁ : ℝ := ε ^ (min 1 (2 * β) * (32 * ((5 * d + 2 : ℕ) : ℝ))⁻¹ * h₀) with hX₁
  set X₂ : ℝ := ε ^ (min 1 (2 * β) / (32 * ((6 * d + 2 : ℕ) : ℝ)) * h₀) with hX₂
  have hLn : 0 ≤ (L ^ (2 * Fintype.card C.Node * d))⁻¹ := by positivity
  have hcancel : (δ / δ') ^ Fintype.card C.Node * (δ' / Fintype.card C.Node) ^ Fintype.card C.Node
      = (δ / Fintype.card C.Node) ^ Fintype.card C.Node := by
    rw [← mul_pow]
    congr 1
    field_simp
  calc (L ^ (2 * Fintype.card C.Node * d))⁻¹ *
        ∑ κ ∈ C.pieceE e L ε R k b, ∏ w, C.resolventFactor e L ε δ ξ Q κ.1 w
      ≤ (L ^ (2 * Fintype.card C.Node * d))⁻¹ * ∑ κ ∈ C.pieceE e L ε R k b,
          (δ / δ') ^ Fintype.card C.Node * ∏ w, C.resolventFactor e L ε δ' ξ Q κ.1 w :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun κ _ ↦ hprod κ) hLn
    _ = (δ / δ') ^ Fintype.card C.Node * ((L ^ (2 * Fintype.card C.Node * d))⁻¹ * S₁) := by
        rw [← mul_sum, hS₁]
        ring
    _ ≤ (δ / δ') ^ Fintype.card C.Node * (Λ ^ (Fintype.card C.Node + 1) *
          (δ' / Fintype.card C.Node) ^ Fintype.card C.Node * X₁) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = Λ ^ (Fintype.card C.Node + 1) * ((δ / δ') ^ Fintype.card C.Node *
          (δ' / Fintype.card C.Node) ^ Fintype.card C.Node) * X₁ := by ring
    _ = Λ ^ (Fintype.card C.Node + 1) * (δ / Fintype.card C.Node) ^ Fintype.card C.Node * X₁ := by
        rw [hcancel]
    _ ≤ Λ ^ (Fintype.card C.Node + 1) * (δ / Fintype.card C.Node) ^ Fintype.card C.Node * X₂ :=
        mul_le_mul_of_nonneg_left hgain (by positivity)

end CutRank

/-! ### Lemma 3.14 (counting of pairings) -/

section PairingCount

variable {C : Couple}

/-- The rank of `{G_S : S ∈ 𝒮}` for the selected sets `S_t = Off(𝔫ᵢ) ⊔ Off(𝔫_{p(i)})` of a pair
pattern, computed for the couple `(T, T', σ)` with the real linear momentum maps, is the pattern
rank (`d ≥ 1`). -/
theorem finrank_span_selSet_eq_patRank {d : ℕ} (hd : 0 < d) (sel : Finset (C.Node × Fin 5))
    (par : C.Node → Fin 5 → Fin 5) (σ : C.CouplingMaps) :
    Module.finrank ℝ (Submodule.span ℝ
      ((fun S ↦ ∑ l ∈ S, (C.withσ σ).leafMomentum d l) ''
        ((sel.image (C.selSet par) : Finset _) : Set (Finset (CoupleLeaf C.T C.T'))))) =
      patRank C sel par σ := by
  classical
  have hrow : ∀ t : C.Node × Fin 5, ∑ l ∈ C.selSet par t, (C.withσ σ).leafMomentum d l =
      (C.withσ σ).realizeR d fun m ↦ ((patRow par σ t m : ℤ) : ℝ) := by
    intro t
    refine ((C.withσ σ).sum_leafMomentum_eq (d := d) (C.selSet par t)).trans ?_
    congr 1
    funext m
    exact congrArg (fun z : ℤ ↦ (z : ℝ)) ((C.withσ σ).sum_leafCoeff_finset (C.selSet par t) m)
  have himg : ((fun S ↦ ∑ l ∈ S, (C.withσ σ).leafMomentum d l) ''
      ((sel.image (C.selSet par) : Finset _) : Set (Finset (CoupleLeaf C.T C.T')))) =
      (C.withσ σ).realizeR d '' Set.range fun t : sel ↦ fun m ↦ ((patRow par σ t.1 m : ℤ) : ℝ) := by
    ext v
    simp only [coe_image, Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨S, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨_, ⟨⟨t, ht⟩, rfl⟩, (hrow t).symm⟩
    · rintro ⟨_, ⟨⟨t, ht⟩, rfl⟩, rfl⟩
      exact ⟨C.selSet par t, ⟨t, ht, rfl⟩, hrow t⟩
  rw [himg, Submodule.span_image,
    LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _
      ((C.withσ σ).realizeR_injective hd) _).symm]
  exact finrank_span_intCast_real_eq_rat (fun t : sel ↦ patRow par σ t.1)

/-- A collection of pairwise disjoint two-element sets of siblings is a valid pair pattern with the
same selected sets. -/
theorem exists_validPat (𝒯 : Finset (Finset C.Vtx))
    (h𝒯 : ∀ p ∈ 𝒯, ∃ (w : C.Node) (i j : Fin 5), i ≠ j ∧ p = {C.child w i, C.child w j})
    (hdisj : ∀ p ∈ 𝒯, ∀ q ∈ 𝒯, p ≠ q → Disjoint p q) :
    ∃ (sel : Finset (C.Node × Fin 5)) (par : C.Node → Fin 5 → Fin 5), C.ValidPat sel par ∧
      sel.card = 𝒯.card ∧
      𝒯.image (fun p ↦ p.biUnion C.leavesBelow) = sel.image (C.selSet par) := by
  classical
  have hc : ∀ p : 𝒯, ∃ t : C.Node × Fin 5 × Fin 5, t.2.1 ≠ t.2.2 ∧
      p.1 = {C.child t.1 t.2.1, C.child t.1 t.2.2} := fun p ↦ by
    obtain ⟨w, i, j, hij, h⟩ := h𝒯 p.1 p.2
    exact ⟨(w, i, j), hij, h⟩
  choose f hf using hc
  set g : 𝒯 → C.Node × Fin 5 := fun p ↦ ((f p).1, (f p).2.1) with hgdef
  have hmem1 : ∀ p : 𝒯, C.child (f p).1 (f p).2.1 ∈ p.1 := fun p ↦ by rw [(hf p).2]; simp
  have hmem2 : ∀ p : 𝒯, C.child (f p).1 (f p).2.2 ∈ p.1 := fun p ↦ by rw [(hf p).2]; simp
  have hsame : ∀ p q : 𝒯, ∀ v, v ∈ p.1 → v ∈ q.1 → p = q := by
    intro p q v hp hq
    by_contra hne
    exact disjoint_left.mp (hdisj p.1 p.2 q.1 q.2 fun h ↦ hne (Subtype.ext h)) hp hq
  have hg : Function.Injective g := by
    intro p q hpq
    have h1 : (f p).1 = (f q).1 := by
      have := congrArg Prod.fst hpq
      simpa [hgdef] using this
    have h2 : (f p).2.1 = (f q).2.1 := by
      have := congrArg Prod.snd hpq
      simpa [hgdef] using this
    exact hsame p q _ (hmem1 p) (by rw [h1, h2]; exact hmem1 q)
  set par : C.Node → Fin 5 → Fin 5 := fun w i ↦
    if h : ∃ p : 𝒯, g p = (w, i) then (f h.choose).2.2 else i with hpardef
  have hpar : ∀ p : 𝒯, par (f p).1 (f p).2.1 = (f p).2.2 := by
    intro p
    have h : ∃ q : 𝒯, g q = ((f p).1, (f p).2.1) := ⟨p, rfl⟩
    simp only [hpardef, dite_eq_left h]
    rw [hg h.choose_spec]
  have hsel : ∀ q : 𝒯, C.selSet par (g q) = q.1.biUnion C.leavesBelow := by
    intro q
    simp only [hgdef, selSet]
    rw [hpar q, (hf q).2, biUnion_insert, singleton_biUnion]
  refine ⟨univ.image g, par, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro t ht
    obtain ⟨p, -, rfl⟩ := mem_image.mp ht
    simp only [hgdef]
    rw [hpar p]
    exact (hf p).1.symm
  · intro t ht t' ht' hw hne
    obtain ⟨p, -, rfl⟩ := mem_image.mp ht
    obtain ⟨q, -, rfl⟩ := mem_image.mp ht'
    have hpq : p ≠ q := fun h ↦ hne (by rw [h])
    simp only [hgdef] at hw ⊢
    rw [hpar p, hpar q]
    have hw' : (f p).1 = (f q).1 := hw
    refine ⟨fun h ↦ hpq (hsame p q _ (hmem1 p) ?_), fun h ↦ hpq (hsame p q _ (hmem2 p) ?_),
      fun h ↦ hpq (hsame p q _ (hmem2 p) ?_)⟩
    · rw [hw', h]; exact hmem2 q
    · rw [hw', h]; exact hmem1 q
    · rw [hw', h]; exact hmem2 q
  · rw [card_image_of_injective _ hg, card_univ, Fintype.card_coe]
  · ext S
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨g ⟨p, hp⟩, ⟨⟨p, hp⟩, rfl⟩, hsel ⟨p, hp⟩⟩
    · rintro ⟨t, ⟨p, rfl⟩, rfl⟩
      exact ⟨p.1, p.2, (hsel p).symm⟩

/-- **Lemma 3.14 (counting of pairings)**, eq. (3.27).

Fix two trees `T, T'` (those of `C`) with a total of `n` nodes and a collection `𝒯` of pairwise
disjoint two-element sets `{u, v}` of vertices with `P(u) = P(v)` (siblings `𝔫_i ≠ 𝔫_j`); put
`s = |𝒯|` and `𝒮 = {Off(u) ⊔ Off(v) : {u, v} ∈ 𝒯}`. For every pairing `σ` of `T, T'`, with
`C_σ = (T, T', σ)` and `G_S = ∑_{𝔩 ∈ S} K_{C_σ}(𝔩)` (real linear momentum maps), and every
`r ∈ ⟦0, s⟧`, at most `(s+1)^{2r} (2n+1-s+r)!` pairings `σ` have `rank{G_S : S ∈ 𝒮} = r`.

The trees are arbitrary (in particular quintic trees); `d ≥ 1` is the standing assumption (for
`d = 0` all momentum maps vanish). -/
theorem pairing_count_by_rank {d : ℕ} (hd : 0 < d) (C : Couple) (𝒯 : Finset (Finset C.Vtx))
    (h𝒯 : ∀ p ∈ 𝒯, ∃ (w : C.Node) (i j : Fin 5), i ≠ j ∧ p = {C.child w i, C.child w j})
    (hdisj : ∀ p ∈ 𝒯, ∀ q ∈ 𝒯, p ≠ q → Disjoint p q) (r : ℕ) (hr : r ≤ 𝒯.card) :
    Nat.card {σ : C.CouplingMaps // Module.finrank ℝ (Submodule.span ℝ
        ((fun S ↦ ∑ l ∈ S, (C.withσ σ).leafMomentum d l) ''
          ((𝒯.image fun p ↦ p.biUnion C.leavesBelow : Finset _) :
            Set (Finset (CoupleLeaf C.T C.T'))))) = r} ≤
      (𝒯.card + 1) ^ (2 * r) * (2 * Fintype.card C.Node + 1 - 𝒯.card + r).factorial := by
  obtain ⟨sel, par, hv, hcard, himg⟩ := exists_validPat 𝒯 h𝒯 hdisj
  have heq : Nat.card {σ : C.CouplingMaps // Module.finrank ℝ (Submodule.span ℝ
        ((fun S ↦ ∑ l ∈ S, (C.withσ σ).leafMomentum d l) ''
          ((𝒯.image fun p ↦ p.biUnion C.leavesBelow : Finset _) :
            Set (Finset (CoupleLeaf C.T C.T'))))) = r} =
      Nat.card {σ : C.CouplingMaps // patRank C sel par σ = r} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun σ ↦ ?_)
    rw [himg, finrank_span_selSet_eq_patRank hd sel par σ]
  rw [heq, ← hcard]
  refine (card_patRank_eq_le' hv r).trans (Nat.mul_le_mul_left _ ?_)
  rcases le_or_gt (sel.card + 1 - r) (2 * Fintype.card C.Node + 1) with h | h
  · exact Nat.factorial_le (by omega)
  · rw [show 2 * Fintype.card C.Node + 1 - (sel.card + 1 - r) + 1 = 1 by omega,
      Nat.factorial_one]
    exact Nat.factorial_pos _

end PairingCount

/-! ### Corollary 3.15 (characterization of fully resonant couples) -/

/-- **Corollary 3.15 (characterization of fully resonant couples).**

Let `C` be a couple, `<'` a compatible order (enumeration `e`) and `b` the good/neutral
classification associated with a decoration `κ` of `C` (`b 𝔫 = true` iff `𝔫` is neutral for `κ`,
with `ε = L^{-1/β}`). With `g` the good degree and `r` the rank of the real linear momentum maps
of eq. (3.18), `g = r = 0` if and only if every node is resonant (Definition 3.6,
`IsResonantNode`). The box size `L > 0` is part of the setting (it makes `ε > 0`). -/
theorem fully_resonant_criterion {d : ℕ} (hd : 0 < d) {β : ℝ} (C : Couple) {n₁ n₂ : ℕ}
    {ι₁ ι₂ : ℤˣ} {η₁ η₂ : Fin 2} (hT : C.T ∈ trees n₁ ι₁ η₁) (hT' : C.T' ∈ trees n₂ ι₂ η₂)
    {e : Fin (Fintype.card C.Node) ≃ C.Node} (he : e ∈ C.compatibleOrders) {L : ℝ} (hL : 0 < L)
    (κ : C.Decoration d) :
    (C.goodDeg e (fun w ↦ decide (C.IsNeutralAt e L (L ^ (-1 / β)) (C.vtxWave κ) w)) = 0 ∧
      C.realCutRank d e (fun w ↦ decide (C.IsNeutralAt e L (L ^ (-1 / β)) (C.vtxWave κ) w)) = 0) ↔
      ∀ w, IsResonantNode C d w := by
  classical
  set ε : ℝ := L ^ (-1 / β) with hεdef
  have hε : 0 < ε := Real.rpow_pos_of_pos hL _
  set b : C.Node → Bool := fun w ↦ decide (C.IsNeutralAt e L ε (C.vtxWave κ) w) with hbdef
  have hC : C ∈ couples n₁ n₂ η₁ η₂ ι₁ ι₂ := ⟨hT, hT'⟩
  -- `κ` lies in the piece `𝒟^b_{k,R'}` for its output `k` and a large radius `R'`
  set k : Fin d → ℤ := C.nodeWaveLeft κ [] with hkdef
  set R' : ℝ := 1 + ∑ p, sqNorm (freq L (κ p)) with hR'def
  have hR'1 : 1 ≤ R' := by
    have : 0 ≤ ∑ p, sqNorm (freq L (κ p)) := sum_nonneg fun p _ ↦ sqNorm_nonneg' _
    linarith
  have hmem : (⟨κ, rfl⟩ : C.Decorations d k) ∈ C.pieceE e L ε R' k b := by
    rw [pieceE, mem_filter]
    refine ⟨?_, fun w ↦ by simp [hbdef]⟩
    simp only [Couple.boundedDecos, mem_subtype, Fintype.mem_piFinset]
    intro p
    rw [mem_ballFinset hL (by linarith)]
    have h1 : sqNorm (freq L (κ p)) ≤ ∑ p', sqNorm (freq L (κ p')) :=
      single_le_sum (f := fun p' ↦ sqNorm (freq L (κ p'))) (fun _ _ ↦ sqNorm_nonneg' _)
        (mem_univ p)
    nlinarith
  have hne : (C.pieceE e L ε R' k b).Nonempty := ⟨_, hmem⟩
  rw [realCutRank_eq_cutRank hd]
  constructor
  · rintro ⟨hg, hr⟩ w
    by_contra hw
    have hnr : ∃ w, ¬C.IsResonant d w :=
      ⟨w, fun h ↦ hw ((resonant_node_definition hd hC w).1.mpr h)⟩
    have := one_le_goodDeg_add_cutRank hd he hne hnr
    omega
  · intro hres
    exact goodDeg_eq_zero_and_cutRank_eq_zero hd he hε hne fun w ↦
      (resonant_node_definition hd hC w).1.mp (hres w)


end WaveTurbulence
