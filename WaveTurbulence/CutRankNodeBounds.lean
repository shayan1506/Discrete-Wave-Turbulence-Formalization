/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.CutRankDirections
public import WaveTurbulence.CutRankCounting
public import WaveTurbulence.LatticeTrace
public import WaveTurbulence.SublevelCount
public import WaveTurbulence.DyadicResolvent
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The node estimates of the local resolvent bounds

This file proves the node estimates in the proof of Lemma 3.12 (local resolvent bounds) of the
paper: the bound (3.20), valid at every node, and the count behind the good-node bound, through
the sublevel counts (3.21), (3.22) and the dyadic shells of (3.23).

Fix a compatible order with enumeration `e`, the node `𝔫 = e(a)` and all other group variables.
The factor of `𝔫` is `A_𝔫 = |Q_𝔫| / |ν - i(ξ + ε⁻¹ω_𝔫(<'))|`, with `ν = n/δ`
(`Couple.nodeFactor`). Summing `A_𝔫^P` over the group variable `z` of `𝔫`:
* `neutral_node_bound`: `∑_z A_𝔫^P ≤ L^{j_𝔫 d} C_tr / ν^P` for `P ≥ 5d + 1` and `L ≥ 1`, by
  the lattice trace bound. Here `C_tr` depends only on `d`, `P` and the bound, Lipschitz constant
  and `L¹` norm of `Q`. For box sizes `L ≥ L₀ > 0` the same holds with a constant depending also
  on `L₀` (`neutral_node_bound_of_le`).
* `good_node_bound`: summing only over the `z` at which `𝔫` is good,
  `∑_z A_𝔫^P ≤ 2^{P+1} B_Q^P (4M+1)^{j_𝔫 d - 1} (4L√(νε) + νL√ε + 2) / ν^P` for `P ≥ 2`.
  This uses lattice lines in a direction with `|h| ≥ 1`, or with slope `|b| ≥ 2√ε`, then the
  scalar sublevel counts and the dyadic shells.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree Finset Torus MeasureTheory
open scoped NNReal

/-! ### Properties of `|Q_ι|` -/

theorem lipschitz_norm_signedMultiplier {d : ℕ} (Q : Multiplier d) {K : ℝ≥0}
    (hK : LipschitzWith K fun p ↦ Q p) (ι : ℤˣ) :
    LipschitzWith K fun p ↦ ‖signedMultiplier Q ι p‖ := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rcases Int.units_eq_one_or ι with rfl | rfl
  · simp only [signedMultiplier, ↓reduceIte]
    calc dist ‖Q p‖ ‖Q q‖ ≤ ‖Q p - Q q‖ := dist_norm_norm_le _ _
      _ = dist (Q p) (Q q) := (dist_eq_norm _ _).symm
      _ ≤ K * dist p q := hK.dist_le_mul p q
  · simp only [signedMultiplier, neg_one_ne_one_units, ↓reduceIte, Complex.norm_conj]
    calc dist ‖Q (-p)‖ ‖Q (-q)‖ ≤ ‖Q (-p) - Q (-q)‖ := dist_norm_norm_le _ _
      _ = dist (Q (-p)) (Q (-q)) := (dist_eq_norm _ _).symm
      _ ≤ K * dist (-p) (-q) := hK.dist_le_mul _ _
      _ = K * dist p q := by rw [dist_neg_neg]

theorem integrable_norm_signedMultiplier {d : ℕ} (Q : Multiplier d)
    (hQ : Integrable fun p ↦ Q p) (ι : ℤˣ) :
    Integrable fun p ↦ ‖signedMultiplier Q ι p‖ := by
  rcases Int.units_eq_one_or ι with rfl | rfl
  · simpa [signedMultiplier] using hQ.norm
  · have := hQ.norm.comp_neg
    simpa [signedMultiplier] using this

/-- The constant of the lattice trace bound for `D = 5d`, `q ≤ 5d` and box sizes `L ≥ L₀`. -/
def traceConstAt (L₀ : ℝ) (d P : ℕ) (BQ : ℝ) (K : ℝ≥0) (I : ℝ) : ℝ :=
  2 * ((K : ℝ) + 1) ^ (5 * d) * (2 * (BQ / (2 * ((K : ℝ) + 1)) + 1) + 1 / L₀) ^ (5 * d) * I *
    BQ ^ (P - (5 * d + 1))

/-- The constant of the lattice trace bound for `D = 5d`, `q ≤ 5d` and box sizes `L ≥ 1`. -/
def traceConst (d P : ℕ) (BQ : ℝ) (K : ℝ≥0) (I : ℝ) : ℝ :=
  2 * ((K : ℝ) + 1) ^ (5 * d) * (2 * (BQ / (2 * ((K : ℝ) + 1)) + 1) + 1) ^ (5 * d) * I *
    BQ ^ (P - (5 * d + 1))

theorem traceConstAt_one (d P : ℕ) (BQ : ℝ) (K : ℝ≥0) (I : ℝ) :
    traceConstAt 1 d P BQ K I = traceConst d P BQ K I := by
  simp only [traceConstAt, traceConst, div_one]

theorem traceConstAt_mono {L₀ : ℝ} (hL₀ : 0 < L₀) {d P : ℕ} {BQ : ℝ} (hBQ : 0 ≤ BQ) (K : ℝ≥0)
    {I₁ I₂ : ℝ} (h : I₁ ≤ I₂) : traceConstAt L₀ d P BQ K I₁ ≤ traceConstAt L₀ d P BQ K I₂ := by
  unfold traceConstAt
  gcongr

namespace Couple

variable (C : Couple) {d : ℕ} (e : Fin (Fintype.card C.Node) ≃ C.Node)

/-- The factor `A_𝔫 = |Q_𝔫| / |ν - i(ξ + ε⁻¹ ω_𝔫(<'))|` at the coordinates `X`. -/
def nodeFactor (L ε ν ξ : ℝ) (Q : Fin 2 → Multiplier d) (X : C.Vtx → Fin d → ℤ)
    (w : C.Node) : ℝ :=
  ‖C.coordWeight (C.edgeEnum e) L Q X w‖ /
    ‖(ν : ℂ) - Complex.I * ((ξ + ε⁻¹ * C.coordTail (C.edgeEnum e) L X e w : ℝ) : ℂ)‖

variable {C e}

theorem nodeFactor_nonneg (L ε ν ξ : ℝ) (Q : Fin 2 → Multiplier d) (X : C.Vtx → Fin d → ℤ)
    (w : C.Node) : 0 ≤ C.nodeFactor e L ε ν ξ Q X w :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

theorem nodeFactor_le {L ε ν ξ : ℝ} (hν : 0 < ν) (Q : Fin 2 → Multiplier d)
    (X : C.Vtx → Fin d → ℤ) (w : C.Node) :
    C.nodeFactor e L ε ν ξ Q X w ≤ ‖C.coordWeight (C.edgeEnum e) L Q X w‖ / ν :=
  div_le_div_of_nonneg_left (norm_nonneg _) hν (le_norm_resolvent ν _)

theorem norm_coordWeight_le (L : ℝ) {Q : Fin 2 → Multiplier d} {BQ : ℝ}
    (hBQ : ∀ η, ‖Q η‖ ≤ BQ) (X : C.Vtx → Fin d → ℤ) (w : C.Node) :
    ‖C.coordWeight (C.edgeEnum e) L Q X w‖ ≤ BQ :=
  (norm_signedMultiplier_le _ _ _).trans (hBQ _)

/-- On the group of `e(a)`, the free child coordinates are the group variable itself. -/
theorem coordWave_assemble_update_free (x : Fin (Fintype.card C.Node) → Fin 5 → Fin d → ℤ)
    (a : Fin (Fintype.card C.Node)) (z : Fin 5 → Fin d → ℤ) (k : Fin d → ℤ) {i : Fin 5}
    (hi : C.child (e a) i ∈ C.freeSet (C.edgeEnum e)) :
    C.coordWave (C.edgeEnum e) (C.assemble e (Function.update x a z) k) (C.child (e a) i) =
      z i := by
  rw [C.coordWave_of_mem _ hi, assemble_child]
  simp

/-! ### Neutral nodes -/

/-- **Neutral node estimate** (eq. (3.20), valid at every node), for box sizes `L ≥ L₀ > 0`:
`∑_z A_𝔫^P ≤ L^{j_𝔫 d} C_tr / ν^P`, with `C_tr` depending also on `L₀`. -/
theorem neutral_node_bound_of_le {L₀ L ε ν ξ : ℝ} (hL₀ : 0 < L₀) (hL : L₀ ≤ L) (hν : 0 < ν)
    {P : ℕ} (hP : 5 * d + 1 ≤ P) {Q : Fin 2 → Multiplier d} {BQ : ℝ} (hBQ : ∀ η, ‖Q η‖ ≤ BQ)
    {K : Fin 2 → ℝ≥0} (hK : ∀ η, LipschitzWith (K η) fun p ↦ Q η p)
    (hQint : ∀ η, Integrable fun p ↦ Q η p) (M : ℤ)
    (x : Fin (Fintype.card C.Node) → Fin 5 → Fin d → ℤ) (a : Fin (Fintype.card C.Node))
    (k : Fin d → ℤ) :
    ∑ z ∈ C.groupSet e M a,
        C.nodeFactor e L ε ν ξ Q (C.assemble e (Function.update x a z) k) (e a) ^ P ≤
      L ^ (C.groupDeg e a * d) * traceConstAt L₀ d P BQ (K (C.nodeColour (e a)))
        (∫ p, ‖signedMultiplier (Q (C.nodeColour (e a))) (C.nodeSign (e a)) p‖) / ν ^ P := by
  classical
  set η := C.nodeColour (e a)
  set ι := C.nodeSign (e a)
  set F : (Fin 5 → Fin d → ℝ) → ℝ := fun p ↦ ‖signedMultiplier (Q η) ι p‖
  set g : (Fin 5 → Fin d → ℤ) → (Fin 5 → Fin d → ℝ) := fun z i ↦
    freq L (C.coordWave (C.edgeEnum e) (C.assemble e (Function.update x a z) k) (C.child (e a) i))
  set j := C.groupDeg e a
  have hL0 : 0 < L := hL₀.trans_le hL
  have hBQ0 : 0 ≤ BQ := (norm_nonneg _).trans (hBQ 0)
  -- the multiplicity bound
  have hmult : ∀ (y : Fin 5 → Fin d → ℝ) (ρ : ℝ), 0 < ρ →
      ((((C.groupSet e M a).filter fun z ↦ dist (g z) y < ρ).card : ℕ) : ℝ) ≤
        (2 * ρ * L + 1) ^ (j * d) := by
    intro y ρ hρ
    have hsub : ((C.groupSet e M a).filter fun z ↦ dist (g z) y < ρ) ⊆
        (C.groupSet e M a).filter fun z ↦ ∀ i, C.child (e a) i ∈ C.freeSet (C.edgeEnum e) →
          ∀ c, |(z i c : ℝ) / L - y i c| < ρ := by
      intro z hz
      rw [mem_filter] at hz ⊢
      refine ⟨hz.1, fun i hi c ↦ ?_⟩
      have h1 := (dist_pi_lt_iff hρ).mp hz.2 i
      have h2 := (dist_pi_lt_iff hρ).mp h1 c
      rw [Real.dist_eq] at h2
      simpa [g, coordWave_assemble_update_free x a z k hi, freq] using h2
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans
      (card_filter_close_le (fun i ↦ C.child (e a) i ∈ C.freeSet (C.edgeEnum e)) M hL0 hρ y)
  have htrace := lattice_trace_bound_of_le (volume : Measure (Fin 5 → Fin d → ℝ)) (D := 5 * d)
    (fun y r hr ↦ (volume_ball_pi_pi y hr).ge) (F := F) (fun p ↦ norm_nonneg _)
    (lipschitz_norm_signedMultiplier (Q η) (hK η) ι)
    (integrable_norm_signedMultiplier (Q η) (hQint η) ι)
    (fun p ↦ (norm_signedMultiplier_le _ _ _).trans (hBQ η)) (C.groupSet e M a) g hL₀ hL hmult
    hP
  have hjd : j * d ≤ 5 * d := by
    have : j ≤ 5 := by
      simpa [j, groupDeg, card_univ, Fintype.card_fin] using
        card_filter_le (univ : Finset (Fin 5)) (fun i ↦ C.child (e a) i ∈ C.freeSet (C.edgeEnum e))
    exact Nat.mul_le_mul_right d this
  have hbase : 1 ≤ 2 * (BQ / (2 * ((K η : ℝ) + 1)) + 1) + 1 / L₀ := by
    have : 0 ≤ BQ / (2 * ((K η : ℝ) + 1)) := by positivity
    have : 0 ≤ 1 / L₀ := by positivity
    linarith
  have hI : 0 ≤ ∫ p, F p := integral_nonneg fun p ↦ norm_nonneg _
  have htrace' : (L ^ (j * d))⁻¹ * ∑ z ∈ C.groupSet e M a, F (g z) ^ P ≤
      traceConstAt L₀ d P BQ (K η) (∫ p, F p) := by
    refine htrace.trans ?_
    simp only [traceConstAt]
    gcongr
  have hLjd : 0 < L ^ (j * d) := by positivity
  have hpt : ∀ z, C.nodeFactor e L ε ν ξ Q (C.assemble e (Function.update x a z) k) (e a) ^ P ≤
      F (g z) ^ P / ν ^ P := by
    intro z
    rw [← div_pow]
    exact pow_le_pow_left₀ (nodeFactor_nonneg _ _ _ _ _ _ _) (nodeFactor_le hν Q _ _) P
  calc ∑ z ∈ C.groupSet e M a,
        C.nodeFactor e L ε ν ξ Q (C.assemble e (Function.update x a z) k) (e a) ^ P
      ≤ ∑ z ∈ C.groupSet e M a, F (g z) ^ P / ν ^ P := sum_le_sum fun z _ ↦ hpt z
    _ = L ^ (j * d) * ((L ^ (j * d))⁻¹ * ∑ z ∈ C.groupSet e M a, F (g z) ^ P) / ν ^ P := by
        rw [← sum_div]
        field_simp
    _ ≤ L ^ (j * d) * traceConstAt L₀ d P BQ (K η) (∫ p, F p) / ν ^ P := by
        gcongr

/-- **Neutral node estimate** (eq. (3.20), valid at every node), for box sizes `L ≥ 1`:
`∑_z A_𝔫^P ≤ L^{j_𝔫 d} C_tr / ν^P`. -/
theorem neutral_node_bound {L ε ν ξ : ℝ} (hL : 1 ≤ L) (hν : 0 < ν) {P : ℕ}
    (hP : 5 * d + 1 ≤ P) {Q : Fin 2 → Multiplier d} {BQ : ℝ} (hBQ : ∀ η, ‖Q η‖ ≤ BQ)
    {K : Fin 2 → ℝ≥0} (hK : ∀ η, LipschitzWith (K η) fun p ↦ Q η p)
    (hQint : ∀ η, Integrable fun p ↦ Q η p) (M : ℤ)
    (x : Fin (Fintype.card C.Node) → Fin 5 → Fin d → ℤ) (a : Fin (Fintype.card C.Node))
    (k : Fin d → ℤ) :
    ∑ z ∈ C.groupSet e M a,
        C.nodeFactor e L ε ν ξ Q (C.assemble e (Function.update x a z) k) (e a) ^ P ≤
      L ^ (C.groupDeg e a * d) * traceConst d P BQ (K (C.nodeColour (e a)))
        (∫ p, ‖signedMultiplier (Q (C.nodeColour (e a))) (C.nodeSign (e a)) p‖) / ν ^ P := by
  rw [← traceConstAt_one]
  exact neutral_node_bound_of_le one_pos hL hν hP hBQ hK hQint M x a k

/-! ### Good nodes -/

/-- The line bound in a direction: at most `2L√(2u) + uL/√ε + 2` points per line. -/
def lineBound (L ε u : ℝ) : ℝ := 2 * L * Real.sqrt (2 * u) + u * L / Real.sqrt ε + 2

theorem lineBound_le {L ε ν : ℝ} (hL : 0 < L) (hε : 0 < ε) (k : ℕ) :
    lineBound L ε (2 ^ k * (ν * ε)) ≤
      2 ^ k * (4 * L * Real.sqrt (ν * ε) + ν * L * Real.sqrt ε + 2) := by
  simp only [lineBound]
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hsq : Real.sqrt (2 * (2 ^ k * (ν * ε))) ≤ 2 * 2 ^ k * Real.sqrt (ν * ε) := by
    rw [show 2 * (2 ^ k * (ν * ε)) = (2 * 2 ^ k) * (ν * ε) by ring,
      Real.sqrt_mul (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hε' : ε / Real.sqrt ε = Real.sqrt ε := by
    rw [div_eq_iff (Real.sqrt_pos.mpr hε).ne', Real.mul_self_sqrt hε.le]
  have h3 : 2 ^ k * (ν * ε) * L / Real.sqrt ε = 2 ^ k * (ν * L * Real.sqrt ε) := by
    calc 2 ^ k * (ν * ε) * L / Real.sqrt ε = 2 ^ k * ν * L * (ε / Real.sqrt ε) := by ring
      _ = 2 ^ k * (ν * L * Real.sqrt ε) := by rw [hε']; ring
  rw [h3]
  nlinarith [Real.sqrt_nonneg (ν * ε), mul_le_mul_of_nonneg_left hsq (by linarith : 0 ≤ 2 * L)]

/-- **Good node estimate** (the count in the display (3.23), before the final step): summing over
the group variables at which `𝔫 = e(a)` is good,
`∑_z A_𝔫^P ≤ 2^{P+1} B_Q^P (4M+1)^{j d - 1} (4L√(νε) + νL√ε + 2) / ν^P`. -/
theorem good_node_bound (he : e ∈ C.compatibleOrders) (hd : 0 < d) {L ε ν ξ : ℝ} (hL : 1 ≤ L)
    (hε : 0 < ε) (hν : 0 < ν) {P : ℕ} (hP : 2 ≤ P) {Q : Fin 2 → Multiplier d} {BQ : ℝ}
    (hBQ : ∀ η, ‖Q η‖ ≤ BQ) {M : ℤ} (hM : 0 ≤ M)
    (x : Fin (Fintype.card C.Node) → Fin 5 → Fin d → ℤ) (a : Fin (Fintype.card C.Node))
    (k : Fin d → ℤ) :
    ∑ z ∈ C.groupSet e M a,
        (if C.IsNeutral e L ε (C.assemble e (Function.update x a z) k) (e a) then 0 else
          C.nodeFactor e L ε ν ξ Q (C.assemble e (Function.update x a z) k) (e a) ^ P) ≤
      BQ ^ P * (2 ^ (P + 1) * (((4 * M + 1 : ℤ) : ℝ) ^ (C.groupDeg e a * d - 1) *
        (4 * L * Real.sqrt (ν * ε) + ν * L * Real.sqrt ε + 2)) / ν ^ P) := by
  classical
  set w := e a
  set N := C.freeSet (C.edgeEnum e)
  set X₀ := C.assemble e (Function.update x a 0) k
  set j := C.groupDeg e a
  have hL0 : 0 < L := by linarith
  have hBQ0 : 0 ≤ BQ := (norm_nonneg _).trans (hBQ 0)
  have hX : ∀ z, C.assemble e (Function.update x a z) k = X₀ + C.grpVec w z :=
    fun z ↦ assemble_update x a z k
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
    have hz : C.IsNeutral e L ε (C.assemble e (Function.update x a z) k) w := by
      rw [hX, isNeutral_add_grpVec he]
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
      (if C.IsNeutral e L ε (C.assemble e (Function.update x a z) k) (e a) then 0 else
        C.nodeFactor e L ε ν ξ Q (C.assemble e (Function.update x a z) k) (e a) ^ P) ≤
      BQ ^ P * (‖(ν : ℂ) - Complex.I * ((φ z / ε : ℝ) : ℂ)‖ ^ P)⁻¹ := by
    intro z _
    split_ifs
    · positivity
    · rw [hX z]
      have hden : ‖(ν : ℂ) - Complex.I *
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

end Couple

end WaveTurbulence
