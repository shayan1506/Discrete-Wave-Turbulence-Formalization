/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.FlowerCutRankMask
public import WaveTurbulence.SummedCoupleAsymptotics
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The masked node estimates (flower setting)

The node estimates of the library's proof of Proposition 3.24 (flower-kernel estimate):
* the free child momenta range over translates of boxes, by `0` or `±k_𝔣` (as in eq. (3.64)),
  and the node bounds of Lemma 3.12 are uniform in the translation;
* the pinned nodes have factor `1` and at most eight free coordinates, so they contribute
  `n^{8d} ≤ Λ^n`; for the time derivatives of the flower kernels there are four pinned nodes,
  with `(Λn)^{16d}`.

Fix a compatible enumeration `e`, a block mask `blk` and the node `𝔫 = e(a)`.

**Arbitrary base.** The node bounds of Lemma 3.12 (`neutral_node_bound`, `good_node_bound`) sum
over the group variable `z ∈ G_a` of the coordinates `assemble(x[a ↦ z])`. Their proofs only use
that these are `X₀ + grpVec 𝔫 z` with `X₀ = assemble(x[a ↦ 0])`; they hold verbatim for an
**arbitrary base** `X₀` (`mask_nodeFactor_neutral_bound`, `mask_nodeFactor_good_bound`). In the
neutral case the free child coordinates become `X₀(𝔫ᵢ) + zᵢ`, so the multiplicity bound is
applied with a shifted centre; in the good case the line counts never used the base. Since the
base is arbitrary, a sum over a translated box `y + G_a` is a sum over `G_a` with base
`X₀ + grpVec 𝔫 y` (`Couple.mask_assemble_update_add`, `Couple.sum_maskShiftSet`): this is the
translation step.

**Masked factors.** At a node of block `b`, `maskFactor = nodeFactor` with damping `ν_b` and
frequency `ξ_b - ε⁻¹ maskRest(X₀)`, a constant on the group of `𝔫` (`maskFactor_eq_nodeFactor`,
`maskRest_add_grpVec`). The bounds of Lemma 3.12 hold for every frequency, so
(`maskFactor_neutral_bound`, `maskFactor_good_bound`):
* neutral: `∑_z A_𝔫^P ≤ L^{jd} C_tr / ν_b^P`;
* good: `∑_z 1[good] A_𝔫^P ≤ L^{jd} goodConst(ν_b) / ν_b^P`.
At a pinned node the factor is `1` and the sum is the box count
`(2M+1)^{jd} = L^{jd} ((2M+1)/L)^{jd}` (`maskFactor_pinned_sum`), with `(2M+1)/L ≤ 7(R+1)n` for
`M = (2n+1)⌈RL⌉` (`pinBox_le`) and `j ≤ 4` (`mask_groupDeg_le_four`); the product over at most `p`
pinned nodes is `≤ (7(R+1))^{4pd} (2^{4pd})^n` (`prod_pinned_le`), i.e. `n^{8d} ≤ Λ^n` (`p = 2`,
the flower kernels) and `n^{16d} ≤ Λ^n` (`p = 4`, their time derivatives).

**Good constant.** `goodConst` is monotone in `ν`; since every block damping satisfies
`ν_b = s_b/δ ≤ n/δ`, the smallness lemma `goodConst_le_of_small` applies to every block (this is
done in `FlowerKernelEstimates.lean`).

**Step bound for the iterated sum.** `maskPieceFactor` (`Φ_a`: `A_𝔫^P` at pinned nodes and the
labelled `1[label] A_𝔫^P` elsewhere) and `maskNodeConst` (`c_a`) package the three cases;
`maskPieceFactor_sum_le` is the per-group bound `∑_{z ∈ y + G_a} Φ_a(x[a ↦ z]) ≤ L^{j_a d} c_a`
for an arbitrary translation `y`, and `maskPieceFactor_congr` the triangular dependence, as needed
by `sum_prod_le_of_triangular`.

**Consumption check.** `maskPiece_sum_pow_le` runs the whole chain for a set of decorations of
output `k` in which one positive leaf `p₀` carries a fixed but unbounded momentum `k₀` and the
others are bounded by `M₀` (the flower fibre, with `p₀ ∈ {𝔣₀, 𝔣₁}`, `k₀ = ±k_𝔣`, `M₀ = ⌈RL⌉`):
base shift (`decCoords_mem_maskShiftSet`), enlargement to the translated boxes, triangular sum,
`∑_𝔫 j_𝔫 = 2n`, giving `∑_κ ∏_𝔫 A_𝔫(κ)^P ≤ L^{2nd} ∏_a c_a` uniformly in `k₀`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree Finset Torus MeasureTheory
open scoped NNReal

namespace FlowerCutRank

/-- `(c n)^q ≤ c^q (2^q)^n`: a polynomial factor in `n` is absorbed into a geometric one. -/
theorem mul_pow_le_pow_mul_two_pow {c : ℝ} (hc : 0 ≤ c) (n q : ℕ) :
    (c * n) ^ q ≤ c ^ q * ((2 : ℝ) ^ q) ^ n := by
  rw [mul_pow, ← pow_mul, mul_comm q n, pow_mul]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg n) ?_ q) (pow_nonneg hc q)
  exact_mod_cast (Nat.lt_two_pow_self).le

/-- The product of the pinned box factors: at most `p` nodes, each of degree `≤ 4`. -/
theorem prod_pinned_le {c : ℝ} (hc : 1 ≤ c) {N : ℕ} (S : Finset (Fin N)) (j : Fin N → ℕ)
    (hj : ∀ a ∈ S, j a ≤ 4) {p : ℕ} (hS : S.card ≤ p) (d : ℕ) :
    ∏ a ∈ S, c ^ (j a * d) ≤ c ^ (4 * p * d) := by
  rw [prod_pow_eq_pow_sum]
  refine pow_le_pow_right₀ hc ?_
  calc ∑ a ∈ S, j a * d ≤ ∑ _a ∈ S, 4 * d := sum_le_sum fun a ha ↦ Nat.mul_le_mul_right d (hj a ha)
    _ = S.card * (4 * d) := by rw [sum_const, smul_eq_mul]
    _ ≤ p * (4 * d) := Nat.mul_le_mul_right _ hS
    _ = 4 * p * d := by ring

/-- The normalized box side: `(2M+1)/L ≤ 7(R+1)n` for `M = (2n+1)⌈RL⌉`, `L ≥ 1`, `n ≥ 1`. -/
theorem pinBox_le {L R : ℝ} (hL : 1 ≤ L) (hR : 0 ≤ R) {n : ℕ} (hn : 1 ≤ n) :
    (((2 * ((2 * (n : ℤ) + 1) * ⌈R * L⌉) + 1 : ℤ)) : ℝ) / L ≤ 7 * (R + 1) * n := by
  have hL0 : 0 < L := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hceil : (⌈R * L⌉ : ℝ) ≤ R * L + 1 := (Int.ceil_lt_add_one _).le
  rw [div_le_iff₀ hL0]
  push_cast
  have h1 : 2 * ((2 * (n : ℝ) + 1) * ⌈R * L⌉) ≤ 2 * ((2 * (n : ℝ) + 1) * (R * L + 1)) := by
    gcongr
  have h2 : 0 ≤ (R + 1) * (n : ℝ) * (L - 1) := by
    have : 0 ≤ L - 1 := by linarith
    positivity
  have h3 : 0 ≤ R * L := by positivity
  nlinarith

/-- `(2M+1)/L ≥ 0` for `M ≥ 0`. -/
theorem pinBox_nonneg {L : ℝ} (hL : 0 < L) {M : ℤ} (hM : 0 ≤ M) :
    0 ≤ (((2 * M + 1 : ℤ)) : ℝ) / L := by
  have : (0 : ℝ) ≤ ((2 * M + 1 : ℤ) : ℝ) := by
    have : (0 : ℤ) ≤ 2 * M + 1 := by omega
    exact_mod_cast this
  positivity

end FlowerCutRank

namespace Couple

variable {C : Couple} {d : ℕ} {e : Fin (Fintype.card C.Node) ≃ C.Node}

/-! ### Degrees and box counts -/

/-- `j_𝔫 ≤ 4`: every free child has a kept partner. -/
theorem mask_groupDeg_le_four (he : e ∈ C.compatibleOrders) (a : Fin (Fintype.card C.Node)) :
    C.groupDeg e a ≤ 4 := by
  classical
  by_contra h
  have h5 : (univ.filter fun i : Fin 5 ↦ C.child (e a) i ∈ C.freeSet (C.edgeEnum e)).card =
      (univ : Finset (Fin 5)).card := by
    have hle := card_filter_le (univ : Finset (Fin 5))
      (fun i ↦ C.child (e a) i ∈ C.freeSet (C.edgeEnum e))
    simp only [groupDeg] at h
    simp only [card_univ, Fintype.card_fin] at hle ⊢
    omega
  have hall : ∀ i : Fin 5, C.child (e a) i ∈ C.freeSet (C.edgeEnum e) := by
    intro i
    have := (filter_eq_self.mp (eq_of_subset_of_card_le (filter_subset _ _) h5.ge)) i (mem_univ i)
    exact this
  exact (partner_spec he (hall 0)).2.1 (hall _)

/-- The box count `#G_a = (2M+1)^{j_a d}`. -/
theorem mask_card_groupSet {M : ℤ} (hM : 0 ≤ M) (a : Fin (Fintype.card C.Node)) :
    ((C.groupSet (d := d) e M a).card : ℝ) = ((2 * M + 1 : ℤ) : ℝ) ^ (C.groupDeg e a * d) := by
  classical
  rw [groupSet, Fintype.card_piFinset, Nat.cast_prod]
  have : ∀ i, (((if C.child (e a) i ∈ C.freeSet (C.edgeEnum e) then box M
      else ({0} : Finset (Fin d → ℤ))).card : ℕ) : ℝ) =
      if C.child (e a) i ∈ C.freeSet (C.edgeEnum e) then ((2 * M + 1 : ℤ) : ℝ) ^ d else 1 := by
    intro i
    by_cases hi : C.child (e a) i ∈ C.freeSet (C.edgeEnum e)
    · simp only [hi, ↓reduceIte, box, Fintype.card_piFinset, Int.card_Icc, prod_const,
        card_univ, Fintype.card_fin, Nat.cast_pow]
      congr 1
      rw [show M + 1 - -M = 2 * M + 1 by ring]
      have h0 : (0 : ℤ) ≤ 2 * M + 1 := by omega
      rw [show (((2 * M + 1).toNat : ℕ) : ℝ) = (((2 * M + 1).toNat : ℤ) : ℝ) by norm_cast,
        Int.toNat_of_nonneg h0]
    · simp [hi]
  rw [prod_congr rfl fun i _ ↦ this i, prod_ite_one_eq_pow, ← pow_mul, mul_comm d, groupDeg]

/-! ### The node bounds of Lemma 3.12 at an arbitrary base -/

/-- **Neutral node estimate at an arbitrary base** (`neutral_node_bound` with `assemble(x[a ↦ z])`
replaced by `X₀ + grpVec 𝔫 z`): `∑_z A_𝔫^P ≤ L^{j_𝔫 d} C_tr / ν^P`. -/
theorem mask_nodeFactor_neutral_bound {L ε ν ξ : ℝ} (hL : 1 ≤ L) (hν : 0 < ν) {P : ℕ}
    (hP : 5 * d + 1 ≤ P) {Q : Fin 2 → Multiplier d} {BQ : ℝ} (hBQ : ∀ η, ‖Q η‖ ≤ BQ)
    {K : Fin 2 → ℝ≥0} (hK : ∀ η, LipschitzWith (K η) fun p ↦ Q η p)
    (hQint : ∀ η, Integrable fun p ↦ Q η p) (M : ℤ) (X₀ : C.Vtx → Fin d → ℤ)
    (a : Fin (Fintype.card C.Node)) :
    ∑ z ∈ C.groupSet e M a, C.nodeFactor e L ε ν ξ Q (X₀ + C.grpVec (e a) z) (e a) ^ P ≤
      L ^ (C.groupDeg e a * d) * C.neutralConst d P Q BQ K (e a) / ν ^ P := by
  classical
  set η := C.nodeColour (e a)
  set ι := C.nodeSign (e a)
  set F : (Fin 5 → Fin d → ℝ) → ℝ := fun p ↦ ‖signedMultiplier (Q η) ι p‖
  set g : (Fin 5 → Fin d → ℤ) → (Fin 5 → Fin d → ℝ) := fun z i ↦
    freq L (C.coordWave (C.edgeEnum e) (X₀ + C.grpVec (e a) z) (C.child (e a) i))
  set j := C.groupDeg e a
  have hL0 : 0 < L := by linarith
  -- the free child coordinates are the base coordinates plus the group variable
  have hfree : ∀ z i, C.child (e a) i ∈ C.freeSet (C.edgeEnum e) →
      C.coordWave (C.edgeEnum e) (X₀ + C.grpVec (e a) z) (C.child (e a) i) =
        C.coordWave (C.edgeEnum e) X₀ (C.child (e a) i) + z i := by
    intro z i hi
    rw [coordWave_add, coordWave_grpVec_child_free hi]
  -- the multiplicity bound, with a shifted centre
  have hmult : ∀ (y : Fin 5 → Fin d → ℝ) (ρ : ℝ), 0 < ρ →
      ((((C.groupSet e M a).filter fun z ↦ dist (g z) y < ρ).card : ℕ) : ℝ) ≤
        (2 * ρ * L + 1) ^ (j * d) := by
    intro y ρ hρ
    set y' : Fin 5 → Fin d → ℝ := fun i c ↦
      y i c - (C.coordWave (C.edgeEnum e) X₀ (C.child (e a) i) c : ℝ) / L
    have hsub : ((C.groupSet e M a).filter fun z ↦ dist (g z) y < ρ) ⊆
        (C.groupSet e M a).filter fun z ↦ ∀ i, C.child (e a) i ∈ C.freeSet (C.edgeEnum e) →
          ∀ c, |(z i c : ℝ) / L - y' i c| < ρ := by
      intro z hz
      rw [mem_filter] at hz ⊢
      refine ⟨hz.1, fun i hi c ↦ ?_⟩
      have h1 := (dist_pi_lt_iff hρ).mp hz.2 i
      have h2 := (dist_pi_lt_iff hρ).mp h1 c
      rw [Real.dist_eq] at h2
      simp only [g, hfree z i hi, freq, Pi.add_apply, Int.cast_add] at h2
      simp only [y']
      have : ((C.coordWave (C.edgeEnum e) X₀ (C.child (e a) i) c : ℝ) + (z i c : ℝ)) / L - y i c =
          (z i c : ℝ) / L -
            (y i c - (C.coordWave (C.edgeEnum e) X₀ (C.child (e a) i) c : ℝ) / L) := by
        ring
      rw [this] at h2
      exact h2
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans
      (card_filter_close_le (fun i ↦ C.child (e a) i ∈ C.freeSet (C.edgeEnum e)) M hL0 hρ y')
  have htrace := lattice_trace_bound (volume : Measure (Fin 5 → Fin d → ℝ)) (D := 5 * d)
    (fun y r hr ↦ (volume_ball_pi_pi y hr).ge) (F := F) (fun p ↦ norm_nonneg _)
    (lipschitz_norm_signedMultiplier (Q η) (hK η) ι)
    (integrable_norm_signedMultiplier (Q η) (hQint η) ι)
    (fun p ↦ (norm_signedMultiplier_le _ _ _).trans (hBQ η)) (C.groupSet e M a) g hL hmult hP
  have hBQ0 : 0 ≤ BQ := (norm_nonneg _).trans (hBQ 0)
  have hjd : j * d ≤ 5 * d := by
    have : j ≤ 5 := by
      simpa [j, groupDeg, card_univ, Fintype.card_fin] using
        card_filter_le (univ : Finset (Fin 5)) (fun i ↦ C.child (e a) i ∈ C.freeSet (C.edgeEnum e))
    exact Nat.mul_le_mul_right d this
  have hbase : 1 ≤ 2 * (BQ / (2 * ((K η : ℝ) + 1)) + 1) + 1 := by
    have : 0 ≤ BQ / (2 * ((K η : ℝ) + 1)) := by positivity
    linarith
  have hI : 0 ≤ ∫ p, F p := integral_nonneg fun p ↦ norm_nonneg _
  have htrace' : (L ^ (j * d))⁻¹ * ∑ z ∈ C.groupSet e M a, F (g z) ^ P ≤
      C.neutralConst d P Q BQ K (e a) := by
    refine htrace.trans ?_
    simp only [neutralConst, traceConst]
    gcongr
  have hLjd : 0 < L ^ (j * d) := by positivity
  have hpt : ∀ z, C.nodeFactor e L ε ν ξ Q (X₀ + C.grpVec (e a) z) (e a) ^ P ≤
      F (g z) ^ P / ν ^ P := by
    intro z
    rw [← div_pow]
    exact pow_le_pow_left₀ (nodeFactor_nonneg _ _ _ _ _ _ _) (nodeFactor_le hν Q _ _) P
  calc ∑ z ∈ C.groupSet e M a, C.nodeFactor e L ε ν ξ Q (X₀ + C.grpVec (e a) z) (e a) ^ P
      ≤ ∑ z ∈ C.groupSet e M a, F (g z) ^ P / ν ^ P := sum_le_sum fun z _ ↦ hpt z
    _ = L ^ (j * d) * ((L ^ (j * d))⁻¹ * ∑ z ∈ C.groupSet e M a, F (g z) ^ P) / ν ^ P := by
        rw [← sum_div]
        field_simp
    _ ≤ L ^ (j * d) * C.neutralConst d P Q BQ K (e a) / ν ^ P := by
        gcongr

/-- **Good node estimate at an arbitrary base** (`good_node_bound` with `assemble(x[a ↦ z])`
replaced by `X₀ + grpVec 𝔫 z`): summing over the group variables at which `𝔫 = e(a)` is good,
`∑_z A_𝔫^P ≤ 2^{P+1} B_Q^P (4M+1)^{j d - 1} (4L√(νε) + νL√ε + 2) / ν^P`. -/
theorem mask_nodeFactor_good_bound (he : e ∈ C.compatibleOrders) (hd : 0 < d) {L ε ν ξ : ℝ}
    (hL : 1 ≤ L) (hε : 0 < ε) (hν : 0 < ν) {P : ℕ} (hP : 2 ≤ P) {Q : Fin 2 → Multiplier d}
    {BQ : ℝ} (hBQ : ∀ η, ‖Q η‖ ≤ BQ) {M : ℤ} (hM : 0 ≤ M) (X₀ : C.Vtx → Fin d → ℤ)
    (a : Fin (Fintype.card C.Node)) :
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
      have hbig : ∃ i₀, C.child w i₀ ∈ N ∧ ∃ c₀,
          Real.sqrt ε ≤ |(C.mismatch e X₀ w i₀ c₀ : ℝ) / L| := by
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

/-- The good node estimate at an arbitrary base in the form `L^{jd} goodConst / ν^P` (also for
`j = 0`, where every point is neutral). -/
theorem mask_nodeFactor_good_bound' (he : e ∈ C.compatibleOrders) (hd : 0 < d) {L ε ν ξ : ℝ}
    (hL : 1 ≤ L) (hε : 0 < ε) (hν : 0 < ν) {P : ℕ} (hP : 2 ≤ P) {Q : Fin 2 → Multiplier d}
    {BQ : ℝ} (hBQ : ∀ η, ‖Q η‖ ≤ BQ) {M : ℤ} (hM : 0 ≤ M) (X₀ : C.Vtx → Fin d → ℤ)
    (a : Fin (Fintype.card C.Node)) :
    ∑ z ∈ C.groupSet e M a,
        (if C.IsNeutral e L ε (X₀ + C.grpVec (e a) z) (e a) then 0 else
          C.nodeFactor e L ε ν ξ Q (X₀ + C.grpVec (e a) z) (e a) ^ P) ≤
      L ^ (C.groupDeg e a * d) * (goodConst L ε ν P BQ M (C.groupDeg e a * d) / ν ^ P) := by
  have hL0 : 0 < L := by linarith
  have hBQ0 : 0 ≤ BQ := (norm_nonneg _).trans (hBQ 0)
  by_cases hj : C.groupDeg e a = 0
  · rw [sum_eq_zero fun z _ ↦ by simp [isNeutral_of_groupDeg_eq_zero (L := L) (ε := ε) hj _]]
    exact mul_nonneg (by positivity)
      (div_nonneg (goodConst_nonneg hL0 hν.le hBQ0 hM _) (by positivity))
  · refine (mask_nodeFactor_good_bound (ξ := ξ) he hd hL hε hν hP hBQ hM X₀ a).trans
      (le_of_eq ?_)
    simp only [goodConst]
    have hpowL : L ^ (C.groupDeg e a * d) = L ^ (C.groupDeg e a * d - 1) * L := by
      rw [← pow_succ]
      congr 1
      have : 1 ≤ C.groupDeg e a * d := Nat.one_le_iff_ne_zero.mpr
        (Nat.mul_ne_zero hj (by omega))
      omega
    rw [hpowL, div_pow]
    field_simp

/-! ### Masked node bounds -/

variable {blk : C.Node → Option (Fin 4)} {L ε : ℝ} {ν ξ : Fin 4 → ℝ} {Q : Fin 2 → Multiplier d}

/-- On the group of `𝔫` (of block `b`), the masked factor is the factor `nodeFactor` of eq. (3.13)
with damping `ν_b` and a frequency that does not depend on the group variable. -/
theorem maskFactor_add_grpVec_eq {a : Fin (Fintype.card C.Node)} {b : Fin 4}
    (hb : blk (e a) = some b) (X₀ : C.Vtx → Fin d → ℤ) (z : Fin 5 → Fin d → ℤ) :
    C.maskFactor e blk L ε ν ξ Q (X₀ + C.grpVec (e a) z) (e a) =
      C.nodeFactor e L ε (ν b) (ξ b - ε⁻¹ * C.maskRest (C.edgeEnum e) L blk X₀ e (e a)) Q
        (X₀ + C.grpVec (e a) z) (e a) := by
  rw [maskFactor_eq_nodeFactor hb, maskRest_add_grpVec]

/-- **Masked neutral node estimate** (the bound of Lemma 3.12 at every node, eq. (3.20)), at an
arbitrary base `X₀`: `∑_z A_𝔫^P ≤ L^{j_𝔫 d} C_tr / ν_b^P`. -/
theorem maskFactor_neutral_bound {a : Fin (Fintype.card C.Node)} {b : Fin 4}
    (hb : blk (e a) = some b) (hL : 1 ≤ L) (hν : 0 < ν b) {P : ℕ} (hP : 5 * d + 1 ≤ P) {BQ : ℝ}
    (hBQ : ∀ η, ‖Q η‖ ≤ BQ) {K : Fin 2 → ℝ≥0} (hK : ∀ η, LipschitzWith (K η) fun p ↦ Q η p)
    (hQint : ∀ η, Integrable fun p ↦ Q η p) (M : ℤ) (X₀ : C.Vtx → Fin d → ℤ) :
    ∑ z ∈ C.groupSet e M a, C.maskFactor e blk L ε ν ξ Q (X₀ + C.grpVec (e a) z) (e a) ^ P ≤
      L ^ (C.groupDeg e a * d) * C.neutralConst d P Q BQ K (e a) / ν b ^ P := by
  simp only [maskFactor_add_grpVec_eq hb]
  exact mask_nodeFactor_neutral_bound hL hν hP hBQ hK hQint M X₀ a

/-- **Masked good node estimate** (the good-node bound of Lemma 3.12, eq. (3.19)), at an arbitrary
base `X₀`:
`∑_z 1[𝔫 good] A_𝔫^P ≤ L^{j_𝔫 d} goodConst(ν_b) / ν_b^P`. -/
theorem maskFactor_good_bound (he : e ∈ C.compatibleOrders) (hd : 0 < d)
    {a : Fin (Fintype.card C.Node)} {b : Fin 4} (hb : blk (e a) = some b) (hL : 1 ≤ L)
    (hε : 0 < ε) (hν : 0 < ν b) {P : ℕ} (hP : 2 ≤ P) {BQ : ℝ} (hBQ : ∀ η, ‖Q η‖ ≤ BQ) {M : ℤ}
    (hM : 0 ≤ M) (X₀ : C.Vtx → Fin d → ℤ) :
    ∑ z ∈ C.groupSet e M a,
        (if C.IsNeutral e L ε (X₀ + C.grpVec (e a) z) (e a) then 0 else
          C.maskFactor e blk L ε ν ξ Q (X₀ + C.grpVec (e a) z) (e a) ^ P) ≤
      L ^ (C.groupDeg e a * d) * (goodConst L ε (ν b) P BQ M (C.groupDeg e a * d) / ν b ^ P) := by
  simp only [maskFactor_add_grpVec_eq hb]
  exact mask_nodeFactor_good_bound' he hd hL hε hν hP hBQ hM X₀ a

/-- **Pinned node**: the factor is `1`, so the conditional sum is the box count
`(2M+1)^{j d} = L^{j d} ((2M+1)/L)^{j d}`. -/
theorem maskFactor_pinned_sum {a : Fin (Fintype.card C.Node)} (hb : blk (e a) = none)
    (hL : 0 < L) {M : ℤ} (hM : 0 ≤ M) (P : ℕ) (X₀ : C.Vtx → Fin d → ℤ) :
    ∑ z ∈ C.groupSet e M a, C.maskFactor e blk L ε ν ξ Q (X₀ + C.grpVec (e a) z) (e a) ^ P =
      L ^ (C.groupDeg e a * d) * ((((2 * M + 1 : ℤ)) : ℝ) / L) ^ (C.groupDeg e a * d) := by
  simp only [maskFactor_of_none hb, one_pow, sum_const, nsmul_eq_mul, mul_one]
  rw [mask_card_groupSet hM, div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hL.ne')]

/-! ### The step bound of the iterated sum -/

/-- The factor `Φ_a(x)` of the masked iterated sum: `A_𝔫^P` at a pinned node `𝔫 = e(a)` (where it
is `1`), and `1[classification of 𝔫 at x is λ(𝔫)] A_𝔫^P` at a non-pinned node. -/
def maskPieceFactor (e : Fin (Fintype.card C.Node) ≃ C.Node) (blk : C.Node → Option (Fin 4))
    (L ε : ℝ) (ν ξ : Fin 4 → ℝ) (Q : Fin 2 → Multiplier d) (k : Fin d → ℤ)
    (lab : C.Node → Bool) (P : ℕ) (a : Fin (Fintype.card C.Node))
    (x : Fin (Fintype.card C.Node) → Fin 5 → Fin d → ℤ) : ℝ :=
  if blk (e a) = none ∨ (C.IsNeutral e L ε (C.assemble e x k) (e a) ↔ lab (e a) = true) then
    C.maskFactor e blk L ε ν ξ Q (C.assemble e x k) (e a) ^ P else 0

/-- The constant `c_a` of the node `e(a)`: `((2M+1)/L)^{j d}` if pinned; the neutral or good
constant over `ν_b^P` in block `b`. -/
def maskNodeConst (e : Fin (Fintype.card C.Node) ≃ C.Node) (blk : C.Node → Option (Fin 4))
    (L ε : ℝ) (ν : Fin 4 → ℝ) (P : ℕ) (Q : Fin 2 → Multiplier d) (BQ : ℝ) (K : Fin 2 → ℝ≥0)
    (M : ℤ) (lab : C.Node → Bool) (a : Fin (Fintype.card C.Node)) : ℝ :=
  match blk (e a) with
  | none => ((((2 * M + 1 : ℤ)) : ℝ) / L) ^ (C.groupDeg e a * d)
  | some b => (if lab (e a) then C.neutralConst d P Q BQ K (e a) else
      goodConst L ε (ν b) P BQ M (C.groupDeg e a * d)) / ν b ^ P

theorem maskPieceFactor_nonneg (k : Fin d → ℤ) (lab : C.Node → Bool) (P : ℕ)
    (a : Fin (Fintype.card C.Node)) (x : Fin (Fintype.card C.Node) → Fin 5 → Fin d → ℤ) :
    0 ≤ C.maskPieceFactor e blk L ε ν ξ Q k lab P a x := by
  unfold maskPieceFactor
  split_ifs
  · exact pow_nonneg (maskFactor_nonneg _ _) _
  · exact le_rfl

theorem maskNodeConst_nonneg (hL : 0 < L) (P : ℕ) {BQ : ℝ} (hBQ : 0 ≤ BQ) (K : Fin 2 → ℝ≥0)
    {M : ℤ} (hM : 0 ≤ M) (lab : C.Node → Bool) (a : Fin (Fintype.card C.Node))
    (hν : ∀ b, blk (e a) = some b → 0 < ν b) :
    0 ≤ C.maskNodeConst e blk L ε ν P Q BQ K M lab a := by
  unfold maskNodeConst
  split
  · exact pow_nonneg (FlowerCutRank.pinBox_nonneg hL hM) _
  · rename_i b hb
    have hνb := hν b hb
    split_ifs
    · exact div_nonneg (C.neutralConst_nonneg Q hBQ K _) (by positivity)
    · exact div_nonneg (goodConst_nonneg hL hνb.le hBQ hM _) (by positivity)

/-- **Triangular dependence**: `Φ_a(x)` depends only on the group variables `x_b`, `b ≥ a`. -/
theorem maskPieceFactor_congr (k : Fin d → ℤ) (lab : C.Node → Bool) (P : ℕ)
    (a : Fin (Fintype.card C.Node)) {x y : Fin (Fintype.card C.Node) → Fin 5 → Fin d → ℤ}
    (hxy : ∀ b, a ≤ b → x b = y b) :
    C.maskPieceFactor e blk L ε ν ξ Q k lab P a x =
      C.maskPieceFactor e blk L ε ν ξ Q k lab P a y := by
  have hag : C.AgreeFrom e (e.symm (e a)) (C.assemble e x k) (C.assemble e y k) := by
    rw [Equiv.symm_apply_apply]
    exact C.agreeFrom_assemble e fun b hb ↦ hxy b (Fin.le_def.mpr hb)
  unfold maskPieceFactor
  rw [maskFactor_congr hag]
  simp only [isNeutral_congr L ε hag]

/-- **The per-group bound** of the masked iterated sum, over an arbitrary translate `y + G_a` of the
group box: `∑_{z ∈ y + G_a} Φ_a(x[a ↦ z]) ≤ L^{j_a d} c_a`. -/
theorem maskPieceFactor_sum_le (he : e ∈ C.compatibleOrders) (hd : 0 < d) (hL : 1 ≤ L)
    (hε : 0 < ε) {P : ℕ} (hP : 5 * d + 1 ≤ P) {BQ : ℝ} (hBQ : ∀ η, ‖Q η‖ ≤ BQ)
    {K : Fin 2 → ℝ≥0} (hK : ∀ η, LipschitzWith (K η) fun p ↦ Q η p)
    (hQint : ∀ η, Integrable fun p ↦ Q η p) {M : ℤ} (hM : 0 ≤ M) (k : Fin d → ℤ)
    (lab : C.Node → Bool) (a : Fin (Fintype.card C.Node))
    (hν : ∀ b, blk (e a) = some b → 0 < ν b) (y : Fin 5 → Fin d → ℤ)
    (x : Fin (Fintype.card C.Node) → Fin 5 → Fin d → ℤ) :
    ∑ z ∈ C.maskShiftSet e y M a,
        C.maskPieceFactor e blk L ε ν ξ Q k lab P a (Function.update x a z) ≤
      L ^ (C.groupDeg e a * d) * C.maskNodeConst e blk L ε ν P Q BQ K M lab a := by
  classical
  have hL0 : 0 < L := by linarith
  rw [sum_maskShiftSet]
  set X₀ := C.assemble e (Function.update x a 0) k + C.grpVec (e a) y
  have hX : ∀ z, C.assemble e (Function.update x a (y + z)) k = X₀ + C.grpVec (e a) z :=
    fun z ↦ C.mask_assemble_update_add x a y z k
  simp only [maskPieceFactor, hX]
  rcases hb : blk (e a) with _ | b
  · -- pinned
    have hc : C.maskNodeConst e blk L ε ν P Q BQ K M lab a =
        ((((2 * M + 1 : ℤ)) : ℝ) / L) ^ (C.groupDeg e a * d) := by
      simp only [maskNodeConst, hb]
    simp only [true_or, ↓reduceIte]
    rw [maskFactor_pinned_sum hb hL0 hM P X₀, hc]
  · have hνb := hν b hb
    simp only [reduceCtorEq, false_or]
    by_cases hlab : lab (e a)
    · have hc : C.maskNodeConst e blk L ε ν P Q BQ K M lab a =
          C.neutralConst d P Q BQ K (e a) / ν b ^ P := by
        simp only [maskNodeConst, hb, hlab, ↓reduceIte]
      calc ∑ z ∈ C.groupSet e M a,
            (if (C.IsNeutral e L ε (X₀ + C.grpVec (e a) z) (e a) ↔ lab (e a) = true) then
              C.maskFactor e blk L ε ν ξ Q (X₀ + C.grpVec (e a) z) (e a) ^ P else 0)
          ≤ ∑ z ∈ C.groupSet e M a,
              C.maskFactor e blk L ε ν ξ Q (X₀ + C.grpVec (e a) z) (e a) ^ P := by
            refine sum_le_sum fun z _ ↦ ?_
            split_ifs
            · exact le_rfl
            · exact pow_nonneg (maskFactor_nonneg _ _) _
        _ ≤ L ^ (C.groupDeg e a * d) * C.neutralConst d P Q BQ K (e a) / ν b ^ P :=
            maskFactor_neutral_bound hb hL hνb hP hBQ hK hQint M X₀
        _ = L ^ (C.groupDeg e a * d) * C.maskNodeConst e blk L ε ν P Q BQ K M lab a := by
            rw [hc]
            ring
    · have hc : C.maskNodeConst e blk L ε ν P Q BQ K M lab a =
          goodConst L ε (ν b) P BQ M (C.groupDeg e a * d) / ν b ^ P := by
        simp only [maskNodeConst, hb, hlab, Bool.false_eq_true, ↓reduceIte]
      have hΦ : ∀ z, (if (C.IsNeutral e L ε (X₀ + C.grpVec (e a) z) (e a) ↔
          lab (e a) = true) then
            C.maskFactor e blk L ε ν ξ Q (X₀ + C.grpVec (e a) z) (e a) ^ P else 0) =
          if C.IsNeutral e L ε (X₀ + C.grpVec (e a) z) (e a) then 0 else
            C.maskFactor e blk L ε ν ξ Q (X₀ + C.grpVec (e a) z) (e a) ^ P := by
        intro z
        simp only [hlab, Bool.false_eq_true, iff_false]
        by_cases h : C.IsNeutral e L ε (X₀ + C.grpVec (e a) z) (e a) <;> simp [h]
      rw [sum_congr rfl fun z _ ↦ hΦ z, hc]
      exact maskFactor_good_bound he hd hb hL hε hνb (by omega) hBQ hM X₀

/-- **The pinned constants**: if at most `p` nodes are pinned and
`M = (2n+1)⌈RL⌉`, then `∏_{pinned a} c_a ≤ (7(R+1))^{4pd} (2^{4pd})^n`; with `p = 2` this is
`(Λn)^{8d} ≤ Λ'^n`, with `p = 4` it is `(Λn)^{16d} ≤ Λ'^n`. -/
theorem prod_pinned_maskNodeConst_le (he : e ∈ C.compatibleOrders) (hL : 1 ≤ L) {R : ℝ}
    (hR : 0 ≤ R) {n : ℕ} (hn : 1 ≤ n) {p : ℕ}
    (hpin : (univ.filter fun a : Fin (Fintype.card C.Node) ↦ blk (e a) = none).card ≤ p)
    (P : ℕ) (BQ : ℝ) (K : Fin 2 → ℝ≥0) (lab : C.Node → Bool) :
    ∏ a ∈ univ.filter (fun a : Fin (Fintype.card C.Node) ↦ blk (e a) = none),
        C.maskNodeConst e blk L ε ν P Q BQ K ((2 * (n : ℤ) + 1) * ⌈R * L⌉) lab a ≤
      (7 * (R + 1)) ^ (4 * p * d) * ((2 : ℝ) ^ (4 * p * d)) ^ n := by
  have hL0 : 0 < L := by linarith
  have hM : (0 : ℤ) ≤ (2 * (n : ℤ) + 1) * ⌈R * L⌉ :=
    mul_nonneg (by omega) (Int.ceil_nonneg (mul_nonneg hR hL0.le))
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc1 : 1 ≤ 7 * (R + 1) * (n : ℝ) := by nlinarith
  calc ∏ a ∈ univ.filter (fun a : Fin (Fintype.card C.Node) ↦ blk (e a) = none),
        C.maskNodeConst e blk L ε ν P Q BQ K ((2 * (n : ℤ) + 1) * ⌈R * L⌉) lab a
      ≤ ∏ a ∈ univ.filter (fun a : Fin (Fintype.card C.Node) ↦ blk (e a) = none),
          (7 * (R + 1) * (n : ℝ)) ^ (C.groupDeg e a * d) := by
        refine prod_le_prod₀ (fun a ha ↦ ?_) fun a ha ↦ ?_
        · have hb := (mem_filter.mp ha).2
          simp only [maskNodeConst, hb]
          exact pow_nonneg (FlowerCutRank.pinBox_nonneg hL0 hM) _
        · have hb := (mem_filter.mp ha).2
          simp only [maskNodeConst, hb]
          exact pow_le_pow_left₀ (FlowerCutRank.pinBox_nonneg hL0 hM)
            (FlowerCutRank.pinBox_le hL hR hn) _
    _ ≤ (7 * (R + 1) * (n : ℝ)) ^ (4 * p * d) :=
        FlowerCutRank.prod_pinned_le hc1 _ _ (fun a _ ↦ mask_groupDeg_le_four he a) hpin d
    _ ≤ (7 * (R + 1)) ^ (4 * p * d) * ((2 : ℝ) ^ (4 * p * d)) ^ n :=
        FlowerCutRank.mul_pow_le_pow_mul_two_pow (by positivity) n _

/-! ### Consumption check: the masked iterated sum over a family with one unbounded leaf -/

/-- **The masked family sum** (the flower analogue of `piece_sum_pow_le`): let `S`
be a set of decorations of output `k` whose distinguished positive leaf `p₀` carries the fixed
momentum `k₀` (in the flower setting `κ(𝔣₀) = k_𝔣` or `κ(𝔣₁) = -k_𝔣`), whose other positive-leaf
momenta are bounded by `M₀`, and whose non-pinned classification is `λ`. Then
`∑_{κ ∈ S} ∏_𝔫 A_𝔫(κ)^P ≤ L^{2nd} ∏_a c_a`, with the masked constants of `maskNodeConst` at
`M = (2n+1)M₀`. No bound on `k₀` is needed. -/
theorem maskPiece_sum_pow_le (he : e ∈ C.compatibleOrders) (hd : 0 < d) (hL : 1 ≤ L)
    (hε : 0 < ε) {P : ℕ} (hP : 5 * d + 1 ≤ P) {BQ : ℝ} (hBQ : ∀ η, ‖Q η‖ ≤ BQ)
    {K : Fin 2 → ℝ≥0} (hK : ∀ η, LipschitzWith (K η) fun p ↦ Q η p)
    (hQint : ∀ η, Integrable fun p ↦ Q η p) {M₀ : ℤ} (hM₀ : 0 ≤ M₀) (k : Fin d → ℤ)
    (lab : C.Node → Bool) (hν : ∀ w b, blk w = some b → 0 < ν b) (p₀ : C.PosLeaf)
    (k₀ : Fin d → ℤ) (S : Finset (C.Decorations d k))
    (hS : ∀ κ ∈ S, κ.1 p₀ = k₀ ∧ (∀ p, p ≠ p₀ → ∀ j, |κ.1 p j| ≤ M₀) ∧
      ∀ w, blk w ≠ none → (C.IsNeutral e L ε (C.vtxWave κ.1) w ↔ lab w = true)) :
    ∑ κ ∈ S, ∏ w, C.maskFactor e blk L ε ν ξ Q (C.vtxWave κ.1) w ^ P ≤
      L ^ (2 * Fintype.card C.Node * d) *
        ∏ a, C.maskNodeConst e blk L ε ν P Q BQ K ((2 * Fintype.card C.Node + 1) * M₀) lab a := by
  classical
  have hL0 : 0 < L := by linarith
  have hBQ0 : 0 ≤ BQ := (norm_nonneg _).trans (hBQ 0)
  set M : ℤ := (2 * Fintype.card C.Node + 1) * M₀ with hMdef
  have hM : 0 ≤ M := mul_nonneg (by positivity) hM₀
  set G : Fin (Fintype.card C.Node) → Finset (Fin 5 → Fin d → ℤ) :=
    fun a ↦ C.maskShiftSet e (C.maskShift e p₀ k₀ a) M a
  -- (a) the value at the group variables of a decoration
  have hval : ∀ κ ∈ S, ∏ w, C.maskFactor e blk L ε ν ξ Q (C.vtxWave κ.1) w ^ P =
      ∏ a, C.maskPieceFactor e blk L ε ν ξ Q k lab P a (C.decCoords e κ.1) := by
    intro κ hκ
    have hlab := (hS κ hκ).2.2
    have hw : ∀ v, C.coordWave (C.edgeEnum e) (C.assemble e (C.decCoords e κ.1) k) v =
        C.coordWave (C.edgeEnum e) (C.vtxWave κ.1) v := fun v ↦ by
      rw [C.coordWave_assemble_decCoords e (vtxWave_rootL_of_mem C κ), coordWave_vtxWave]
    rw [← Equiv.prod_comp e]
    refine prod_congr rfl fun a _ ↦ ?_
    have hcond : blk (e a) = none ∨
        (C.IsNeutral e L ε (C.assemble e (C.decCoords e κ.1) k) (e a) ↔ lab (e a) = true) := by
      by_cases hb : blk (e a) = none
      · exact Or.inl hb
      · exact Or.inr ((isNeutral_congr_wave hw (e a)).trans (hlab (e a) hb))
    unfold maskPieceFactor
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h, maskFactor_congr_wave hw]
  -- (b) enlargement to the product of the translated boxes
  have hinj : Set.InjOn (fun κ : C.Decorations d k ↦ C.decCoords e κ.1) S := by
    intro κ _ κ' _ h
    exact Subtype.ext (C.decCoords_injective e (vtxWave_rootL_of_mem C κ)
      (vtxWave_rootL_of_mem C κ') h)
  have hsub : S.image (fun κ ↦ C.decCoords e κ.1) ⊆ Fintype.piFinset G := by
    intro x hx
    obtain ⟨κ, hκ, rfl⟩ := mem_image.mp hx
    rw [Fintype.mem_piFinset]
    intro a
    have h := C.decCoords_mem_maskShiftSet (e := e) (hS κ hκ).2.1 hM₀ a
    rw [(hS κ hκ).1] at h
    exact h
  have hbox : ∑ κ ∈ S, ∏ w, C.maskFactor e blk L ε ν ξ Q (C.vtxWave κ.1) w ^ P ≤
      ∑ x ∈ Fintype.piFinset G, ∏ a, C.maskPieceFactor e blk L ε ν ξ Q k lab P a x := by
    rw [sum_congr rfl hval,
      ← sum_image (f := fun x ↦ ∏ a, C.maskPieceFactor e blk L ε ν ξ Q k lab P a x) hinj]
    exact sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦
      prod_nonneg fun a _ ↦ maskPieceFactor_nonneg _ _ _ _ _
  -- (c) the iterated sum
  have hiter := sum_prod_le_of_triangular (Fintype.card C.Node) G
    (C.maskPieceFactor e blk L ε ν ξ Q k lab P)
    (fun a ↦ L ^ (C.groupDeg e a * d) * C.maskNodeConst e blk L ε ν P Q BQ K M lab a)
    (fun a x ↦ maskPieceFactor_nonneg _ _ _ _ _)
    (fun a ↦ mul_nonneg (by positivity)
      (maskNodeConst_nonneg hL0 P hBQ0 K hM lab a fun b hb ↦ hν _ b hb))
    (fun a x y hxy ↦ maskPieceFactor_congr k lab P a hxy)
    (fun a x _ ↦ maskPieceFactor_sum_le he hd hL hε hP hBQ hK hQint hM k lab a
      (fun b hb ↦ hν _ b hb) _ x)
  refine hbox.trans (hiter.trans (le_of_eq ?_))
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, ← sum_mul, sum_groupDeg hd he]

end Couple

end WaveTurbulence
