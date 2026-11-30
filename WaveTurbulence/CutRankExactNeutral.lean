/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.CutRankExactCoords
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Good and neutral nodes with the Euclidean threshold

This file formalizes the good/neutral classification of Definition 3.9 of the paper, the second
part of Lemma 3.11 (properties of neutral nodes), and the good-node count of the proof of
Lemma 3.12 (local resolvent bounds) for this classification.

* `Couple.IsGoodAt e L ε X 𝔫`: the node has positive degree, and `H_𝔫 ≠ 0` or
  `|ℓ_𝔫| ≥ ε^{1/2}` (Euclidean norm of `ℓ_𝔫 ∈ (ℝ^d)^{j_𝔫}`). `Couple.IsNeutralAt` is its negation;
  in particular degree-zero nodes are neutral.
* `isNeutralAt_iff`: a node is neutral iff it has degree zero, or it is degenerate and
  `∑_u |G_u|² < ε`.
* `exists_neutral_pairs`: a neutral node has `j_𝔫 ≤ 2` and `j_𝔫` disjoint opposite-sign child
  pairs `(u, v)` with `|K_C(u)(κ) + K_C(v)(κ)| < ε^{1/2}`.
* `good_node_boundE`: the good-node estimate for the Euclidean classification, obtained from the
  coordinatewise estimate `good_node_bound` by rescaling `(ε, ν, ξ) ↦ (ε/(5d), 5dν, 5dξ)`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree Finset Torus

namespace Couple

variable {C : Couple} {d : ℕ} {e : Fin (Fintype.card C.Node) ≃ C.Node}

variable (C e) in
/-- The degree `j_𝔫` of a node: its number of free children. -/
def nodeDeg (w : C.Node) : ℕ :=
  (univ.filter fun i : Fin 5 ↦ C.child w i ∈ C.freeSet (C.edgeEnum e)).card

theorem sqNorm_nonneg' (x : Fin d → ℝ) : 0 ≤ sqNorm x :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

theorem sqNorm_mismatch_le_sum (L : ℝ) (X : C.Vtx → Fin d → ℤ) {w : C.Node}
    (u : C.FreeChild e w) : sqNorm (freq L (C.mismatch e X w u.1)) ≤
      ∑ u' : C.FreeChild e w, sqNorm (freq L (C.mismatch e X w u'.1)) :=
  single_le_sum (f := fun u' : C.FreeChild e w ↦ sqNorm (freq L (C.mismatch e X w u'.1)))
    (fun _ _ ↦ sqNorm_nonneg' _) (mem_univ u)

theorem groupDeg_eq_nodeDeg (a : Fin (Fintype.card C.Node)) :
    C.groupDeg e a = C.nodeDeg e (e a) := rfl

theorem card_freeChild (w : C.Node) : Fintype.card (C.FreeChild e w) = C.nodeDeg e w := by
  rw [Fintype.card_subtype]
  rfl

variable (C e) in
/-- **Good node** (Definition 3.9): a node of positive degree with `H_𝔫 ≠ 0` or
`|ℓ_𝔫| ≥ ε^{1/2}`, where `|ℓ_𝔫| = (∑_u |ℓ_{𝔫,u}|²)^{1/2}`. -/
def IsGoodAt (L ε : ℝ) (X : C.Vtx → Fin d → ℤ) (w : C.Node) : Prop :=
  0 < C.nodeDeg e w ∧
    (C.phaseH e w ≠ 0 ∨ ε ^ (1 / 2 : ℝ) ≤ Real.sqrt (∑ u, sqNorm (C.phaseSlope e L X w u)))

variable (C e) in
/-- **Neutral node** (Definition 3.9): a node that is not good. Degree-zero nodes are neutral. -/
def IsNeutralAt (L ε : ℝ) (X : C.Vtx → Fin d → ℤ) (w : C.Node) : Prop :=
  ¬C.IsGoodAt e L ε X w

open Classical in
noncomputable instance (L ε : ℝ) (X : C.Vtx → Fin d → ℤ) (w : C.Node) :
    Decidable (C.IsNeutralAt e L ε X w) :=
  Classical.dec _

theorem isNeutralAt_of_nodeDeg_eq_zero {L ε : ℝ} {w : C.Node} (h : C.nodeDeg e w = 0)
    (X : C.Vtx → Fin d → ℤ) : C.IsNeutralAt e L ε X w := fun hg ↦ by
  have := hg.1
  omega

theorem notMem_freeSet_of_nodeDeg_eq_zero {w : C.Node} (h : C.nodeDeg e w = 0) (i : Fin 5) :
    C.child w i ∉ C.freeSet (C.edgeEnum e) := by
  intro hi
  have : 0 < C.nodeDeg e w := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  omega

theorem isDeg_of_nodeDeg_eq_zero {w : C.Node} (h : C.nodeDeg e w = 0) : C.IsDeg e w :=
  ⟨fun i _ hi ↦ absurd hi (notMem_freeSet_of_nodeDeg_eq_zero h i),
    fun i hi ↦ absurd hi (notMem_freeSet_of_nodeDeg_eq_zero h i)⟩

/-- **Characterization of neutral nodes**: degree zero, or degenerate with `∑_u |G_u|² < ε`. -/
theorem isNeutralAt_iff (he : e ∈ C.compatibleOrders) {L ε : ℝ}
    (X : C.Vtx → Fin d → ℤ) (w : C.Node) :
    C.IsNeutralAt e L ε X w ↔ C.nodeDeg e w = 0 ∨
      (C.IsDeg e w ∧ ∑ u : C.FreeChild e w, sqNorm (freq L (C.mismatch e X w u.1)) < ε) := by
  rw [IsNeutralAt, IsGoodAt, ← Real.sqrt_eq_rpow]
  constructor
  · intro h
    by_cases h0 : C.nodeDeg e w = 0
    · exact Or.inl h0
    · right
      push Not at h
      obtain ⟨hH, hS⟩ := h (Nat.pos_of_ne_zero h0)
      have hdeg := (phaseH_eq_zero_iff he w).mp hH
      refine ⟨hdeg, ?_⟩
      rw [sum_sqNorm_phaseSlope_of_isDeg he L hdeg X] at hS
      exact (Real.sqrt_lt_sqrt_iff (sum_nonneg fun _ _ ↦ sqNorm_nonneg' _)).mp hS
  · rintro (h0 | ⟨hdeg, hS⟩) hg
    · have := hg.1
      omega
    · rcases hg.2 with hH | hS'
      · exact hH ((phaseH_eq_zero_iff he w).mpr hdeg)
      · rw [sum_sqNorm_phaseSlope_of_isDeg he L hdeg X] at hS'
        exact absurd hS' (not_le.mpr (Real.sqrt_lt_sqrt
          (sum_nonneg fun _ _ ↦ sqNorm_nonneg' _) hS))

theorem isDeg_of_isNeutralAt (he : e ∈ C.compatibleOrders) {L ε : ℝ}
    {X : C.Vtx → Fin d → ℤ} {w : C.Node} (h : C.IsNeutralAt e L ε X w) : C.IsDeg e w := by
  rcases (isNeutralAt_iff he X w).mp h with h0 | ⟨hdeg, -⟩
  · exact isDeg_of_nodeDeg_eq_zero h0
  · exact hdeg

/-- The classification depends only on the coordinates at and after the node. -/
theorem isNeutralAt_congr (he : e ∈ C.compatibleOrders) {L ε : ℝ} {w : C.Node}
    {X Y : C.Vtx → Fin d → ℤ} (h : C.AgreeFrom e (e.symm w) X Y) :
    C.IsNeutralAt e L ε X w ↔ C.IsNeutralAt e L ε Y w := by
  simp only [isNeutralAt_iff he, mismatch_congr h]

/-- The classification does not depend on the group of the node itself. -/
theorem isNeutralAt_add_grpVec (he : e ∈ C.compatibleOrders) {L ε : ℝ}
    {w : C.Node} (X : C.Vtx → Fin d → ℤ) (z : Fin 5 → Fin d → ℤ) :
    C.IsNeutralAt e L ε (X + C.grpVec w z) w ↔ C.IsNeutralAt e L ε X w := by
  rw [isNeutralAt_iff he, isNeutralAt_iff he]
  constructor
  · rintro (h0 | ⟨hdeg, hS⟩)
    · exact Or.inl h0
    · refine Or.inr ⟨hdeg, ?_⟩
      have hm : ∀ u : C.FreeChild e w, C.mismatch e (X + C.grpVec w z) w u.1 =
          C.mismatch e X w u.1 := fun u ↦ mismatch_add_grpVec he hdeg u.2 X z
      rw [sum_congr rfl fun u _ ↦ by rw [hm u]] at hS
      exact hS
  · rintro (h0 | ⟨hdeg, hS⟩)
    · exact Or.inl h0
    · refine Or.inr ⟨hdeg, ?_⟩
      have hm : ∀ u : C.FreeChild e w, C.mismatch e (X + C.grpVec w z) w u.1 =
          C.mismatch e X w u.1 := fun u ↦ mismatch_add_grpVec he hdeg u.2 X z
      rw [sum_congr rfl fun u _ ↦ by rw [hm u]]
      exact hS

theorem isNeutralAt_congr_wave (he : e ∈ C.compatibleOrders) {L ε : ℝ}
    {X Y : C.Vtx → Fin d → ℤ}
    (h : ∀ v, C.coordWave (C.edgeEnum e) X v = C.coordWave (C.edgeEnum e) Y v) (w : C.Node) :
    C.IsNeutralAt e L ε X w ↔ C.IsNeutralAt e L ε Y w := by
  have hm : ∀ i, C.mismatch e X w i = C.mismatch e Y w i := fun i ↦ by
    simp only [mismatch, h]
  rw [isNeutralAt_iff he, isNeutralAt_iff he]
  simp only [hm]

theorem sq_le_sqNorm (x : Fin d → ℝ) (j : Fin d) : x j ^ 2 ≤ sqNorm x :=
  single_le_sum (f := fun j ↦ x j ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ j)

/-- The Euclidean neutrality implies the coordinatewise one. -/
theorem isNeutral_of_isNeutralAt (he : e ∈ C.compatibleOrders) {L ε : ℝ}
    {X : C.Vtx → Fin d → ℤ} {w : C.Node} (h : C.IsNeutralAt e L ε X w) :
    C.IsNeutral e L ε X w := by
  rcases (isNeutralAt_iff he X w).mp h with h0 | ⟨hdeg, hS⟩
  · exact ⟨isDeg_of_nodeDeg_eq_zero h0,
      fun i hi ↦ absurd hi (notMem_freeSet_of_nodeDeg_eq_zero h0 i)⟩
  · refine ⟨hdeg, fun i hi j ↦ ?_⟩
    have h1 : sqNorm (freq L (C.mismatch e X w i)) < ε :=
      lt_of_le_of_lt (sqNorm_mismatch_le_sum L X (⟨i, hi⟩ : C.FreeChild e w)) hS
    have h2 := (sq_le_sqNorm (freq L (C.mismatch e X w i)) j).trans_lt h1
    rw [← Real.sqrt_lt_sqrt_iff (sq_nonneg _), Real.sqrt_sq_eq_abs] at h2
    simpa [freq] using h2

/-- The coordinatewise neutrality at `ε/(5d)` implies the Euclidean one at `ε`. -/
theorem isNeutralAt_of_isNeutral (he : e ∈ C.compatibleOrders) (hd : 0 < d) {L ε : ℝ}
    {X : C.Vtx → Fin d → ℤ} {w : C.Node}
    (h : C.IsNeutral e L (ε / (5 * d)) X w) : C.IsNeutralAt e L ε X w := by
  rw [isNeutralAt_iff he]
  by_cases h0 : C.nodeDeg e w = 0
  · exact Or.inl h0
  right
  refine ⟨h.1, ?_⟩
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hterm : ∀ u : C.FreeChild e w, ∀ j : Fin d,
      (freq L (C.mismatch e X w u.1) j) ^ 2 < ε / (5 * d) := by
    intro u j
    have := h.2 u.1 u.2 j
    rw [← Real.sqrt_lt_sqrt_iff (sq_nonneg _), Real.sqrt_sq_eq_abs]
    simpa [freq] using this
  have hne : (univ : Finset (C.FreeChild e w)).Nonempty := by
    rw [univ_nonempty_iff]
    obtain ⟨i, hi⟩ := card_pos.mp (Nat.pos_of_ne_zero h0)
    exact ⟨⟨i, (mem_filter.mp hi).2⟩⟩
  have hjd : (univ : Finset (Fin d)).Nonempty := univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩
  have hu : ∀ u : C.FreeChild e w, sqNorm (freq L (C.mismatch e X w u.1)) < d * (ε / (5 * d)) := by
    intro u
    unfold sqNorm
    calc ∑ j, freq L (C.mismatch e X w u.1) j ^ 2 < ∑ _j : Fin d, ε / (5 * d) :=
          sum_lt_sum_of_nonempty hjd fun j _ ↦ hterm u j
      _ = d * (ε / (5 * d)) := by simp
  calc ∑ u : C.FreeChild e w, sqNorm (freq L (C.mismatch e X w u.1))
      < ∑ _u : C.FreeChild e w, (d * (ε / (5 * d)) : ℝ) :=
        sum_lt_sum_of_nonempty hne fun u _ ↦ hu u
    _ = (C.nodeDeg e w : ℝ) * (d * (ε / (5 * d))) := by
        rw [sum_const, card_univ, card_freeChild, nsmul_eq_mul]
    _ ≤ 5 * (d * (ε / (5 * d))) := by
        obtain ⟨u₀⟩ := univ_nonempty_iff.mp hne
        have hpos : 0 ≤ ε / (5 * d) := (sq_nonneg _).trans (hterm u₀ ⟨0, hd⟩).le
        have : C.nodeDeg e w ≤ 5 := by
          simpa [nodeDeg, card_univ, Fintype.card_fin] using card_filter_le (univ : Finset (Fin 5))
            (fun i ↦ C.child w i ∈ C.freeSet (C.edgeEnum e))
        have h5 : (C.nodeDeg e w : ℝ) ≤ 5 := by exact_mod_cast this
        exact mul_le_mul_of_nonneg_right h5 (mul_nonneg hd'.le hpos)
    _ = ε := by field_simp

/-! ### The neutral pairs -/

/-- **Neutral nodes** (Lemma 3.11, second part): a neutral node has `j_𝔫 ≤ 2` and admits `j_𝔫`
disjoint opposite-sign child pairs `(u, v)` with `|K_C(u)(κ) + K_C(v)(κ)| < ε^{1/2}`; the pairs
constructed are the free children with their partners. -/
theorem exists_neutral_pairs (he : e ∈ C.compatibleOrders) {L ε : ℝ}
    (κ : C.Decoration d) {w : C.Node} (h : C.IsNeutralAt e L ε (C.vtxWave κ) w) :
    C.nodeDeg e w ≤ 2 ∧ ∃ S : Finset (Fin 5 × Fin 5), S.card = C.nodeDeg e w ∧
      (∀ p ∈ S, p.1 ≠ p.2 ∧
        (C.vtxSign (C.child w p.1) : ℤ) = -(C.vtxSign (C.child w p.2) : ℤ) ∧
        Real.sqrt (sqNorm (freq L (C.vtxWave κ (C.child w p.1) + C.vtxWave κ (C.child w p.2)))) <
          ε ^ (1 / 2 : ℝ)) ∧
      ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
        p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
  have hdeg := isDeg_of_isNeutralAt he h
  have hle2 : C.nodeDeg e w ≤ 2 := by
    have := groupDeg_le_two_of_isDeg he (a := e.symm w) (by rw [Equiv.apply_symm_apply]; exact hdeg)
    rwa [groupDeg_eq_nodeDeg, Equiv.apply_symm_apply] at this
  refine ⟨hle2, (univ.filter fun i : Fin 5 ↦ C.child w i ∈ C.freeSet (C.edgeEnum e)).image
    fun i ↦ (i, C.partner e w i), ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ fun i j h ↦ (Prod.mk.inj h).1]
    rfl
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    have hi' := (mem_filter.mp hi).2
    refine ⟨(partner_spec he hi').1.symm, (by rw [hdeg.2 i hi', neg_neg]), ?_⟩
    rw [← Real.sqrt_eq_rpow]
    refine Real.sqrt_lt_sqrt (sqNorm_nonneg' _) ?_
    rcases (isNeutralAt_iff he _ w).mp h with h0 | ⟨-, hS⟩
    · exact absurd hi' (notMem_freeSet_of_nodeDeg_eq_zero h0 i)
    · have hval : C.mismatch e (C.vtxWave κ) w i =
          C.vtxWave κ (C.child w i) + C.vtxWave κ (C.child w (C.partner e w i)) := by
        simp only [mismatch, coordWave_vtxWave]
      rw [← hval]
      exact lt_of_le_of_lt (sqNorm_mismatch_le_sum L (C.vtxWave κ)
        (⟨i, hi'⟩ : C.FreeChild e w)) hS
  · intro p hp q hq hpq
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    obtain ⟨i', hi'', rfl⟩ := mem_image.mp hq
    have h1 := (mem_filter.mp hi).2
    have h2 := (mem_filter.mp hi'').2
    have hne : i ≠ i' := fun h' ↦ hpq (by rw [h'])
    refine ⟨hne, fun h' ↦ (partner_spec he h2).2.1 ?_,
      fun h' ↦ (partner_spec he h1).2.1 ?_, hdeg.1 i i' h1 h2 hne⟩
    · have h'' : i = C.partner e w i' := h'
      rw [← h'']
      exact h1
    · have h'' : C.partner e w i = i' := h'
      rw [h'']
      exact h2

/-! ### The good-node estimate for the Euclidean classification -/

/-- Rescaling the resolvent factor. -/
theorem nodeFactor_rescale {L ε ν ξ c : ℝ} (hc : 0 < c) (hε : ε ≠ 0) (Q : Fin 2 → Multiplier d)
    (X : C.Vtx → Fin d → ℤ) (w : C.Node) :
    C.nodeFactor e L ε ν ξ Q X w = c * C.nodeFactor e L (ε / c) (c * ν) (c * ξ) Q X w := by
  unfold nodeFactor
  have hden : ((c * ν : ℝ) : ℂ) - Complex.I *
      ((c * ξ + (ε / c)⁻¹ * C.coordTail (C.edgeEnum e) L X e w : ℝ) : ℂ) =
      (c : ℂ) * ((ν : ℂ) - Complex.I *
        ((ξ + ε⁻¹ * C.coordTail (C.edgeEnum e) L X e w : ℝ) : ℂ)) := by
    have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    push_cast
    field_simp
  rw [hden, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
  field_simp

/-- **Good node estimate, Euclidean classification**: summing over the group variables at
which `𝔫 = e(a)` is good,
`∑_z A_𝔫^P ≤ 2^{P+1} B_Q^P (4M+1)^{jd-1} (4L√(νε) + √(5d) νL√ε + 2) / ν^P`. -/
theorem good_node_boundE (he : e ∈ C.compatibleOrders) (hd : 0 < d) {L ε ν ξ : ℝ}
    (hL : 1 ≤ L) (hε : 0 < ε) (hν : 0 < ν) {P : ℕ} (hP : 2 ≤ P) {Q : Fin 2 → Multiplier d}
    {BQ : ℝ} (hBQ : ∀ η, ‖Q η‖ ≤ BQ) {M : ℤ} (hM : 0 ≤ M)
    (x : Fin (Fintype.card C.Node) → Fin 5 → Fin d → ℤ) (a : Fin (Fintype.card C.Node))
    (k : Fin d → ℤ) :
    ∑ z ∈ C.groupSet e M a,
        (if C.IsNeutralAt e L ε (C.assemble e (Function.update x a z) k) (e a) then 0 else
          C.nodeFactor e L ε ν ξ Q (C.assemble e (Function.update x a z) k) (e a) ^ P) ≤
      BQ ^ P * (2 ^ (P + 1) * (((4 * M + 1 : ℤ) : ℝ) ^ (C.groupDeg e a * d - 1) *
        (4 * L * Real.sqrt (ν * ε) + Real.sqrt (5 * d) * ν * L * Real.sqrt ε + 2)) / ν ^ P) := by
  set c : ℝ := 5 * d with hcdef
  have hc : 0 < c := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  have hcε : 0 < ε / c := div_pos hε hc
  have hcν : 0 < c * ν := mul_pos hc hν
  have hpt : ∀ z, (if C.IsNeutralAt e L ε (C.assemble e (Function.update x a z) k) (e a) then 0
      else C.nodeFactor e L ε ν ξ Q (C.assemble e (Function.update x a z) k) (e a) ^ P) ≤
      c ^ P * (if C.IsNeutral e L (ε / c) (C.assemble e (Function.update x a z) k) (e a) then 0
        else C.nodeFactor e L (ε / c) (c * ν) (c * ξ) Q
          (C.assemble e (Function.update x a z) k) (e a) ^ P) := by
    intro z
    by_cases hN : C.IsNeutralAt e L ε (C.assemble e (Function.update x a z) k) (e a)
    · simp only [hN, ↓reduceIte]
      split_ifs
      · simp
      · exact mul_nonneg (by positivity) (pow_nonneg (nodeFactor_nonneg _ _ _ _ _ _ _) _)
    · have hN' : ¬C.IsNeutral e L (ε / c) (C.assemble e (Function.update x a z) k) (e a) :=
        fun h' ↦ hN (isNeutralAt_of_isNeutral he hd h')
      simp only [hN, hN', ↓reduceIte]
      rw [nodeFactor_rescale hc hε.ne', mul_pow]
  have hgood := good_node_bound (ξ := c * ξ) (P := P) he hd hL hcε hcν hP hBQ hM x a k
  calc _ ≤ ∑ z ∈ C.groupSet e M a, c ^ P * (if C.IsNeutral e L (ε / c)
          (C.assemble e (Function.update x a z) k) (e a) then 0
        else C.nodeFactor e L (ε / c) (c * ν) (c * ξ) Q
          (C.assemble e (Function.update x a z) k) (e a) ^ P) := sum_le_sum fun z _ ↦ hpt z
    _ = c ^ P * ∑ z ∈ C.groupSet e M a, (if C.IsNeutral e L (ε / c)
          (C.assemble e (Function.update x a z) k) (e a) then 0
        else C.nodeFactor e L (ε / c) (c * ν) (c * ξ) Q
          (C.assemble e (Function.update x a z) k) (e a) ^ P) := by rw [mul_sum]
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

end Couple

end WaveTurbulence
