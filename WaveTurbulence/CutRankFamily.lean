/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.CutRankNodeBounds
public import WaveTurbulence.TriangularSum
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The good-family estimate

This file contains the Hölder step on the fibre in the proof of Lemma 3.13 (global resolvent
bound) of the paper, which leads to the good-node family bound (3.26).

Fix a couple `C`, a compatible order with enumeration `e`, and a labelling `λ` of the nodes
(`λ 𝔫 = true` for neutral). The piece `𝒟^λ` consists of the supported decorations of output `k`
whose neutral nodes are exactly those labelled neutral.
* `sum_groupDeg`: `∑_𝔫 j_𝔫 = 2n` (the degree counting identity (3.10) of Proposition 3.5).
* `piece_sum_pow_le`: `∑_{κ ∈ 𝒟^λ} ∏_𝔫 A_𝔫(κ)^P ≤ L^{2nd} ∏_a c_a`. Here `c_a` is the neutral
  bound `C_tr/ν^P` or the good bound `G_a/ν^P` of the node `e(a)`. The proof enlarges the piece to
  the product of the group boxes and sums the groups in the order `<'`.
* `piece_holder`: `F_λ^P ≤ ((2R+3)^{2nd})^{P-1} ∏_a c_a`, where
  `F_λ = L^{-2nd} ∑_{κ ∈ 𝒟^λ} ∏_𝔫 A_𝔫(κ)`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree Finset Torus MeasureTheory
open scoped NNReal

namespace Couple

variable {C : Couple} {d : ℕ} {e : Fin (Fintype.card C.Node) ≃ C.Node}

/-- `∑_𝔫 j_𝔫 = 2n`. -/
theorem sum_groupDeg (hd : 0 < d) (he : e ∈ C.compatibleOrders) :
    ∑ a, C.groupDeg e a = 2 * Fintype.card C.Node := by
  classical
  have hspec := C.freeSet_spec d hd (C.edgeEnum e)
  obtain ⟨h1, -, -⟩ := C.degree_identities hd (C.edgeEnum e) (C.edgeEnum_compatible he)
    (C.freeSet (C.edgeEnum e)) hspec.1 hspec.2.1 hspec.2.2.2
  have hsum := C.sum_degree (C.freeSet (C.edgeEnum e))
  have hsplit := card_filter_add_card_filter_not (s := C.freeSet (C.edgeEnum e)) (· ∈ C.roots)
  have hr : ((C.freeSet (C.edgeEnum e)).filter (· ∈ C.roots)).card = 1 := by
    rw [filter_mem_eq_inter, inter_comm, h1]
  have hN := hspec.1
  simp only [groupDeg_eq_degree]
  rw [Equiv.sum_comp e (fun w ↦ degree (C.freeSet (C.edgeEnum e)) w), hsum]
  omega

variable (C e) in
/-- The vertex wave numbers of a decoration of output `k`. -/
theorem vtxWave_rootL_of_mem {k : Fin d → ℤ} (κ : C.Decorations d k) :
    C.vtxWave κ.1 C.rootL = k := by
  rw [vtxWave_rootL]
  exact κ.2

theorem nodeFactor_congr_wave {L ε ν ξ : ℝ} {Q : Fin 2 → Multiplier d} {X Y : C.Vtx → Fin d → ℤ}
    (h : ∀ v, C.coordWave (C.edgeEnum e) X v = C.coordWave (C.edgeEnum e) Y v) (w : C.Node) :
    C.nodeFactor e L ε ν ξ Q X w = C.nodeFactor e L ε ν ξ Q Y w := by
  simp only [nodeFactor, coordWeight, coordTail, coordRes, h]

theorem isNeutral_congr_wave {L ε : ℝ} {X Y : C.Vtx → Fin d → ℤ}
    (h : ∀ v, C.coordWave (C.edgeEnum e) X v = C.coordWave (C.edgeEnum e) Y v) (w : C.Node) :
    C.IsNeutral e L ε X w ↔ C.IsNeutral e L ε Y w := by
  simp only [IsNeutral, mismatch, h]

theorem nodeFactor_congr {L ε ν ξ : ℝ} {Q : Fin 2 → Multiplier d} {w : C.Node}
    {X Y : C.Vtx → Fin d → ℤ} (h : C.AgreeFrom e (e.symm w) X Y) :
    C.nodeFactor e L ε ν ξ Q X w = C.nodeFactor e L ε ν ξ Q Y w := by
  simp only [nodeFactor, coordWeight_congr L Q h, coordTail_congr L h]

theorem isNeutral_of_groupDeg_eq_zero {L ε : ℝ} {a : Fin (Fintype.card C.Node)}
    (h : C.groupDeg e a = 0) (X : C.Vtx → Fin d → ℤ) : C.IsNeutral e L ε X (e a) := by
  have hfree : ∀ i, C.child (e a) i ∉ C.freeSet (C.edgeEnum e) := by
    intro i hi
    have : 0 < C.groupDeg e a := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    omega
  exact ⟨⟨fun i _ hi ↦ absurd hi (hfree i), fun i hi ↦ absurd hi (hfree i)⟩,
    fun i hi ↦ absurd hi (hfree i)⟩

theorem abs_le_of_mem_boundedDecos {L R : ℝ} {k : Fin d → ℤ} {κ : C.Decorations d k}
    (hκ : κ ∈ C.boundedDecos L R k) (p : C.PosLeaf) (j : Fin d) : |κ.1 p j| ≤ ⌈R * L⌉ := by
  simp only [Couple.boundedDecos, mem_subtype, Fintype.mem_piFinset] at hκ
  have := hκ p
  simp only [ballFinset, mem_filter, Fintype.mem_piFinset, mem_Icc] at this
  exact abs_le.mpr (this.1 j)

/-- The neutral constant of a node. -/
def neutralConst (d P : ℕ) (Q : Fin 2 → Multiplier d) (BQ : ℝ) (K : Fin 2 → ℝ≥0) (w : C.Node) :
    ℝ :=
  traceConst d P BQ (K (C.nodeColour w))
    (∫ p, ‖signedMultiplier (Q (C.nodeColour w)) (C.nodeSign w) p‖)

/-- The good constant `B_Q^P 2^{P+1} ((4M+1)/L)^{jd-1} (4√(νε) + ν√ε + 2/L)`. -/
def goodConst (L ε ν : ℝ) (P : ℕ) (BQ : ℝ) (M : ℤ) (q : ℕ) : ℝ :=
  BQ ^ P * 2 ^ (P + 1) * ((((4 * M + 1 : ℤ) : ℝ)) / L) ^ (q - 1) *
    (4 * Real.sqrt (ν * ε) + ν * Real.sqrt ε + 2 / L)

theorem neutralConst_nonneg {P : ℕ} (Q : Fin 2 → Multiplier d) {BQ : ℝ} (hBQ : 0 ≤ BQ)
    (K : Fin 2 → ℝ≥0) (w : C.Node) : 0 ≤ C.neutralConst d P Q BQ K w := by
  simp only [neutralConst, traceConst]
  have : 0 ≤ ∫ p, ‖signedMultiplier (Q (C.nodeColour w)) (C.nodeSign w) p‖ :=
    integral_nonneg fun p ↦ norm_nonneg _
  positivity

theorem goodConst_nonneg {L ε ν : ℝ} (hL : 0 < L) (hν : 0 ≤ ν) {P : ℕ} {BQ : ℝ}
    (hBQ : 0 ≤ BQ) {M : ℤ} (hM : 0 ≤ M) (q : ℕ) : 0 ≤ goodConst L ε ν P BQ M q := by
  simp only [goodConst]
  have : (0 : ℝ) ≤ ((4 * M + 1 : ℤ) : ℝ) := by
    have : (0 : ℤ) ≤ 4 * M + 1 := by omega
    exact_mod_cast this
  positivity

/-- The factor `Φ_a(x) = 1[label of e(a) at x is λ] A_{e(a)}(x)^P` of the iterated sum. -/
def pieceFactor (e : Fin (Fintype.card C.Node) ≃ C.Node) (L ε ν ξ : ℝ) (Q : Fin 2 → Multiplier d)
    (k : Fin d → ℤ) (lab : C.Node → Bool) (P : ℕ) (a : Fin (Fintype.card C.Node))
    (x : Fin (Fintype.card C.Node) → Fin 5 → Fin d → ℤ) : ℝ :=
  if (C.IsNeutral e L ε (C.assemble e x k) (e a) ↔ lab (e a) = true) then
    C.nodeFactor e L ε ν ξ Q (C.assemble e x k) (e a) ^ P else 0

/-- The bound `c_a` of the node `e(a)`: the neutral or the good constant, divided by `ν^P`. -/
def pieceConst (e : Fin (Fintype.card C.Node) ≃ C.Node) (L ε ν : ℝ) (P : ℕ)
    (Q : Fin 2 → Multiplier d) (BQ : ℝ) (K : Fin 2 → ℝ≥0) (M : ℤ) (lab : C.Node → Bool)
    (a : Fin (Fintype.card C.Node)) : ℝ :=
  (if lab (e a) then C.neutralConst d P Q BQ K (e a) else
    goodConst L ε ν P BQ M (C.groupDeg e a * d)) / ν ^ P

theorem pieceFactor_nonneg (L ε ν ξ : ℝ) (Q : Fin 2 → Multiplier d) (k : Fin d → ℤ)
    (lab : C.Node → Bool) (P : ℕ) (a : Fin (Fintype.card C.Node))
    (x : Fin (Fintype.card C.Node) → Fin 5 → Fin d → ℤ) :
    0 ≤ C.pieceFactor e L ε ν ξ Q k lab P a x := by
  unfold pieceFactor
  split_ifs
  · exact pow_nonneg (nodeFactor_nonneg _ _ _ _ _ _ _) _
  · exact le_rfl

theorem pieceConst_nonneg {L ε ν : ℝ} (hL : 0 < L) (hν : 0 < ν) (P : ℕ)
    (Q : Fin 2 → Multiplier d) {BQ : ℝ} (hBQ : 0 ≤ BQ) (K : Fin 2 → ℝ≥0) {M : ℤ} (hM : 0 ≤ M)
    (lab : C.Node → Bool) (a : Fin (Fintype.card C.Node)) :
    0 ≤ C.pieceConst e L ε ν P Q BQ K M lab a := by
  unfold pieceConst
  split_ifs
  · exact div_nonneg (C.neutralConst_nonneg Q hBQ K _) (by positivity)
  · exact div_nonneg (goodConst_nonneg hL hν.le hBQ hM _) (by positivity)

/-- The supported decorations of output `k` whose neutral nodes are those labelled by `λ`. -/
def piece (e : Fin (Fintype.card C.Node) ≃ C.Node) (L ε R : ℝ) (k : Fin d → ℤ)
    (lab : C.Node → Bool) : Finset (C.Decorations d k) :=
  (C.boundedDecos L R k).filter fun κ ↦ ∀ w,
    (C.IsNeutral e L ε (C.vtxWave κ.1) w ↔ lab w = true)

/-- Enlargement of a piece to the product of the group boxes. -/
theorem piece_sum_le_box (L ε ν ξ R : ℝ) (Q : Fin 2 → Multiplier d) (k : Fin d → ℤ)
    (lab : C.Node → Bool) (P : ℕ) :
    ∑ κ ∈ C.piece e L ε R k lab, ∏ w, C.nodeFactor e L ε ν ξ Q (C.vtxWave κ.1) w ^ P ≤
      ∑ x ∈ Fintype.piFinset (C.groupSet e ((2 * Fintype.card C.Node + 1) * ⌈R * L⌉)),
        ∏ a, C.pieceFactor e L ε ν ξ Q k lab P a x := by
  have hval : ∀ κ ∈ C.piece e L ε R k lab,
      ∏ w, C.nodeFactor e L ε ν ξ Q (C.vtxWave κ.1) w ^ P =
        ∏ a, C.pieceFactor e L ε ν ξ Q k lab P a (C.decCoords e κ.1) := by
    intro κ hκ
    have hlab := (mem_filter.mp hκ).2
    have hw : ∀ v, C.coordWave (C.edgeEnum e) (C.assemble e (C.decCoords e κ.1) k) v =
        C.coordWave (C.edgeEnum e) (C.vtxWave κ.1) v := fun v ↦ by
      rw [C.coordWave_assemble_decCoords e (vtxWave_rootL_of_mem C κ), coordWave_vtxWave]
    rw [← Equiv.prod_comp e]
    refine prod_congr rfl fun a _ ↦ ?_
    have hcond : C.IsNeutral e L ε (C.assemble e (C.decCoords e κ.1) k) (e a) ↔
        lab (e a) = true := (isNeutral_congr_wave hw (e a)).trans (hlab (e a))
    unfold pieceFactor
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h, nodeFactor_congr_wave hw]
  have hinj : Set.InjOn (fun κ : C.Decorations d k ↦ C.decCoords e κ.1)
      (C.piece e L ε R k lab) := by
    intro κ _ κ' _ h
    exact Subtype.ext (C.decCoords_injective e (vtxWave_rootL_of_mem C κ)
      (vtxWave_rootL_of_mem C κ') h)
  have hsub : (C.piece e L ε R k lab).image (fun κ ↦ C.decCoords e κ.1) ⊆
      Fintype.piFinset (C.groupSet e ((2 * Fintype.card C.Node + 1) * ⌈R * L⌉)) := by
    intro x hx
    obtain ⟨κ, hκ, rfl⟩ := mem_image.mp hx
    rw [Fintype.mem_piFinset]
    intro a
    exact C.decCoords_mem_groupSet e
      (fun p j ↦ abs_le_of_mem_boundedDecos (mem_filter.mp hκ).1 p j) a
  rw [sum_congr rfl hval,
    ← sum_image (f := fun x ↦ ∏ a, C.pieceFactor e L ε ν ξ Q k lab P a x) hinj]
  exact sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦
    prod_nonneg fun a _ ↦ pieceFactor_nonneg _ _ _ _ _ _ _ _ _ _

/-- The bound for one group of the iterated sum. -/
theorem pieceFactor_sum_le (he : e ∈ C.compatibleOrders) (hd : 0 < d) {L ε ν ξ : ℝ}
    (hL : 1 ≤ L) (hε : 0 < ε) (hν : 0 < ν) {P : ℕ} (hP : 5 * d + 1 ≤ P)
    {Q : Fin 2 → Multiplier d} {BQ : ℝ} (hBQ : ∀ η, ‖Q η‖ ≤ BQ) {K : Fin 2 → ℝ≥0}
    (hK : ∀ η, LipschitzWith (K η) fun p ↦ Q η p) (hQint : ∀ η, Integrable fun p ↦ Q η p)
    {M : ℤ} (hM : 0 ≤ M) (k : Fin d → ℤ) (lab : C.Node → Bool) (a : Fin (Fintype.card C.Node))
    (x : Fin (Fintype.card C.Node) → Fin 5 → Fin d → ℤ) :
    ∑ z ∈ C.groupSet e M a, C.pieceFactor e L ε ν ξ Q k lab P a (Function.update x a z) ≤
      L ^ (C.groupDeg e a * d) * C.pieceConst e L ε ν P Q BQ K M lab a := by
  have hL0 : 0 < L := by linarith
  have hBQ0 : 0 ≤ BQ := (norm_nonneg _).trans (hBQ 0)
  by_cases hlab : lab (e a)
  · calc ∑ z ∈ C.groupSet e M a, C.pieceFactor e L ε ν ξ Q k lab P a (Function.update x a z)
        ≤ ∑ z ∈ C.groupSet e M a, C.nodeFactor e L ε ν ξ Q
            (C.assemble e (Function.update x a z) k) (e a) ^ P := by
          refine sum_le_sum fun z _ ↦ ?_
          unfold pieceFactor
          split_ifs
          · exact le_rfl
          · exact pow_nonneg (nodeFactor_nonneg _ _ _ _ _ _ _) _
      _ ≤ L ^ (C.groupDeg e a * d) * C.neutralConst d P Q BQ K (e a) / ν ^ P :=
          neutral_node_bound hL hν hP hBQ hK hQint M x a k
      _ = L ^ (C.groupDeg e a * d) * C.pieceConst e L ε ν P Q BQ K M lab a := by
          simp only [pieceConst, hlab, ↓reduceIte]
          ring
  · have hΦ : ∀ z, C.pieceFactor e L ε ν ξ Q k lab P a (Function.update x a z) =
        if C.IsNeutral e L ε (C.assemble e (Function.update x a z) k) (e a) then 0 else
          C.nodeFactor e L ε ν ξ Q (C.assemble e (Function.update x a z) k) (e a) ^ P := by
      intro z
      unfold pieceFactor
      simp only [hlab, Bool.false_eq_true, iff_false]
      by_cases h : C.IsNeutral e L ε (C.assemble e (Function.update x a z) k) (e a) <;> simp [h]
    rw [sum_congr rfl fun z _ ↦ hΦ z]
    by_cases hj : C.groupDeg e a = 0
    · rw [sum_eq_zero fun z _ ↦ by simp [isNeutral_of_groupDeg_eq_zero (L := L) (ε := ε) hj _]]
      exact mul_nonneg (by positivity) (pieceConst_nonneg hL0 hν P Q hBQ0 K hM lab a)
    · have hgood := good_node_bound (ξ := ξ) (P := P) he hd hL hε hν (by omega) hBQ hM x a k
      refine hgood.trans (le_of_eq ?_)
      simp only [pieceConst, hlab, Bool.false_eq_true, ↓reduceIte, goodConst]
      have hpowL : L ^ (C.groupDeg e a * d) = L ^ (C.groupDeg e a * d - 1) * L := by
        rw [← pow_succ]
        congr 1
        have : 1 ≤ C.groupDeg e a * d := Nat.one_le_iff_ne_zero.mpr
          (Nat.mul_ne_zero hj (by omega))
        omega
      rw [hpowL, div_pow]
      field_simp

/-- **The piece estimate**: `∑_{κ ∈ 𝒟^λ} ∏_𝔫 A_𝔫^P ≤ L^{2nd} ∏_a c_a`. -/
theorem piece_sum_pow_le (he : e ∈ C.compatibleOrders) (hd : 0 < d) {L ε ν ξ : ℝ}
    (hL : 1 ≤ L) (hε : 0 < ε) (hν : 0 < ν) {P : ℕ} (hP : 5 * d + 1 ≤ P)
    {Q : Fin 2 → Multiplier d} {BQ : ℝ} (hBQ : ∀ η, ‖Q η‖ ≤ BQ) {K : Fin 2 → ℝ≥0}
    (hK : ∀ η, LipschitzWith (K η) fun p ↦ Q η p) (hQint : ∀ η, Integrable fun p ↦ Q η p)
    {R : ℝ} (hR : 0 ≤ R) (k : Fin d → ℤ) (lab : C.Node → Bool) :
    ∑ κ ∈ C.piece e L ε R k lab, ∏ w, C.nodeFactor e L ε ν ξ Q (C.vtxWave κ.1) w ^ P ≤
      L ^ (2 * Fintype.card C.Node * d) * ∏ a, C.pieceConst e L ε ν P Q BQ K
        ((2 * Fintype.card C.Node + 1) * ⌈R * L⌉) lab a := by
  have hL0 : 0 < L := by linarith
  have hBQ0 : 0 ≤ BQ := (norm_nonneg _).trans (hBQ 0)
  obtain ⟨M, hMdef⟩ : ∃ M : ℤ, M = (2 * Fintype.card C.Node + 1) * ⌈R * L⌉ := ⟨_, rfl⟩
  have hM : 0 ≤ M := by
    have : (0 : ℤ) ≤ ⌈R * L⌉ := Int.ceil_nonneg (mul_nonneg hR hL0.le)
    rw [hMdef]
    positivity
  rw [← hMdef]
  have hdep : ∀ a x y, (∀ b, a ≤ b → x b = y b) → C.pieceFactor e L ε ν ξ Q k lab P a x =
      C.pieceFactor e L ε ν ξ Q k lab P a y := by
    intro a x y hxy
    have hag : C.AgreeFrom e (e.symm (e a)) (C.assemble e x k) (C.assemble e y k) := by
      rw [Equiv.symm_apply_apply]
      exact C.agreeFrom_assemble e fun b hb ↦ hxy b (Fin.le_def.mpr hb)
    unfold pieceFactor
    rw [nodeFactor_congr hag]
    simp only [isNeutral_congr L ε hag]
  have hiter := sum_prod_le_of_triangular (Fintype.card C.Node) (C.groupSet e M)
    (C.pieceFactor e L ε ν ξ Q k lab P)
    (fun a ↦ L ^ (C.groupDeg e a * d) * C.pieceConst e L ε ν P Q BQ K M lab a)
    (fun a x ↦ pieceFactor_nonneg _ _ _ _ _ _ _ _ _ _)
    (fun a ↦ mul_nonneg (by positivity) (pieceConst_nonneg hL0 hν P Q hBQ0 K hM lab a)) hdep
    (fun a x _ ↦ pieceFactor_sum_le he hd hL hε hν hP hBQ hK hQint hM k lab a x)
  have hle := C.piece_sum_le_box (e := e) L ε ν ξ R Q k lab P
  rw [← hMdef] at hle
  refine hle.trans (hiter.trans (le_of_eq ?_))
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, ← sum_mul, sum_groupDeg hd he]

/-- **Hölder on the fibre**: with `F_λ = L^{-2nd} ∑_{κ ∈ 𝒟^λ} ∏_𝔫 A_𝔫(κ)`,
`F_λ^P ≤ ((2R+3)^{2nd})^{P-1} ∏_a c_a`. -/
theorem piece_holder (he : e ∈ C.compatibleOrders) (hd : 0 < d) {L ε ν ξ : ℝ}
    (hL : 1 ≤ L) (hε : 0 < ε) (hν : 0 < ν) {P : ℕ} (hP : 5 * d + 1 ≤ P)
    {Q : Fin 2 → Multiplier d} {BQ : ℝ} (hBQ : ∀ η, ‖Q η‖ ≤ BQ) {K : Fin 2 → ℝ≥0}
    (hK : ∀ η, LipschitzWith (K η) fun p ↦ Q η p) (hQint : ∀ η, Integrable fun p ↦ Q η p)
    {R : ℝ} (hR : 0 ≤ R) (k : Fin d → ℤ) (lab : C.Node → Bool) :
    ((L ^ (2 * Fintype.card C.Node * d))⁻¹ *
      ∑ κ ∈ C.piece e L ε R k lab, ∏ w, C.nodeFactor e L ε ν ξ Q (C.vtxWave κ.1) w) ^ P ≤
      ((2 * R + 3) ^ (2 * Fintype.card C.Node * d)) ^ (P - 1) *
        ∏ a, C.pieceConst e L ε ν P Q BQ K ((2 * Fintype.card C.Node + 1) * ⌈R * L⌉) lab a := by
  have hL0 : 0 < L := by linarith
  have hP1 : P = (P - 1) + 1 := by omega
  have hjensen := pow_sum_le_card_mul_sum_pow (s := C.piece e L ε R k lab)
    (f := fun κ ↦ ∏ w, C.nodeFactor e L ε ν ξ Q (C.vtxWave κ.1) w)
    (fun κ _ ↦ prod_nonneg fun w _ ↦ nodeFactor_nonneg _ _ _ _ _ _ _) (P - 1)
  rw [← hP1] at hjensen
  simp only [← prod_pow] at hjensen
  have hmain := piece_sum_pow_le (ξ := ξ) he hd hL hε hν hP hBQ hK hQint hR k lab
  have hcard : ((L ^ (2 * Fintype.card C.Node * d))⁻¹ * (C.piece e L ε R k lab).card) ≤
      (2 * R + 3) ^ (2 * Fintype.card C.Node * d) := by
    have h1 : ((C.piece e L ε R k lab).card : ℝ) ≤ (C.boundedDecos L R k).card := by
      exact_mod_cast card_filter_le _ _
    have h2 : ((C.boundedDecos L R k).card : ℝ) ≤
        ((ballFinset L R d).card : ℝ) ^ (2 * Fintype.card C.Node) := by
      exact_mod_cast C.card_boundedDecos_le L R k
    have h3 : ((ballFinset L R d).card : ℝ) ≤ ((2 * R + 3) * L) ^ d := card_ballFinset_le hL hR
    have h4 : ((ballFinset L R d).card : ℝ) ^ (2 * Fintype.card C.Node) ≤
        (((2 * R + 3) * L) ^ d) ^ (2 * Fintype.card C.Node) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) h3 _
    rw [inv_mul_le_iff₀ (by positivity)]
    calc ((C.piece e L ε R k lab).card : ℝ)
        ≤ (((2 * R + 3) * L) ^ d) ^ (2 * Fintype.card C.Node) := h1.trans (h2.trans h4)
      _ = L ^ (2 * Fintype.card C.Node * d) * (2 * R + 3) ^ (2 * Fintype.card C.Node * d) := by
          rw [← pow_mul, mul_pow, mul_comm d (2 * Fintype.card C.Node)]
          ring
  have hsum0 : 0 ≤ (L ^ (2 * Fintype.card C.Node * d))⁻¹ *
      ∑ κ ∈ C.piece e L ε R k lab, ∏ w, C.nodeFactor e L ε ν ξ Q (C.vtxWave κ.1) w ^ P :=
    mul_nonneg (by positivity) (sum_nonneg fun κ _ ↦ prod_nonneg fun w _ ↦
      pow_nonneg (nodeFactor_nonneg _ _ _ _ _ _ _) _)
  calc ((L ^ (2 * Fintype.card C.Node * d))⁻¹ *
        ∑ κ ∈ C.piece e L ε R k lab, ∏ w, C.nodeFactor e L ε ν ξ Q (C.vtxWave κ.1) w) ^ P
      = ((L ^ (2 * Fintype.card C.Node * d))⁻¹) ^ P *
          (∑ κ ∈ C.piece e L ε R k lab, ∏ w, C.nodeFactor e L ε ν ξ Q (C.vtxWave κ.1) w) ^ P :=
        mul_pow _ _ _
    _ ≤ ((L ^ (2 * Fintype.card C.Node * d))⁻¹) ^ P *
          (((C.piece e L ε R k lab).card : ℝ) ^ (P - 1) *
            ∑ κ ∈ C.piece e L ε R k lab, ∏ w, C.nodeFactor e L ε ν ξ Q (C.vtxWave κ.1) w ^ P) :=
        mul_le_mul_of_nonneg_left hjensen (by positivity)
    _ = ((L ^ (2 * Fintype.card C.Node * d))⁻¹ * (C.piece e L ε R k lab).card) ^ (P - 1) *
          ((L ^ (2 * Fintype.card C.Node * d))⁻¹ *
            ∑ κ ∈ C.piece e L ε R k lab, ∏ w, C.nodeFactor e L ε ν ξ Q (C.vtxWave κ.1) w ^ P) := by
        have hx : ((L ^ (2 * Fintype.card C.Node * d))⁻¹) ^ P =
            ((L ^ (2 * Fintype.card C.Node * d))⁻¹) ^ (P - 1) *
              (L ^ (2 * Fintype.card C.Node * d))⁻¹ := by
          rw [← pow_succ, ← hP1]
        rw [hx, mul_pow]
        ring
    _ ≤ ((2 * R + 3) ^ (2 * Fintype.card C.Node * d)) ^ (P - 1) *
          ((L ^ (2 * Fintype.card C.Node * d))⁻¹ * (L ^ (2 * Fintype.card C.Node * d) *
            ∏ a, C.pieceConst e L ε ν P Q BQ K ((2 * Fintype.card C.Node + 1) * ⌈R * L⌉) lab a)) :=
        mul_le_mul (pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr (pow_nonneg hL0.le _))
            (Nat.cast_nonneg _)) hcard (P - 1))
          (mul_le_mul_of_nonneg_left hmain (inv_nonneg.mpr (pow_nonneg hL0.le _))) hsum0
          (pow_nonneg (pow_nonneg (by linarith) _) _)
    _ = ((2 * R + 3) ^ (2 * Fintype.card C.Node * d)) ^ (P - 1) *
          ∏ a, C.pieceConst e L ε ν P Q BQ K ((2 * Fintype.card C.Node + 1) * ⌈R * L⌉) lab a := by
        rw [inv_mul_cancel_left₀ (by positivity)]

end Couple

end WaveTurbulence
