/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.FlowerCouples
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Proposition 3.23 (flower couple representation)

Proof of `flower_couple_decomposition`, modelled on the proof of Proposition 2.12 (couple
representation of Dyson correlations, `couple_expectation_identity` in `CoupleExpectation.lean`).
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree Finset MeasureTheory Torus WienerAlgebra
open scoped ComplexConjugate Pointwise

/-! ### Signed couplings with a prescribed pair `a ↔ b` -/

section FixedPair

variable {J : Type*} {sgn : J → ℤˣ}

theorem isSignedCoupling_iff_sign {σ : J → J} :
    IsSignedCoupling sgn σ ↔ Function.Involutive σ ∧ ∀ l, sgn (σ l) = -sgn l := by
  refine ⟨fun h ↦ ⟨h.1, h.sign_apply⟩, fun ⟨hinv, hs⟩ ↦ ⟨hinv, ?_⟩⟩
  ext y
  constructor
  · rintro ⟨l, hl, rfl⟩
    have hl' : sgn l = 1 := hl
    change sgn (σ l) = -1
    rw [hs, hl']
  · intro hy
    have hy' : sgn y = -1 := hy
    refine ⟨σ y, ?_, hinv y⟩
    change sgn (σ y) = 1
    rw [hs, hy', neg_neg]

/-- The complement `J ∖ {a, b}`. -/
abbrev PairCompl (a b : J) := {j : J // j ≠ a ∧ j ≠ b}

variable [DecidableEq J]

/-- Extension of a map of `J ∖ {a, b}` by `a ↦ b`, `b ↦ a`. -/
def extendPair (a b : J) (σ' : PairCompl a b → PairCompl a b) (x : J) : J :=
  if h : x ≠ a ∧ x ≠ b then (σ' ⟨x, h⟩).1 else if x = a then b else a

/-- Restriction of a map of `J` to `J ∖ {a, b}` (meaningful when it preserves `J ∖ {a, b}`). -/
def restrictPair (a b : J) (σ : J → J) (x : PairCompl a b) : PairCompl a b :=
  if h : σ x.1 ≠ a ∧ σ x.1 ≠ b then ⟨σ x.1, h⟩ else x

theorem extendPair_left (a b : J) (σ' : PairCompl a b → PairCompl a b) :
    extendPair a b σ' a = b := by
  simp [extendPair]

theorem extendPair_right {a b : J} (hab : a ≠ b) (σ' : PairCompl a b → PairCompl a b) :
    extendPair a b σ' b = a := by
  simp [extendPair, hab.symm]

theorem extendPair_val {a b : J} (σ' : PairCompl a b → PairCompl a b) (x : PairCompl a b) :
    extendPair a b σ' x.1 = (σ' x).1 := by
  rw [extendPair, dite_eq_left x.2]

theorem isSignedCoupling_extendPair {a b : J} (hab : a ≠ b) (hsgn : sgn b = -sgn a)
    {σ' : PairCompl a b → PairCompl a b}
    (hσ' : IsSignedCoupling (fun j : PairCompl a b ↦ sgn j.1) σ') :
    IsSignedCoupling sgn (extendPair a b σ') := by
  rw [isSignedCoupling_iff_sign] at hσ' ⊢
  have key : ∀ x, (x = a ∨ x = b) ∨ (x ≠ a ∧ x ≠ b) := fun x ↦ by tauto
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · rcases key x with (rfl | rfl) | hx
    · rw [extendPair_left, extendPair_right hab]
    · rw [extendPair_right hab, extendPair_left]
    · have h1 := extendPair_val σ' ⟨x, hx⟩
      simp only at h1
      rw [h1, extendPair_val σ' (σ' ⟨x, hx⟩), hσ'.1]
  · rcases key x with (rfl | rfl) | hx
    · rw [extendPair_left, hsgn]
    · rw [extendPair_right hab, hsgn, neg_neg]
    · have h1 := extendPair_val σ' ⟨x, hx⟩
      simp only at h1
      rw [h1]
      exact hσ'.2 ⟨x, hx⟩

theorem restrictPair_val {a b : J} {σ : J → J} (hinv : Function.Involutive σ) (hσ : σ a = b)
    (x : PairCompl a b) : (restrictPair a b σ x).1 = σ x.1 := by
  have h : σ x.1 ≠ a ∧ σ x.1 ≠ b := by
    refine ⟨fun h ↦ x.2.2 ?_, fun h ↦ x.2.1 ?_⟩
    · rw [← hinv x.1, h, hσ]
    · rw [← hinv x.1, h, ← hσ, hinv a]
  rw [restrictPair, dite_eq_left h]

theorem isSignedCoupling_restrictPair {a b : J} {σ : J → J} (hσ : IsSignedCoupling sgn σ)
    (hab : σ a = b) :
    IsSignedCoupling (fun j : PairCompl a b ↦ sgn j.1) (restrictPair a b σ) := by
  rw [isSignedCoupling_iff_sign] at hσ ⊢
  refine ⟨fun x ↦ Subtype.ext ?_, fun x ↦ ?_⟩
  · rw [restrictPair_val hσ.1 hab, restrictPair_val hσ.1 hab, hσ.1]
  · show sgn (restrictPair a b σ x).1 = -sgn x.1
    rw [restrictPair_val hσ.1 hab, hσ.2]

variable [Fintype J]

/-- Signed couplings of `J ∖ {a,b}` are the signed couplings of `J` with `σ(a) = b`. -/
theorem sum_signedCouplings_pairCompl {R : Type*} [AddCommMonoid R] {a b : J} (hab : a ≠ b)
    (hsgn : sgn b = -sgn a) (G : (J → J) → R) :
    ∑ σ' ∈ signedCouplings (fun j : PairCompl a b ↦ sgn j.1), G (extendPair a b σ') =
      ∑ σ ∈ (signedCouplings sgn).filter (fun σ ↦ σ a = b), G σ := by
  refine sum_nbij' (extendPair a b) (restrictPair a b) (fun σ' hσ' ↦ ?_) (fun σ hσ ↦ ?_)
    (fun σ' hσ' ↦ ?_) (fun σ hσ ↦ ?_) (fun _ _ ↦ rfl)
  · rw [mem_filter, mem_signedCouplings]
    exact ⟨isSignedCoupling_extendPair hab hsgn (mem_signedCouplings.mp hσ'),
      extendPair_left a b σ'⟩
  · rw [mem_filter, mem_signedCouplings] at hσ
    exact mem_signedCouplings.mpr (isSignedCoupling_restrictPair hσ.1 hσ.2)
  · have hinv := (isSignedCoupling_extendPair hab hsgn (mem_signedCouplings.mp hσ')).1
    funext x
    apply Subtype.ext
    rw [restrictPair_val hinv (extendPair_left a b σ'), extendPair_val]
  · rw [mem_filter, mem_signedCouplings] at hσ
    funext x
    by_cases hx : x ≠ a ∧ x ≠ b
    · have h1 := extendPair_val (restrictPair a b σ) ⟨x, hx⟩
      simp only at h1
      rw [h1, restrictPair_val hσ.1.1 hσ.2]
    · have hx' : x = a ∨ x = b := by tauto
      rcases hx' with rfl | rfl
      · rw [extendPair_left, hσ.2]
      · rw [extendPair_right hab, ← hσ.2, hσ.1.1]

theorem prod_pos_pairCompl {R : Type*} [CommMonoid R] {a b : J} (w : J → J → R)
    (σ' : PairCompl a b → PairCompl a b) :
    ∏ j ∈ univ.filter (fun j : PairCompl a b ↦ sgn j.1 = 1), w j.1 (σ' j).1 =
      ∏ l ∈ univ.filter (fun l ↦ sgn l = 1 ∧ l ≠ a ∧ l ≠ b), w l (extendPair a b σ' l) := by
  refine prod_bij (fun j _ ↦ j.1) (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ Subtype.ext h)
    (fun l hl ↦ ?_) (fun j _ ↦ ?_)
  · rw [mem_filter] at hj ⊢
    exact ⟨mem_univ _, hj.2, j.2⟩
  · rw [mem_filter] at hl
    exact ⟨⟨l, hl.2.2⟩, mem_filter.mpr ⟨mem_univ _, hl.2.1⟩, rfl⟩
  · rw [extendPair_val]

end FixedPair

/-! ### Wick expansion with a removed pair of leaves -/

section Wick

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {L : ℝ}
  {μ : (Fin d → ℤ) → Fin 2 → Ω → ℂ} {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ}

/-- `∏_{𝔩 ∈ ℒ(T), 𝔩 ≠ a} μ_{κ(𝔩)}^{η_𝔩,ι_𝔩}`. -/
def markedLeafProd (μ : (Fin d → ℤ) → Fin 2 → Ω → ℂ) (T : LabelledTree) (a : ↥T.leafSet)
    (κ : Decoration d T) (ω : Ω) : ℂ :=
  ∏ l : {l : ↥T.leafSet // l ≠ a}, signedMode μ (T.colourAt l.1.1) (T.signAt l.1.1) (κ l.1) ω

/-- The Wick weight of `σ` on `ℒ(T) ⊔ ℒ(T')` with the pair `{a, b}` removed. -/
def markedWickWeight (L : ℝ) (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {T T' : LabelledTree}
    (a : ↥T.leafSet) (b : ↥T'.leafSet) (σ : CoupleLeaf T T' → CoupleLeaf T T')
    (κ₁ : Decoration d T) (κ₂ : Decoration d T') : ℂ :=
  ∏ l ∈ univ.filter (fun l : CoupleLeaf T T' ↦
      coupleLeafSign l = 1 ∧ l ≠ Sum.inl a ∧ l ≠ Sum.inr b),
    (if Sum.elim κ₁ κ₂ l + Sum.elim κ₁ κ₂ (σ l) = 0 then
      M (coupleLeafColour l) (coupleLeafColour (σ l)) (freq L (Sum.elim κ₁ κ₂ l)) else 0)

theorem markedLeafProd_mul (T T' : LabelledTree) (a : ↥T.leafSet) (b : ↥T'.leafSet)
    (κ₁ : Decoration d T) (κ₂ : Decoration d T') (ω : Ω) :
    markedLeafProd μ T a κ₁ ω * markedLeafProd μ T' b κ₂ ω =
      ∏ j : PairCompl (Sum.inl a : CoupleLeaf T T') (Sum.inr b),
        signedMode μ (coupleLeafColour j.1) (coupleLeafSign j.1) (Sum.elim κ₁ κ₂ j.1) ω := by
  let e : PairCompl (Sum.inl a : CoupleLeaf T T') (Sum.inr b) ≃
      {l : ↥T.leafSet // l ≠ a} ⊕ {l : ↥T'.leafSet // l ≠ b} :=
    Equiv.subtypeSum.trans (Equiv.sumCongr (Equiv.subtypeEquivRight fun l ↦ by simp)
      (Equiv.subtypeEquivRight fun l ↦ by simp))
  rw [Fintype.prod_equiv e _
    (Sum.elim (fun l ↦ signedMode μ (T.colourAt l.1.1) (T.signAt l.1.1) (κ₁ l.1) ω)
      (fun l ↦ signedMode μ (T'.colourAt l.1.1) (T'.signAt l.1.1) (κ₂ l.1) ω)),
    Fintype.prod_sum_type]
  · rfl
  · rintro ⟨x | x, hx⟩ <;> rfl

namespace IsGaussianInitialData

variable (h : IsGaussianInitialData P L μ M)
include h

theorem integrable_markedLeafProd_mul (T T' : LabelledTree) (a : ↥T.leafSet)
    (b : ↥T'.leafSet) (κ₁ : Decoration d T) (κ₂ : Decoration d T') :
    Integrable (fun ω ↦ markedLeafProd μ T a κ₁ ω * markedLeafProd μ T' b κ₂ ω) P := by
  simp_rw [markedLeafProd_mul]
  exact integrable_comp_of_polyBounded
    (h.hasGaussianLaw_signedModes (fun j : PairCompl (Sum.inl a : CoupleLeaf T T') (Sum.inr b) ↦
      Sum.elim κ₁ κ₂ j.1) (fun j ↦ coupleLeafColour j.1) (fun j ↦ coupleLeafSign j.1))
    (F := fun y ↦ ∏ j, y j) (by fun_prop) (PolyBounded.prod univ fun j _ ↦ PolyBounded.coord j)

theorem integral_markedLeafProd_mul (T T' : LabelledTree) (a : ↥T.leafSet)
    (b : ↥T'.leafSet) (hsgn : T'.signAt b.1 = -T.signAt a.1)
    (κ₁ : Decoration d T) (κ₂ : Decoration d T') :
    ∫ ω, markedLeafProd μ T a κ₁ ω * markedLeafProd μ T' b κ₂ ω ∂P =
      ∑ σ ∈ (signedCouplings (coupleLeafSign (T := T) (T' := T'))).filter
          (fun σ ↦ σ (Sum.inl a) = Sum.inr b),
        markedWickWeight L M a b σ κ₁ κ₂ := by
  classical
  have hab : (Sum.inl a : CoupleLeaf T T') ≠ Sum.inr b := Sum.inl_ne_inr
  have hsgn' : coupleLeafSign (Sum.inr b : CoupleLeaf T T') =
      -coupleLeafSign (Sum.inl a : CoupleLeaf T T') := hsgn
  simp_rw [markedLeafProd_mul]
  rw [h.integral_prod_signedMode
      (fun j : PairCompl (Sum.inl a : CoupleLeaf T T') (Sum.inr b) ↦ Sum.elim κ₁ κ₂ j.1)
      (fun j ↦ coupleLeafColour j.1) (fun j ↦ coupleLeafSign j.1) univ,
    sum_pairings_eq_sum_signedCouplings
      (sgn := fun j : PairCompl (Sum.inl a : CoupleLeaf T T') (Sum.inr b) ↦ coupleLeafSign j.1)]
  · rw [← sum_signedCouplings_pairCompl hab hsgn' (fun σ ↦ markedWickWeight L M a b σ κ₁ κ₂)]
    refine sum_congr rfl fun σ' hσ' ↦ ?_
    have hσ'' := mem_signedCouplings.mp hσ'
    rw [markedWickWeight, ← prod_pos_pairCompl (sgn := coupleLeafSign)
      (fun x y : CoupleLeaf T T' ↦ if Sum.elim κ₁ κ₂ x + Sum.elim κ₁ κ₂ y = 0 then
        M (coupleLeafColour x) (coupleLeafColour y) (freq L (Sum.elim κ₁ κ₂ x)) else 0)]
    refine prod_congr rfl fun l hl ↦ ?_
    have hl1 : coupleLeafSign l.1 = 1 := (mem_filter.mp hl).2
    have hσl : coupleLeafSign (σ' l).1 = -coupleLeafSign l.1 := hσ''.sign_apply l
    simp only [signedPairWeight, hσl, true_and, hl1, signConj, ite_true, Units.val_one, one_smul]
  · intro x y hxy
    exact ite_eq_right_iff.mpr fun hc ↦ absurd hc.1 hxy

end IsGaussianInitialData

end Wick

/-! ### Tree kernels as finite sums -/

namespace FlowerTree

variable {d : ℕ} {N n : ℕ} {ι : ℤˣ} {η : Fin 2}

/-- The constant `(-iε)^{n(T)} / L^{d(2n(T)-1)} ∏_𝔫 ι_𝔫` of `𝒢_T`. -/
def kernelConst (ε L : ℝ) (d : ℕ) (F : FlowerTree N n ι η) : ℂ :=
  (-(Complex.I * ε)) ^ F.toTree.numNodes / (L : ℂ) ^ (d * (2 * F.toTree.numNodes - 1)) *
    (∏ w ∈ F.toTree.nodeSet, ((F.toTree.signAt w : ℤ) : ℂ))

/-- The deterministic factor of the summand of `𝒢_T`. -/
def kernelDet (L : ℝ) (Q : Fin 2 → Multiplier d) (F : FlowerTree N n ι η) (hn : 1 ≤ n)
    (t s : ℝ) (κ : Decoration d F.toTree) : ℂ :=
  nodePhase L F.toTree κ (F.flowerParent hn).1 s *
    (∏ w ∈ F.toTree.nodeSet, nodeWeight L Q F.toTree w κ) *
    (∫ τ in F.toTree.pinnedTimeDomain (F.flowerParent hn) t s,
      ∏ w : {w : ↥F.toTree.nodeSet // w ≠ F.flowerParent hn},
        nodePhase L F.toTree κ w.1.1 (τ w))

/-- The decorations `κ ∈ 𝒟_{k,k_𝔣}(T)` with all non-flower leaf wave numbers in `B_R`. -/
def decoFinsetF (L R : ℝ) (F : FlowerTree N n ι η) (k k𝔣 : Fin d → ℤ) :
    Finset (Decoration d F.toTree) :=
  (Fintype.piFinset fun l : ↥F.toTree.leafSet ↦
      if l = F.flowerLeaf then {k𝔣} else ballFinset L R d).filter
    fun κ ↦ waveNumber F.toTree [] κ = k

theorem mem_decoFinsetF {L R : ℝ} {F : FlowerTree N n ι η} {k k𝔣 : Fin d → ℤ}
    {κ : Decoration d F.toTree} :
    κ ∈ F.decoFinsetF L R k k𝔣 ↔
      κ F.flowerLeaf = k𝔣 ∧ (∀ l, l ≠ F.flowerLeaf → κ l ∈ ballFinset L R d) ∧
        waveNumber F.toTree [] κ = k := by
  simp only [decoFinsetF, mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨h, hk⟩
    refine ⟨?_, fun l hl ↦ ?_, hk⟩
    · simpa using h F.flowerLeaf
    · simpa [hl] using h l
  · rintro ⟨h1, h2, hk⟩
    refine ⟨fun l ↦ ?_, hk⟩
    split_ifs with hl
    · rw [hl, h1]
      exact mem_singleton_self _
    · exact h2 l hl

variable {L : ℝ} [Fact (0 < L)]

/-- On the event that the modes vanish outside `B_R`, `𝒢_T` is a finite sum. -/
theorem kernel_eq_sum (ε : ℝ) (Q : Fin 2 → Multiplier d) (fIni : Fin 2 → WienerAlgebra d L)
    {R : ℝ} (hzero : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode fIni η ι k = 0)
    (F : FlowerTree N n ι η) (hn : 1 ≤ n) (t s : ℝ) (k k𝔣 : Fin d → ℤ) :
    F.kernel ε Q fIni hn t s k k𝔣 =
      F.kernelConst ε L d * ∑ κ ∈ F.decoFinsetF L R k k𝔣, F.kernelDet L Q hn t s κ *
        ∏ l : {l : ↥F.toTree.leafSet // l ≠ F.flowerLeaf},
          initialMode fIni (F.toTree.colourAt l.1.1) (F.toTree.signAt l.1.1) (κ l.1) := by
  classical
  have hinj : Function.Injective (fun κ : F.Decorations d k k𝔣 ↦ κ.1.1) :=
    Subtype.val_injective.comp Subtype.val_injective
  obtain ⟨g, hg⟩ : ∃ g : Decoration d F.toTree → ℂ, g = fun κ ↦ F.kernelDet L Q hn t s κ *
      ∏ l : {l : ↥F.toTree.leafSet // l ≠ F.flowerLeaf},
        initialMode fIni (F.toTree.colourAt l.1.1) (F.toTree.signAt l.1.1) (κ l.1) := ⟨_, rfl⟩
  have hker : F.kernel ε Q fIni hn t s k k𝔣 =
      F.kernelConst ε L d * ∑' κ : F.Decorations d k k𝔣, g κ.1.1 := by
    rw [hg]
    rfl
  have hzero' : ∀ κ ∉ (F.decoFinsetF L R k k𝔣).preimage _ hinj.injOn, g κ.1.1 = 0 := by
    intro κ hκ
    rw [mem_preimage, mem_decoFinsetF] at hκ
    have : ∃ l, l ≠ F.flowerLeaf ∧ κ.1.1 l ∉ ballFinset L R d := by
      by_contra h
      simp only [not_exists, not_and, not_not] at h
      exact hκ ⟨κ.2, h, κ.1.2⟩
    obtain ⟨l, hl, hb⟩ := this
    rw [hg]
    exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ ⟨l, hl⟩) (hzero _ _ _ hb))
  have hrange : ∀ x ∈ F.decoFinsetF L R k k𝔣,
      x ∉ Set.range (fun κ : F.Decorations d k k𝔣 ↦ κ.1.1) → g x = 0 := by
    intro x hx hxr
    obtain ⟨hf, -, hk⟩ := mem_decoFinsetF.mp hx
    exact absurd ⟨⟨⟨x, hk⟩, hf⟩, rfl⟩ hxr
  rw [hker, tsum_eq_sum hzero', sum_preimage (fun κ : F.Decorations d k k𝔣 ↦ κ.1.1) _ _ g hrange,
    hg]

end FlowerTree

/-! ### Expansion of `E[𝒴 𝒴']` into flower trees and decorations -/

section Expansion

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ} {L : ℝ}
  [Fact (0 < L)] {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ}

theorem integral_flowerKernelSum_mul_eq_sum (ε : ℝ) (Q : Fin 2 → Multiplier d) {R : ℝ}
    (hR : 0 < R) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M)
    (N : ℕ) {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (n₁ n₂ : ℕ)
    (η η' η𝔣 η𝔣' : Fin 2) (ι ι' ι𝔣 ι𝔣' : ℤˣ) (t s : ℝ) (k k' k𝔣 k𝔣' : Fin d → ℤ) :
    ∫ ω, flowerKernelSum ε Q (fIni ω) N m₁ n₁ hm₁ η ι η𝔣 ι𝔣 t s k k𝔣 *
        flowerKernelSum ε Q (fIni ω) N m₂ n₂ hm₂ η' ι' η𝔣' ι𝔣' t s k' k𝔣' ∂P =
      ∑ F₀ ∈ flowerTreesLeavesSC N m₁ n₁ ι η ι𝔣 η𝔣,
        ∑ F₁ ∈ flowerTreesLeavesSC N m₂ n₂ ι' η' ι𝔣' η𝔣',
          F₀.kernelConst ε L d * F₁.kernelConst ε L d *
            ∑ κ₀ ∈ F₀.decoFinsetF L R k k𝔣, ∑ κ₁ ∈ F₁.decoFinsetF L R k' k𝔣',
              F₀.kernelDet L Q hm₁ t s κ₀ * F₁.kernelDet L Q hm₂ t s κ₁ *
                ∫ ω, markedLeafProd (fun k η ω ↦ fourierHat (fIni ω η) k) F₀.toTree
                    F₀.flowerLeaf κ₀ ω *
                  markedLeafProd (fun k η ω ↦ fourierHat (fIni ω η) k) F₁.toTree
                    F₁.flowerLeaf κ₁ ω ∂P := by
  have hG := hdata.ae_signedMode_eq_zero (Fact.out : (0 : ℝ) < L) hR.le hM
  have hml : ∀ ω {n : ℕ} {ι₀ : ℤˣ} {η₀ : Fin 2} (F : FlowerTree N n ι₀ η₀)
      (κ : Decoration d F.toTree),
      ∏ l : {l : ↥F.toTree.leafSet // l ≠ F.flowerLeaf},
          initialMode (fIni ω) (F.toTree.colourAt l.1.1) (F.toTree.signAt l.1.1) (κ l.1) =
        markedLeafProd (fun k η ω ↦ fourierHat (fIni ω η) k) F.toTree F.flowerLeaf κ ω :=
    fun _ _ _ _ _ _ ↦ rfl
  have hpt : ∀ᵐ ω ∂P, flowerKernelSum ε Q (fIni ω) N m₁ n₁ hm₁ η ι η𝔣 ι𝔣 t s k k𝔣 *
      flowerKernelSum ε Q (fIni ω) N m₂ n₂ hm₂ η' ι' η𝔣' ι𝔣' t s k' k𝔣' =
      ∑ F₀ ∈ flowerTreesLeavesSC N m₁ n₁ ι η ι𝔣 η𝔣,
        ∑ F₁ ∈ flowerTreesLeavesSC N m₂ n₂ ι' η' ι𝔣' η𝔣',
          F₀.kernelConst ε L d * F₁.kernelConst ε L d *
            ∑ κ₀ ∈ F₀.decoFinsetF L R k k𝔣, ∑ κ₁ ∈ F₁.decoFinsetF L R k' k𝔣',
              F₀.kernelDet L Q hm₁ t s κ₀ * F₁.kernelDet L Q hm₂ t s κ₁ *
                (markedLeafProd (fun k η ω ↦ fourierHat (fIni ω η) k) F₀.toTree
                    F₀.flowerLeaf κ₀ ω *
                  markedLeafProd (fun k η ω ↦ fourierHat (fIni ω η) k) F₁.toTree
                    F₁.flowerLeaf κ₁ ω) := by
    filter_upwards [hG] with ω hω
    have hzero : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
        initialMode (fIni ω) η ι k = 0 := fun η ι k hk ↦ hω η ι k hk
    unfold flowerKernelSum
    rw [sum_mul_sum]
    refine sum_congr rfl fun F₀ _ ↦ sum_congr rfl fun F₁ _ ↦ ?_
    rw [FlowerTree.kernel_eq_sum ε Q (fIni ω) hzero, FlowerTree.kernel_eq_sum ε Q (fIni ω) hzero,
      mul_mul_mul_comm, sum_mul_sum]
    refine congrArg (F₀.kernelConst ε L d * F₁.kernelConst ε L d * ·) ?_
    refine sum_congr rfl fun κ₀ _ ↦ sum_congr rfl fun κ₁ _ ↦ ?_
    rw [hml ω F₀ κ₀, hml ω F₁ κ₁]
    ring
  rw [integral_congr_ae hpt]
  have hinner : ∀ (F₀ : FlowerTree N m₁ ι η) (F₁ : FlowerTree N m₂ ι' η'), Integrable (fun ω ↦
      ∑ κ₀ ∈ F₀.decoFinsetF L R k k𝔣, ∑ κ₁ ∈ F₁.decoFinsetF L R k' k𝔣',
        F₀.kernelDet L Q hm₁ t s κ₀ * F₁.kernelDet L Q hm₂ t s κ₁ *
          (markedLeafProd (fun k η ω ↦ fourierHat (fIni ω η) k) F₀.toTree F₀.flowerLeaf κ₀ ω *
            markedLeafProd (fun k η ω ↦ fourierHat (fIni ω η) k) F₁.toTree
              F₁.flowerLeaf κ₁ ω)) P := fun F₀ F₁ ↦
    integrable_finsetSum _ fun κ₀ _ ↦ integrable_finsetSum _ fun κ₁ _ ↦
      (hdata.integrable_markedLeafProd_mul F₀.toTree F₁.toTree _ _ κ₀ κ₁).const_mul _
  rw [integral_sum_sum_const_mul _ _ _ _ hinner]
  refine sum_congr rfl fun F₀ _ ↦ sum_congr rfl fun F₁ _ ↦ ?_
  rw [integral_sum_sum_const_mul _ _ _ _ fun κ₀ κ₁ ↦
    hdata.integrable_markedLeafProd_mul F₀.toTree F₁.toTree _ _ κ₀ κ₁]

end Expansion

/-! ### Time integrals over the pinned regions -/

namespace LabelledTree

theorem card_ne_nodeSet (T : LabelledTree) (ñ : ↥T.nodeSet) :
    Fintype.card {v : ↥T.nodeSet // v ≠ ñ} = T.numNodes - 1 := by
  classical
  rw [Fintype.card_subtype, filter_ne' univ ñ, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_coe, card_nodeSet]

theorem smul_pinnedTimeDomain (T : LabelledTree) (ñ : ↥T.nodeSet) {c : ℝ} (hc : 0 < c)
    (t s : ℝ) : c • T.pinnedTimeDomain ñ t s = T.pinnedTimeDomain ñ (c * t) (c * s) := by
  ext τ
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨τ', ⟨h1, h2, h3, h4⟩, rfl⟩
    refine ⟨fun v ↦ ?_, fun v w hvw ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · obtain ⟨a, b⟩ := h1 v
      simp only [Pi.smul_apply, smul_eq_mul]
      exact ⟨mul_nonneg hc.le a, mul_le_mul_of_nonneg_left b hc.le⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (h2 v w hvw) hc.le
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (h3 v hv) hc.le
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (h4 v hv) hc.le
  · rintro ⟨h1, h2, h3, h4⟩
    have hc' : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
    refine ⟨c⁻¹ • τ, ⟨fun v ↦ ?_, fun v w hvw ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_⟩,
      by simp [smul_smul, hc.ne']⟩
    · obtain ⟨a, b⟩ := h1 v
      simp only [Pi.smul_apply, smul_eq_mul]
      refine ⟨mul_nonneg hc' a, ?_⟩
      rw [inv_mul_le_iff₀ hc]
      exact b
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (h2 v w hvw) hc'
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [le_inv_mul_iff₀ hc]
      exact h3 v hv
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [inv_mul_le_iff₀ hc]
      exact h4 v hv

/-- Rescaling the pinned node times: `∫_{I_T(ct, cs)} F = c^{n(T)-1} ∫_{I_T(t,s)} F(c ·)`. -/
theorem setIntegral_pinnedTimeDomain_mul (T : LabelledTree) (ñ : ↥T.nodeSet) {c : ℝ}
    (hc : 0 < c) (t s : ℝ) (F : ({v : ↥T.nodeSet // v ≠ ñ} → ℝ) → ℂ) :
    ∫ τ in T.pinnedTimeDomain ñ (c * t) (c * s), F τ =
      ((c ^ (T.numNodes - 1) : ℝ) : ℂ) * ∫ τ in T.pinnedTimeDomain ñ t s, F (c • τ) := by
  rw [Measure.setIntegral_comp_smul_of_pos volume F _ hc, smul_pinnedTimeDomain T ñ hc,
    Module.finrank_fintype_fun_eq_card, card_ne_nodeSet, Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul, mul_inv_cancel₀ (pow_ne_zero _ hc.ne'), Complex.ofReal_one, one_mul]

end LabelledTree

namespace Couple

variable {d : ℕ} {L : ℝ} {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ} (D : Couple)

/-- On the decorations induced by a couple, the marked Wick weight of `σ` (pair `{a, b}`
removed) is `∏_{𝔩 ∈ ℒ(C)_+ ∖ {a,b}} M^{η_𝔩,η_{σ(𝔩)}}(κ(𝔩))`. -/
theorem markedWickWeight_decoLeft_decoRight (a : ↥D.T.leafSet) (b : ↥D.T'.leafSet)
    (κ : D.Decoration d) :
    markedWickWeight L M a b D.σ (D.decoLeft κ) (D.decoRight κ) =
      ∏ l : {l : D.PosLeaf // l.1 ≠ Sum.inl a ∧ l.1 ≠ Sum.inr b},
        M (D.leafColour l.1.1) (D.leafColour (D.σ l.1.1)) (freq L (κ l.1)) := by
  classical
  unfold markedWickWeight
  rw [D.sumElim_decoLeft_decoRight]
  symm
  refine prod_bij (fun l _ ↦ l.1.1) (fun l _ ↦ ?_) (fun l₁ _ l₂ _ h ↦ ?_) (fun l hl ↦ ?_)
    (fun l _ ↦ ?_)
  · exact mem_filter.mpr ⟨mem_univ _, l.1.2, l.2.1, l.2.2⟩
  · exact Subtype.ext (Subtype.ext h)
  · obtain ⟨-, h1, h2, h3⟩ := mem_filter.mp hl
    exact ⟨⟨⟨l, h1⟩, h2, h3⟩, mem_univ _, rfl⟩
  · rw [ite_eq_left (D.leafWave_add_leafWave_σ κ l.1.1), D.leafWave_pos κ l.1]
    rfl

theorem decoLeft_decoRight_injective {κ κ' : D.Decoration d}
    (h1 : D.decoLeft κ = D.decoLeft κ') (h2 : D.decoRight κ = D.decoRight κ') : κ = κ' := by
  funext l
  have h : D.leafWave κ = D.leafWave κ' := by
    rw [← D.sumElim_decoLeft_decoRight, ← D.sumElim_decoLeft_decoRight, h1, h2]
  rw [← D.leafWave_pos κ l, ← D.leafWave_pos κ' l, h]

end Couple

namespace FlowerCouple

variable {N m₁ m₂ : ℕ} {η η' : Fin 2} {ι : ℤˣ} (C : FlowerCouple N m₁ m₂ η η' ι)

theorem pinnedTimeDomain_eq_preimage (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (t s : ℝ) :
    C.pinnedTimeDomain hm₁ hm₂ t s =
      (MeasurableEquiv.sumPiEquivProdPi fun _ : C.PinnedNode hm₁ hm₂ ↦ ℝ) ⁻¹'
        (C.T₀.toTree.pinnedTimeDomain (C.T₀.flowerParent hm₁) t s ×ˢ
          C.T₁.toTree.pinnedTimeDomain (C.T₁.flowerParent hm₂) t s) := rfl

/-- Fubini on `I_C(t, t_𝔣) = I_{T₀}(t, t_𝔣) × I_{T₁}(t, t_𝔣)` for product integrands. -/
theorem setIntegral_pinnedTimeDomain_prod (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (t s : ℝ)
    (g : C.PinnedNode hm₁ hm₂ → ℝ → ℂ) :
    ∫ τ in C.pinnedTimeDomain hm₁ hm₂ t s, ∏ v, g v (τ v) =
      (∫ τ in C.T₀.toTree.pinnedTimeDomain (C.T₀.flowerParent hm₁) t s,
          ∏ v, g (Sum.inl v) (τ v)) *
        ∫ τ in C.T₁.toTree.pinnedTimeDomain (C.T₁.flowerParent hm₂) t s,
          ∏ v, g (Sum.inr v) (τ v) := by
  have hmp := volume_measurePreserving_sumPiEquivProdPi (fun _ : C.PinnedNode hm₁ hm₂ ↦ ℝ)
  have h := hmp.setIntegral_preimage_emb
    (MeasurableEquiv.sumPiEquivProdPi fun _ : C.PinnedNode hm₁ hm₂ ↦ ℝ).measurableEmbedding
    (fun y ↦ (∏ v, g (Sum.inl v) (y.1 v)) * ∏ v, g (Sum.inr v) (y.2 v))
    (C.T₀.toTree.pinnedTimeDomain (C.T₀.flowerParent hm₁) t s ×ˢ
      C.T₁.toTree.pinnedTimeDomain (C.T₁.flowerParent hm₂) t s)
  rw [pinnedTimeDomain_eq_preimage]
  have hfun : ∀ τ : C.PinnedNode hm₁ hm₂ → ℝ, ∏ v, g v (τ v) =
      (∏ v, g (Sum.inl v)
        (((MeasurableEquiv.sumPiEquivProdPi fun _ : C.PinnedNode hm₁ hm₂ ↦ ℝ) τ).1 v)) *
        ∏ v, g (Sum.inr v)
          (((MeasurableEquiv.sumPiEquivProdPi fun _ : C.PinnedNode hm₁ hm₂ ↦ ℝ) τ).2 v) :=
    fun τ ↦ Fintype.prod_sum_type _
  simp_rw [hfun]
  rw [h]
  exact setIntegral_prod_mul (μ := volume) (ν := volume)
    (fun x : {v : ↥C.T₀.toTree.nodeSet // v ≠ C.T₀.flowerParent hm₁} → ℝ ↦
      ∏ v, g (Sum.inl v) (x v))
    (fun y : {v : ↥C.T₁.toTree.nodeSet // v ≠ C.T₁.flowerParent hm₂} → ℝ ↦
      ∏ v, g (Sum.inr v) (y v)) _ _

/-! ### The decoration bijection for a flower couple -/

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ}

omit [Fact (0 < L)] in
/-- On the decorations induced by the couple, the marked Wick weight of `σ` is
`∏_{𝔩 ∈ ℒ(C)_+ ∖ {𝔣₀,𝔣₁}} M^{η_𝔩,η_{σ(𝔩)}}(κ(𝔩))`. -/
theorem markedWickWeight_deco (κ : C.toCouple.Decoration d) :
    markedWickWeight L M C.T₀.flowerLeaf C.T₁.flowerLeaf C.σ (C.toCouple.decoLeft κ)
        (C.toCouple.decoRight κ) =
      ∏ l : C.PairedLeaf, M (C.toCouple.leafColour l.1.1)
        (C.toCouple.leafColour (C.toCouple.σ l.1.1)) (freq L (κ l.1)) :=
  C.toCouple.markedWickWeight_decoLeft_decoRight C.T₀.flowerLeaf C.T₁.flowerLeaf κ

omit [Fact (0 < L)] in
/-- If the `M`-product of a couple decoration does not vanish, then every leaf other than the
flowers carries a wave number in `B_R`. -/
theorem leafWave_mem_ballFinset_of_ne_zero
    (hσ : C.σ (Sum.inl C.T₀.flowerLeaf) = Sum.inr C.T₁.flowerLeaf) {R : ℝ} (hR : 0 ≤ R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) (hL : 0 < L) (κ : C.toCouple.Decoration d)
    (hne : ∏ l : C.PairedLeaf, M (C.toCouple.leafColour l.1.1)
      (C.toCouple.leafColour (C.toCouple.σ l.1.1)) (freq L (κ l.1)) ≠ 0)
    (l : CoupleLeaf C.toCouple.T C.toCouple.T') (h0 : l ≠ Sum.inl C.T₀.flowerLeaf)
    (h1 : l ≠ Sum.inr C.T₁.flowerLeaf) :
    C.toCouple.leafWave κ l ∈ ballFinset L R d := by
  have hpos : ∀ p : C.toCouple.PosLeaf, p.1 ≠ Sum.inl C.T₀.flowerLeaf →
      p.1 ≠ Sum.inr C.T₁.flowerLeaf → κ p ∈ ballFinset L R d := by
    intro p hp0 hp1
    by_contra hb
    refine hne (prod_eq_zero (mem_univ ⟨p, hp0, hp1⟩) (hM _ _ _ ?_))
    rw [mem_ballFinset hL hR] at hb
    exact lt_of_not_ge hb
  have hinv := C.toCouple.σ_involutive
  have hσ' : C.toCouple.σ (Sum.inl C.T₀.flowerLeaf) = Sum.inr C.T₁.flowerLeaf := hσ
  rcases C.toCouple.sign_eq_one_or_neg_one l with hl | hl
  · rw [show C.toCouple.leafWave κ l = κ ⟨l, hl⟩ by simp [Couple.leafWave, hl]]
    exact hpos ⟨l, hl⟩ h0 h1
  · have hne1 : ¬coupleLeafSign l = 1 := fun h ↦ neg_one_ne_one_units (hl.symm.trans h)
    rw [show C.toCouple.leafWave κ l = -κ ⟨C.toCouple.σ l, C.toCouple.sign_σ_of_neg hl⟩ by
      simp [Couple.leafWave, hne1], neg_mem_ballFinset_iff hL hR]
    refine hpos _ (fun h ↦ h1 ?_) (fun h ↦ h0 ?_)
    · exact (hinv l).symm.trans ((congrArg C.toCouple.σ h).trans hσ')
    · exact (hinv l).symm.trans ((congrArg C.toCouple.σ (h.trans hσ'.symm)).trans (hinv _))

/-- The map `κ ↦ (K_C(·)(κ)|_{T₀}, K_C(·)(κ)|_{T₁})`. -/
def decoPair {k k𝔣 : Fin d → ℤ} (κ : C.Decorations d k k𝔣) :
    Decoration d C.T₀.toTree × Decoration d C.T₁.toTree :=
  (C.toCouple.decoLeft κ.1.1, C.toCouple.decoRight κ.1.1)

omit [Fact (0 < L)] in
theorem decoPair_injective (k k𝔣 : Fin d → ℤ) :
    Function.Injective (C.decoPair (k := k) (k𝔣 := k𝔣)) := by
  intro κ κ' h
  exact Subtype.ext (Subtype.ext (C.toCouple.decoLeft_decoRight_injective
    (congrArg Prod.fst h) (congrArg Prod.snd h)))

theorem decoPair_mem
    (hσ : C.σ (Sum.inl C.T₀.flowerLeaf) = Sum.inr C.T₁.flowerLeaf) {R : ℝ} (hR : 0 ≤ R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) {k k𝔣 : Fin d → ℤ}
    (κ : C.Decorations d k k𝔣)
    (hne : ∏ l : C.PairedLeaf, M (C.toCouple.leafColour l.1.1)
      (C.toCouple.leafColour (C.toCouple.σ l.1.1)) (freq L (κ.1.1 l.1)) ≠ 0) :
    C.decoPair κ ∈ C.T₀.decoFinsetF L R k k𝔣 ×ˢ C.T₁.decoFinsetF L R (-k) (-k𝔣) := by
  have hL : (0 : ℝ) < L := Fact.out
  refine mem_product.mpr ⟨FlowerTree.mem_decoFinsetF.mpr ⟨κ.2, fun l hl ↦ ?_, κ.1.2⟩,
    FlowerTree.mem_decoFinsetF.mpr ⟨C.leafWave_flower₁_of_σ hσ κ, fun l hl ↦ ?_, ?_⟩⟩
  · exact C.leafWave_mem_ballFinset_of_ne_zero hσ hR hM hL κ.1.1 hne _
      (fun h ↦ hl (Sum.inl_injective h)) Sum.inl_ne_inr
  · exact C.leafWave_mem_ballFinset_of_ne_zero hσ hR hM hL κ.1.1 hne _ Sum.inr_ne_inl
      (fun h ↦ hl (Sum.inr_injective h))
  · have h0 := C.toCouple.nodeWaveLeft_add_nodeWaveRight_root κ.1.1
    rw [κ.1.2] at h0
    exact eq_neg_of_add_eq_zero_right h0

omit [Fact (0 < L)] in
/-- Surjectivity of the decoration correspondence: a pair `(κ₀, κ₁)` with non-vanishing marked
Wick weight comes from a decoration of the flower couple. -/
theorem exists_decoPair_eq
    (hσ : C.σ (Sum.inl C.T₀.flowerLeaf) = Sum.inr C.T₁.flowerLeaf) {R : ℝ} {k k𝔣 : Fin d → ℤ}
    {κ₀ : Decoration d C.T₀.toTree} {κ₁ : Decoration d C.T₁.toTree}
    (h₀ : κ₀ ∈ C.T₀.decoFinsetF L R k k𝔣) (h₁ : κ₁ ∈ C.T₁.decoFinsetF L R (-k) (-k𝔣))
    (hne : markedWickWeight L M C.T₀.flowerLeaf C.T₁.flowerLeaf C.σ κ₀ κ₁ ≠ 0) :
    ∃ κ : C.Decorations d k k𝔣, C.decoPair κ = (κ₀, κ₁) := by
  classical
  obtain ⟨hf₀, -, hk₀⟩ := FlowerTree.mem_decoFinsetF.mp h₀
  obtain ⟨hf₁, -, -⟩ := FlowerTree.mem_decoFinsetF.mp h₁
  have hσinv : C.σ (Sum.inr C.T₁.flowerLeaf) = Sum.inl C.T₀.flowerLeaf := by
    rw [← hσ]
    exact C.isCouplingMap.1 _
  have hcon : ∀ l : CoupleLeaf C.T₀.toTree C.T₁.toTree, coupleLeafSign l = 1 →
      Sum.elim κ₀ κ₁ l + Sum.elim κ₀ κ₁ (C.σ l) = 0 := by
    intro l hl
    by_cases h0 : l = Sum.inl C.T₀.flowerLeaf
    · rw [h0, hσ]
      simp only [Sum.elim_inl, Sum.elim_inr, hf₀, hf₁, add_neg_cancel]
    by_cases h1 : l = Sum.inr C.T₁.flowerLeaf
    · rw [h1, hσinv]
      simp only [Sum.elim_inl, Sum.elim_inr, hf₀, hf₁, neg_add_cancel]
    by_contra hc
    exact hne (prod_eq_zero (mem_filter.mpr ⟨mem_univ _, hl, h0, h1⟩)
      (ite_eq_right_iff.mpr fun h ↦ absurd h hc))
  have hw := C.toCouple.leafWave_restrict (κ₁ := κ₀) (κ₂ := κ₁) hcon
  have hfst : C.toCouple.decoLeft (fun l : C.toCouple.PosLeaf ↦ Sum.elim κ₀ κ₁ l.1) = κ₀ :=
    funext fun l ↦ congrFun hw (Sum.inl l)
  have hsnd : C.toCouple.decoRight (fun l : C.toCouple.PosLeaf ↦ Sum.elim κ₀ κ₁ l.1) = κ₁ :=
    funext fun l ↦ congrFun hw (Sum.inr l)
  have hroot : C.toCouple.nodeWaveLeft (fun l : C.toCouple.PosLeaf ↦ Sum.elim κ₀ κ₁ l.1) [] =
      k := by
    rw [← C.toCouple.waveNumber_decoLeft, hfst]
    exact hk₀
  have hflower : C.toCouple.leafWave (fun l : C.toCouple.PosLeaf ↦ Sum.elim κ₀ κ₁ l.1)
      (Sum.inl C.T₀.flowerLeaf) = k𝔣 :=
    (congrFun hw _).trans hf₀
  exact ⟨⟨⟨_, hroot⟩, hflower⟩, Prod.ext hfst hsnd⟩

theorem sum_decoFinsetF_markedWickWeight
    (hσ : C.σ (Sum.inl C.T₀.flowerLeaf) = Sum.inr C.T₁.flowerLeaf) {R : ℝ} (hR : 0 < R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (G : Decoration d C.T₀.toTree → Decoration d C.T₁.toTree → ℂ) (k k𝔣 : Fin d → ℤ) :
    ∑ κ₀ ∈ C.T₀.decoFinsetF L R k k𝔣, ∑ κ₁ ∈ C.T₁.decoFinsetF L R (-k) (-k𝔣),
        G κ₀ κ₁ * markedWickWeight L M C.T₀.flowerLeaf C.T₁.flowerLeaf C.σ κ₀ κ₁ =
      ∑' κ : C.Decorations d k k𝔣,
        G (C.toCouple.decoLeft κ.1.1) (C.toCouple.decoRight κ.1.1) *
          ∏ l : C.PairedLeaf,
            M (C.toCouple.leafColour l.1.1) (C.toCouple.leafColour (C.toCouple.σ l.1.1))
              (freq L (κ.1.1 l.1)) := by
  classical
  obtain ⟨H, hH⟩ : ∃ H : Decoration d C.T₀.toTree × Decoration d C.T₁.toTree → ℂ,
      H = fun p ↦ G p.1 p.2 *
        markedWickWeight L M C.T₀.flowerLeaf C.T₁.flowerLeaf C.σ p.1 p.2 := ⟨_, rfl⟩
  set P := C.T₀.decoFinsetF L R k k𝔣 ×ˢ C.T₁.decoFinsetF L R (-k) (-k𝔣) with hP
  have hLHS : ∑ κ₀ ∈ C.T₀.decoFinsetF L R k k𝔣, ∑ κ₁ ∈ C.T₁.decoFinsetF L R (-k) (-k𝔣),
      G κ₀ κ₁ * markedWickWeight L M C.T₀.flowerLeaf C.T₁.flowerLeaf C.σ κ₀ κ₁ =
      ∑ x ∈ P, H x := by
    rw [hH, hP, ← sum_product']
  have hRHS : ∀ κ : C.Decorations d k k𝔣,
      G (C.toCouple.decoLeft κ.1.1) (C.toCouple.decoRight κ.1.1) *
        ∏ l : C.PairedLeaf,
          M (C.toCouple.leafColour l.1.1) (C.toCouple.leafColour (C.toCouple.σ l.1.1))
            (freq L (κ.1.1 l.1)) = H (C.decoPair κ) := fun κ ↦ by
    rw [hH]
    exact congrArg (G _ _ * ·) (C.markedWickWeight_deco κ.1.1).symm
  have hzero : ∀ κ ∉ P.preimage C.decoPair ((C.decoPair_injective k k𝔣).injOn),
      H (C.decoPair κ) = 0 := by
    intro κ hκ
    rw [mem_preimage] at hκ
    rw [← hRHS κ]
    by_contra hne
    exact hκ (C.decoPair_mem hσ hR.le hM κ (right_ne_zero_of_mul hne))
  have hsurj : ∀ x ∈ P, x ∉ Set.range (C.decoPair (k := k) (k𝔣 := k𝔣)) → H x = 0 := by
    rintro ⟨κ₀, κ₁⟩ hx hxr
    by_contra hne
    obtain ⟨h₀, h₁⟩ := mem_product.mp hx
    rw [hH] at hne
    obtain ⟨κ, hκ⟩ := C.exists_decoPair_eq hσ h₀ h₁ (right_ne_zero_of_mul hne)
    exact hxr ⟨κ, hκ⟩
  rw [hLHS, tsum_congr hRHS, tsum_eq_sum hzero, sum_preimage C.decoPair P _ H hsurj]

/-! ### The per-couple identity -/

omit [Fact (0 < L)] in
/-- The prefactor of eq. (3.59) as the product of the prefactors of eq. (3.53) of the two trees,
after the rescaling `t_𝔫 = ε^{-1} t'_𝔫` of the `b_i - 1` integrated node times of each tree. -/
theorem flower_prefactor {ε : ℝ} (hε : ε ≠ 0) (hL : L ≠ 0) (b₁ b₂ : ℕ) (h₁ : 1 ≤ b₁)
    (h₂ : 1 ≤ b₂) :
    (-(Complex.I * ε)) ^ b₁ / (L : ℂ) ^ (d * (2 * b₁ - 1)) * ((ε⁻¹ ^ (b₁ - 1) : ℝ) : ℂ) *
      ((-(Complex.I * ε)) ^ b₂ / (L : ℂ) ^ (d * (2 * b₂ - 1)) * ((ε⁻¹ ^ (b₂ - 1) : ℝ) : ℂ)) =
    (ε : ℂ) ^ 2 * (-Complex.I) ^ (b₁ + b₂) / (L : ℂ) ^ (2 * d * (b₁ + b₂ - 1)) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' h₁
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' h₂
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL
  have e1 : d * (2 * (a + 1) - 1) = d * (2 * a + 1) := by congr 1
  have e2 : d * (2 * (c + 1) - 1) = d * (2 * c + 1) := by congr 1
  have e3 : 2 * d * (a + 1 + (c + 1) - 1) = d * (2 * a + 1) + d * (2 * c + 1) := by
    rw [show a + 1 + (c + 1) - 1 = a + c + 1 by omega]; ring
  push_cast
  rw [e1, e2, e3, pow_add (L : ℂ)]
  rw [neg_mul_eq_neg_mul, mul_pow, mul_pow, inv_pow, inv_pow]
  field_simp
  ring

omit [Fact (0 < L)] in
/-- `𝒢_T`'s deterministic factor at times `(ε⁻¹t, ε⁻¹s)`, after the substitution
`t_𝔫 = ε⁻¹ t'_𝔫` of the `n(T) - 1` integrated node times. -/
theorem _root_.WaveTurbulence.FlowerTree.kernelDet_inv_mul {N n : ℕ} {ι : ℤˣ} {η : Fin 2}
    (F : FlowerTree N n ι η) (hn : 1 ≤ n) (Q : Fin 2 → Multiplier d) {ε : ℝ} (hε : 0 < ε)
    (t s : ℝ) (κ : Decoration d F.toTree) :
    F.kernelDet L Q hn (ε⁻¹ * t) (ε⁻¹ * s) κ =
      nodePhase L F.toTree κ (F.flowerParent hn).1 (ε⁻¹ * s) *
        (∏ w ∈ F.toTree.nodeSet, nodeWeight L Q F.toTree w κ) *
        (((ε⁻¹ ^ (F.toTree.numNodes - 1) : ℝ) : ℂ) *
          ∫ τ in F.toTree.pinnedTimeDomain (F.flowerParent hn) t s,
            ∏ w : {w : ↥F.toTree.nodeSet // w ≠ F.flowerParent hn},
              nodePhase L F.toTree κ w.1.1 (ε⁻¹ * τ w)) := by
  unfold FlowerTree.kernelDet
  rw [LabelledTree.setIntegral_pinnedTimeDomain_mul _ _ (inv_pos.mpr hε)]
  simp only [Pi.smul_apply, smul_eq_mul]

omit [Fact (0 < L)] in
theorem prod_nodeSign_eq :
    ∏ v : C.toCouple.Node, ((C.toCouple.nodeSign v : ℤ) : ℂ) =
      (∏ w ∈ C.T₀.toTree.nodeSet, ((C.T₀.toTree.signAt w : ℤ) : ℂ)) *
        ∏ w ∈ C.T₁.toTree.nodeSet, ((C.T₁.toTree.signAt w : ℤ) : ℂ) := by
  rw [Fintype.prod_sum_type, ← prod_coe_sort C.T₀.toTree.nodeSet,
    ← prod_coe_sort C.T₁.toTree.nodeSet]
  rfl

omit [Fact (0 < L)] in
theorem prod_nodeWeight_eq (Q : Fin 2 → Multiplier d) (κ : C.toCouple.Decoration d) :
    ∏ v : C.toCouple.Node, C.toCouple.nodeWeight L Q κ v =
      (∏ w ∈ C.T₀.toTree.nodeSet, nodeWeight L Q C.T₀.toTree w (C.toCouple.decoLeft κ)) *
        ∏ w ∈ C.T₁.toTree.nodeSet, nodeWeight L Q C.T₁.toTree w (C.toCouple.decoRight κ) := by
  rw [Fintype.prod_sum_type, ← prod_coe_sort C.T₀.toTree.nodeSet,
    ← prod_coe_sort C.T₁.toTree.nodeSet]
  rfl

omit [Fact (0 < L)] in
/-- The pinned phase of `𝒢_C` is the product of the pinned phases of `𝒢_{T₀}` and `𝒢_{T₁}`. -/
theorem exp_pinnedPhase_eq (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (ε s : ℝ)
    (κ : C.toCouple.Decoration d) :
    Complex.exp (Complex.I * (ε⁻¹ : ℂ) * s *
      (((C.toCouple.nodeSign (Sum.inl (C.T₀.flowerParent hm₁)) : ℤ) : ℂ) *
          (C.toCouple.nodeResonance L κ (Sum.inl (C.T₀.flowerParent hm₁)) : ℂ) +
        ((C.toCouple.nodeSign (Sum.inr (C.T₁.flowerParent hm₂)) : ℤ) : ℂ) *
          (C.toCouple.nodeResonance L κ (Sum.inr (C.T₁.flowerParent hm₂)) : ℂ))) =
      nodePhase L C.T₀.toTree (C.toCouple.decoLeft κ) (C.T₀.flowerParent hm₁).1 (ε⁻¹ * s) *
        nodePhase L C.T₁.toTree (C.toCouple.decoRight κ) (C.T₁.flowerParent hm₂).1
          (ε⁻¹ * s) := by
  have e1 : C.toCouple.nodeSign (Sum.inl (C.T₀.flowerParent hm₁)) =
      C.T₀.toTree.signAt (C.T₀.flowerParent hm₁).1 := rfl
  have e2 : C.toCouple.nodeSign (Sum.inr (C.T₁.flowerParent hm₂)) =
      C.T₁.toTree.signAt (C.T₁.flowerParent hm₂).1 := rfl
  have e3 : C.toCouple.nodeResonance L κ (Sum.inl (C.T₀.flowerParent hm₁)) =
      nodeResonance L C.T₀.toTree (C.T₀.flowerParent hm₁).1 (C.toCouple.decoLeft κ) := rfl
  have e4 : C.toCouple.nodeResonance L κ (Sum.inr (C.T₁.flowerParent hm₂)) =
      nodeResonance L C.T₁.toTree (C.T₁.flowerParent hm₂).1 (C.toCouple.decoRight κ) := rfl
  unfold nodePhase
  rw [← Complex.exp_add, e1, e2, e3, e4]
  congr 1
  push_cast
  ring

omit [Fact (0 < L)] in
/-- The time integral of `𝒢_C` is the product of the (rescaled) time integrals of the trees. -/
theorem setIntegral_pinnedPhase_eq (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (ε t s : ℝ)
    (κ : C.toCouple.Decoration d) :
    ∫ τ in C.pinnedTimeDomain hm₁ hm₂ t s, ∏ v : C.PinnedNode hm₁ hm₂,
      Complex.exp (Complex.I * ((C.toCouple.nodeSign (C.pinnedNodeVal v) : ℤ) : ℂ) *
        (ε⁻¹ : ℂ) * (C.toCouple.nodeResonance L κ (C.pinnedNodeVal v) : ℂ) * τ v) =
      (∫ τ in C.T₀.toTree.pinnedTimeDomain (C.T₀.flowerParent hm₁) t s,
        ∏ w : {w : ↥C.T₀.toTree.nodeSet // w ≠ C.T₀.flowerParent hm₁},
          nodePhase L C.T₀.toTree (C.toCouple.decoLeft κ) w.1.1 (ε⁻¹ * τ w)) *
      ∫ τ in C.T₁.toTree.pinnedTimeDomain (C.T₁.flowerParent hm₂) t s,
        ∏ w : {w : ↥C.T₁.toTree.nodeSet // w ≠ C.T₁.flowerParent hm₂},
          nodePhase L C.T₁.toTree (C.toCouple.decoRight κ) w.1.1 (ε⁻¹ * τ w) := by
  rw [C.setIntegral_pinnedTimeDomain_prod hm₁ hm₂ t s (fun v x ↦ Complex.exp (Complex.I *
    ((C.toCouple.nodeSign (C.pinnedNodeVal v) : ℤ) : ℂ) * (ε⁻¹ : ℂ) *
      (C.toCouple.nodeResonance L κ (C.pinnedNodeVal v) : ℂ) * x))]
  have h0 : ∀ τ : {w : ↥C.T₀.toTree.nodeSet // w ≠ C.T₀.flowerParent hm₁} → ℝ,
      ∏ w, Complex.exp (Complex.I *
        ((C.toCouple.nodeSign (C.pinnedNodeVal (hm₁ := hm₁) (hm₂ := hm₂) (Sum.inl w)) : ℤ) :
          ℂ) * (ε⁻¹ : ℂ) *
          (C.toCouple.nodeResonance L κ
            (C.pinnedNodeVal (hm₁ := hm₁) (hm₂ := hm₂) (Sum.inl w)) : ℂ) * τ w) =
      ∏ w, nodePhase L C.T₀.toTree (C.toCouple.decoLeft κ) w.1.1 (ε⁻¹ * τ w) := by
    intro τ
    refine prod_congr rfl fun w _ ↦ ?_
    have e1 : C.toCouple.nodeSign (C.pinnedNodeVal (hm₁ := hm₁) (hm₂ := hm₂) (Sum.inl w)) =
        C.T₀.toTree.signAt w.1.1 := rfl
    have e2 : C.toCouple.nodeResonance L κ
        (C.pinnedNodeVal (hm₁ := hm₁) (hm₂ := hm₂) (Sum.inl w)) =
        nodeResonance L C.T₀.toTree w.1.1 (C.toCouple.decoLeft κ) := rfl
    unfold nodePhase
    rw [e1, e2]
    congr 1
    push_cast
    ring
  have h1 : ∀ τ : {w : ↥C.T₁.toTree.nodeSet // w ≠ C.T₁.flowerParent hm₂} → ℝ,
      ∏ w, Complex.exp (Complex.I *
        ((C.toCouple.nodeSign (C.pinnedNodeVal (hm₁ := hm₁) (hm₂ := hm₂) (Sum.inr w)) : ℤ) :
          ℂ) * (ε⁻¹ : ℂ) *
          (C.toCouple.nodeResonance L κ
            (C.pinnedNodeVal (hm₁ := hm₁) (hm₂ := hm₂) (Sum.inr w)) : ℂ) * τ w) =
      ∏ w, nodePhase L C.T₁.toTree (C.toCouple.decoRight κ) w.1.1 (ε⁻¹ * τ w) := by
    intro τ
    refine prod_congr rfl fun w _ ↦ ?_
    have e1 : C.toCouple.nodeSign (C.pinnedNodeVal (hm₁ := hm₁) (hm₂ := hm₂) (Sum.inr w)) =
        C.T₁.toTree.signAt w.1.1 := rfl
    have e2 : C.toCouple.nodeResonance L κ
        (C.pinnedNodeVal (hm₁ := hm₁) (hm₂ := hm₂) (Sum.inr w)) =
        nodeResonance L C.T₁.toTree w.1.1 (C.toCouple.decoRight κ) := rfl
    unfold nodePhase
    rw [e1, e2]
    congr 1
    push_cast
    ring
  simp_rw [h0, h1]

omit [Fact (0 < L)] in
theorem mul_shuffle_aux {R : Type*} [CommSemiring R]
    (c₀ S₀ c₁ S₁ φ₀ W₀ e₀ I₀ φ₁ W₁ e₁ I₁ P : R) :
    c₀ * S₀ * (c₁ * S₁) * (φ₀ * W₀ * (e₀ * I₀) * (φ₁ * W₁ * (e₁ * I₁)) * P) =
      c₀ * e₀ * (c₁ * e₁) * (S₀ * S₁) * (W₀ * W₁ * (φ₀ * φ₁) * (I₀ * I₁) * P) := by
  ring

theorem kernel_eq_sum_decoFinsetF {N b₁ b₂ : ℕ} {η𝔣 η𝔣' : Fin 2} {ι𝔣 : ℤˣ}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) {C : FlowerCouple N m₁ m₂ η η' ι}
    (hC : C ∈ flowerCoupleFinset N m₁ b₁ m₂ b₂ hm₁ hm₂ η η' ι ι𝔣 η𝔣 η𝔣')
    {ε : ℝ} (hε : 0 < ε) (Q : Fin 2 → Multiplier d) {R : ℝ} (hR : 0 < R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) (t s : ℝ) (k k𝔣 : Fin d → ℤ) :
    C.T₀.kernelConst ε L d * C.T₁.kernelConst ε L d *
        ∑ κ₀ ∈ C.T₀.decoFinsetF L R k k𝔣, ∑ κ₁ ∈ C.T₁.decoFinsetF L R (-k) (-k𝔣),
          C.T₀.kernelDet L Q hm₁ (ε⁻¹ * t) (ε⁻¹ * s) κ₀ *
            C.T₁.kernelDet L Q hm₂ (ε⁻¹ * t) (ε⁻¹ * s) κ₁ *
              markedWickWeight L M C.T₀.flowerLeaf C.T₁.flowerLeaf C.σ κ₀ κ₁ =
      C.kernel ε L Q M hm₁ hm₂ (FlowerCouple.σ_flowerLeaf_of_mem hC) t s k k𝔣 := by
  have hσ := FlowerCouple.σ_flowerLeaf_of_mem hC
  have hmem := (Set.Finite.mem_toFinset _).mp hC
  obtain ⟨hn₀, hn₁⟩ := FlowerCouple.numNodes_eq hmem
  have hcard := FlowerCouple.card_node_eq_of_mem hC
  have hb₁ : 1 ≤ b₁ := hn₀ ▸ hm₁.trans C.T₀.le_numNodes
  have hb₂ : 1 ≤ b₂ := hn₁ ▸ hm₂.trans C.T₁.le_numNodes
  rw [C.sum_decoFinsetF_markedWickWeight hσ hR hM
    (fun κ₀ κ₁ ↦ C.T₀.kernelDet L Q hm₁ (ε⁻¹ * t) (ε⁻¹ * s) κ₀ *
      C.T₁.kernelDet L Q hm₂ (ε⁻¹ * t) (ε⁻¹ * s) κ₁) k k𝔣]
  unfold FlowerCouple.kernel
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun κ ↦ ?_
  rcases κ with ⟨⟨κ, -⟩, -⟩
  dsimp only
  rw [FlowerTree.kernelDet_inv_mul C.T₀ hm₁ Q hε t s (C.toCouple.decoLeft κ),
    FlowerTree.kernelDet_inv_mul C.T₁ hm₂ Q hε t s (C.toCouple.decoRight κ)]
  unfold FlowerTree.kernelConst
  rw [mul_shuffle_aux, hn₀, hn₁, flower_prefactor hε.ne' (ne_of_gt Fact.out) b₁ b₂ hb₁ hb₂,
    hcard, C.prod_nodeSign_eq, C.prod_nodeWeight_eq Q κ, C.exp_pinnedPhase_eq hm₁ hm₂ ε s κ,
    C.setIntegral_pinnedPhase_eq hm₁ hm₂ ε t s κ]

end FlowerCouple

/-! ### Summing over flower couples -/

theorem FlowerCouple.mem_flowerCoupleFinset_iff {N m₁ b₁ m₂ b₂ : ℕ} {hm₁ : 1 ≤ m₁}
    {hm₂ : 1 ≤ m₂} {η η' η𝔣 η𝔣' : Fin 2} {ι ι𝔣 : ℤˣ} {C : FlowerCouple N m₁ m₂ η η' ι} :
    C ∈ flowerCoupleFinset N m₁ b₁ m₂ b₂ hm₁ hm₂ η η' ι ι𝔣 η𝔣 η𝔣' ↔
      C.T₀ ∈ flowerTreesLeavesSC N m₁ (4 * b₁) ι η ι𝔣 η𝔣 ∧
        C.T₁ ∈ flowerTreesLeavesSC N m₂ (4 * b₂) (-ι) η' (-ι𝔣) η𝔣' ∧
          C.σ (Sum.inl C.T₀.flowerLeaf) = Sum.inr C.T₁.flowerLeaf := by
  rw [flowerCoupleFinset, Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · rintro ⟨h0, h1, h2⟩
    have hc0 : C.T₀.toTree.leafSet.card = 4 * b₁ + 1 :=
      (mem_filter.mp (mem_filter.mp h0).1).2
    have hc1 : C.T₁.toTree.leafSet.card = 4 * b₂ + 1 :=
      (mem_filter.mp (mem_filter.mp h1).1).2
    rw [C.T₀.card_leafSet_toTree] at hc0
    rw [C.T₁.card_leafSet_toTree] at hc1
    have t0 := C.T₀.toTree_mem_trees
    have t1 := C.T₁.toTree_mem_trees
    rw [show C.T₀.toTree.numNodes = b₁ by omega] at t0
    rw [show C.T₁.toTree.numNodes = b₂ by omega] at t1
    exact ⟨⟨t0, t1⟩, h0, h1, h2⟩

theorem sum_flowerTrees_sum_couplings_eq (N m₁ b₁ m₂ b₂ : ℕ) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (η η' : Fin 2) (ι ι𝔣 : ℤˣ) (η𝔣 η𝔣' : Fin 2) (f : FlowerCouple N m₁ m₂ η η' ι → ℂ) :
    ∑ F₀ ∈ flowerTreesLeavesSC N m₁ (4 * b₁) ι η ι𝔣 η𝔣,
      ∑ F₁ ∈ flowerTreesLeavesSC N m₂ (4 * b₂) (-ι) η' (-ι𝔣) η𝔣',
        ∑ σ ∈ ((signedCouplings (coupleLeafSign (T := F₀.toTree) (T' := F₁.toTree))).filter
            (fun σ ↦ σ (Sum.inl F₀.flowerLeaf) = Sum.inr F₁.flowerLeaf)).attach,
          f ⟨F₀, F₁, σ.1, isCouplingMap_iff.mpr (mem_signedCouplings.mp (mem_filter.mp σ.2).1)⟩ =
      ∑ C ∈ flowerCoupleFinset N m₁ b₁ m₂ b₂ hm₁ hm₂ η η' ι ι𝔣 η𝔣 η𝔣', f C := by
  set A := flowerTreesLeavesSC N m₁ (4 * b₁) ι η ι𝔣 η𝔣 with hA
  set B := flowerTreesLeavesSC N m₂ (4 * b₂) (-ι) η' (-ι𝔣) η𝔣' with hB
  rw [← sum_product' (s := A) (t := B)
      (f := fun F₀ F₁ ↦ ∑ σ ∈ ((signedCouplings (coupleLeafSign (T := F₀.toTree)
          (T' := F₁.toTree))).filter
            (fun σ ↦ σ (Sum.inl F₀.flowerLeaf) = Sum.inr F₁.flowerLeaf)).attach,
          f ⟨F₀, F₁, σ.1, isCouplingMap_iff.mpr (mem_signedCouplings.mp (mem_filter.mp σ.2).1)⟩)]
  rw [sum_sigma']
  refine sum_bij' (fun x _ ↦ ⟨x.1.1, x.1.2, x.2.1,
      isCouplingMap_iff.mpr (mem_signedCouplings.mp (mem_filter.mp x.2.2).1)⟩)
    (fun C hC ↦ ⟨(C.T₀, C.T₁), ⟨C.σ, mem_filter.mpr
      ⟨mem_signedCouplings.mpr (isCouplingMap_iff.mp C.isCouplingMap),
        (FlowerCouple.mem_flowerCoupleFinset_iff.mp hC).2.2⟩⟩⟩) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hp, -⟩ := mem_sigma.mp hx
    obtain ⟨h0, h1⟩ := mem_product.mp hp
    exact FlowerCouple.mem_flowerCoupleFinset_iff.mpr ⟨h0, h1, (mem_filter.mp x.2.2).2⟩
  · intro C hC
    have h := FlowerCouple.mem_flowerCoupleFinset_iff.mp hC
    exact mem_sigma.mpr ⟨mem_product.mpr ⟨h.1, h.2.1⟩, mem_attach _ _⟩
  · intro x _
    rfl
  · intro C _
    rfl
  · intro x _
    rfl

/-! ### Proposition 3.23 -/

/-- **Proposition 3.23 (flower couple representation).** Let `ε > 0`, let `M^{η,η'}` vanish
outside `B_R` (`R > 0`) and let the random initial data satisfy the assumptions of eq. (1.6).
For `m₁, m₂ ≥ 1`, `n_i = 4 b_i ∈ 4ℕ`, colours `η, η', η_𝔣, η_𝔣'`, signs `ι, ι_𝔣`,
`0 ≤ t_𝔣 ≤ t` and `k, k_𝔣 ∈ ℤ_L^d`,
`E[𝒴_{m₁,n₁}^{η,ι,η_𝔣,ι_𝔣}(ε^{-1}t, ε^{-1}t_𝔣, k, k_𝔣)
   𝒴_{m₂,n₂}^{η',-ι,η_𝔣',-ι_𝔣}(ε^{-1}t, ε^{-1}t_𝔣, -k, -k_𝔣)]
  = ∑_{C ∈ \tilde 𝒞_{m₁,n₁,m₂,n₂}^{η,η',ι,-ι}(ι_𝔣,η_𝔣,η_𝔣')} 𝒢_C(ε^{-1}t, ε^{-1}t_𝔣, k, k_𝔣)`. -/
theorem flower_couple_decomposition
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ} {L : ℝ}
    [Fact (0 < L)] {ε : ℝ} (hε : 0 < ε) (Q : Fin 2 → Multiplier d)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {R : ℝ} (hR : 0 < R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M)
    (N : ℕ) {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (b₁ b₂ : ℕ)
    (η η' η𝔣 η𝔣' : Fin 2) (ι ι𝔣 : ℤˣ) {t s : ℝ} (_hs : 0 ≤ s) (_hst : s ≤ t)
    (k k𝔣 : Fin d → ℤ) :
    ∫ ω, flowerKernelSum ε Q (fIni ω) N m₁ (4 * b₁) hm₁ η ι η𝔣 ι𝔣 (ε⁻¹ * t) (ε⁻¹ * s) k k𝔣 *
        flowerKernelSum ε Q (fIni ω) N m₂ (4 * b₂) hm₂ η' (-ι) η𝔣' (-ι𝔣)
          (ε⁻¹ * t) (ε⁻¹ * s) (-k) (-k𝔣) ∂P =
      ∑ C ∈ (flowerCoupleFinset N m₁ b₁ m₂ b₂ hm₁ hm₂ η η' ι ι𝔣 η𝔣 η𝔣').attach,
        C.1.kernel ε L Q M hm₁ hm₂ (FlowerCouple.σ_flowerLeaf_of_mem C.2) t s k k𝔣 := by
  classical
  set g : FlowerCouple N m₁ m₂ η η' ι → ℂ := fun C ↦
    if hC : C ∈ flowerCoupleFinset N m₁ b₁ m₂ b₂ hm₁ hm₂ η η' ι ι𝔣 η𝔣 η𝔣' then
      C.kernel ε L Q M hm₁ hm₂ (FlowerCouple.σ_flowerLeaf_of_mem hC) t s k k𝔣 else 0 with hg
  have hrhs : ∑ C ∈ (flowerCoupleFinset N m₁ b₁ m₂ b₂ hm₁ hm₂ η η' ι ι𝔣 η𝔣 η𝔣').attach,
      C.1.kernel ε L Q M hm₁ hm₂ (FlowerCouple.σ_flowerLeaf_of_mem C.2) t s k k𝔣 =
      ∑ C ∈ flowerCoupleFinset N m₁ b₁ m₂ b₂ hm₁ hm₂ η η' ι ι𝔣 η𝔣 η𝔣', g C := by
    rw [← sum_attach _ g]
    refine sum_congr rfl fun C _ ↦ ?_
    rw [hg]
    dsimp only
    rw [dite_eq_left C.2]
  rw [hrhs, integral_flowerKernelSum_mul_eq_sum ε Q hR hM fIni hdata N hm₁ hm₂,
    ← sum_flowerTrees_sum_couplings_eq]
  refine sum_congr rfl fun F₀ hF₀ ↦ sum_congr rfl fun F₁ hF₁ ↦ ?_
  have hsgn : F₁.toTree.signAt F₁.flowerLeaf.1 = -F₀.toTree.signAt F₀.flowerLeaf.1 := by
    simp only [flowerTreesLeavesSC, mem_filter] at hF₀ hF₁
    have h0 : F₀.flowerSign = ι𝔣 := hF₀.2.1
    have h1 : F₁.flowerSign = -ι𝔣 := hF₁.2.1
    rw [FlowerTree.flowerSign] at h0 h1
    change F₁.toTree.signAt F₁.flowerPos = -F₀.toTree.signAt F₀.flowerPos
    rw [h0, h1]
  simp_rw [hdata.integral_markedLeafProd_mul _ _ _ _ hsgn, mul_sum]
  rw [sum_sum_sum_comm, ← sum_attach]
  refine sum_congr rfl fun σ _ ↦ ?_
  set C : FlowerCouple N m₁ m₂ η η' ι :=
    ⟨F₀, F₁, σ.1, isCouplingMap_iff.mpr (mem_signedCouplings.mp (mem_filter.mp σ.2).1)⟩ with hCdef
  have hC : C ∈ flowerCoupleFinset N m₁ b₁ m₂ b₂ hm₁ hm₂ η η' ι ι𝔣 η𝔣 η𝔣' :=
    FlowerCouple.mem_flowerCoupleFinset_iff.mpr ⟨hF₀, hF₁, (mem_filter.mp σ.2).2⟩
  rw [hg]
  dsimp only
  rw [dite_eq_left hC, ← FlowerCouple.kernel_eq_sum_decoFinsetF hm₁ hm₂ hC hε Q hR hM t s k k𝔣,
    mul_sum]
  refine sum_congr rfl fun κ₁ _ ↦ ?_
  rw [mul_sum]

end WaveTurbulence
