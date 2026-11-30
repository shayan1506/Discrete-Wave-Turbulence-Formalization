/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.MainCharacterizations
public import WaveTurbulence.OrderedCoupleTerm
public import WaveTurbulence.ResonantCount
public import WaveTurbulence.CoupleTimeVolume
public import WaveTurbulence.CoupleTimeIntegral
public import WaveTurbulence.CutRankFunctions
public import WaveTurbulence.TernaryCatalan
public import WaveTurbulence.LipschitzQuadrature
public import WaveTurbulence.IntegralGronwall
public import WaveTurbulence.DysonGaussianPoly
public import WaveTurbulence.SummedCoupleEstimate

/-!
# Resonant couples, gluing and the lattice cubic map (definitions)

Definitions and small lemmas for Section 5 of the paper and for the proof of Theorem 1.1.

* Resonant couples: resonant labellings (Definition 3.6), fully resonant couples, the
  coefficient `\tilde J_C` of eq. (5.2) (`resCoeff`) and the sets `Res_n` (`resonantFinset`).
* The resonant gluing `resGlue`, the converse of the decomposition of Lemma 5.2 (six patterns,
  leaf regrouping, coupling map, signs).
* The fully resonant coefficients `ρ_{L,n}` of eq. (5.7) (`resonantCoeff`) and the volume
  polynomials.
* The lattice cubic map `ℬ_L` (`latTri`).
* Marked ternary trees and the zero-order couple.
* `MicroGood`, `dysonTrunc`, `lbErr` and small lemmas for the proof of Theorem 1.1.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal ComplexConjugate
open MeasureTheory Filter Topology Set

set_option autoImplicit false

namespace WaveTurbulence

open LabelledTree Torus

/-! ## Resonant couples -/

namespace Couple

variable (C : Couple) {d : ℕ}

/-- The pairing condition of Definition 3.6 (eq. (3.11)) for a labelling `π` of the children of
`v`: `(π 0, π 1)` and `(π 2, π 3)` are pairs with cancelling momentum maps, here also required to
have opposite signs (for `d ≥ 1` this follows from the momentum condition, Remark 3.7); `π 4` is
the unpaired child. `IsResonant d v ↔ ∃ π, IsResonantLabelling` (`Iff.rfl`). -/
def IsResonantLabelling (d : ℕ) (v : C.Node) (π : Equiv.Perm (Fin 5)) : Prop :=
  ((C.vtxSign (C.child v (π 0)) : ℤ) + C.vtxSign (C.child v (π 1)) = 0 ∧
      C.momentum d (C.child v (π 0)) + C.momentum d (C.child v (π 1)) = 0) ∧
    ((C.vtxSign (C.child v (π 2)) : ℤ) + C.vtxSign (C.child v (π 3)) = 0 ∧
      C.momentum d (C.child v (π 2)) + C.momentum d (C.child v (π 3)) = 0)

theorem isResonant_iff (v : C.Node) :
    C.IsResonant d v ↔ ∃ π, C.IsResonantLabelling d v π := Iff.rfl

/-- **Fully resonant couples**: every branching node is resonant in the sense of Definition 3.6,
i.e. `Node_res(C) = Node(C)` (Corollary 3.15 and the set `𝓡_n` of Section 3.2). -/
def IsFullyResonant (d : ℕ) : Prop := ∀ v : C.Node, C.IsResonant d v

/-- Full resonance is `n_res(C) = n(C)`; the non-resonant couples `𝒞_n ∖ 𝓡_n` of
Proposition 3.16 are those with `n_res(C) ≠ n(C)`. -/
theorem isFullyResonant_iff_resCount :
    C.IsFullyResonant d ↔ C.resCount d = Fintype.card C.Node := by
  classical
  rw [Couple.resCount, Couple.resSet, ← Finset.card_univ, Finset.card_filter_eq_iff]
  simp [IsFullyResonant]

/-- The coefficient `\tilde J_C(k)` of eq. (5.2):
`(-i)^{n(C)} L^{-2d n(C)} ∑_{κ ∈ 𝒟_k(C)} ∏_𝔫 ι_𝔫 Q_𝔫(κ) ∏_{𝔩 ∈ ℒ(C)_+} M^{η_𝔩, η_{σ(𝔩)}}(κ(𝔩))`. -/
def resCoeff (L : ℝ) (Q : Fin 2 → Multiplier d) (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ)
    (k : Fin d → ℤ) : ℂ :=
  (-Complex.I) ^ Fintype.card C.Node * ((L : ℂ) ^ (2 * d * Fintype.card C.Node))⁻¹ *
    ∑' κ : C.Decorations d k,
      (∏ v : C.Node, ((C.nodeSign v : ℤ) : ℂ) * C.nodeWeight L Q κ.1 v) *
        ∏ l : C.PosLeaf, M (C.leafColour l.1) (C.leafColour (C.σ l.1)) (freq L (κ.1 l))

/-- The branching side `τ` of a couple is a node (`τ = false`: left root `r_A`; `τ = true`: right
root `r_{A'}`). -/
def SideIsNode (τ : Bool) : Prop := 0 < (bif τ then C.T' else C.T).numNodes

end Couple

open Classical in
/-- **`Res_n(ι, ι', η, η')`**: the fully resonant couples in `⨆_{n₁+n₂=n} 𝒞_{n₁,n₂}^{η,η',ι,ι'}`.
The set `Res_n(ι,η,η')` of Section 5.1 is the case `ι' = -ι`. -/
def resonantFinset (d n : ℕ) (ι ι' : ℤˣ) (η η' : Fin 2) : Finset Couple :=
  (Finset.range (n + 1)).biUnion fun n₁ ↦
    (coupleFinset n₁ (n - n₁) η η' ι ι').filter fun C ↦ C.IsFullyResonant d

theorem mem_resonantFinset {d n : ℕ} {ι ι' : ℤˣ} {η η' : Fin 2} {C : Couple} :
    C ∈ resonantFinset d n ι ι' η η' ↔
      (∃ n₁ ≤ n, C ∈ couples n₁ (n - n₁) η η' ι ι') ∧ C.IsFullyResonant d := by
  classical
  simp only [resonantFinset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
    mem_coupleFinset]
  constructor
  · rintro ⟨n₁, h₁, hC, hf⟩
    exact ⟨⟨n₁, Nat.lt_succ_iff.mp h₁, hC⟩, hf⟩
  · rintro ⟨⟨n₁, h₁, hC⟩, hf⟩
    exact ⟨n₁, Nat.lt_succ_iff.mpr h₁, hC, hf⟩

/-! ## The root decomposition (gluing) of fully resonant couples -/

namespace ResGlue

/-- **The six ordered patterns**: the configurations `1l, …, 6l` of Lemma 5.2, as depicted in the
figure of Section 5.1. Lean `j = 0,…,5` is the paper's `j = 1,…,6`. Position `i` of the branching
root carries `A_{m+1}` if `resPattern j i = (m, false)` and `A'_{m+1}` if
`resPattern j i = (m, true)`; `A₃` (`m = 2`) is the carried child. -/
def resPattern : Fin 6 → Fin 5 → Fin 3 × Bool :=
  ![![(2, false), (0, true), (1, true), (0, false), (1, false)],
    ![(2, false), (1, true), (0, true), (0, false), (1, false)],
    ![(0, false), (0, true), (1, true), (2, false), (1, false)],
    ![(0, false), (1, true), (0, true), (2, false), (1, false)],
    ![(0, false), (0, true), (1, true), (1, false), (2, false)],
    ![(0, false), (1, true), (0, true), (1, false), (2, false)]]

/-- The six slots of a glued couple: the five children of the branching root and the other
entire tree `A'₃` (`Sum.inr ()`). -/
def slotOf (j : Fin 6) : Fin 5 ⊕ Unit → Fin 3 × Bool := Sum.elim (resPattern j) fun _ ↦ (2, true)

theorem slotOf_bijective (j : Fin 6) : Function.Bijective (slotOf j) := by
  revert j; decide

/-- The slots as an equivalence. -/
def slotEquiv (j : Fin 6) : Fin 5 ⊕ Unit ≃ Fin 3 × Bool :=
  Equiv.ofBijective (slotOf j) (slotOf_bijective j)

/-- `A_{m+1} = C_m.T` (`b = false`) and `A'_{m+1} = C_m.T'` (`b = true`). -/
def subTree (C : Fin 3 → Couple) (x : Fin 3 × Bool) : LabelledTree :=
  bif x.2 then (C x.1).T' else (C x.1).T

/-- The branching tree `•(B₁,…,B₅)` with root sign `ι_*` and colour `η_*`. -/
def resBranch (ι : ℤˣ) (η : Fin 2) (j : Fin 6) (C : Fin 3 → Couple) : LabelledTree :=
  node ι η (subTree C (resPattern j 0)) (subTree C (resPattern j 1)) (subTree C (resPattern j 2))
    (subTree C (resPattern j 3)) (subTree C (resPattern j 4))

theorem child_resBranch (ι : ℤˣ) (η : Fin 2) (j : Fin 6) (C : Fin 3 → Couple) (i : Fin 5) :
    (resBranch ι η j C).child i = subTree C (resPattern j i) := by
  fin_cases i <;> rfl

/-- Leaves of the branching tree, by child. -/
def branchLeafEquiv (ι : ℤˣ) (η : Fin 2) (j : Fin 6) (C : Fin 3 → Couple) :
    ↥(resBranch ι η j C).leafSet ≃ Σ i : Fin 5, ↥(subTree C (resPattern j i)).leafSet :=
  leafEquiv.trans (Equiv.sigmaCongrRight fun i ↦
    Equiv.subtypeEquivRight fun x ↦ by
      change x ∈ ((resBranch ι η j C).child i).leafSet ↔ _
      rw [child_resBranch])

/-- The six slot trees, regrouped by subcouple. -/
def slotRegroup (C : Fin 3 → Couple) :
    (Σ x : Fin 3 × Bool, ↥(subTree C x).leafSet) ≃ Σ m : Fin 3, CoupleLeaf (C m).T (C m).T' where
  toFun y := ⟨y.1.1, match y with
    | ⟨(_, false), l⟩ => Sum.inl l
    | ⟨(_, true), l⟩ => Sum.inr l⟩
  invFun y := match y with
    | ⟨m, Sum.inl l⟩ => ⟨(m, false), l⟩
    | ⟨m, Sum.inr l⟩ => ⟨(m, true), l⟩
  left_inv := by rintro ⟨⟨m, _ | _⟩, l⟩ <;> rfl
  right_inv := by rintro ⟨m, l | l⟩ <;> rfl

/-- All leaves of a left-glued couple `(•(B), A'₃)`, regrouped by subcouple. -/
def leftLeafEquiv (ι : ℤˣ) (η : Fin 2) (j : Fin 6) (C : Fin 3 → Couple) :
    CoupleLeaf (resBranch ι η j C) (C 2).T' ≃ Σ m : Fin 3, CoupleLeaf (C m).T (C m).T' :=
  ((((branchLeafEquiv ι η j C).sumCongr
      (Equiv.uniqueSigma fun _ : Unit ↦ ↥(subTree C (2, true)).leafSet).symm).trans
    (Equiv.sumSigmaDistrib fun s ↦ ↥(subTree C (slotOf j s)).leafSet).symm).trans
    (Equiv.sigmaCongrLeft (β := fun x ↦ ↥(subTree C x).leafSet) (slotEquiv j))).trans
    (slotRegroup C)

/-- All leaves of a right-glued couple `(A'₃, •(B))`, regrouped by subcouple. -/
def rightLeafEquiv (ι : ℤˣ) (η : Fin 2) (j : Fin 6) (C : Fin 3 → Couple) :
    CoupleLeaf (C 2).T' (resBranch ι η j C) ≃ Σ m : Fin 3, CoupleLeaf (C m).T (C m).T' :=
  (Equiv.sumComm _ _).trans (leftLeafEquiv ι η j C)

theorem slotRegroup_sign (C : Fin 3 → Couple) (y : Σ x : Fin 3 × Bool, ↥(subTree C x).leafSet) :
    coupleLeafSign (slotRegroup C y).2 = (subTree C y.1).signAt y.2.1 := by
  rcases y with ⟨⟨m, _ | _⟩, l⟩ <;> rfl

theorem leftLeafEquiv_sign (ι : ℤˣ) (η : Fin 2) (j : Fin 6) (C : Fin 3 → Couple)
    (x : CoupleLeaf (resBranch ι η j C) (C 2).T') :
    coupleLeafSign (leftLeafEquiv ι η j C x).2 = coupleLeafSign x := by
  rcases x with ⟨p, hp⟩ | ⟨p, hp⟩
  · have hne : p ≠ [] := ne_nil_of_mem_leafSet_node hp
    obtain ⟨i, q, rfl⟩ := List.exists_cons_of_ne_nil hne
    have hq : q ∈ (subTree C (resPattern j i)).leafSet := by
      rw [← child_resBranch ι η j C i]; exact tail_mem_leafSet_node hp
    change coupleLeafSign (slotRegroup C ⟨resPattern j i, ⟨q, hq⟩⟩).2 =
      (resBranch ι η j C).signAt (i :: q)
    rw [slotRegroup_sign]
    exact (congrArg (fun T : LabelledTree ↦ T.signAt q) (child_resBranch ι η j C i)).symm
  · rfl

theorem rightLeafEquiv_sign (ι : ℤˣ) (η : Fin 2) (j : Fin 6) (C : Fin 3 → Couple)
    (x : CoupleLeaf (C 2).T' (resBranch ι η j C)) :
    coupleLeafSign (rightLeafEquiv ι η j C x).2 = coupleLeafSign x := by
  rcases x with l | l
  · exact leftLeafEquiv_sign ι η j C (Sum.inr l)
  · exact leftLeafEquiv_sign ι η j C (Sum.inl l)

end ResGlue

theorem Couple.sign_σ (C : Couple) (l : CoupleLeaf C.T C.T') :
    coupleLeafSign (C.σ l) = -coupleLeafSign l := by
  rcases C.sign_eq_one_or_neg_one l with h | h
  · rw [C.sign_σ_of_pos h, h]
  · rw [C.sign_σ_of_neg h, h, neg_neg]

/-- The conjugated involution `e⁻¹ ∘ (⨆ σ_m) ∘ e`. -/
def glueSigma {T T' : LabelledTree} {ιs : Type} (C : ιs → Couple)
    (e : CoupleLeaf T T' ≃ Σ m, CoupleLeaf (C m).T (C m).T') (x : CoupleLeaf T T') :
    CoupleLeaf T T' :=
  e.symm (Sigma.map id (fun m ↦ (C m).σ) (e x))

theorem glueSigma_isCouplingMap {T T' : LabelledTree} {ιs : Type} (C : ιs → Couple)
    (e : CoupleLeaf T T' ≃ Σ m, CoupleLeaf (C m).T (C m).T')
    (he : ∀ x, coupleLeafSign (e x).2 = coupleLeafSign x) :
    IsCouplingMap (glueSigma C e) := by
  have hinv : Function.Involutive (glueSigma C e) := by
    intro x
    simp only [glueSigma, Equiv.apply_symm_apply, Equiv.symm_apply_eq]
    rcases e x with ⟨m, y⟩
    simp [Sigma.map, (C m).σ_involutive y]
  have hsign : ∀ x, coupleLeafSign (glueSigma C e x) = -coupleLeafSign x := by
    intro x
    rw [← he (glueSigma C e x), ← he x, glueSigma, Equiv.apply_symm_apply]
    rcases e x with ⟨m, y⟩
    exact (C m).sign_σ y
  refine ⟨hinv, Set.ext fun y ↦ ⟨?_, fun hy ↦ ⟨glueSigma C e y, ?_, hinv y⟩⟩⟩
  · rintro ⟨x, hx, rfl⟩
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [hsign, hx]
  · simp only [Set.mem_ofPred_eq] at hy ⊢
    rw [hsign, hy, neg_neg]

/-- A couple on trees `T, T'` whose leaves are regrouped by `e` into the leaves of a family of
couples, with `σ = e⁻¹ ∘ (⨆ σ_m) ∘ e`, so that each `σ_m` is a restriction of `σ` (as in
Lemma 5.2). -/
def Couple.ofLeafEquiv {T T' : LabelledTree} {ιs : Type} (C : ιs → Couple)
    (e : CoupleLeaf T T' ≃ Σ m, CoupleLeaf (C m).T (C m).T')
    (he : ∀ x, coupleLeafSign (e x).2 = coupleLeafSign x) : Couple where
  T := T
  T' := T'
  σ := glueSigma C e
  isCouplingMap := glueSigma_isCouplingMap C e he

namespace ResGlue

/-- `ι_*`, the sign of the branching root `𝔫_*` of Lemma 5.2: `τ = false` (configurations `jl`,
`𝔫_* = r_A`) gives `ι`, `τ = true` (configurations `jr`) gives `-ι`. -/
def rootSign (τ : Bool) (ι : ℤˣ) : ℤˣ := bif τ then -ι else ι

/-- `η_*`, the colour of the branching root `𝔫_*` of Lemma 5.2. -/
def rootColour (τ : Bool) (η η' : Fin 2) : Fin 2 := bif τ then η' else η

/-- `η_∘` (the colour of the other root). -/
def otherColour (τ : Bool) (η η' : Fin 2) : Fin 2 := bif τ then η else η'

/-- **Subcouple root colours** `(η_i, η_i')`, the table eq. (5.1) of Lemma 5.2, in terms of `η_*`
and `η_∘`; rows `j = 1,2` (Lean `0,1`) and `j = 3,…,6` (Lean `2,…,5`). -/
def subColours (j : Fin 6) (ηs ηo : Fin 2) : Fin 3 → Fin 2 × Fin 2 :=
  if (j : ℕ) < 2 then ![(1 - ηs, ηs), (1 - ηs, ηs), (ηs, ηo)]
  else ![(ηs, ηs), (1 - ηs, ηs), (1 - ηs, ηo)]

/-- `k_* = k` (`τ = l`), `k_* = -k` (`τ = r`), as in Lemma 5.3. -/
def kStar {d : ℕ} (τ : Bool) (k : Fin d → ℤ) : Fin d → ℤ := bif τ then -k else k

/-- Momentum of the slot `A_{m+1}` (`-k_{m+1}`), `A'_{m+1}` (`k_{m+1}`) and `A₃` (`k_*`), with
the summation variables `k₁, k₂` of eq. (5.5). -/
def slotMomentum {d : ℕ} (k₁ k₂ ks : Fin d → ℤ) (x : Fin 3 × Bool) : Fin d → ℤ :=
  if x.1 = 2 then ks else bif x.2 then ![k₁, k₂, ks] x.1 else -![k₁, k₂, ks] x.1

/-- The ordered child momenta `(p₁,…,p₅)` of the branching root. -/
def resSlots {d : ℕ} (j : Fin 6) (k₁ k₂ ks : Fin d → ℤ) : Fin 5 → Fin d → ℤ :=
  fun i ↦ slotMomentum k₁ k₂ ks (resPattern j i)

/-- The left-glued couple `(•(B₁,…,B₅), A'₃, σ₁ ⊔ σ₂ ⊔ σ₃)`. -/
def glueL (ιs : ℤˣ) (ηs : Fin 2) (j : Fin 6) (C : Fin 3 → Couple) : Couple :=
  Couple.ofLeafEquiv C (leftLeafEquiv ιs ηs j C) (leftLeafEquiv_sign ιs ηs j C)

/-- The right-glued couple `(A'₃, •(B₁,…,B₅), σ₁ ⊔ σ₂ ⊔ σ₃)`. -/
def glueR (ιs : ℤˣ) (ηs : Fin 2) (j : Fin 6) (C : Fin 3 → Couple) : Couple :=
  Couple.ofLeafEquiv C (rightLeafEquiv ιs ηs j C) (rightLeafEquiv_sign ιs ηs j C)

end ResGlue

open ResGlue

/-- **The resonant gluing**, the converse of the decomposition of Lemma 5.2 used in the proof of
Proposition 5.4: for a prescribed couple type `(ι, η, η')`, branching side `τ`, pattern `j` and
subcouples `C₀, C₁, C₂` (`= C₁, C₂, C₃` of the paper), the couple with branching root of sign
`ι_*`, colour `η_*`. -/
def resGlue (τ : Bool) (ι : ℤˣ) (η η' : Fin 2) (j : Fin 6) (C : Fin 3 → Couple) : Couple :=
  bif τ then glueR (rootSign τ ι) (rootColour τ η η') j C
  else glueL (rootSign τ ι) (rootColour τ η η') j C

/-- The positive leaves of a glued couple, regrouped by subcouple. -/
def posRegroup (C : Fin 3 → Couple) :
    {y : Σ m, CoupleLeaf (C m).T (C m).T' // coupleLeafSign y.2 = 1} ≃ Σ m, (C m).PosLeaf where
  toFun y := ⟨y.1.1, ⟨y.1.2, y.2⟩⟩
  invFun y := ⟨⟨y.1, y.2.1⟩, y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The leaf regrouping of `resGlue`. -/
def resGlueLeafEquiv (τ : Bool) (ι : ℤˣ) (η η' : Fin 2) (j : Fin 6) (C : Fin 3 → Couple) :
    CoupleLeaf (resGlue τ ι η η' j C).T (resGlue τ ι η η' j C).T' ≃
      Σ m, CoupleLeaf (C m).T (C m).T' :=
  match τ with
  | false => leftLeafEquiv (rootSign false ι) (rootColour false η η') j C
  | true => rightLeafEquiv (rootSign true ι) (rootColour true η η') j C

theorem resGlueLeafEquiv_sign (τ : Bool) (ι : ℤˣ) (η η' : Fin 2) (j : Fin 6) (C : Fin 3 → Couple)
    (x : CoupleLeaf (resGlue τ ι η η' j C).T (resGlue τ ι η η' j C).T') :
    coupleLeafSign (resGlueLeafEquiv τ ι η η' j C x).2 = coupleLeafSign x :=
  match τ with
  | false => leftLeafEquiv_sign _ _ j C x
  | true => rightLeafEquiv_sign _ _ j C x

/-- Positive leaves of `resGlue`, regrouped by subcouple. -/
def resGluePosEquiv (τ : Bool) (ι : ℤˣ) (η η' : Fin 2) (j : Fin 6) (C : Fin 3 → Couple) :
    (resGlue τ ι η η' j C).PosLeaf ≃ Σ m, (C m).PosLeaf :=
  (Equiv.subtypeEquiv (resGlueLeafEquiv τ ι η η' j C)
    fun x ↦ by rw [resGlueLeafEquiv_sign]).trans (posRegroup C)

/-- **Restriction of a decoration** of the glued couple to the three subcouples (eq. (5.6)). -/
def resGlueRestrict {d : ℕ} (τ : Bool) (ι : ℤˣ) (η η' : Fin 2) (j : Fin 6) (C : Fin 3 → Couple)
    (κ : (resGlue τ ι η η' j C).Decoration d) (m : Fin 3) : (C m).Decoration d :=
  fun l ↦ κ ((resGluePosEquiv τ ι η η' j C).symm ⟨m, l⟩)

/-- The branching root `𝔫_*` of the glued couple. -/
def resGlueRoot (τ : Bool) (ι : ℤˣ) (η η' : Fin 2) (j : Fin 6) (C : Fin 3 → Couple) :
    (resGlue τ ι η η' j C).Node :=
  match τ with
  | false => Sum.inl ⟨[], nil_mem_nodeSet_node⟩
  | true => Sum.inr ⟨[], nil_mem_nodeSet_node⟩

/-- `ζ_{l,ι}^η(ξ₁, ξ₂, ξ) = Q_ι^η(slice_l(ξ₁, ξ₂, ξ))` of eq. (1.8); Lean `l = 0,…,5` is the
paper's `l = 1,…,6`. -/
def zetaSlice {d : ℕ} (Q : Fin 2 → Multiplier d) (η : Fin 2) (ι : ℤˣ) (l : Fin 6)
    (ξ₁ ξ₂ ξ : Fin d → ℝ) : ℂ :=
  signedMultiplier (Q η) ι (msSlice l ξ₁ ξ₂ ξ)

/-- The case distinction of eq. (5.5): `ζ_1(k₁, k₂, k_*)`, `ζ_2(k₂, k₁, k_*)` and
`ζ_j(-k₁, k₂, k_*)` for `j ≥ 3`. -/
def resLookup {d : ℕ} (L : ℝ) (Q : Fin 2 → Multiplier d) (η : Fin 2) (ι : ℤˣ) (j : Fin 6)
    (k₁ k₂ ks : Fin d → ℤ) : ℂ :=
  if j = 0 then zetaSlice Q η ι 0 (freq L k₁) (freq L k₂) (freq L ks)
  else if j = 1 then zetaSlice Q η ι 1 (freq L k₂) (freq L k₁) (freq L ks)
  else zetaSlice Q η ι j (freq L (-k₁)) (freq L k₂) (freq L ks)

/-- Evaluating `Q_{𝔫_*}` at the slot momenta gives the case distinction of eq. (5.5) (a finite
computation). -/
theorem resSlots_lookup {d : ℕ} (L : ℝ) (Q : Fin 2 → Multiplier d) (ηs : Fin 2) (ιs : ℤˣ)
    (j : Fin 6) (k₁ k₂ ks : Fin d → ℤ) :
    signedMultiplier (Q ηs) ιs (fun i ↦ freq L (resSlots j k₁ k₂ ks i)) =
      resLookup L Q ηs ιs j k₁ k₂ ks := by
  fin_cases j <;>
  · simp only [resLookup, zetaSlice, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ite_true, ite_false,
      Fin.isValue]
    congr 1
    funext i
    fin_cases i <;> simp [resSlots, slotMomentum, resPattern, msSlice, freq_neg]

/-! ## Signed resonant coefficients and the volume polynomials -/

/-- **`ρ_{L,n}^{(η,η'),ι}(t,k)`** of eq. (5.7): `∑_{C ∈ Res_n(ι,η,η')} J_C(ε^{-1}t, k)`. -/
def resonantCoeff (d : ℕ) (ε L : ℝ) (Q : Fin 2 → Multiplier d)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) (n : ℕ) (ι : ℤˣ) (η η' : Fin 2) (t : ℝ)
    (k : Fin d → ℤ) : ℂ :=
  ∑ C ∈ resonantFinset d n ι (-ι) η η', C.coupleTerm ε L Q M t k

/-- The volume polynomial `P_T(t) = |I_T(t)|` of a tree, by its root recursion
(`P_{(⊥,ι,η)} = 1`, `P_{•(T₀,…,T₄)}(t) = ∫₀ᵗ ∏ᵢ P_{Tᵢ}(s) ds`), for all real `t`. -/
def LabelledTree.volPoly : LabelledTree → ℝ → ℝ
  | leaf _ _ => fun _ ↦ 1
  | node _ _ T₀ T₁ T₂ T₃ T₄ => fun t ↦
      ∫ s in (0 : ℝ)..t, T₀.volPoly s * T₁.volPoly s * T₂.volPoly s * T₃.volPoly s * T₄.volPoly s

/-- Its derivative: `0` for a leaf, `∏ᵢ P_{Tᵢ}` for `•(T₀,…,T₄)`. -/
def LabelledTree.volPolyDeriv : LabelledTree → ℝ → ℝ
  | leaf _ _ => fun _ ↦ 0
  | node _ _ T₀ T₁ T₂ T₃ T₄ => fun s ↦
      T₀.volPoly s * T₁.volPoly s * T₂.volPoly s * T₃.volPoly s * T₄.volPoly s

/-- `P_C(t) = P_T(t) P_{T'}(t) = |I_C(t)|`. -/
def Couple.volPoly (C : Couple) (t : ℝ) : ℝ := C.T.volPoly t * C.T'.volPoly t

/-- The `τ`-side term of the product rule `P_C' = P_T' P_{T'} + P_T P_{T'}'`. -/
def Couple.sideTerm (C : Couple) (τ : Bool) (s : ℝ) : ℝ :=
  bif τ then C.T.volPoly s * C.T'.volPolyDeriv s else C.T.volPolyDeriv s * C.T'.volPoly s

/-! ## The lattice cubic map `ℬ_L` -/

/-- Lattice triples `((u⁰, u¹), u^×)` on `ℤ_L^d` (labels `ℤ^d`). -/
abbrev LatFun (d : ℕ) := (Fin 2 → (Fin d → ℤ) → ℂ) × ((Fin d → ℤ) → ℂ)

/-- `u^{×,0} = u^×`, `u^{×,1} = \overline{u^×}` on the lattice. -/
def latCrossOrient {d : ℕ} (η : Fin 2) (u : (Fin d → ℤ) → ℂ) : (Fin d → ℤ) → ℂ :=
  if η = 0 then u else fun k ↦ conj (u k)

/-- `ℬ_L^η(u,v,w)(k)`: `effDiagTri` (with `u^η(ξ₁)` inside `Im`) with every `∫_{ℝ^{2d}}` replaced
by `L^{-2d} ∑_{x,y ∈ ℤ_L^d}`; the counterpart of the map `𝓑_L` of Section 1.2.2 in the library's
convention. -/
def latDiagTri {d : ℕ} (L : ℝ) (Q : Fin 2 → Multiplier d) (η : Fin 2) (u v w : LatFun d)
    (k : Fin d → ℤ) : ℂ :=
  2 * (∑ l ∈ ({0, 1} : Finset (Fin 6)),
        w.1 η k * ((((L ^ (2 * d))⁻¹ * ∑' p : (Fin d → ℤ) × (Fin d → ℤ),
          (Q η (msSlice l (freq L p.1) (freq L p.2) (freq L k)) *
            conj (latCrossOrient η u.2 (-p.1)) * conj (latCrossOrient η v.2 (-p.2))).im : ℝ)
              : ℂ)) +
      ∑ l ∈ ({2, 3, 4, 5} : Finset (Fin 6)),
        ((((L ^ (2 * d))⁻¹ * ∑' p : (Fin d → ℤ) × (Fin d → ℤ),
          (conj (latCrossOrient η w.2 k) * Q η (msSlice l (freq L p.1) (freq L p.2) (freq L k)) *
            u.1 η p.1 * conj (latCrossOrient η v.2 (-p.2))).im : ℝ) : ℂ)))

/-- `ℬ_L^×(u,v,w)(k)`: `effCrossTri` with `∫_{ℝ^{2d}}` replaced by `L^{-2d} ∑_{x,y ∈ ℤ_L^d}`. -/
def latCrossTri {d : ℕ} (L : ℝ) (Q : Fin 2 → Multiplier d) (u v w : LatFun d)
    (k : Fin d → ℤ) : ℂ :=
  -Complex.I * ((∑ l ∈ ({0, 1} : Finset (Fin 6)),
        w.2 k * (((L : ℂ) ^ (2 * d))⁻¹ * ∑' p : (Fin d → ℤ) × (Fin d → ℤ),
          (Q 0 (msSlice l (freq L p.1) (freq L p.2) (freq L k)) -
              conj (Q 1 (msSlice l (freq L p.1) (freq L p.2) (freq L k)))) *
            conj (u.2 (-p.1)) * conj (v.2 (-p.2)))) +
      ∑ l ∈ ({2, 3, 4, 5} : Finset (Fin 6)),
        ((L : ℂ) ^ (2 * d))⁻¹ * ∑' p : (Fin d → ℤ) × (Fin d → ℤ),
          (w.1 1 k * Q 0 (msSlice l (freq L p.1) (freq L p.2) (freq L k)) * u.1 0 p.1 -
            w.1 0 k * conj (Q 1 (msSlice l (freq L p.1) (freq L p.2) (freq L k))) * u.1 1 p.1) *
            conj (v.2 (-p.2)))

/-- **`ℬ_L`**, the real-trilinear lattice cubic map. -/
def latTri {d : ℕ} (L : ℝ) (Q : Fin 2 → Multiplier d) (u v w : LatFun d) : LatFun d :=
  (fun η k ↦ latDiagTri L Q η u v w k, fun k ↦ latCrossTri L Q u v w k)

/-- `ρ_{L,n}(t) = (ρ_{L,n}^{(0,0),+}, ρ_{L,n}^{(1,1),+}, ρ_{L,n}^{(0,1),+})(t)` (Section 5.2). -/
def resTriple (d : ℕ) (ε L : ℝ) (Q : Fin 2 → Multiplier d) (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ)
    (n : ℕ) (t : ℝ) : LatFun d :=
  (fun η k ↦ resonantCoeff d ε L Q M n 1 η η t k, fun k ↦ resonantCoeff d ε L Q M n 1 0 1 t k)

/-- `M|_{ℤ_L^d} = (M^{0,0}, M^{1,1}, M^{0,1})` on the lattice. -/
def latInit {d : ℕ} (L : ℝ) (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) : LatFun d :=
  (fun η k ↦ M η η (freq L k), fun k ↦ M 0 1 (freq L k))

/-- Componentwise `ℓ^∞` bound with the maximum component norm. -/
def LatBound {d : ℕ} (u : LatFun d) (a : ℝ) : Prop :=
  (∀ η k, ‖u.1 η k‖ ≤ a) ∧ ∀ k, ‖u.2 k‖ ≤ a

/-- Support in `B_R(0) ∩ ℤ_L^d`. -/
def LatSupported {d : ℕ} (L R : ℝ) (u : LatFun d) : Prop :=
  ∀ k, R ^ 2 < sqNorm (freq L k) → (∀ η, u.1 η k = 0) ∧ u.2 k = 0

/-! ### Fully resonant and non-resonant couples -/

/-- **Fully resonant and non-resonant couples**: at total order `n`, the couple sum splits into the
fully resonant part `∑_{Res_n}` and the non-resonant couples `n_res(C) ≠ n` of Proposition 3.16
(the set `𝒞_n ∖ 𝓡_n`). -/
theorem sum_coupleFinset_split (d n : ℕ) (η η' : Fin 2) (ι : ℤˣ) (F : Couple → ℂ) :
    ∑ n₁ ∈ Finset.range (n + 1), ∑ C ∈ coupleFinset n₁ (n - n₁) η η' ι (-ι), F C =
      ∑ C ∈ resonantFinset d n ι (-ι) η η', F C +
        ∑ n₁ ∈ Finset.range (n + 1),
          ∑ C ∈ (coupleFinset n₁ (n - n₁) η η' ι (-ι)).filter (fun C ↦ C.resCount d ≠ n), F C := by
  classical
  rw [resonantFinset, Finset.sum_biUnion]
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n₁ hn₁ ↦ ?_
    rw [← Finset.sum_filter_add_sum_filter_not (coupleFinset n₁ (n - n₁) η η' ι (-ι))
      (fun C ↦ C.IsFullyResonant d)]
    congr 1
    refine Finset.sum_congr (Finset.filter_congr fun C hC ↦ ?_) fun _ _ ↦ rfl
    have hcard : Fintype.card C.Node = n := by
      rw [Couple.card_node_of_mem_coupleFinset hC]
      have := Finset.mem_range.mp hn₁
      omega
    rw [Couple.isFullyResonant_iff_resCount, hcard]
  · intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun C hCa hCb ↦ hab ?_
    have ha := (mem_coupleFinset.mp (Finset.mem_filter.mp hCa).1).1
    have hb := (mem_coupleFinset.mp (Finset.mem_filter.mp hCb).1).1
    exact (IsTree.numNodes_eq ha).symm.trans (IsTree.numNodes_eq hb)

/-! ## Marked ternary trees and the zero-order couple -/

/-- Planar ternary trees with marks `j τ`: each branching node records a configuration `jl` or
`jr` of Lemma 5.2, as in the ternary trees of Section 5.2. The root type `(ι, (η, η'))` is a
parameter; the types of the children are forced by the root signs `(ι_*, -ι_*)` and the colour
table eq. (5.1) of Lemma 5.2. -/
inductive TernTree
  | leaf : TernTree
  | node (j : Fin 6) (τ : Bool) (G₀ G₁ G₂ : TernTree) : TernTree

namespace TernTree

/-- `|𝒩(G)|`. -/
def numNodes : TernTree → ℕ
  | leaf => 0
  | node _ _ G₀ G₁ G₂ => G₀.numNodes + G₁.numNodes + G₂.numNodes + 1

/-- Node positions (root `[]`, children `i :: p`). -/
def nodeSet : TernTree → Finset (List (Fin 3))
  | leaf => ∅
  | node _ _ G₀ G₁ G₂ => insert []
      (((G₀.nodeSet.map ⟨List.cons 0, List.cons_injective⟩) ∪
        G₁.nodeSet.map ⟨List.cons 1, List.cons_injective⟩) ∪
        G₂.nodeSet.map ⟨List.cons 2, List.cons_injective⟩)

/-- Parentality order on nodes (`v ≤ w` iff `w` is `v` or an ancestor of `v`). -/
def nodeLE (G : TernTree) (v w : ↥G.nodeSet) : Prop := w.1 <+: v.1

theorem signAt_leaf (ι : ℤˣ) (η : Fin 2) : ∀ p, (LabelledTree.leaf ι η).signAt p = ι
  | [] => rfl
  | _ :: p => signAt_leaf ι η p

/-- The swap of the two leaves of `((⊥, ι, η), (⊥, -ι, η'))`. -/
def zeroSwap (ι : ℤˣ) (η η' : Fin 2) :
    CoupleLeaf (LabelledTree.leaf ι η) (LabelledTree.leaf (-ι) η') →
      CoupleLeaf (LabelledTree.leaf ι η) (LabelledTree.leaf (-ι) η') :=
  Sum.elim (fun l ↦ Sum.inr ⟨l.1, l.2⟩) (fun l ↦ Sum.inl ⟨l.1, l.2⟩)

theorem zeroSwap_sign (ι : ℤˣ) (η η' : Fin 2) (x) :
    coupleLeafSign (zeroSwap ι η η' x) = -coupleLeafSign x := by
  rcases x with l | l <;> simp [zeroSwap, coupleLeafSign, signAt_leaf]

/-- The zero-order couple `((⊥, ι, η), (⊥, -ι, η'), swap)`. -/
def zeroCouple (ι : ℤˣ) (η η' : Fin 2) : Couple where
  T := LabelledTree.leaf ι η
  T' := LabelledTree.leaf (-ι) η'
  σ := zeroSwap ι η η'
  isCouplingMap := by
    have hinv : Function.Involutive (zeroSwap ι η η') := by rintro (l | l) <;> rfl
    refine ⟨hinv, Set.ext fun y ↦ ⟨?_, fun hy ↦ ⟨zeroSwap ι η η' y, ?_, hinv y⟩⟩⟩
    · rintro ⟨x, hx, rfl⟩
      simp only [Set.mem_ofPred_eq] at hx ⊢
      rw [zeroSwap_sign, hx]
    · simp only [Set.mem_ofPred_eq] at hy ⊢
      rw [zeroSwap_sign, hy, neg_neg]

/-- **`C_G`**: the couple built from a marked ternary tree `G` by the recursive gluing `resGlue`
(Section 5.2 describes the passage from a fully resonant couple to its ternary tree). -/
def toCouple : TernTree → ℤˣ → Fin 2 → Fin 2 → Couple
  | leaf, ι, η, η' => zeroCouple ι η η'
  | node j τ G₀ G₁ G₂, ι, η, η' =>
      resGlue τ ι η η' j ![G₀.toCouple (rootSign τ ι)
          (subColours j (rootColour τ η η') (otherColour τ η η') 0).1
          (subColours j (rootColour τ η η') (otherColour τ η η') 0).2,
        G₁.toCouple (rootSign τ ι) (subColours j (rootColour τ η η') (otherColour τ η η') 1).1
          (subColours j (rootColour τ η η') (otherColour τ η η') 1).2,
        G₂.toCouple (rootSign τ ι) (subColours j (rootColour τ η η') (otherColour τ η η') 2).1
          (subColours j (rootColour τ η η') (otherColour τ η η') 2).2]

end TernTree

/-! ## The conclusion of Proposition 3.26 for one sample -/

/-- The conclusion of Proposition 3.26 for one sample of the data, with `ε, T, N` as parameters:
the data have no modes outside `B_R`; `Id - 𝓛` is invertible; `Ψ` is a strict contraction of the
ball `Z = {‖v‖ ≤ L^{-α}}` with a unique fixed point `v`; `F_{≤N} + v` is the unique solution of
the interaction-picture equation; and it gives the unique solution of (qNLS). -/
def MicroGood {d : ℕ} {L : ℝ} [Fact (0 < L)] {s : ℝ} (hs : (d : ℝ) / 2 < s) (ε : ℝ)
    (Q : Fin 2 → Multiplier d) (fIni : Fin 2 → WienerAlgebra d L) (R : ℝ) (N : ℕ)
    (T α : ℝ) : Prop :=
  ∃ hz : (∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode fIni η ι k = 0),
    let F : PathPair d L s hs T := dysonPartialSumX hs ε Q fIni hz N T
    let F₀ : PathPair d L s hs T := dysonX hs ε Q fIni hz 0 T
    let Z : Set (PathPair d L s hs T) := {v | ‖v‖ ≤ L ^ (-α)}
    ∃ hU : IsUnit (1 - flowerLinearX ε Q F),
      MapsTo (microPsi ε Q F F₀ hU) Z Z ∧
      (∃ K : ℝ≥0, K < 1 ∧ LipschitzOnWith K (microPsi ε Q F F₀ hU) Z) ∧
      ∃ v ∈ Z, microPsi ε Q F F₀ hU v = v ∧
        (∀ w ∈ Z, microPsi ε Q F F₀ hU w = w → w = v) ∧
        (∀ w ∈ Z, IsIPSolutionX ε Q fIni (F + w) ↔ w = v) ∧
        (∀ G : PathPair d L s hs T, IsIPSolutionX ε Q fIni G ↔ G = F + v) ∧
        ∃ f : Fin 2 → ℝ → Sobolev d L s hs,
          (∀ (η : Fin 2) (t : Icc (0 : ℝ) T), f η t = Sobolev.expILaplacian t ((F + v) η t)) ∧
          IsQNLSSolution ε Q T fIni f ∧
          ∀ g, IsQNLSSolution ε Q T fIni g → ∀ η, EqOn (g η) (f η) (Icc 0 T)

/-! ## The large-box limit: definitions and lemmas -/

/-- `\hat F_{≤N}^η(τ, k) = ∑_{j ≤ N} \hat F_j^η(τ, k)`. -/
def dysonTrunc {d : ℕ} {L : ℝ} [Fact (0 < L)] (ε : ℝ) (Q : Fin 2 → Multiplier d)
    (fIni : Fin 2 → WienerAlgebra d L) (N : ℕ) (η : Fin 2) (τ : ℝ) (k : Fin d → ℤ) : ℂ :=
  ∑ j ∈ Finset.range (N + 1), fourierHat (dysonCoeff ε Q fIni j η τ) k

/-- The total error of the large-box limit at `L`: the event errors (`lb_cov_error`), the
non-resonant couples and the orders `N < n ≤ 2N` (`lb_nonresonant_reduction_exp`), and the
comparison of the truncated resonant sums with the solution of (MS) (`lb_discrete_continuum`). -/
def lbErr (C₄ α A Λ δ ν₁ β C₃ L : ℝ) (N : ℕ) : ℝ :=
  (2 * C₄ * L ^ (-α) + (L ^ (-α)) ^ 2 + C₄ ^ 2 * √(L ^ (-A))) +
    (∑ n ∈ Finset.Icc 1 N, Λ * (Λ * δ) ^ n * (L ^ (-1 / β)) ^ ν₁ +
      ∑ n ∈ Finset.Icc (N + 1) (2 * N), Λ * (Λ * δ) ^ n) +
    C₃ * ((1 / 2) ^ N + 1 / L)

/-- `(L^{-1/β})^{-1} = L^{1/β}`. -/
theorem rpow_neg_div_inv {L β : ℝ} (hL : 0 < L) : (L ^ (-1 / β))⁻¹ = L ^ (1 / β) := by
  rw [neg_div, Real.rpow_neg hL.le, inv_inv]

/-- The real diagonal expectation as a complex one. -/
theorem integral_indicator_norm_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (E : Set Ω)
    (X : Ω → ℂ) :
    (((∫ ω, E.indicator (fun ω ↦ ‖X ω‖ ^ 2) ω ∂P : ℝ)) : ℂ) =
      ∫ ω, E.indicator (fun ω ↦ X ω * conj (X ω)) ω ∂P := by
  have h : (fun ω ↦ E.indicator (fun ω ↦ X ω * conj (X ω)) ω) =
      fun ω ↦ ((E.indicator (fun ω ↦ ‖X ω‖ ^ 2) ω : ℝ) : ℂ) := by
    funext ω
    by_cases hω : ω ∈ E
    · simp [hω, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · simp [hω]
  rw [h, integral_complex_ofReal]

theorem integrable_indicator_norm_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Set Ω} {X : Ω → ℂ} (h : Integrable (E.indicator fun ω ↦ X ω * conj (X ω)) P) :
    Integrable (E.indicator fun ω ↦ ‖X ω‖ ^ 2) P := by
  have h' := h.re
  refine h'.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  by_cases hω : ω ∈ E
  · simp only [hω, Set.indicator_of_mem, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  · simp [hω]

end WaveTurbulence
