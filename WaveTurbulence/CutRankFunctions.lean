/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.CutRankCoordinates
public import WaveTurbulence.OrderedCoupleTerm

/-!
# Vertex weights and phases as functions of the free coordinates

This file proves the dependence property used in the proof of Lemma 3.13 (global resolvent
bound) of the paper: `Q_μ` and `ω_μ(<')`, hence the factor `A_μ`, are independent of `X_𝔫`
whenever `𝔫 <' μ`.

* `Couple.vtxWave κ v = K_C(v)(κ) ∈ ℤ^d` for every vertex, from the coefficient vector `kcoeff`;
  it agrees with the wave numbers used in `nodeWeight`, `nodeResonance` and `tailPhase`.
* `Couple.coordWave f X v = ∑_{g ∈ 𝒩} c(v, g) X(g)` is `K_C(v)` as a function of an assignment
  `X` of the free coordinates. At `X = (K_C(g)(κ))_g` it is `K_C(v)(κ)` (`coordWave_vtxWave`).
* `coordWeight`, `coordRes` and `coordTail` are `Q_𝔫`, `Ω_𝔫` and `ω_𝔫(<')` as functions of `X`.
* For the edge enumeration of a compatible order `<'`, these objects at the node in position `a`
  depend only on the free coordinates of index at least `5a` (`coordTail_congr`, ...).
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree Finset Torus

namespace Couple

variable (C : Couple) {d : ℕ}

/-! ### Wave numbers of vertices -/

/-- The wave number `K_C(𝔳)(κ) = ∑_𝔪 c_𝔳(𝔪) κ(𝔪) ∈ ℤ^d` of a vertex. -/
def vtxWave (κ : C.Decoration d) (v : C.Vtx) : Fin d → ℤ := ∑ p, C.kcoeff v p • κ p

theorem momentum_apply_cast (κ : C.Decoration d) (v : C.Vtx) :
    C.momentum d v (fun m j ↦ (κ m j : ℝ)) = fun j ↦ (C.vtxWave κ v j : ℝ) := by
  rw [momentum_eq_realize]
  funext j
  simp [realize, vtxWave, Finset.sum_apply]

theorem vtxWave_inl (κ : C.Decoration d) (p : ↥C.T.vtxSet) :
    C.vtxWave κ (Sum.inl p) = C.nodeWaveLeft κ p.1 := by
  funext j
  have h := congrFun ((C.momentum_inl_apply d κ p).symm.trans (C.momentum_apply_cast κ _)) j
  exact_mod_cast h.symm

theorem vtxWave_inr (κ : C.Decoration d) (p : ↥C.T'.vtxSet) :
    C.vtxWave κ (Sum.inr p) = C.nodeWaveRight κ p.1 := by
  funext j
  have h := congrFun ((C.momentum_inr_apply d κ p).symm.trans (C.momentum_apply_cast κ _)) j
  exact_mod_cast h.symm

theorem vtxWave_rootL (κ : C.Decoration d) : C.vtxWave κ C.rootL = C.nodeWaveLeft κ [] :=
  C.vtxWave_inl κ _

theorem vtxWave_rootL_add_rootR (κ : C.Decoration d) :
    C.vtxWave κ C.rootL + C.vtxWave κ C.rootR = 0 := by
  funext j
  have h := congrFun (congrArg (fun F ↦ F (fun m j ↦ (κ m j : ℝ)))
    (C.momentum_rootL_add_rootR d)) j
  simp only [LinearMap.add_apply, C.momentum_apply_cast, Pi.add_apply, LinearMap.zero_apply,
    Pi.zero_apply] at h
  simp only [Pi.add_apply, Pi.zero_apply]
  exact_mod_cast h

theorem vtxWave_leafVtx_pos (κ : C.Decoration d) (p : C.PosLeaf) :
    C.vtxWave κ (C.leafVtx p.1) = κ p := by
  simp only [vtxWave, kcoeff_leafVtx, leafCoeff_pos, ite_smul, one_smul, zero_smul]
  rw [sum_ite_eq]
  simp

/-- The colour `η_𝔫` of a node. -/
def nodeColour : C.Node → Fin 2 :=
  Sum.elim (fun v ↦ C.T.colourAt v.1) (fun v ↦ C.T'.colourAt v.1)

theorem nodeWeight_eq (L : ℝ) (Q : Fin 2 → Multiplier d) (κ : C.Decoration d) (v : C.Node) :
    C.nodeWeight L Q κ v = signedMultiplier (Q (C.nodeColour v)) (C.nodeSign v)
      (fun i ↦ freq L (C.vtxWave κ (C.child v i))) := by
  rcases v with v | v
  · simp only [nodeWeight, nodeColour, nodeSign, Sum.elim_inl, child, vtxWave_inl]
  · simp only [nodeWeight, nodeColour, nodeSign, Sum.elim_inr, child, vtxWave_inr]

theorem nodeResonance_eq (L : ℝ) (κ : C.Decoration d) (v : C.Node) :
    C.nodeResonance L κ v = sqNorm (freq L (C.vtxWave κ (C.nodeVtx v))) -
      ((C.nodeSign v : ℤ) : ℝ) * ∑ i, ((C.vtxSign (C.child v i) : ℤ) : ℝ) *
        sqNorm (freq L (C.vtxWave κ (C.child v i))) := by
  rcases v with v | v
  · simp only [nodeResonance, nodeSign, Sum.elim_inl, nodeVtx, child, vtxWave_inl, vtxSign]
  · simp only [nodeResonance, nodeSign, Sum.elim_inr, nodeVtx, child, vtxWave_inr, vtxSign]

/-! ### Functions of the free coordinates -/

section Coord

variable {m : ℕ} (f : Fin m ≃ C.Vtx)

theorem coord_eq_zero_of_notMem {v g : C.Vtx} (hg : g ∉ C.freeSet f) : C.coord f v g = 0 := by
  by_contra h
  exact hg (C.coord_ne_zero f h).1

/-- `K_C(𝔳)` as a function of the free coordinates: `∑_{g ∈ 𝒩} c(𝔳, g) X(g)`. -/
def coordWave (X : C.Vtx → Fin d → ℤ) (v : C.Vtx) : Fin d → ℤ :=
  ∑ g ∈ C.freeSet f, C.coord f v g • X g

theorem vtxWave_eq_sum_coord (κ : C.Decoration d) (v : C.Vtx) :
    C.vtxWave κ v = ∑ g ∈ C.freeSet f, C.coord f v g • C.vtxWave κ g := by
  have hk : C.kcoeff v = ∑ g ∈ C.freeSet f, C.coord f v g • C.kcoeff g := by
    rw [C.kcoeff_eq_sum_coord f v]
    exact (sum_subset (subset_univ _) fun g _ hg ↦ by
      rw [C.coord_eq_zero_of_notMem f hg, zero_smul]).symm
  unfold vtxWave
  rw [hk]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_smul, smul_sum, mul_smul]
  rw [sum_comm]

/-- At the true coordinates, `coordWave` is the wave number. -/
theorem coordWave_vtxWave (κ : C.Decoration d) (v : C.Vtx) :
    C.coordWave f (C.vtxWave κ) v = C.vtxWave κ v :=
  (C.vtxWave_eq_sum_coord f κ v).symm

theorem coordWave_congr {X Y : C.Vtx → Fin d → ℤ} {v : C.Vtx}
    (h : ∀ g ∈ C.freeSet f, C.coord f v g ≠ 0 → X g = Y g) :
    C.coordWave f X v = C.coordWave f Y v := by
  refine sum_congr rfl fun g hg ↦ ?_
  by_cases hc : C.coord f v g = 0
  · simp [hc]
  · rw [h g hg hc]

theorem coordWave_of_mem {v : C.Vtx} (hv : v ∈ C.freeSet f) (X : C.Vtx → Fin d → ℤ) :
    C.coordWave f X v = X v := by
  simp only [coordWave, C.coord_of_mem f hv, ite_smul, one_smul, zero_smul, sum_ite_eq, hv,
    ↓reduceIte]

theorem coordWave_add (X Y : C.Vtx → Fin d → ℤ) (v : C.Vtx) :
    C.coordWave f (X + Y) v = C.coordWave f X v + C.coordWave f Y v := by
  simp only [coordWave, Pi.add_apply, smul_add, sum_add_distrib]

theorem coordWave_smul (c : ℤ) (X : C.Vtx → Fin d → ℤ) (v : C.Vtx) :
    C.coordWave f (c • X) v = c • C.coordWave f X v := by
  simp only [coordWave, Pi.smul_apply, smul_sum, smul_comm c]

theorem coordWave_nodeVtx (X : C.Vtx → Fin d → ℤ) (v : C.Node) :
    C.coordWave f X (C.nodeVtx v) = ∑ i, C.coordWave f X (C.child v i) := by
  unfold coordWave
  rw [sum_comm]
  refine sum_congr rfl fun g hg ↦ ?_
  rw [C.coord_eq_sum_children f v hg, sum_smul]

variable (L : ℝ)

/-- `Q_𝔫` as a function of the free coordinates. -/
def coordWeight (Q : Fin 2 → Multiplier d) (X : C.Vtx → Fin d → ℤ) (v : C.Node) : ℂ :=
  signedMultiplier (Q (C.nodeColour v)) (C.nodeSign v)
    fun i ↦ freq L (C.coordWave f X (C.child v i))

/-- `Ω_𝔫` as a function of the free coordinates. -/
def coordRes (X : C.Vtx → Fin d → ℤ) (v : C.Node) : ℝ :=
  sqNorm (freq L (C.coordWave f X (C.nodeVtx v))) -
    ((C.nodeSign v : ℤ) : ℝ) * ∑ i, ((C.vtxSign (C.child v i) : ℤ) : ℝ) *
      sqNorm (freq L (C.coordWave f X (C.child v i)))

/-- `ω_𝔫(<')` as a function of the free coordinates. -/
def coordTail (X : C.Vtx → Fin d → ℤ) (e : Fin (Fintype.card C.Node) ≃ C.Node) (v : C.Node) :
    ℝ :=
  ∑ v', if e.symm v ≤ e.symm v' then ((C.nodeSign v' : ℤ) : ℝ) * C.coordRes f L X v' else 0

theorem coordWeight_vtxWave (Q : Fin 2 → Multiplier d) (κ : C.Decoration d) (v : C.Node) :
    C.coordWeight f L Q (C.vtxWave κ) v = C.nodeWeight L Q κ v := by
  simp only [coordWeight, coordWave_vtxWave, nodeWeight_eq]

theorem coordRes_vtxWave (κ : C.Decoration d) (v : C.Node) :
    C.coordRes f L (C.vtxWave κ) v = C.nodeResonance L κ v := by
  simp only [coordRes, coordWave_vtxWave, nodeResonance_eq]

theorem coordTail_vtxWave (κ : C.Decoration d) (e : Fin (Fintype.card C.Node) ≃ C.Node)
    (v : C.Node) : C.coordTail f L (C.vtxWave κ) e v = C.tailPhase L κ e v := by
  simp only [coordTail, coordRes_vtxWave, tailPhase]

end Coord

/-! ### Dependence on later coordinates -/

section Later

variable {e : Fin (Fintype.card C.Node) ≃ C.Node}

/-- `X` and `Y` agree on the free coordinates of index at least `5a`. -/
def AgreeFrom (e : Fin (Fintype.card C.Node) ≃ C.Node) (a : ℕ) (X Y : C.Vtx → Fin d → ℤ) :
    Prop :=
  ∀ g ∈ C.freeSet (C.edgeEnum e), 5 * a ≤ ((C.edgeEnum e).symm g).val → X g = Y g

theorem AgreeFrom.mono {a b : ℕ} {X Y : C.Vtx → Fin d → ℤ} (h : C.AgreeFrom e a X Y)
    (hab : a ≤ b) : C.AgreeFrom e b X Y :=
  fun g hg hle ↦ h g hg (le_trans (by omega) hle)

variable {C}

theorem coordWave_child_congr {v : C.Node} {X Y : C.Vtx → Fin d → ℤ}
    (h : C.AgreeFrom e (e.symm v) X Y) (i : Fin 5) :
    C.coordWave (C.edgeEnum e) X (C.child v i) = C.coordWave (C.edgeEnum e) Y (C.child v i) := by
  refine C.coordWave_congr _ fun g hg hc ↦ h g hg ?_
  have := (C.coord_ne_zero _ hc).2
  rw [Fin.le_def, edgeEnum_symm_child] at this
  omega

theorem coordWave_nodeVtx_congr {v : C.Node} {X Y : C.Vtx → Fin d → ℤ}
    (h : C.AgreeFrom e (e.symm v) X Y) :
    C.coordWave (C.edgeEnum e) X (C.nodeVtx v) = C.coordWave (C.edgeEnum e) Y (C.nodeVtx v) := by
  rw [coordWave_nodeVtx, coordWave_nodeVtx]
  exact sum_congr rfl fun i _ ↦ coordWave_child_congr h i

theorem coordWeight_congr (L : ℝ) (Q : Fin 2 → Multiplier d) {v : C.Node}
    {X Y : C.Vtx → Fin d → ℤ} (h : C.AgreeFrom e (e.symm v) X Y) :
    C.coordWeight (C.edgeEnum e) L Q X v = C.coordWeight (C.edgeEnum e) L Q Y v := by
  simp only [coordWeight, coordWave_child_congr h]

theorem coordRes_congr (L : ℝ) {v : C.Node} {X Y : C.Vtx → Fin d → ℤ}
    (h : C.AgreeFrom e (e.symm v) X Y) :
    C.coordRes (C.edgeEnum e) L X v = C.coordRes (C.edgeEnum e) L Y v := by
  simp only [coordRes, coordWave_child_congr h, coordWave_nodeVtx_congr h]

theorem coordTail_congr (L : ℝ) {v : C.Node} {X Y : C.Vtx → Fin d → ℤ}
    (h : C.AgreeFrom e (e.symm v) X Y) :
    C.coordTail (C.edgeEnum e) L X e v = C.coordTail (C.edgeEnum e) L Y e v := by
  refine sum_congr rfl fun v' _ ↦ ?_
  split_ifs with hle
  · rw [coordRes_congr L (AgreeFrom.mono C h (Fin.le_def.mp hle))]
  · rfl

end Later

end Couple

end WaveTurbulence
