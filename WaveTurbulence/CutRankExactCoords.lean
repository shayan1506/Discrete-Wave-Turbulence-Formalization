/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.CutRankDichotomy

/-!
# The coordinate system of Section 3.2

This file formalizes the coordinate transformation `I` set up at the start of Section 3.2 of the
paper from Proposition 3.5 (unimodular momentum coordinates), and the quadratic-affine form
(3.15) of the phase in these coordinates.

For a couple `C` and a compatible node order `<'` (enumeration `e`), the coordinate system is the
free set `N = C.freeSet (C.edgeEnum e)` of the greedy spanning forest; it plays the role of the
basis `𝒩_{<_f}(C)` of Proposition 3.5.
* `groupDeg_le_four`: `j_𝔫 ∈ {0, …, 4}` (each free child has a kept partner).
* `coordMatrix`, `coordMatrixInv`: the integer matrices of the change of variables
  `κ ↦ (K_C(g)(κ))_{g ∈ N}` and of its inverse; `coordMatrix_mul_inv`, `coordMatrixInv_mul`
  (unimodularity).
* `rootR_mem_freeSet`, `vtxWave_rootR_of_mem`: the free root coordinate is the output momentum
  (`K_C(r_2)(κ) = -k` on `𝒟_k(C)`). The paper's coordinates use the left root instead, with
  `K_C(root_C) = k`.
* `phaseH`, `phaseSlope`, `phaseLocalConst`, `phaseTailConst`: the quadratic matrix `H_𝔫`, the
  affine slope `ℓ_𝔫` and the constants of the signed local phase `ι_𝔫 Ω_𝔫` and of the tail phase
  `ω_𝔫(<')`, as polynomials in the group `X_𝔫` (eq. (3.15)).
* `phaseH_eq_zero_iff`: `H_𝔫 = 0` iff the node is degenerate (`Couple.IsDeg`); for such nodes
  `phaseSlope_of_isDeg` gives `ℓ_{𝔫,u} = -ι_u G_u`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree Finset Torus

namespace Couple

variable {C : Couple} {d : ℕ} {e : Fin (Fintype.card C.Node) ≃ C.Node}

/-! ### Degrees -/

theorem groupDeg_le_five (a : Fin (Fintype.card C.Node)) : C.groupDeg e a ≤ 5 := by
  simpa [groupDeg, card_univ, Fintype.card_fin] using
    card_filter_le (univ : Finset (Fin 5)) (fun i ↦ C.child (e a) i ∈ C.freeSet (C.edgeEnum e))

/-- **`j_𝔫 ≤ 4`**: a free child has a kept partner, so not all five children are free. -/
theorem groupDeg_le_four (he : e ∈ C.compatibleOrders) (a : Fin (Fintype.card C.Node)) :
    C.groupDeg e a ≤ 4 := by
  classical
  by_contra h
  have h5 : C.groupDeg e a = 5 := le_antisymm (groupDeg_le_five a) (by omega)
  have hall : ∀ i, C.child (e a) i ∈ C.freeSet (C.edgeEnum e) := by
    intro i
    have hcard : (univ.filter fun i : Fin 5 ↦ C.child (e a) i ∈ C.freeSet (C.edgeEnum e)).card =
        (univ : Finset (Fin 5)).card := by
      rw [card_univ, Fintype.card_fin]
      exact h5
    have := (card_filter_eq_iff.mp hcard) i (mem_univ i)
    exact this
  exact (partner_spec he (hall 0)).2.1 (hall _)

/-! ### Unimodularity -/

variable (C e) in
/-- The matrix of the coordinate map `κ ↦ (K_C(g)(κ))_{g ∈ N}`: rows are the free vertices,
columns the positive leaves. -/
def coordMatrix : Matrix (C.freeSet (C.edgeEnum e)) C.PosLeaf ℤ := fun g p ↦ C.kcoeff g.1 p

variable (C e) in
/-- The matrix of the inverse map: `κ(𝔩) = ∑_{g ∈ N} c(𝔩, g) K_C(g)(κ)`. -/
def coordMatrixInv : Matrix C.PosLeaf (C.freeSet (C.edgeEnum e)) ℤ :=
  fun p g ↦ C.coord (C.edgeEnum e) (C.leafVtx p.1) g.1

theorem kcoeff_eq_sum_freeSet {m : ℕ} (f : Fin m ≃ C.Vtx) (v : C.Vtx) :
    C.kcoeff v = ∑ g : C.freeSet f, C.coord f v g.1 • C.kcoeff g.1 := by
  rw [C.kcoeff_eq_sum_coord f v, sum_coe_sort (C.freeSet f) (fun g ↦ C.coord f v g • C.kcoeff g)]
  exact (sum_subset (subset_univ _) fun g _ hg ↦ by
    rw [C.coord_eq_zero_of_notMem f hg, zero_smul]).symm

theorem coordMatrixInv_mul : C.coordMatrixInv e * C.coordMatrix e = 1 := by
  classical
  ext p p'
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h := congrFun (kcoeff_eq_sum_freeSet (C.edgeEnum e) (C.leafVtx p.1)) p'
  rw [kcoeff_leafVtx, leafCoeff_pos] at h
  rw [h, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, coordMatrixInv, coordMatrix]

theorem card_freeSet_edgeEnum :
    Fintype.card (C.freeSet (C.edgeEnum e)) = Fintype.card C.PosLeaf := by
  rw [Fintype.card_coe, (C.freeSet_spec 1 Nat.one_pos (C.edgeEnum e)).1, card_posLeaf]

theorem coordMatrix_mul_inv : C.coordMatrix e * C.coordMatrixInv e = 1 := by
  classical
  obtain ⟨eqv⟩ : Nonempty (C.freeSet (C.edgeEnum e) ≃ C.PosLeaf) :=
    ⟨Fintype.equivOfCardEq card_freeSet_edgeEnum⟩
  exact (Matrix.mul_eq_one_comm_of_equiv (A := C.coordMatrix e) (B := C.coordMatrixInv e)
    eqv).mpr coordMatrixInv_mul

/-- **Unimodularity**: the coordinate matrix has a two-sided inverse with integer entries. -/
theorem coordMatrix_unimodular :
    C.coordMatrix e * C.coordMatrixInv e = 1 ∧ C.coordMatrixInv e * C.coordMatrix e = 1 :=
  ⟨coordMatrix_mul_inv, coordMatrixInv_mul⟩

variable (C e) in
/-- The coordinate map `κ ↦ (K_C(g)(κ))_{g ∈ N}` on decorations. -/
def coordMap (κ : C.Decoration d) : C.freeSet (C.edgeEnum e) → Fin d → ℤ :=
  fun g ↦ C.vtxWave κ g.1

variable (C e) in
/-- The inverse coordinate map, with integer coefficients. -/
def coordMapInv (X : C.freeSet (C.edgeEnum e) → Fin d → ℤ) : C.Decoration d :=
  fun p ↦ ∑ g, C.coordMatrixInv e p g • X g

theorem coordMapInv_coordMap (κ : C.Decoration d) :
    C.coordMapInv e (C.coordMap e κ) = κ := by
  funext p
  simp only [coordMapInv, coordMap, vtxWave, smul_sum]
  rw [sum_comm]
  have h := congrFun (congrFun (coordMatrixInv_mul (C := C) (e := e)) p)
  simp only [Matrix.mul_apply, coordMatrix] at h
  calc ∑ p', ∑ g, C.coordMatrixInv e p g • C.kcoeff g.1 p' • κ p'
      = ∑ p', (∑ g, C.coordMatrixInv e p g * C.kcoeff g.1 p') • κ p' := by
        simp only [sum_smul, mul_smul]
    _ = ∑ p', (1 : Matrix C.PosLeaf C.PosLeaf ℤ) p p' • κ p' := by simp only [h]
    _ = κ p := by
        classical
        simp [Matrix.one_apply]

theorem coordMap_coordMapInv (X : C.freeSet (C.edgeEnum e) → Fin d → ℤ) :
    C.coordMap e (C.coordMapInv e X) = X := by
  funext g
  simp only [coordMap, coordMapInv, vtxWave, smul_sum]
  rw [sum_comm]
  have h := congrFun (congrFun (coordMatrix_mul_inv (C := C) (e := e)) g)
  simp only [Matrix.mul_apply, coordMatrix] at h
  calc ∑ g', ∑ p, C.kcoeff g.1 p • C.coordMatrixInv e p g' • X g'
      = ∑ g', (∑ p, C.kcoeff g.1 p * C.coordMatrixInv e p g') • X g' := by
        simp only [sum_smul, mul_smul]
    _ = ∑ g', (1 : Matrix (C.freeSet (C.edgeEnum e)) (C.freeSet (C.edgeEnum e)) ℤ) g g' • X g' := by
        simp only [h]
    _ = X g := by
        classical
        simp [Matrix.one_apply]

/-- The change of variables is a bijection of the integer lattices. -/
theorem coordMap_bijective : Function.Bijective (C.coordMap (d := d) e) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨C.coordMapInv e, coordMapInv_coordMap, coordMap_coordMapInv⟩

/-! ### The free root and the free children -/

theorem kcoeff_rootR_ne_zero {n₁ n₂ : ℕ} {ι₁ ι₂ : ℤˣ} {η₁ η₂ : Fin 2}
    (hT : C.T ∈ trees n₁ ι₁ η₁) (hT' : C.T' ∈ trees n₂ ι₂ η₂) : C.kcoeff C.rootR ≠ 0 := by
  intro h
  have := C.sum_kcoeff hT hT' C.rootR
  rw [h] at this
  simp only [Pi.zero_apply, sum_const_zero] at this
  rcases Int.units_eq_one_or (C.vtxSign C.rootR) with h' | h' <;> rw [h'] at this <;>
    norm_num at this

/-- **The free root**: the right root is a free coordinate. -/
theorem rootR_mem_freeSet {n₁ n₂ : ℕ} {ι₁ ι₂ : ℤˣ} {η₁ η₂ : Fin 2}
    (hT : C.T ∈ trees n₁ ι₁ η₁) (hT' : C.T' ∈ trees n₂ ι₂ η₂) :
    C.rootR ∈ C.freeSet (C.edgeEnum e) := by
  by_contra hR
  apply kcoeff_rootR_ne_zero hT hT'
  rw [C.kcoeff_eq_sum_coord (C.edgeEnum e) C.rootR]
  refine sum_eq_zero fun g _ ↦ ?_
  by_cases hc : C.coord (C.edgeEnum e) C.rootR g = 0
  · rw [hc, zero_smul]
  · obtain ⟨hg, hle⟩ := C.coord_ne_zero _ hc
    have hmax : ((C.edgeEnum e).symm g).val ≤ 5 * Fintype.card C.Node + 1 := by
      have := ((C.edgeEnum e).symm g).2
      omega
    rw [Fin.le_def, edgeEnum_symm_rootR] at hle
    have heq : (C.edgeEnum e).symm g = (C.edgeEnum e).symm C.rootR :=
      Fin.ext (by rw [edgeEnum_symm_rootR]; omega)
    rw [(C.edgeEnum e).symm.injective heq] at hg
    exact absurd hg hR

/-- The left root is not a free coordinate. -/
theorem rootL_notMem_freeSet (hd : 0 < d) {n₁ n₂ : ℕ} {ι₁ ι₂ : ℤˣ} {η₁ η₂ : Fin 2}
    (hT : C.T ∈ trees n₁ ι₁ η₁) (hT' : C.T' ∈ trees n₂ ι₂ η₂) (he : e ∈ C.compatibleOrders) :
    C.rootL ∉ C.freeSet (C.edgeEnum e) := by
  classical
  intro hL
  have hspec := C.freeSet_spec d hd (C.edgeEnum e)
  obtain ⟨h1, -, -⟩ := C.degree_identities hd (C.edgeEnum e) (C.edgeEnum_compatible he)
    (C.freeSet (C.edgeEnum e)) hspec.1 hspec.2.1 hspec.2.2.2
  have hsub : ({C.rootL, C.rootR} : Finset C.Vtx) ⊆ C.roots ∩ C.freeSet (C.edgeEnum e) := by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact mem_inter.mpr ⟨by simp [roots], hL⟩
    · exact mem_inter.mpr ⟨by simp [roots], rootR_mem_freeSet hT hT'⟩
  have := card_le_card hsub
  rw [h1, card_pair C.rootL_ne_rootR] at this
  omega

/-- The free root momentum is `-k` on `𝒟_k(C)`. -/
theorem vtxWave_rootR_of_mem {k : Fin d → ℤ} (κ : C.Decorations d k) :
    C.vtxWave κ.1 C.rootR = -k := by
  have h := C.vtxWave_rootL_add_rootR κ.1
  rw [vtxWave_rootL_of_mem C κ] at h
  rw [eq_neg_iff_add_eq_zero, add_comm]
  exact h

/-- Every free vertex other than the right root is a child vertex. -/
theorem exists_child_of_mem_freeSet (hd : 0 < d) {n₁ n₂ : ℕ} {ι₁ ι₂ : ℤˣ} {η₁ η₂ : Fin 2}
    (hT : C.T ∈ trees n₁ ι₁ η₁) (hT' : C.T' ∈ trees n₂ ι₂ η₂) (he : e ∈ C.compatibleOrders)
    {g : C.Vtx} (hg : g ∈ C.freeSet (C.edgeEnum e)) (hgr : g ≠ C.rootR) :
    ∃ w i, g = C.child w i := by
  rcases C.vtx_cases g with h | rfl | rfl
  · exact h
  · exact absurd hg (rootL_notMem_freeSet hd hT hT' he)
  · exact absurd rfl hgr

/-- The `2n` free child coordinates. -/
theorem card_freeSet_erase_rootR {n₁ n₂ : ℕ} {ι₁ ι₂ : ℤˣ} {η₁ η₂ : Fin 2}
    (hT : C.T ∈ trees n₁ ι₁ η₁) (hT' : C.T' ∈ trees n₂ ι₂ η₂) :
    ((C.freeSet (C.edgeEnum e)).erase C.rootR).card = 2 * Fintype.card C.Node := by
  rw [card_erase_of_mem (rootR_mem_freeSet hT hT'),
    (C.freeSet_spec 1 Nat.one_pos (C.edgeEnum e)).1]
  omega

/-! ### The group of a node, and the quadratic-affine form of the phase -/

variable (C e) in
/-- The free children `u` of `𝔫` (the index set of the group `X_𝔫`). -/
abbrev FreeChild (w : C.Node) := {i : Fin 5 // C.child w i ∈ C.freeSet (C.edgeEnum e)}

variable (C e) in
/-- The coordinates with the group of `𝔫` set to zero. -/
def grpZero (w : C.Node) (X : C.Vtx → Fin d → ℤ) : C.Vtx → Fin d → ℤ :=
  X - C.grpVec w fun i ↦ X (C.child w i)

variable (C e) in
/-- `R_v(X)`: the part of `K_C(v)` that does not involve the group `X_𝔫`. -/
def grpRest (w : C.Node) (X : C.Vtx → Fin d → ℤ) (v : C.Vtx) : Fin d → ℤ :=
  C.coordWave (C.edgeEnum e) (C.grpZero w X) v

theorem coordWave_grpVec_restrict (w : C.Node) (X : C.Vtx → Fin d → ℤ) (v : C.Vtx) :
    C.coordWave (C.edgeEnum e) (C.grpVec w fun i ↦ X (C.child w i)) v =
      ∑ u : C.FreeChild e w, C.coord (C.edgeEnum e) v (C.child w u.1) • X (C.child w u.1) := by
  classical
  rw [coordWave_grpVec]
  rw [← sum_filter_add_sum_filter_not univ fun i ↦ C.child w i ∈ C.freeSet (C.edgeEnum e)]
  rw [sum_eq_zero (s := univ.filter fun i ↦ C.child w i ∉ C.freeSet (C.edgeEnum e))
    fun i hi ↦ by rw [C.coord_eq_zero_of_notMem _ (mem_filter.mp hi).2, zero_smul], add_zero]
  exact (sum_subtype _ (fun i ↦ by simp) _)

/-- `K_C(v) = R_v + ∑_u c(v,u) x_u`. -/
theorem coordWave_eq_grpRest_add (w : C.Node) (X : C.Vtx → Fin d → ℤ) (v : C.Vtx) :
    C.coordWave (C.edgeEnum e) X v = C.grpRest e w X v +
      ∑ u : C.FreeChild e w, C.coord (C.edgeEnum e) v (C.child w u.1) • X (C.child w u.1) := by
  rw [grpRest, grpZero, ← coordWave_grpVec_restrict, ← coordWave_add, sub_add_cancel]

theorem freq_coordWave_eq (L : ℝ) (w : C.Node) (X : C.Vtx → Fin d → ℤ) (v : C.Vtx) :
    freq L (C.coordWave (C.edgeEnum e) X v) = freq L (C.grpRest e w X v) +
      ∑ u : C.FreeChild e w, ((C.coord (C.edgeEnum e) v (C.child w u.1) : ℤ) : ℝ) •
        freq L (X (C.child w u.1)) := by
  rw [coordWave_eq_grpRest_add w X v, freq_add, freq_sum]
  congr 1
  refine sum_congr rfl fun u _ ↦ ?_
  funext j
  simp [freq, mul_div_assoc]

/-- **Expansion of a square**. -/
theorem sqNorm_add_sum_smul {ι : Type*} [Fintype ι] (a : Fin d → ℝ) (c : ι → ℝ)
    (x : ι → Fin d → ℝ) :
    sqNorm (a + ∑ u, c u • x u) =
      sqNorm a + 2 * ∑ u, c u * (a ⬝ᵥ x u) + ∑ u, ∑ v, c u * c v * (x u ⬝ᵥ x v) := by
  simp only [sqNorm, dotProduct, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hj : ∀ j, (a j + ∑ u, c u * x u j) ^ 2 = a j ^ 2 + 2 * ∑ u, c u * (a j * x u j) +
      ∑ u, ∑ v, c u * c v * (x u j * x v j) := by
    intro j
    rw [add_sq, sq (∑ u, c u * x u j), sum_mul_sum, mul_sum, mul_sum]
    congr 1
    · congr 1
      refine sum_congr rfl fun u _ ↦ ?_
      ring
    · refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
      ring
  simp only [hj, sum_add_distrib, ← mul_sum]
  congr 1
  · congr 1
    rw [sum_comm]
    simp only [mul_sum]
  · rw [sum_comm]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [sum_comm]
    simp only [mul_sum]

variable (C e) in
/-- **The quadratic matrix `H_𝔫 ∈ Sym_{j_𝔫}(ℤ)`** of the signed local phase `ι_𝔫 Ω_𝔫` in the
group `X_𝔫`, obtained by inserting eq. (3.16) into `ι_𝔫 Ω_𝔫` and expanding:
`H_{uv} = ι_𝔫 c(𝔫,u) c(𝔫,v) - ∑_{v' ∈ C(𝔫)} ι_{v'} c(v',u) c(v',v)`. -/
def phaseH (w : C.Node) : Matrix (C.FreeChild e w) (C.FreeChild e w) ℤ := fun u v ↦
  (C.nodeSign w : ℤ) * C.coord (C.edgeEnum e) (C.nodeVtx w) (C.child w u.1) *
      C.coord (C.edgeEnum e) (C.nodeVtx w) (C.child w v.1) -
    ∑ i, (C.vtxSign (C.child w i) : ℤ) * C.coord (C.edgeEnum e) (C.child w i) (C.child w u.1) *
      C.coord (C.edgeEnum e) (C.child w i) (C.child w v.1)

theorem phaseH_isSymm (w : C.Node) : (C.phaseH e w).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, phaseH]
  congr 1
  · ring
  · exact sum_congr rfl fun i _ ↦ by ring

variable (C e) in
/-- **The affine slope `ℓ_𝔫 = (ℓ_{𝔫,u})_u`** of `ι_𝔫 Ω_𝔫` in the group `X_𝔫`:
`ℓ_{𝔫,u} = ι_𝔫 c(𝔫,u) R_𝔫 - ∑_{v' ∈ C(𝔫)} ι_{v'} c(v',u) R_{v'}` (in `ℤ_L^d`). -/
def phaseSlope (L : ℝ) (X : C.Vtx → Fin d → ℤ) (w : C.Node) (u : C.FreeChild e w) : Fin d → ℝ :=
  (((C.nodeSign w : ℤ) * C.coord (C.edgeEnum e) (C.nodeVtx w) (C.child w u.1) : ℤ) : ℝ) •
      freq L (C.grpRest e w X (C.nodeVtx w)) -
    ∑ i, (((C.vtxSign (C.child w i) : ℤ) * C.coord (C.edgeEnum e) (C.child w i) (C.child w u.1) :
      ℤ) : ℝ) • freq L (C.grpRest e w X (C.child w i))

variable (C e) in
/-- The constant term of `ι_𝔫 Ω_𝔫` in the group `X_𝔫`. -/
def phaseLocalConst (L : ℝ) (X : C.Vtx → Fin d → ℤ) (w : C.Node) : ℝ :=
  ((C.nodeSign w : ℤ) : ℝ) * sqNorm (freq L (C.grpRest e w X (C.nodeVtx w))) -
    ∑ i, ((C.vtxSign (C.child w i) : ℤ) : ℝ) * sqNorm (freq L (C.grpRest e w X (C.child w i)))

variable (C e) in
/-- The constant term `c_𝔫` of the tail phase `ω_𝔫(<')` in the group `X_𝔫`. -/
def phaseTailConst (L : ℝ) (X : C.Vtx → Fin d → ℤ) (w : C.Node) : ℝ :=
  C.phaseLocalConst e L X w + ∑ v', if e.symm w < e.symm v' then
    ((C.nodeSign v' : ℤ) : ℝ) * C.coordRes (C.edgeEnum e) L X v' else 0

theorem vtxSign_nodeVtx' (v : C.Node) : C.vtxSign (C.nodeVtx v) = C.nodeSign v := by
  rcases v with v | v <;> rfl

/-- The algebra behind the expansion of `ι_𝔫 Ω_𝔫` in the group `X_𝔫`: expanding
`s_w (|R_w + ∑ c_w(u) x_u|² - s_w ∑_i s_i |R_i + ∑ c_i(u) x_u|²)` in the variables `x_u`. -/
theorem quad_expand {F ι : Type*} [Fintype F] [Fintype ι] {sw : ℝ} (hsw : sw * sw = 1)
    (s : ι → ℝ) (Rw : Fin d → ℝ) (R : ι → Fin d → ℝ) (cw : F → ℝ) (c : ι → F → ℝ)
    (x : F → Fin d → ℝ) :
    sw * (sqNorm (Rw + ∑ u, cw u • x u) - sw * ∑ i, s i * sqNorm (R i + ∑ u, c i u • x u)) =
      ∑ u, ∑ v, (sw * cw u * cw v - ∑ i, s i * c i u * c i v) * (x u ⬝ᵥ x v) +
        2 * ∑ u, (((sw * cw u) • Rw - ∑ i, (s i * c i u) • R i) ⬝ᵥ x u) +
        (sw * sqNorm Rw - ∑ i, s i * sqNorm (R i)) := by
  have h1 : ∑ u, ∑ v, (sw * cw u * cw v - ∑ i, s i * c i u * c i v) * (x u ⬝ᵥ x v) =
      sw * ∑ u, ∑ v, cw u * cw v * (x u ⬝ᵥ x v) -
        ∑ i, s i * ∑ u, ∑ v, c i u * c i v * (x u ⬝ᵥ x v) := by
    simp only [sub_mul, sum_sub_distrib, sum_mul, mul_sum]
    congr 1
    · exact sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ by ring
    · conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun u _ ↦ ?_
      rw [sum_comm]
      exact sum_congr rfl fun v _ ↦ sum_congr rfl fun i _ ↦ by ring
  have h2 : ∑ u, (((sw * cw u) • Rw - ∑ i, (s i * c i u) • R i) ⬝ᵥ x u) =
      sw * ∑ u, cw u * (Rw ⬝ᵥ x u) - ∑ i, s i * ∑ u, c i u * (R i ⬝ᵥ x u) := by
    simp only [sub_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul, sum_sub_distrib,
      mul_sum]
    congr 1
    · exact sum_congr rfl fun u _ ↦ by ring
    · rw [sum_comm]
      exact sum_congr rfl fun u _ ↦ sum_congr rfl fun i _ ↦ by ring
  have h3 : ∑ i, s i * (sqNorm (R i) + 2 * ∑ u, c i u * (R i ⬝ᵥ x u) +
      ∑ u, ∑ v, c i u * c i v * (x u ⬝ᵥ x v)) = ∑ i, s i * sqNorm (R i) +
        2 * ∑ i, s i * ∑ u, c i u * (R i ⬝ᵥ x u) +
        ∑ i, s i * ∑ u, ∑ v, c i u * c i v * (x u ⬝ᵥ x v) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  simp only [sqNorm_add_sum_smul]
  rw [h1, h2, h3, mul_sub, ← mul_assoc, hsw, one_mul]
  ring

/-- `Ω_𝔫` with the momenta split as `K_C(v) = R_v + ∑_u c(v,u) x_u`. -/
theorem coordRes_eq_split (L : ℝ) (w : C.Node) (X : C.Vtx → Fin d → ℤ) :
    C.coordRes (C.edgeEnum e) L X w =
      sqNorm (freq L (C.grpRest e w X (C.nodeVtx w)) + ∑ u : C.FreeChild e w,
          ((C.coord (C.edgeEnum e) (C.nodeVtx w) (C.child w u.1) : ℤ) : ℝ) •
            freq L (X (C.child w u.1))) -
        ((C.nodeSign w : ℤ) : ℝ) * ∑ i, ((C.vtxSign (C.child w i) : ℤ) : ℝ) *
          sqNorm (freq L (C.grpRest e w X (C.child w i)) + ∑ u : C.FreeChild e w,
            ((C.coord (C.edgeEnum e) (C.child w i) (C.child w u.1) : ℤ) : ℝ) •
              freq L (X (C.child w u.1))) := by
  rw [coordRes, freq_coordWave_eq L w X (C.nodeVtx w)]
  simp only [freq_coordWave_eq L w X (C.child w _)]

/-- **The signed local phase in the group `X_𝔫`**:
`ι_𝔫 Ω_𝔫 = ∑_{u,v} H_{uv} x_u·x_v + 2 ∑_u ℓ_u·x_u + c`. -/
theorem signedRes_eq (L : ℝ) (w : C.Node) (X : C.Vtx → Fin d → ℤ) :
    ((C.nodeSign w : ℤ) : ℝ) * C.coordRes (C.edgeEnum e) L X w =
      ∑ u, ∑ v, ((C.phaseH e w u v : ℤ) : ℝ) *
          (freq L (X (C.child w u.1)) ⬝ᵥ freq L (X (C.child w v.1))) +
        2 * ∑ u, (C.phaseSlope e L X w u ⬝ᵥ freq L (X (C.child w u.1))) +
        C.phaseLocalConst e L X w := by
  rw [coordRes_eq_split, quad_expand (sq_units _)]
  simp only [phaseH, phaseSlope, phaseLocalConst]
  push_cast
  rfl

/-- **Later coordinates**: `R_v`, for `v` the node or one of its children, depends only on the
free coordinates of the later nodes and the root. -/
theorem grpRest_child_congr {w : C.Node} {X Y : C.Vtx → Fin d → ℤ}
    (h : C.AgreeFrom e (e.symm w + 1) X Y) (i : Fin 5) :
    C.grpRest e w X (C.child w i) = C.grpRest e w Y (C.child w i) := by
  refine C.coordWave_congr _ fun g hg hc ↦ ?_
  have hle := (C.coord_ne_zero _ hc).2
  rw [Fin.le_def, edgeEnum_symm_child] at hle
  rcases C.vtx_cases g with ⟨w', i', rfl⟩ | rfl | rfl
  · by_cases hw : w' = w
    · subst hw
      simp [grpZero]
    · simp only [grpZero, Pi.sub_apply, grpVec_child, hw, ↓reduceIte, sub_zero]
      refine h _ hg ?_
      rw [edgeEnum_symm_child] at hle ⊢
      have hne : (e.symm w').val ≠ (e.symm w).val := fun h' ↦ hw (e.symm.injective (Fin.ext h'))
      have : (e.symm w).val < (e.symm w').val := by
        rcases lt_or_gt_of_ne hne with h' | h'
        · exfalso
          have := i.2
          have := i'.2
          omega
        · exact h'
      omega
  · simp only [grpZero, Pi.sub_apply, grpVec_rootL, sub_zero]
    refine h _ hg ?_
    rw [edgeEnum_symm_rootL]
    have := (e.symm w).2
    omega
  · simp only [grpZero, Pi.sub_apply, grpVec_rootR, sub_zero]
    refine h _ hg ?_
    rw [edgeEnum_symm_rootR]
    have := (e.symm w).2
    omega

theorem grpRest_nodeVtx_eq (w : C.Node) (X : C.Vtx → Fin d → ℤ) :
    C.grpRest e w X (C.nodeVtx w) = ∑ i, C.grpRest e w X (C.child w i) := by
  simp only [grpRest, coordWave_nodeVtx]

theorem grpRest_nodeVtx_congr {w : C.Node} {X Y : C.Vtx → Fin d → ℤ}
    (h : C.AgreeFrom e (e.symm w + 1) X Y) :
    C.grpRest e w X (C.nodeVtx w) = C.grpRest e w Y (C.nodeVtx w) := by
  rw [grpRest_nodeVtx_eq, grpRest_nodeVtx_eq]
  exact sum_congr rfl fun i _ ↦ grpRest_child_congr h i

theorem phaseSlope_congr (L : ℝ) {w : C.Node} {X Y : C.Vtx → Fin d → ℤ}
    (h : C.AgreeFrom e (e.symm w + 1) X Y) :
    C.phaseSlope e L X w = C.phaseSlope e L Y w := by
  funext u
  simp only [phaseSlope, grpRest_nodeVtx_congr h, grpRest_child_congr h]

theorem phaseLocalConst_congr (L : ℝ) {w : C.Node} {X Y : C.Vtx → Fin d → ℤ}
    (h : C.AgreeFrom e (e.symm w + 1) X Y) :
    C.phaseLocalConst e L X w = C.phaseLocalConst e L Y w := by
  simp only [phaseLocalConst, grpRest_nodeVtx_congr h, grpRest_child_congr h]

theorem phaseTailConst_congr (L : ℝ) {w : C.Node} {X Y : C.Vtx → Fin d → ℤ}
    (h : C.AgreeFrom e (e.symm w + 1) X Y) :
    C.phaseTailConst e L X w = C.phaseTailConst e L Y w := by
  unfold phaseTailConst
  rw [phaseLocalConst_congr L h]
  refine congrArg (fun t ↦ C.phaseLocalConst e L Y w + t) (sum_congr rfl fun v' _ ↦ ?_)
  split_ifs with hlt
  · rw [coordRes_congr L (AgreeFrom.mono C h (by rw [Fin.lt_def] at hlt; omega))]
  · rfl

/-- **The tail phase in the group `X_𝔫`** (eq. (3.15)):
`ω_𝔫(<') = ∑_{u,v} H_{uv} x_u·x_v + 2 ∑_u ℓ_u·x_u + c_𝔫`. -/
theorem coordTail_eq (L : ℝ) (w : C.Node) (X : C.Vtx → Fin d → ℤ) :
    C.coordTail (C.edgeEnum e) L X e w =
      ∑ u, ∑ v, ((C.phaseH e w u v : ℤ) : ℝ) *
          (freq L (X (C.child w u.1)) ⬝ᵥ freq L (X (C.child w v.1))) +
        2 * ∑ u, (C.phaseSlope e L X w u ⬝ᵥ freq L (X (C.child w u.1))) +
        C.phaseTailConst e L X w := by
  classical
  have hterm : ∀ v', (if e.symm w ≤ e.symm v' then ((C.nodeSign v' : ℤ) : ℝ) *
      C.coordRes (C.edgeEnum e) L X v' else 0) =
      (if v' = w then ((C.nodeSign w : ℤ) : ℝ) * C.coordRes (C.edgeEnum e) L X w else 0) +
      (if e.symm w < e.symm v' then ((C.nodeSign v' : ℤ) : ℝ) *
        C.coordRes (C.edgeEnum e) L X v' else 0) := by
    intro v'
    by_cases hv : v' = w
    · subst hv
      simp
    · have hne' : e.symm w ≠ e.symm v' := fun h ↦ hv (e.symm.injective h).symm
      by_cases hle : e.symm w ≤ e.symm v'
      · simp [hv, hle, lt_of_le_of_ne hle hne']
      · simp [hv, hle, not_lt.mpr (le_of_lt (not_le.mp hle))]
  have hsplit : C.coordTail (C.edgeEnum e) L X e w =
      ((C.nodeSign w : ℤ) : ℝ) * C.coordRes (C.edgeEnum e) L X w + ∑ v', if e.symm w < e.symm v'
        then ((C.nodeSign v' : ℤ) : ℝ) * C.coordRes (C.edgeEnum e) L X v' else 0 := by
    simp only [coordTail]
    rw [sum_congr rfl fun v' _ ↦ hterm v', sum_add_distrib, sum_ite_eq']
    simp
  rw [hsplit, signedRes_eq, phaseTailConst]
  ring

/-! ### Degenerate nodes -/

theorem coord_child_child_eq_sub (he : e ∈ C.compatibleOrders) {w : C.Node} {i : Fin 5}
    (hi : C.child w i ∈ C.freeSet (C.edgeEnum e)) (k : Fin 5) :
    C.coord (C.edgeEnum e) (C.child w k) (C.child w i) =
      (if k = i then 1 else 0) - (if k = C.partner e w i then 1 else 0) := by
  rw [coord_child_child he hi]
  have hp := (partner_spec he hi).1
  by_cases h1 : k = i
  · subst h1
    simp [Ne.symm hp]
  · by_cases h2 : k = C.partner e w i <;> simp [h1, h2, hp]

/-- The entries of `H_𝔫`: `H_{uv} = -(ι_u [u = v] + ι_{p(u)} [p(u) = p(v)])`. -/
theorem phaseH_apply (he : e ∈ C.compatibleOrders) (w : C.Node) (u v : C.FreeChild e w) :
    C.phaseH e w u v = -((if u = v then (C.vtxSign (C.child w u.1) : ℤ) else 0) +
      (if C.partner e w u.1 = C.partner e w v.1 then
        (C.vtxSign (C.child w (C.partner e w u.1)) : ℤ) else 0)) := by
  classical
  have hu := u.2
  have hv := v.2
  have hpu := partner_spec he hu
  have hpv := partner_spec he hv
  simp only [phaseH, coord_nodeVtx_child he hu, coord_nodeVtx_child he hv, mul_zero, zero_sub,
    coord_child_child_eq_sub he hu, coord_child_child_eq_sub he hv]
  congr 1
  have hupv : u.1 ≠ C.partner e w v.1 := fun h ↦ hpv.2.1 (h ▸ hu)
  have hpuv : C.partner e w u.1 ≠ v.1 := fun h ↦ hpu.2.1 (h ▸ hv)
  have hexp : ∀ k : Fin 5, (C.vtxSign (C.child w k) : ℤ) *
      ((if k = u.1 then 1 else 0) - (if k = C.partner e w u.1 then 1 else 0)) *
      ((if k = v.1 then 1 else 0) - (if k = C.partner e w v.1 then 1 else 0)) =
      (if k = u.1 then (if u.1 = v.1 then (C.vtxSign (C.child w u.1) : ℤ) else 0) else 0) +
      (if k = C.partner e w u.1 then (if C.partner e w u.1 = C.partner e w v.1 then
        (C.vtxSign (C.child w (C.partner e w u.1)) : ℤ) else 0) else 0) := by
    intro k
    by_cases h1 : k = u.1
    · rw [h1]
      by_cases h2 : u.1 = v.1
      · rw [← h2]
        simp [hpu.1.symm]
      · simp [h2, hpu.1.symm, hupv]
    · by_cases h3 : k = C.partner e w u.1
      · rw [h3]
        by_cases h4 : C.partner e w u.1 = C.partner e w v.1
        · rw [← h4]
          simp [hpu.1, hpuv]
        · simp [hpu.1, h4, hpuv]
      · simp [h1, h3]
  rw [sum_congr rfl fun k _ ↦ hexp k, sum_add_distrib, sum_ite_eq', sum_ite_eq']
  simp only [mem_univ, ↓reduceIte, Subtype.ext_iff]

/-- **`H_𝔫 = 0` iff the node is degenerate.** -/
theorem phaseH_eq_zero_iff (he : e ∈ C.compatibleOrders) (w : C.Node) :
    C.phaseH e w = 0 ↔ C.IsDeg e w := by
  classical
  constructor
  · intro h
    refine ⟨fun i i' hi hi' hne hp ↦ ?_, fun i hi ↦ ?_⟩
    · have := congrFun (congrFun h ⟨i, hi⟩) ⟨i', hi'⟩
      rw [phaseH_apply he] at this
      have hne' : (⟨i, hi⟩ : C.FreeChild e w) ≠ ⟨i', hi'⟩ := fun h' ↦ hne (congrArg Subtype.val h')
      simp only [hne', ↓reduceIte, zero_add, hp, Matrix.zero_apply, neg_eq_zero] at this
      exact absurd this (Units.ne_zero _)
    · have := congrFun (congrFun h ⟨i, hi⟩) ⟨i, hi⟩
      rw [phaseH_apply he] at this
      simp only [↓reduceIte, Matrix.zero_apply, neg_eq_zero] at this
      linarith
  · intro h
    ext u v
    rw [phaseH_apply he, Matrix.zero_apply, neg_eq_zero]
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte]
      rw [h.2 u.1 u.2]
      ring
    · have hp : C.partner e w u.1 ≠ C.partner e w v.1 :=
        h.1 u.1 v.1 u.2 v.2 fun h' ↦ huv (Subtype.ext h')
      simp [huv, hp]

/-- At a degenerate node, `R_u = 0` at a free child and `R_{p(u)} = G_u` at its partner. -/
theorem grpRest_child_free {w : C.Node} {i : Fin 5}
    (hi : C.child w i ∈ C.freeSet (C.edgeEnum e)) (X : C.Vtx → Fin d → ℤ) :
    C.grpRest e w X (C.child w i) = 0 := by
  rw [grpRest, C.coordWave_of_mem _ hi]
  simp [grpZero]

theorem grpRest_partner (he : e ∈ C.compatibleOrders) {w : C.Node} (hdeg : C.IsDeg e w)
    {i : Fin 5} (hi : C.child w i ∈ C.freeSet (C.edgeEnum e)) (X : C.Vtx → Fin d → ℤ) :
    C.grpRest e w X (C.child w (C.partner e w i)) = C.mismatch e X w i := by
  classical
  have hp := partner_spec he hi
  have hX : C.grpZero w X = X - C.grpVec w fun k ↦ X (C.child w k) := rfl
  rw [grpRest, hX, show X - C.grpVec w (fun k ↦ X (C.child w k)) =
    X + C.grpVec w ((-1 : ℤ) • fun k ↦ X (C.child w k)) by
      rw [grpVec_smul, neg_one_smul, sub_eq_add_neg], coordWave_add,
    coordWave_grpVec_child_kept he hp.2.1]
  have hfilt : (univ.filter fun k ↦ C.child w k ∈ C.freeSet (C.edgeEnum e) ∧
      C.partner e w k = C.partner e w i) = {i} := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨hk, hpk⟩
      by_contra hne
      exact hdeg.1 k i hk hi hne hpk
    · rintro rfl
      exact ⟨hi, rfl⟩
  rw [hfilt, sum_singleton, mismatch, C.coordWave_of_mem _ hi]
  simp only [Pi.smul_apply, neg_one_smul, neg_neg]
  rw [add_comm]

/-- **The slope at a degenerate node**: `ℓ_{𝔫,u} = -ι_u G_u` (as in the proof of Lemma 3.11). -/
theorem phaseSlope_of_isDeg (he : e ∈ C.compatibleOrders) (L : ℝ) {w : C.Node}
    (hdeg : C.IsDeg e w) (X : C.Vtx → Fin d → ℤ) (u : C.FreeChild e w) :
    C.phaseSlope e L X w u =
      -(((C.vtxSign (C.child w u.1) : ℤ) : ℝ) • freq L (C.mismatch e X w u.1)) := by
  classical
  have hu := u.2
  simp only [phaseSlope, coord_nodeVtx_child he hu, mul_zero, Int.cast_zero, zero_smul,
    zero_sub, coord_child_child_eq_sub he hu]
  have hpu := (partner_spec he hu).1
  have hexp : ∀ k : Fin 5, (((C.vtxSign (C.child w k) : ℤ) *
      ((if k = u.1 then 1 else 0) - (if k = C.partner e w u.1 then 1 else 0)) : ℤ) : ℝ) •
      freq L (C.grpRest e w X (C.child w k)) =
      -(if k = C.partner e w u.1 then ((C.vtxSign (C.child w k) : ℤ) : ℝ) •
        freq L (C.mismatch e X w u.1) else 0) := by
    intro k
    by_cases h1 : k = u.1
    · subst h1
      have h0 : freq L (0 : Fin d → ℤ) = 0 := by
        funext j
        simp [freq]
      simp [Ne.symm hpu, grpRest_child_free hu, h0]
    · by_cases h2 : k = C.partner e w u.1
      · subst h2
        simp [h1, grpRest_partner he hdeg hu]
      · simp [h1, h2]
  rw [sum_congr rfl fun k _ ↦ hexp k, sum_neg_distrib, neg_neg, sum_ite_eq']
  simp only [mem_univ, ↓reduceIte, hdeg.2 u.1 hu]
  push_cast
  rw [neg_smul]

/-- `|ℓ_𝔫|² = ∑_u |G_u|²` at a degenerate node. -/
theorem sum_sqNorm_phaseSlope_of_isDeg (he : e ∈ C.compatibleOrders) (L : ℝ) {w : C.Node}
    (hdeg : C.IsDeg e w) (X : C.Vtx → Fin d → ℤ) :
    ∑ u, sqNorm (C.phaseSlope e L X w u) = ∑ u : C.FreeChild e w,
      sqNorm (freq L (C.mismatch e X w u.1)) := by
  refine sum_congr rfl fun u _ ↦ ?_
  rw [phaseSlope_of_isDeg he L hdeg X u]
  simp only [sqNorm, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_sq, mul_pow]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← sq_abs (((C.vtxSign (C.child w u.1) : ℤ) : ℝ)), abs_units_cast, one_pow, one_mul]

end Couple

end WaveTurbulence
