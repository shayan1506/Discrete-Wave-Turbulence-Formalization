/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.CutRankExactPiece
public import WaveTurbulence.ResonantEquivalent
public import WaveTurbulence.ResonantDefs

/-!
# Proposition 3.5, Definition 3.6 and Lemma 3.11: momentum coordinates, resonant and neutral nodes

Statements of Sections 3.1–3.2 of the paper. Couples, momentum maps and enumerations are the
library's (`Couple`, `Couple.momentum`, `Couple.freeSet`); the box is in the library's convention
(the paper's box of size `L` is the library's box of size `L/(2π)`).

* `unimodular_momentum_coordinates`: Proposition 3.5, bundled as stated, for every enumeration
  compatible with parentality. The basis is the free set `Couple.freeSet f` (`Couple.freeSet_spec`);
  unimodularity is proved for every enumeration (`Couple.coordMatrix_unimodular` covers the
  cut-rank enumeration only), and the root and degree claims are `Couple.degree_identities` for
  this basis.
* `IsResonantNode`, `IsJResonantNode`, `resonant_node_definition`: Definition 3.6 (resonant
  nodes), without the sign conditions of the library's `Couple.IsResonant`; equivalent to it for
  couples of signed trees and `d ≥ 1`. `mem_resonantFinset_iff` restates the library's
  `resonantFinset` with the paper's notion. This is the definition of resonant nodes used by the
  statements of Sections 3 and 5.
* `properties_of_neutral_nodes`: Lemma 3.11 (properties of neutral nodes), with the retained
  partners and the selected neutral pairs as explicit witnesses.

**The order `<_f` of Section 3.2.** The paper fixes `<_f` as: the five children of each node, the
nodes in the order `<'`, then the root of the right tree, then the root of the left tree. The
library's enumeration `Couple.edgeEnum e` lists the same child blocks and then the left root
before the right root. The greedy forest treats the child edges first in both orders, so the free
children `B_𝔫` (and hence the degrees `j_𝔫`, the retained partners and the good/neutral
classification, which only involve the children) are the same; only the free root differs (the
paper: the left root, `K_C(r_C) = k`; the library: the right root, `K_C(r'_C) = -k`).
`properties_of_neutral_nodes` is stated with the library's enumeration.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree Finset Torus

variable {d : ℕ}

/-! ### Proposition 3.5 (unimodular momentum coordinates) -/

section Unimodular

variable (C : Couple) {m : ℕ} (f : Fin m ≃ C.Vtx)

/-- The integer matrix of the coordinate change `κ ↦ (K_C(g)(κ))_{g ∈ 𝒩_f(C)}`, for any
enumeration `f`: rows are the free vertices, columns the positive leaves. -/
def coordMatrixOf : Matrix (C.freeSet f) C.PosLeaf ℤ := Matrix.of fun g p ↦ C.kcoeff g.1 p

/-- Its inverse, with integer entries: `κ(𝔩) = ∑_{g ∈ 𝒩_f(C)} c(𝔩, g) K_C(g)(κ)`. -/
def coordMatrixInvOf : Matrix C.PosLeaf (C.freeSet f) ℤ :=
  Matrix.of fun p g ↦ C.coord f (C.leafVtx p.1) g.1

theorem coordMatrixInvOf_mul : coordMatrixInvOf C f * coordMatrixOf C f = 1 := by
  classical
  ext p p'
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h := congrFun (Couple.kcoeff_eq_sum_freeSet f (C.leafVtx p.1)) p'
  rw [Couple.kcoeff_leafVtx, Couple.leafCoeff_pos] at h
  rw [h, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, coordMatrixInvOf, coordMatrixOf, Matrix.of_apply]

theorem card_freeSet_eq_card_posLeaf :
    Fintype.card (C.freeSet f) = Fintype.card C.PosLeaf := by
  rw [Fintype.card_coe, (C.freeSet_spec 1 Nat.one_pos f).1, Couple.card_posLeaf]

theorem coordMatrixOf_mul_inv : coordMatrixOf C f * coordMatrixInvOf C f = 1 := by
  classical
  obtain ⟨eqv⟩ : Nonempty (C.freeSet f ≃ C.PosLeaf) :=
    ⟨Fintype.equivOfCardEq (card_freeSet_eq_card_posLeaf C f)⟩
  exact (Matrix.mul_eq_one_comm_of_equiv (A := coordMatrixOf C f) (B := coordMatrixInvOf C f)
    eqv).mpr (coordMatrixInvOf_mul C f)

/-- The coordinate matrix is the matrix of the momentum maps in the leaf coordinates. -/
theorem momentum_apply_eq_sum_coordMatrixOf (g : C.freeSet f) (κ : C.PosLeaf → Fin d → ℝ) :
    C.momentum d g.1 κ = ∑ p, (coordMatrixOf C f g p : ℝ) • κ p := by
  rw [Couple.momentum_eq_realize]
  change (∑ p, (C.kcoeff g.1 p : ℝ) • LinearMap.proj p) κ = _
  simp [coordMatrixOf]

end Unimodular

/-- **Proposition 3.5**, bundled as stated, in the library's convention. Let `d ≥ 1` and let `<_f`
be a total order on the vertices of `C` compatible with parentality, with enumeration
`f : ⟦1, 5n(C)+2⟧ → 𝒩(C) ⊔ ℒ(C)` (here `Fin (5n(C)+2)`, from `0`; `𝔳 ≤_f 𝔳'` iff
`f⁻¹(𝔳) ≤ f⁻¹(𝔳')`; compatibility: `𝔳 ≤ 𝔳'` for parentality implies `𝔳 ≤_f 𝔳'`). Then there is
`𝒩_{<_f}(C) ⊆ 𝒩(C) ⊔ ℒ(C)` with:
* `|𝒩_{<_f}(C)| = 2n(C) + 1`;
* `(K_C(𝔳))_{𝔳 ∈ 𝒩_{<_f}(C)}` is a basis of `V(C)`;
* every `K_C(𝔳)` is a signed combination of `(K_C(𝔳'))_{𝔳 ≤_f 𝔳' ∈ 𝒩_{<_f}(C)}`;
* the associated change of wave-number coordinates `κ ↦ (K_C(𝔳)(κ))_{𝔳 ∈ 𝒩_{<_f}(C)}` is
  unimodular: its matrix `A` in the leaf coordinates has integer entries and an integer two-sided
  inverse `B`;
* exactly one root of `C` belongs to `𝒩_{<_f}(C)`;
* with `B_𝔫 = C(𝔫) ∩ 𝒩_{<_f}(C)` and `j_𝔫 = |B_𝔫|`: `0 ≤ j_𝔫 ≤ 4` for every node, and
  `∑_𝔫 j_𝔫 = 2n(C)` (eq. (3.10)).

The statement holds for every couple of labelled trees, not only for `C ∈ 𝒞_{n₁,n₂}`; this makes
it stronger. The basis is `Couple.freeSet f`. -/
theorem unimodular_momentum_coordinates (C : Couple) (hd : 0 < d)
    (f : Fin (5 * Fintype.card C.Node + 2) ≃ C.Vtx)
    (hf : ∀ a b, C.vtxLE a b → f.symm a ≤ f.symm b) :
    ∃ N : Finset C.Vtx,
      N.card = 2 * Fintype.card C.Node + 1 ∧
      (LinearIndependent ℝ (fun v : N ↦ C.momentum d v.1) ∧
        Submodule.span ℝ (C.momentum d '' N) = C.momentumSpace d) ∧
      (∀ v : C.Vtx, ∃ s : C.Vtx → ℝ, (∀ v', s v' = -1 ∨ s v' = 0 ∨ s v' = 1) ∧
        C.momentum d v = ∑ v' ∈ N with f.symm v ≤ f.symm v', s v' • C.momentum d v') ∧
      (∃ A : Matrix N C.PosLeaf ℤ,
        (∀ (v : N) (κ : C.PosLeaf → Fin d → ℝ), C.momentum d v.1 κ = ∑ p, (A v p : ℝ) • κ p) ∧
        ∃ B : Matrix C.PosLeaf N ℤ, A * B = 1 ∧ B * A = 1) ∧
      (C.roots ∩ N).card = 1 ∧
      (∀ ν : C.Node, (C.children ν ∩ N).card ≤ 4) ∧
      ∑ ν : C.Node, (C.children ν ∩ N).card = 2 * Fintype.card C.Node := by
  classical
  have hspec := C.freeSet_spec d hd f
  obtain ⟨h1, h5, -⟩ := C.degree_identities hd f hf (C.freeSet f) hspec.1 hspec.2.1
    hspec.2.2.2
  refine ⟨C.freeSet f, hspec.1, ⟨hspec.2.1, hspec.2.2.1⟩, hspec.2.2.2,
    ⟨coordMatrixOf C f, momentum_apply_eq_sum_coordMatrixOf C f, coordMatrixInvOf C f,
      coordMatrixOf_mul_inv C f, coordMatrixInvOf_mul C f⟩, h1, fun ν ↦ ?_, ?_⟩
  · have h5' : Couple.degree (C.freeSet f) ν ≠ 5 := fun h ↦ by
      have hm : ν ∈ Couple.degClass (C.freeSet f) 5 := by
        simp [Couple.degClass, h]
      rw [h5] at hm
      exact absurd hm (Finset.notMem_empty ν)
    have := C.degree_le_five (C.freeSet f) ν
    change Couple.degree (C.freeSet f) ν ≤ 4
    omega
  · change ∑ ν, Couple.degree (C.freeSet f) ν = _
    rw [C.sum_degree]
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := C.freeSet f) (fun v ↦ v ∈ C.roots)
    have hin : (C.freeSet f).filter (fun v ↦ v ∈ C.roots) = C.roots ∩ C.freeSet f := by
      rw [Finset.filter_mem_eq_inter, Finset.inter_comm]
    rw [hin, h1, hspec.1] at hsplit
    omega

/-! ### Definition 3.6 (resonant nodes) -/

/-- **Definition 3.6**: a node `𝔫` of a couple is resonant if its children can be labelled
`𝔫₁, …, 𝔫₅` (not necessarily from left to right; `𝔫_{i+1} = C.child 𝔫 (π i)`) such that
`K_C(𝔫₁) + K_C(𝔫₂) = K_C(𝔫₃) + K_C(𝔫₄) = 0` (eq. (3.11)). The definition has no sign conditions;
the library's `Couple.IsResonant` also requires `ι_{𝔫₁} + ι_{𝔫₂} = ι_{𝔫₃} + ι_{𝔫₄} = 0`. The two
notions agree on couples of signed trees for `d ≥ 1` (`resonant_node_definition`). -/
def IsResonantNode (C : Couple) (d : ℕ) (ν : C.Node) : Prop :=
  ∃ π : Equiv.Perm (Fin 5),
    C.momentum d (C.child ν (π 0)) + C.momentum d (C.child ν (π 1)) = 0 ∧
      C.momentum d (C.child ν (π 2)) + C.momentum d (C.child ν (π 3)) = 0

/-- A resonant node is `j`-resonant if its `j`-th child in the left-to-right order (Lean index
`j : Fin 5`, the paper's `j+1`) has momentum map `K_C(𝔫)` (Definition 3.6). -/
def IsJResonantNode (C : Couple) (d : ℕ) (ν : C.Node) (j : Fin 5) : Prop :=
  IsResonantNode C d ν ∧ C.momentum d (C.child ν j) = C.momentum d (C.nodeVtx ν)

/-- **Definition 3.6 (resonant nodes)**: for a couple of signed trees
`C ∈ 𝒞_{n₁,n₂}^{η,η',ι,ι'}` and `d ≥ 1`,
* the paper's notion of a resonant node (no sign conditions) agrees with the library's
  `Couple.IsResonant` (with the sign conditions); the signs follow from the quintic sign rule
  through Remark 3.7;
* for every labelling with eq. (3.11), `K_C(𝔫₅) = K_C(𝔫)` (momentum conservation; this holds for
  every couple);
* the paper's `j`-resonant nodes are the library's `Couple.IsJResonant`. -/
theorem resonant_node_definition (hd : 0 < d) {C : Couple} {n₁ n₂ : ℕ} {η η' : Fin 2}
    {ι ι' : ℤˣ} (hC : C ∈ couples n₁ n₂ η η' ι ι') (ν : C.Node) :
    (IsResonantNode C d ν ↔ C.IsResonant d ν) ∧
    (∀ π : Equiv.Perm (Fin 5),
      C.momentum d (C.child ν (π 0)) + C.momentum d (C.child ν (π 1)) = 0 →
      C.momentum d (C.child ν (π 2)) + C.momentum d (C.child ν (π 3)) = 0 →
      C.momentum d (C.child ν (π 4)) = C.momentum d (C.nodeVtx ν)) ∧
    ∀ j : Fin 5, IsJResonantNode C d ν j ↔ C.IsJResonant d ν j := by
  have hiff : IsResonantNode C d ν ↔ C.IsResonant d ν := by
    constructor
    · rintro ⟨π, h1, h2⟩
      have hab : ∀ a b : Fin 5, a ≠ b → π a ≠ π b := fun a b h ↦ π.injective.ne h
      have hs1 := Couple.vtxSign_child_add_child_eq_zero hC ν (hab 0 1 (by decide))
        ((Couple.momentum_child_add_child_eq_zero_iff hd ν (hab 0 1 (by decide))).mp h1)
      have hs2 := Couple.vtxSign_child_add_child_eq_zero hC ν (hab 2 3 (by decide))
        ((Couple.momentum_child_add_child_eq_zero_iff hd ν (hab 2 3 (by decide))).mp h2)
      exact ⟨π, ⟨hs1, h1⟩, ⟨hs2, h2⟩⟩
    · rintro ⟨π, ⟨-, h1⟩, ⟨-, h2⟩⟩
      exact ⟨π, h1, h2⟩
  refine ⟨hiff, fun π h1 h2 ↦ Couple.momentum_fifth_eq h1 h2, fun j ↦ ?_⟩
  unfold IsJResonantNode Couple.IsJResonant
  rw [hiff]

/-- **`ℛ_n(ι, η, η')` with the resonant nodes of Definition 3.6**: the library's `resonantFinset`
(fully resonant couples in `⊔_{n₁+n₂=n} 𝒞_{n₁,n₂}^{η,η',ι,ι'}`, with `Couple.IsResonant`) is the
set `ℛ_n(ι, η, η')` of fully resonant couples of Section 5.1, for `d ≥ 1`. -/
theorem mem_resonantFinset_iff (hd : 0 < d) {n : ℕ} {ι ι' : ℤˣ} {η η' : Fin 2} {C : Couple} :
    C ∈ resonantFinset d n ι ι' η η' ↔
      (∃ n₁ ≤ n, C ∈ couples n₁ (n - n₁) η η' ι ι') ∧ ∀ ν : C.Node, IsResonantNode C d ν := by
  rw [mem_resonantFinset]
  constructor
  · rintro ⟨⟨n₁, hn₁, hC⟩, hres⟩
    exact ⟨⟨n₁, hn₁, hC⟩, fun ν ↦ ((resonant_node_definition hd hC ν).1).mpr (hres ν)⟩
  · rintro ⟨⟨n₁, hn₁, hC⟩, hres⟩
    exact ⟨⟨n₁, hn₁, hC⟩, fun ν ↦ ((resonant_node_definition hd hC ν).1).mp (hres ν)⟩

/-! ### Lemma 3.11 (properties of neutral nodes) -/

section Neutral

variable (C : Couple) (e : Fin (Fintype.card C.Node) ≃ C.Node)

/-- The selected pairs `(v, w)` at a node `𝔫` (Definition 3.10), as pairs of Lean child
indices: `v ∈ B_𝔫` runs over the free children and `w` is its retained partner
(`Couple.partner`, the kept sibling with coefficient `-1` on `K_C(v)`). -/
def selectedPairs (ν : C.Node) : Finset (Fin 5 × Fin 5) :=
  (univ.filter fun i : Fin 5 ↦ C.child ν i ∈ C.freeSet (C.edgeEnum e)).image
    fun i ↦ (i, C.partner e ν i)

variable {C e}

/-- `j_𝔫 = |C(𝔫) ∩ 𝒩_{<_f}(C)|` is the library's `Couple.nodeDeg`. -/
theorem card_children_inter_freeSet (ν : C.Node) :
    (C.children ν ∩ C.freeSet (C.edgeEnum e)).card = C.nodeDeg e ν := by
  classical
  rw [Couple.nodeDeg, Couple.children, ← Finset.filter_mem_eq_inter, Finset.filter_image,
    Finset.card_image_of_injective _ (C.child_injective ν)]

theorem card_selectedPairs (ν : C.Node) : (selectedPairs C e ν).card = C.nodeDeg e ν := by
  rw [selectedPairs, card_image_of_injective _ fun i j h ↦ (Prod.mk.inj h).1]
  rfl

/-- **Retained partners** (first claim of the lemma): for a free child `v = C.child 𝔫 i` with
retained partner `w = C.child 𝔫 (partner i)`, `w ≠ v`, `w ∉ 𝒩`, and `K_C(v) + K_C(w)` lies in the
span of the other basis vectors `K_C(g)`, `g ∈ 𝒩 ∖ {v}`, i.e. it is independent of `K_C(v)`. -/
theorem momentum_add_partner_mem_span (he : e ∈ C.compatibleOrders) {ν : C.Node} {i : Fin 5}
    (hi : C.child ν i ∈ C.freeSet (C.edgeEnum e)) :
    C.momentum d (C.child ν i) + C.momentum d (C.child ν (C.partner e ν i)) ∈
      Submodule.span ℝ (C.momentum d '' ((C.freeSet (C.edgeEnum e)).erase (C.child ν i))) := by
  classical
  set f := C.edgeEnum e
  set N := C.freeSet f
  set p := C.partner e ν i
  -- coefficients of the two children in the free coordinates
  set c : C.Vtx → ℤ := fun g ↦ C.coord f (C.child ν i) g + C.coord f (C.child ν p) g with hc
  have hzero : ∀ (x h : C.Vtx), h ∉ N → C.coord f x h = 0 := fun x h hh ↦ by
    by_contra hne
    exact hh (C.coord_ne_zero f hne).1
  have hk : C.kcoeff (C.child ν i) + C.kcoeff (C.child ν p) =
      ∑ g ∈ N.erase (C.child ν i), c g • C.kcoeff g := by
    have hrestr : ∀ x : C.Vtx, C.kcoeff x = ∑ g ∈ N, C.coord f x g • C.kcoeff g := fun x ↦ by
      rw [C.kcoeff_eq_sum_coord f x]
      exact (sum_subset (subset_univ _) fun g _ hg ↦ by rw [hzero x g hg, zero_smul]).symm
    rw [hrestr (C.child ν i), hrestr (C.child ν p), ← sum_add_distrib]
    simp_rw [← add_smul]
    rw [← Finset.add_sum_erase N _ hi]
    have hci : c (C.child ν i) = 0 := by
      have h1 : C.coord f (C.child ν i) (C.child ν i) = 1 := by
        rw [C.coord_of_mem f hi]
        simp
      have h2 : C.coord f (C.child ν p) (C.child ν i) = -1 := (Couple.partner_spec he hi).2.2
      simp only [hc, h1, h2]
      norm_num
    rw [show C.coord f (C.child ν i) (C.child ν i) + C.coord f (C.child ν p) (C.child ν i) = 0
      from hci, zero_smul, zero_add]
  rw [Couple.momentum_eq_realize, Couple.momentum_eq_realize, ← map_add, hk,
    Couple.realize_sum_zsmul]
  refine Submodule.sum_mem _ fun g hg ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  rw [← Couple.momentum_eq_realize]
  exact ⟨g, hg, rfl⟩

end Neutral

/-- **Lemma 3.11 (properties of neutral nodes)**, in the library's convention, for a couple `C`
and a compatible node order `<'` (enumeration `e`), with the basis
`𝒩 = Couple.freeSet (Couple.edgeEnum e)` (see the module docstring for the order of the two roots):
* for every node `𝔫` and `v = C.child 𝔫 i ∈ B_𝔫`, its retained partner
  `w = C.child 𝔫 (Couple.partner e 𝔫 i)` is a child of `𝔫` in `C(𝔫) ∖ B_𝔫`, and the momentum map
  `K_C(v) + K_C(w)` is independent of `K_C(v)` (it lies in the span of `K_C(g)`, `g ∈ 𝒩 ∖ {v}`);
* every neutral node `𝔫` satisfies `j_𝔫 ≤ 2` and has `j_𝔫` disjoint selected neutral pairs
  `(u, v)` (`selectedPairs`) with `ι_u + ι_v = 0` and `|K_C(u)(κ) + K_C(v)(κ)| < ε^{1/2}` for
  every `κ ∈ 𝒟^b_{k,R}(C)` (`Couple.pieceE`, Euclidean classification).

A classification is `b : 𝒩(C) → Bool` (`true` = neutral). **The meaning of "neutral":**
"neutral" means `b(𝔫) = neutral` for a classification whose set `𝒟^b_{k,R}(C)` is nonempty, i.e.
`𝔫` is neutral with respect to some `κ ∈ 𝒟^b_{k,R}(C)`; the proof uses `H_𝔫 = 0` at such a `κ`.
Without nonemptiness `j_𝔫 ≤ 2` can fail (a node with `H_𝔫 ≠ 0` labelled neutral). The retained
partner is characterized by its coefficient (`Couple.partner_spec`); the paper's description
through fundamental cycles (Definition 3.10) is not formalized. The statement holds for every
couple of labelled trees. -/
theorem properties_of_neutral_nodes (C : Couple) (e : Fin (Fintype.card C.Node) ≃ C.Node)
    (he : e ∈ C.compatibleOrders) :
    (∀ (ν : C.Node) (i : Fin 5), C.child ν i ∈ C.freeSet (C.edgeEnum e) →
      C.partner e ν i ≠ i ∧ C.child ν (C.partner e ν i) ∉ C.freeSet (C.edgeEnum e) ∧
      C.momentum d (C.child ν i) + C.momentum d (C.child ν (C.partner e ν i)) ∈
        Submodule.span ℝ (C.momentum d '' ((C.freeSet (C.edgeEnum e)).erase (C.child ν i)))) ∧
    ∀ (L ε R : ℝ) (k : Fin d → ℤ) (b : C.Node → Bool) (ν : C.Node), b ν = true →
      (C.pieceE e L ε R k b).Nonempty →
      (C.children ν ∩ C.freeSet (C.edgeEnum e)).card ≤ 2 ∧
      (selectedPairs C e ν).card = (C.children ν ∩ C.freeSet (C.edgeEnum e)).card ∧
      (∀ p ∈ selectedPairs C e ν, ∀ q ∈ selectedPairs C e ν, p ≠ q →
        p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
      ∀ p ∈ selectedPairs C e ν,
        (C.vtxSign (C.child ν p.1) : ℤ) + C.vtxSign (C.child ν p.2) = 0 ∧
        ∀ κ ∈ C.pieceE e L ε R k b,
          Real.sqrt (sqNorm (freq L (C.vtxWave κ.1 (C.child ν p.1) +
            C.vtxWave κ.1 (C.child ν p.2)))) < ε ^ (1 / 2 : ℝ) := by
  refine ⟨fun ν i hi ↦ ⟨(Couple.partner_spec he hi).1, (Couple.partner_spec he hi).2.1,
    momentum_add_partner_mem_span he hi⟩, fun L ε R k b ν hb hne ↦ ?_⟩
  obtain ⟨κ₀, hκ₀⟩ := hne
  have hneutral : ∀ κ ∈ C.pieceE e L ε R k b, C.IsNeutralAt e L ε (C.vtxWave κ.1) ν :=
    fun κ hκ ↦ ((Finset.mem_filter.mp hκ).2 ν).mpr hb
  have hdeg := Couple.isDeg_of_isNeutralAt he (hneutral κ₀ hκ₀)
  have hle2 : C.nodeDeg e ν ≤ 2 := by
    have := Couple.groupDeg_le_two_of_isDeg he (a := e.symm ν)
      (by rw [Equiv.apply_symm_apply]; exact hdeg)
    rwa [Couple.groupDeg_eq_nodeDeg, Equiv.apply_symm_apply] at this
  rw [card_children_inter_freeSet]
  refine ⟨hle2, card_selectedPairs ν, ?_, ?_⟩
  · intro p hp q hq hpq
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    obtain ⟨i', hi'', rfl⟩ := mem_image.mp hq
    have h1 := (mem_filter.mp hi).2
    have h2 := (mem_filter.mp hi'').2
    have hne : i ≠ i' := fun h' ↦ hpq (by rw [h'])
    refine ⟨hne, fun h' ↦ (Couple.partner_spec he h2).2.1 ?_,
      fun h' ↦ (Couple.partner_spec he h1).2.1 ?_, hdeg.1 i i' h1 h2 hne⟩
    · have h'' : i = C.partner e ν i' := h'
      rw [← h'']
      exact h1
    · have h'' : C.partner e ν i = i' := h'
      rw [h'']
      exact h2
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    have hi' := (mem_filter.mp hi).2
    refine ⟨by rw [hdeg.2 i hi']; ring, fun κ hκ ↦ ?_⟩
    rw [← Real.sqrt_eq_rpow]
    refine Real.sqrt_lt_sqrt (Couple.sqNorm_nonneg' _) ?_
    rcases (Couple.isNeutralAt_iff he _ ν).mp (hneutral κ hκ) with h0 | ⟨-, hS⟩
    · exact absurd hi' (Couple.notMem_freeSet_of_nodeDeg_eq_zero h0 i)
    · have hval : C.mismatch e (C.vtxWave κ.1) ν i =
          C.vtxWave κ.1 (C.child ν i) + C.vtxWave κ.1 (C.child ν (C.partner e ν i)) := by
        simp only [Couple.mismatch, Couple.coordWave_vtxWave]
      rw [← hval]
      exact lt_of_le_of_lt (Couple.sqNorm_mismatch_le_sum L (C.vtxWave κ.1)
        (⟨i, hi'⟩ : C.FreeChild e ν)) hS

end WaveTurbulence
