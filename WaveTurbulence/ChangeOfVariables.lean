/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.MomentumGraph
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Momentum maps of a couple and the basis of Proposition 3.5

The momentum maps `K_C(𝔳) ∈ L((ℝ^d)^{ℒ(C)_+}, ℝ^d)` of Definition 2.10 (`Couple.momentum`),
given by eq. (2.10):
* `K_C(𝔩)(κ) = κ(𝔩)` for `𝔩 ∈ ℒ(C)_+`;
* `K_C(𝔩) = -K_C(σ(𝔩))` for `𝔩 ∈ ℒ(C)_-`;
* `K_C(𝔫) = ∑_{𝔩 < 𝔫} K_C(𝔩)` for nodes.

`V(C) = span{K_C(𝔩) | 𝔩 ∈ ℒ(C)_+}` (`Couple.momentumSpace`). On integer decorations, `K_C`
agrees with the wave numbers `nodeWaveLeft`/`nodeWaveRight` (`momentum_inl_apply`,
`momentum_inr_apply`).

**The basis of Proposition 3.5** (`freeSet_spec`). Enumerate the vertices by a bijection `f`
(compatible with parentality or not). Then there is a set `𝒩_f(C)` of `2n(C)+1` vertices such
that:
* `(K_C(𝔳))_{𝔳 ∈ 𝒩_f(C)}` is a basis of `V(C)`;
* every `K_C(𝔳)` is a signed combination (coefficients in `{-1,0,1}`) of the `K_C(𝔳')` with
  `𝔳 ≤_f 𝔳' ∈ 𝒩_f(C)`.

The paper takes `𝒩_f(C)` from a spanning-tree construction in the literature. Here, on the
momentum graph (`MomentumGraph.lean`), the greedy spanning forest is taken in the order of `f`, and
`𝒩_f(C)` is the set of edges it rejects (`FlowGraph.signed_expansion`). The graph has `3n(C)+2`
vertices and `5n(C)+2` edges, so at most `2n(C)+1` edges are free. They span `V(C)`, which has
dimension `2n(C)+1`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree Finset

namespace Couple

variable (C : Couple) (d : ℕ)

/-- The momentum map `K_C(𝔩)` of a leaf, as a linear map `(ℝ^d)^{ℒ(C)_+} → ℝ^d`, eq. (2.10):
`κ ↦ κ(𝔩)` if `𝔩 ∈ ℒ(C)_+`, and `-K_C(σ(𝔩))` if `𝔩 ∈ ℒ(C)_-`. -/
def leafMomentum (l : CoupleLeaf C.T C.T') : (C.PosLeaf → Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
  if h : coupleLeafSign l = 1 then LinearMap.proj (⟨l, h⟩ : C.PosLeaf)
  else -LinearMap.proj
    (⟨C.σ l, C.sign_σ_of_neg ((C.sign_eq_one_or_neg_one l).resolve_left h)⟩ : C.PosLeaf)

/-- The momentum map `K_C(𝔳) = ∑_{𝔩 ∈ ℒ(C), 𝔩 ≤ 𝔳} K_C(𝔩)`, eq. (2.10).
For a node `𝔳` the leaves `𝔩 ≤ 𝔳` are those strictly below it. For a leaf `𝔳` the only one is
`𝔳` itself (`momentum_leafVtx`). -/
def momentum (v : C.Vtx) : (C.PosLeaf → Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
  ∑ l ∈ C.leavesBelow v, C.leafMomentum d l

/-- The space `V(C) = span{K_C(𝔩) | 𝔩 ∈ ℒ(C)_+}`. -/
def momentumSpace : Submodule ℝ ((C.PosLeaf → Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) :=
  Submodule.span ℝ (Set.range fun m : C.PosLeaf ↦ C.momentum d (C.leafVtx m.1))

theorem momentum_leafVtx (x : CoupleLeaf C.T C.T') :
    C.momentum d (C.leafVtx x) = C.leafMomentum d x := by
  simp [momentum, leavesBelow_leafVtx]

/-! ### Agreement with the integer wave numbers -/

theorem leafMomentum_apply_cast (κ : C.Decoration d) (l : CoupleLeaf C.T C.T') :
    C.leafMomentum d l (fun m j ↦ (κ m j : ℝ)) = fun j ↦ (C.leafWave κ l j : ℝ) := by
  unfold leafMomentum leafWave
  split_ifs with h
  · rfl
  · funext j
    simp

/-- `K_C(𝔳)(κ)` is the wave number `nodeWaveLeft κ 𝔳` for a vertex `𝔳` of the left tree. -/
theorem momentum_inl_apply (κ : C.Decoration d) (p : ↥C.T.vtxSet) :
    C.momentum d (Sum.inl p) (fun m j ↦ (κ m j : ℝ)) = fun j ↦ (C.nodeWaveLeft κ p.1 j : ℝ) := by
  funext j
  simp only [momentum, leavesBelow, LinearMap.coe_sum, Finset.sum_apply, sum_map,
    Function.Embedding.inl_apply, leafMomentum_apply_cast, nodeWaveLeft, Int.cast_sum]

/-- `K_C(𝔳)(κ)` is the wave number `nodeWaveRight κ 𝔳` for a vertex `𝔳` of the right tree. -/
theorem momentum_inr_apply (κ : C.Decoration d) (p : ↥C.T'.vtxSet) :
    C.momentum d (Sum.inr p) (fun m j ↦ (κ m j : ℝ)) = fun j ↦ (C.nodeWaveRight κ p.1 j : ℝ) := by
  funext j
  simp only [momentum, leavesBelow, LinearMap.coe_sum, Finset.sum_apply, sum_map,
    Function.Embedding.inr_apply, leafMomentum_apply_cast, nodeWaveRight, Int.cast_sum]

/-! ### Coefficient vectors -/

/-- The linear map with coefficient vector `c`: `κ ↦ ∑_𝔪 c(𝔪) κ(𝔪)`. -/
def realize : (C.PosLeaf → ℤ) →+ ((C.PosLeaf → Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) where
  toFun c := ∑ m, (c m : ℝ) • LinearMap.proj m
  map_zero' := by simp
  map_add' c c' := by simp [add_smul, sum_add_distrib]

theorem leafCoeff_eq (x : CoupleLeaf C.T C.T') (m : C.PosLeaf) :
    C.leafCoeff x m = if C.pairOf x = m then (coupleLeafSign x : ℤ) else 0 := by
  rw [leafCoeff]
  by_cases h : coupleLeafSign x = 1
  · have hσ : C.σ x ≠ m.1 := fun hx ↦ by
      have := C.sign_σ_of_pos h
      rw [hx, m.2] at this
      exact absurd this (by decide)
    have hp : C.pairOf x = m ↔ x = m.1 := by
      simp only [pairOf, h, ↓reduceDIte, Subtype.ext_iff]
    by_cases hx : x = m.1
    · obtain ⟨m, hm⟩ := m
      simp only at hx hσ
      subst hx
      simp [hσ, pairOf, h]
    · simp [hσ, hx, mt hp.mp hx]
  · have hneg := (C.sign_eq_one_or_neg_one x).resolve_left h
    have hx : x ≠ m.1 := fun hx ↦ h (hx ▸ m.2)
    have hp : C.pairOf x = m ↔ C.σ x = m.1 := by
      simp only [pairOf, h, ↓reduceDIte, Subtype.ext_iff]
    by_cases hσ : C.σ x = m.1
    · simp [hσ, hx, hp.mpr hσ, hneg]
    · simp [hσ, hx, mt hp.mp hσ]

theorem leafMomentum_eq_realize (x : CoupleLeaf C.T C.T') :
    C.leafMomentum d x = C.realize d (C.leafCoeff x) := by
  have hr : C.realize d (C.leafCoeff x) =
      ((coupleLeafSign x : ℤ) : ℝ) • LinearMap.proj (C.pairOf x) := by
    change ∑ m, (C.leafCoeff x m : ℝ) • LinearMap.proj m = _
    simp only [leafCoeff_eq, apply_ite (fun z : ℤ ↦ (z : ℝ)), Int.cast_zero, ite_smul,
      zero_smul, sum_ite_eq, mem_univ, ↓reduceIte]
  rw [hr, leafMomentum]
  by_cases h : coupleLeafSign x = 1
  · simp [h, pairOf]
  · have hneg := (C.sign_eq_one_or_neg_one x).resolve_left h
    simp [hneg, pairOf]

theorem momentum_eq_realize (v : C.Vtx) : C.momentum d v = C.realize d (C.kcoeff v) := by
  have hk : C.kcoeff v = ∑ x ∈ C.leavesBelow v, C.leafCoeff x := by
    funext m
    simp [kcoeff]
  rw [momentum, hk, map_sum]
  exact sum_congr rfl fun x _ ↦ C.leafMomentum_eq_realize d x

theorem realize_sum_zsmul {ι : Type*} (s : Finset ι) (a : ι → ℤ) (c : ι → C.PosLeaf → ℤ) :
    C.realize d (∑ g ∈ s, a g • c g) = ∑ g ∈ s, (a g : ℝ) • C.realize d (c g) := by
  rw [map_sum]
  exact sum_congr rfl fun g _ ↦ by rw [map_zsmul, Int.cast_smul_eq_zsmul]

/-! ### The space `V(C)` -/

theorem momentum_pos (m : C.PosLeaf) : C.momentum d (C.leafVtx m.1) = LinearMap.proj m := by
  simp only [momentum_leafVtx, leafMomentum, m.2, ↓reduceDIte]

theorem momentumSpace_eq :
    C.momentumSpace d = Submodule.span ℝ (Set.range fun m : C.PosLeaf ↦
      (LinearMap.proj m : (C.PosLeaf → Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))) := by
  simp only [momentumSpace, momentum_pos]

/-- Every `K_C(𝔳)` lies in `V(C)`. -/
theorem momentum_mem_momentumSpace (v : C.Vtx) : C.momentum d v ∈ C.momentumSpace d := by
  rw [momentum_eq_realize, momentumSpace_eq]
  exact Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)

/-- For `d ≥ 1` the maps `κ ↦ κ(𝔪)`, `𝔪 ∈ ℒ(C)_+`, are linearly independent. -/
theorem linearIndependent_proj (hd : 0 < d) :
    LinearIndependent ℝ fun m : C.PosLeaf ↦
      (LinearMap.proj m : (C.PosLeaf → Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg m
  have := congrArg (fun F ↦ F (Pi.single m fun _ ↦ (1 : ℝ)) ⟨0, hd⟩) hg
  simpa [Pi.single_apply, ite_apply] using this

/-- `dim V(C) = |ℒ(C)_+| = 2n(C) + 1` for `d ≥ 1`. -/
theorem finrank_momentumSpace (hd : 0 < d) :
    Module.finrank ℝ (C.momentumSpace d) = 2 * Fintype.card C.Node + 1 := by
  rw [momentumSpace_eq, finrank_span_eq_card (C.linearIndependent_proj d hd), card_posLeaf]

/-! ### The change of variables -/

open Classical in
/-- The free vertices `𝒩_f(C)`: the edges `e(𝔳)` rejected by the greedy spanning forest in the
order of `f`. -/
noncomputable def freeSet {m : ℕ} (f : Fin m ≃ C.Vtx) : Finset C.Vtx :=
  (univ.filter fun g ↦ ¬FlowGraph.IsTree (C.esrc ∘ f) (C.etgt ∘ f) g).map f.toEmbedding

theorem mem_freeSet {m : ℕ} {f : Fin m ≃ C.Vtx} {v : C.Vtx} :
    v ∈ C.freeSet f ↔ ¬FlowGraph.IsTree (C.esrc ∘ f) (C.etgt ∘ f) (f.symm v) := by
  classical
  simp [freeSet, mem_map_equiv]

/-- The free vertices have the properties listed in the three bullets of Proposition 3.5: there are
`2n(C)+1` of them, their momentum maps form a basis of `V(C)`, and every `K_C(𝔳)` is a signed
combination of the `K_C(𝔳')` with `𝔳 ≤_f 𝔳'` free. -/
theorem freeSet_spec (hd : 0 < d) {m : ℕ} (f : Fin m ≃ C.Vtx) :
      (C.freeSet f).card = 2 * Fintype.card C.Node + 1 ∧
      LinearIndependent ℝ (fun v : C.freeSet f ↦ C.momentum d v.1) ∧
      Submodule.span ℝ (C.momentum d '' C.freeSet f) = C.momentumSpace d ∧
      ∀ v : C.Vtx, ∃ s : C.Vtx → ℝ, (∀ v', s v' = -1 ∨ s v' = 0 ∨ s v' = 1) ∧
        C.momentum d v =
          ∑ v' ∈ C.freeSet f with f.symm v ≤ f.symm v', s v' • C.momentum d v' := by
  classical
  set src := C.esrc ∘ f
  set tgt := C.etgt ∘ f
  have hk := C.isKirchhoff f
  set F : Finset (Fin m) := univ.filter fun g ↦ ¬FlowGraph.IsTree src tgt g with hF
  set N : Finset C.Vtx := C.freeSet f with hN
  have hmemN : ∀ v', v' ∈ N ↔ ¬FlowGraph.IsTree src tgt (f.symm v') := fun v' ↦ C.mem_freeSet
  -- the signed combinations
  have hsigned : ∀ v : C.Vtx, ∃ s : C.Vtx → ℝ, (∀ v', s v' = -1 ∨ s v' = 0 ∨ s v' = 1) ∧
      C.momentum d v =
        ∑ v' ∈ N.filter (fun v' ↦ f.symm v ≤ f.symm v'), s v' • C.momentum d v' := by
    intro v
    obtain ⟨s, hs1, hs2, hsum⟩ := FlowGraph.signed_expansion hk (f.symm v)
    refine ⟨fun v' ↦ (s (f.symm v') : ℝ), fun v' ↦ ?_, ?_⟩
    · rcases hs1 (f.symm v') with h | h | h <;> simp [h]
    · have hsum' : C.kcoeff v = ∑ g, s g • C.kcoeff (f g) := by
        simpa using hsum
      rw [momentum_eq_realize, hsum', realize_sum_zsmul]
      simp_rw [← momentum_eq_realize]
      rw [← Equiv.sum_comp f.symm (fun g ↦ (s g : ℝ) • C.momentum d (f g))]
      simp only [Equiv.apply_symm_apply]
      symm
      refine sum_subset (subset_univ _) fun v' _ hv' ↦ ?_
      by_cases h0 : s (f.symm v') = 0
      · simp [h0]
      · exfalso
        obtain ⟨hfree, hle⟩ := hs2 _ h0
        exact hv' (mem_filter.mpr ⟨(hmemN v').mpr hfree, hle⟩)
  -- the span
  have hspan : Submodule.span ℝ (C.momentum d '' N) = C.momentumSpace d := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨v, _, rfl⟩
      exact C.momentum_mem_momentumSpace d v
    · rw [momentumSpace, Submodule.span_le]
      rintro _ ⟨m', rfl⟩
      obtain ⟨s, -, hs⟩ := hsigned (C.leafVtx m'.1)
      change C.momentum d (C.leafVtx m'.1) ∈ _
      rw [hs]
      exact Submodule.sum_mem _ fun v' hv' ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨v', (mem_filter.mp hv').1, rfl⟩)
  -- the count
  have hcardN : N.card ≤ 2 * Fintype.card C.Node + 1 := by
    have htree := FlowGraph.card_le_card_treeEdges_add_one (src := src) (tgt := tgt)
      (C.conn_univ f)
    have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
      (FlowGraph.IsTree src tgt)
    have hm : m = 5 * Fintype.card C.Node + 2 := by
      rw [← C.card_vtx, ← Fintype.card_fin m]
      exact Fintype.card_congr f
    rw [card_univ, Fintype.card_fin] at hsplit
    rw [card_mvert] at htree
    have hNF : N.card = F.card := card_map _
    have hF' : F.card = (univ.filter fun g ↦ ¬FlowGraph.IsTree src tgt g).card := rfl
    have htree' : 3 * Fintype.card C.Node + 2 ≤
        (univ.filter (FlowGraph.IsTree src tgt)).card + 1 := by
      convert htree using 3
    omega
  have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range fun v : N ↦ C.momentum d v.1)) =
      2 * Fintype.card C.Node + 1 := by
    have hr : (Set.range fun v : N ↦ C.momentum d v.1) = C.momentum d '' N := by
      ext y
      simp
    rw [hr, hspan, C.finrank_momentumSpace d hd]
  have hli : LinearIndependent ℝ (fun v : N ↦ C.momentum d v.1) := by
    rw [linearIndependent_iff_card_le_finrank_span, Set.finrank, hfin, Fintype.card_coe]
    exact hcardN
  refine ⟨?_, hli, hspan, hsigned⟩
  have := linearIndependent_iff_card_eq_finrank_span.mp hli
  rw [Set.finrank, hfin, Fintype.card_coe] at this
  exact this

end Couple

end WaveTurbulence
