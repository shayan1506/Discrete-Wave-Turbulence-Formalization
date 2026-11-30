/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.CutRankFamily
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The masked node layer: segmented phases and masked node factors

The node layer of the library's proof of Proposition 3.24 (flower-kernel estimate). For each tree
`T_i` of a flower couple, the proof fixes a node-time order `ρ_i` and splits the integrated nodes
of `T_i` into the blocks `𝒩^{<_ρ}(T_i)` and `𝒩^{>_ρ}(T_i)` of the nodes before and after the
pinned node `P(𝔣_i)`; it applies the resolvent identity (Lemma 3.3) on each block, with its own
damping. (The paper's proof uses two blocks, the times before and after `t_𝔣`.) The segmented
phase of a node is the sum of the phases of the later nodes of its block; like the tail phase
`ω_𝔫(<')`, it depends only on the later free coordinates.

Fix a couple `C`, an enumeration `e` of its nodes (in the flower setting: the concatenation of the
two node-time orders `ρ₀, ρ₁`) and a **block mask** `blk : 𝒩(C) → Option (Fin 4)`:
* `blk 𝔫 = none` for a pinned node (`P(𝔣₀)`, `P(𝔣₁)`, and for the derivative kernel also the roots
  `r_{T₀}`, `r_{T₁}`);
* `blk 𝔫 = some a` when `𝔫` lies in the damping block `a` (one of the at most four blocks
  `𝒩^{<_ρ}(T_i)`, `𝒩^{>_ρ}(T_i)`, minus the root in the derivative case).

Objects:
* `Couple.maskPhase L blk κ e 𝔫 = ∑_{μ : e⁻¹𝔫 ≤ e⁻¹μ, blk μ = blk 𝔫} ι_μ Ω_μ(κ)`: for a non-pinned
  node this is the segmented phase `ω_𝔫^ρ` (both `𝔫, μ` lie in the same block, hence in the same
  tree, where `≤_ρ` and the concatenated order agree), resp. its analogue `ω_𝔫^{pin}` in the
  derivative case.
* `Couple.maskTail f L blk X e 𝔫`: the same sum as a function of the free coordinates `X`
  (`maskTail_vtxWave`), analogous to `coordTail` (the tail phase `ω_𝔫(<')`).
* `Couple.maskRest`: the complementary part `coordTail - maskTail` (later nodes of other blocks).
* `Couple.maskFactor e blk L ε ν ξ Q X 𝔫`: the masked node factor
  `|Q_𝔫| / |ν_a - i(ξ_a + ε⁻¹ ω_𝔫^ρ)|` with the damping `(ν_a, ξ_a)` of its block `a = blk 𝔫` (the
  analogue of the factor `A_𝔫` of eq. (3.13)), and `1` at pinned nodes (their coefficients are
  bounded pointwise and pulled out before any summation, as in the proof of Proposition 3.24).

Main facts (the node arguments of Lemmas 3.12 and 3.13 carry over):
* `maskTail_congr`: the masked tail of `𝔫` depends only on the free coordinates of index
  `≥ 5 e⁻¹(𝔫)` (analogue of `coordTail_congr`).
* `maskFactor_eq_nodeFactor`: at a non-pinned node, the masked factor is the factor `nodeFactor`
  of eq. (3.13) with damping `ν_a` and the shifted frequency `ξ_a - ε⁻¹ maskRest`;
  `maskRest_add_grpVec`: the shift does not depend on the group variable of the node. So along the
  group of `𝔫` only the local phase changes: the quadratic matrix and the affine slope of the
  segmented phase are those of the signed local phase `ι_𝔫 Ω_𝔫`, as in eq. (3.15), and the node
  bounds of Lemma 3.12 transfer.

Translated boxes: `maskShiftSet e y M a = y + G_a`, `sum_maskShiftSet`,
`mask_assemble_update_add` (the group variable `y + z` is the base `assemble(x[a ↦ 0]) + grpVec y`
plus `grpVec z`), and the base shift `decCoords_mem_maskShiftSet`: if every positive-leaf momentum
except `κ(p₀)` is bounded by `M₀`, the group variable of `e(a)` lies in
`maskShift(p₀, κ(p₀)) + G_a` with `M = (2n+1) M₀`, whatever `κ(p₀)` is.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree Finset Torus

namespace Couple

variable (C : Couple) {d : ℕ}

/-! ### Segmented phases -/

/-- The **segmented phase** `∑_{μ : e⁻¹𝔫 ≤ e⁻¹μ, blk μ = blk 𝔫} ι_μ Ω_μ(κ)` (for a non-pinned
node `𝔫`). -/
def maskPhase (L : ℝ) (blk : C.Node → Option (Fin 4)) (κ : C.Decoration d)
    (e : Fin (Fintype.card C.Node) ≃ C.Node) (v : C.Node) : ℝ :=
  ∑ v', if e.symm v ≤ e.symm v' ∧ blk v' = blk v then
    ((C.nodeSign v' : ℤ) : ℝ) * C.nodeResonance L κ v' else 0

section Coord

variable {m : ℕ} (f : Fin m ≃ C.Vtx) (L : ℝ) (blk : C.Node → Option (Fin 4))

/-- The **masked tail** `ω_𝔫^ρ` as a function of the free coordinates `X`. -/
def maskTail (X : C.Vtx → Fin d → ℤ) (e : Fin (Fintype.card C.Node) ≃ C.Node) (v : C.Node) : ℝ :=
  ∑ v', if e.symm v ≤ e.symm v' ∧ blk v' = blk v then
    ((C.nodeSign v' : ℤ) : ℝ) * C.coordRes f L X v' else 0

/-- The part of the tail phase `ω_𝔫(<')` that the mask removes: later nodes of other blocks. -/
def maskRest (X : C.Vtx → Fin d → ℤ) (e : Fin (Fintype.card C.Node) ≃ C.Node) (v : C.Node) : ℝ :=
  ∑ v', if e.symm v ≤ e.symm v' ∧ ¬blk v' = blk v then
    ((C.nodeSign v' : ℤ) : ℝ) * C.coordRes f L X v' else 0

theorem maskTail_vtxWave (κ : C.Decoration d) (e : Fin (Fintype.card C.Node) ≃ C.Node)
    (v : C.Node) : C.maskTail f L blk (C.vtxWave κ) e v = C.maskPhase L blk κ e v := by
  simp only [maskTail, coordRes_vtxWave, maskPhase]

/-- `ω_𝔫(<') = ω_𝔫^ρ + (removed part)`. -/
theorem coordTail_eq_maskTail_add_maskRest (X : C.Vtx → Fin d → ℤ)
    (e : Fin (Fintype.card C.Node) ≃ C.Node) (v : C.Node) :
    C.coordTail f L X e v = C.maskTail f L blk X e v + C.maskRest f L blk X e v := by
  simp only [coordTail, maskTail, maskRest, ← sum_add_distrib]
  refine sum_congr rfl fun v' _ ↦ ?_
  by_cases h1 : e.symm v ≤ e.symm v' <;> by_cases h2 : blk v' = blk v <;> simp [h1, h2]

end Coord

/-! ### Dependence on later coordinates -/

section Later

variable {C} {e : Fin (Fintype.card C.Node) ≃ C.Node} (blk : C.Node → Option (Fin 4))

/-- **Analogue of `coordTail_congr`**: the masked tail of `𝔫` depends only on the free coordinates
of index at least `5 e⁻¹(𝔫)`. -/
theorem maskTail_congr (L : ℝ) {v : C.Node} {X Y : C.Vtx → Fin d → ℤ}
    (h : C.AgreeFrom e (e.symm v) X Y) :
    C.maskTail (C.edgeEnum e) L blk X e v = C.maskTail (C.edgeEnum e) L blk Y e v := by
  refine sum_congr rfl fun v' _ ↦ ?_
  split_ifs with hle
  · rw [coordRes_congr L (AgreeFrom.mono C h (Fin.le_def.mp hle.1))]
  · rfl

end Later

/-! ### The masked tail along the group of a node -/

section Lines

variable {C} (e : Fin (Fintype.card C.Node) ≃ C.Node) (L : ℝ) (blk : C.Node → Option (Fin 4))

/-- The removed part does not depend on the group variable of `𝔫`. -/
theorem maskRest_add_grpVec (w : C.Node) (X : C.Vtx → Fin d → ℤ) (z : Fin 5 → Fin d → ℤ) :
    C.maskRest (C.edgeEnum e) L blk (X + C.grpVec w z) e w =
      C.maskRest (C.edgeEnum e) L blk X e w := by
  refine sum_congr rfl fun v' _ ↦ ?_
  split_ifs with hle
  · have hne : v' ≠ w := fun h ↦ hle.2 (h ▸ rfl)
    have hlt : e.symm w < e.symm v' :=
      lt_of_le_of_ne hle.1 fun h ↦ hne (e.symm.injective h).symm
    rw [coordRes_add_grpVec_later e L hlt]
  · rfl

end Lines

/-! ### Masked node factors -/

section Factor

variable {C}

/-- The **masked node factor**: `|Q_𝔫| / |ν_a - i(ξ_a + ε⁻¹ ω_𝔫^ρ)|` at a node of block `a`, and `1`
at a pinned node. -/
def maskFactor (e : Fin (Fintype.card C.Node) ≃ C.Node) (blk : C.Node → Option (Fin 4))
    (L ε : ℝ) (ν ξ : Fin 4 → ℝ) (Q : Fin 2 → Multiplier d) (X : C.Vtx → Fin d → ℤ)
    (w : C.Node) : ℝ :=
  match blk w with
  | none => 1
  | some b => ‖C.coordWeight (C.edgeEnum e) L Q X w‖ /
      ‖((ν b : ℝ) : ℂ) - Complex.I *
        ((ξ b + ε⁻¹ * C.maskTail (C.edgeEnum e) L blk X e w : ℝ) : ℂ)‖

variable {e : Fin (Fintype.card C.Node) ≃ C.Node} {blk : C.Node → Option (Fin 4)}
  {L ε : ℝ} {ν ξ : Fin 4 → ℝ} {Q : Fin 2 → Multiplier d}

theorem maskFactor_of_none {w : C.Node} (hw : blk w = none) (X : C.Vtx → Fin d → ℤ) :
    C.maskFactor e blk L ε ν ξ Q X w = 1 := by
  simp only [maskFactor, hw]

theorem maskFactor_of_some {w : C.Node} {b : Fin 4} (hw : blk w = some b)
    (X : C.Vtx → Fin d → ℤ) :
    C.maskFactor e blk L ε ν ξ Q X w = ‖C.coordWeight (C.edgeEnum e) L Q X w‖ /
      ‖((ν b : ℝ) : ℂ) - Complex.I *
        ((ξ b + ε⁻¹ * C.maskTail (C.edgeEnum e) L blk X e w : ℝ) : ℂ)‖ := by
  simp only [maskFactor, hw]

theorem maskFactor_nonneg (X : C.Vtx → Fin d → ℤ) (w : C.Node) :
    0 ≤ C.maskFactor e blk L ε ν ξ Q X w := by
  unfold maskFactor
  split
  · exact zero_le_one
  · exact div_nonneg (norm_nonneg _) (norm_nonneg _)

theorem maskFactor_le {w : C.Node} {b : Fin 4} (hw : blk w = some b) (hν : 0 < ν b)
    (X : C.Vtx → Fin d → ℤ) :
    C.maskFactor e blk L ε ν ξ Q X w ≤ ‖C.coordWeight (C.edgeEnum e) L Q X w‖ / ν b := by
  rw [maskFactor_of_some hw]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hν (le_norm_resolvent (ν b) _)

theorem maskFactor_le_of_bound {w : C.Node} {b : Fin 4} (hw : blk w = some b) (hν : 0 < ν b)
    {BQ : ℝ} (hBQ : ∀ η, ‖Q η‖ ≤ BQ) (X : C.Vtx → Fin d → ℤ) :
    C.maskFactor e blk L ε ν ξ Q X w ≤ BQ / ν b :=
  (maskFactor_le hw hν X).trans
    (div_le_div_of_nonneg_right (norm_coordWeight_le L hBQ X w) hν.le)

/-- **Reduction to the factor of eq. (3.13)**: at a node of block `a`, the masked factor is
`nodeFactor` with damping `ν_a` and the frequency `ξ_a - ε⁻¹ maskRest` (`maskRest` is independent of
the group variable of the node, `maskRest_add_grpVec`). -/
theorem maskFactor_eq_nodeFactor {w : C.Node} {b : Fin 4} (hw : blk w = some b)
    (X : C.Vtx → Fin d → ℤ) :
    C.maskFactor e blk L ε ν ξ Q X w = C.nodeFactor e L ε (ν b)
      (ξ b - ε⁻¹ * C.maskRest (C.edgeEnum e) L blk X e w) Q X w := by
  rw [maskFactor_of_some hw, nodeFactor, C.coordTail_eq_maskTail_add_maskRest _ L blk]
  congr 5
  ring

/-- The masked factor at the true coordinates of a decoration. -/
theorem maskFactor_vtxWave {w : C.Node} {b : Fin 4} (hw : blk w = some b) (κ : C.Decoration d) :
    C.maskFactor e blk L ε ν ξ Q (C.vtxWave κ) w = ‖C.nodeWeight L Q κ w‖ /
      ‖((ν b : ℝ) : ℂ) - Complex.I * ((ξ b + ε⁻¹ * C.maskPhase L blk κ e w : ℝ) : ℂ)‖ := by
  rw [maskFactor_of_some hw, coordWeight_vtxWave, maskTail_vtxWave]

/-- **Analogue of `nodeFactor_congr`**: the masked factor of `𝔫` depends only on the free
coordinates of index at least `5 e⁻¹(𝔫)`. -/
theorem maskFactor_congr {w : C.Node} {X Y : C.Vtx → Fin d → ℤ}
    (h : C.AgreeFrom e (e.symm w) X Y) :
    C.maskFactor e blk L ε ν ξ Q X w = C.maskFactor e blk L ε ν ξ Q Y w := by
  unfold maskFactor
  split
  · rfl
  · rw [coordWeight_congr L Q h, maskTail_congr blk L h]

/-- The masked factor depends on `X` only through the wave numbers `coordWave X`. -/
theorem maskFactor_congr_wave {X Y : C.Vtx → Fin d → ℤ}
    (h : ∀ v, C.coordWave (C.edgeEnum e) X v = C.coordWave (C.edgeEnum e) Y v) (w : C.Node) :
    C.maskFactor e blk L ε ν ξ Q X w = C.maskFactor e blk L ε ν ξ Q Y w := by
  simp only [maskFactor, coordWeight, maskTail, coordRes, h]

end Factor

/-! ### Group variables with a translated base -/

/-- Assembling the group variable `y + z` at position `a`: the base `X₀ = assemble(x[a ↦ 0]) +
grpVec(y)` plus the group vector of `z`. -/
theorem mask_assemble_update_add {e : Fin (Fintype.card C.Node) ≃ C.Node}
    (x : Fin (Fintype.card C.Node) → Fin 5 → Fin d → ℤ) (a : Fin (Fintype.card C.Node))
    (y z : Fin 5 → Fin d → ℤ) (k : Fin d → ℤ) :
    C.assemble e (Function.update x a (y + z)) k =
      (C.assemble e (Function.update x a 0) k + C.grpVec (e a) y) + C.grpVec (e a) z := by
  rw [assemble_update, grpVec_add, add_assoc]

/-- The **translated group set** `y + G_a` of the node in position `a` (the range of the group
variable when the free coordinates are signed sums of the prescribed flower momentum and bounded
Gaussian momenta). -/
def maskShiftSet (e : Fin (Fintype.card C.Node) ≃ C.Node) (y : Fin 5 → Fin d → ℤ) (M : ℤ)
    (a : Fin (Fintype.card C.Node)) : Finset (Fin 5 → Fin d → ℤ) :=
  (C.groupSet e M a).map (addLeftEmbedding y)

theorem mem_maskShiftSet {e : Fin (Fintype.card C.Node) ≃ C.Node} {y z : Fin 5 → Fin d → ℤ}
    {M : ℤ} {a : Fin (Fintype.card C.Node)} :
    z ∈ C.maskShiftSet e y M a ↔ z - y ∈ C.groupSet e M a := by
  simp only [maskShiftSet, mem_map, addLeftEmbedding_apply]
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa using hw
  · intro h
    exact ⟨z - y, h, by abel⟩

theorem sum_maskShiftSet {e : Fin (Fintype.card C.Node) ≃ C.Node} (y : Fin 5 → Fin d → ℤ)
    (M : ℤ) (a : Fin (Fintype.card C.Node)) (F : (Fin 5 → Fin d → ℤ) → ℝ) :
    ∑ z ∈ C.maskShiftSet e y M a, F z = ∑ z ∈ C.groupSet e M a, F (y + z) := by
  simp only [maskShiftSet, sum_map, addLeftEmbedding_apply]

/-! ### The base shift of a decoration with one unbounded leaf -/

/-- The translation of the group of `e(a)` caused by one distinguished positive leaf `p₀` of
momentum `k₀` (in the flower setting `p₀ ∈ {𝔣₀, 𝔣₁}`, `k₀ = ±k_𝔣`): `c(𝔫ᵢ, p₀) k₀` at the free
children, `0` at the kept ones. -/
def maskShift (e : Fin (Fintype.card C.Node) ≃ C.Node) (p₀ : C.PosLeaf) (k₀ : Fin d → ℤ)
    (a : Fin (Fintype.card C.Node)) : Fin 5 → Fin d → ℤ :=
  fun i ↦ if C.child (e a) i ∈ C.freeSet (C.edgeEnum e) then C.kcoeff (C.child (e a) i) p₀ • k₀
    else 0

/-- Removing the distinguished leaf, a wave number is a signed sum of the `2n` other positive-leaf
momenta: `|K_C(𝔳)(κ)_j - c(𝔳, p₀) κ(p₀)_j| ≤ 2n M₀`. -/
theorem mask_abs_vtxWave_sub_le {κ : C.Decoration d} {p₀ : C.PosLeaf} {M₀ : ℤ}
    (hκ : ∀ p, p ≠ p₀ → ∀ j, |κ p j| ≤ M₀) (v : C.Vtx) (j : Fin d) :
    |C.vtxWave κ v j - C.kcoeff v p₀ * κ p₀ j| ≤ 2 * Fintype.card C.Node * M₀ := by
  classical
  have hsplit : C.vtxWave κ v j =
      C.kcoeff v p₀ * κ p₀ j + ∑ p ∈ univ.erase p₀, C.kcoeff v p * κ p j := by
    simp only [vtxWave, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← add_sum_erase _ _ (mem_univ p₀)]
  rw [hsplit, add_sub_cancel_left]
  calc |∑ p ∈ univ.erase p₀, C.kcoeff v p * κ p j|
      ≤ ∑ p ∈ univ.erase p₀, |C.kcoeff v p * κ p j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ univ.erase p₀, M₀ := sum_le_sum fun p hp ↦ by
        rw [abs_mul]
        calc |C.kcoeff v p| * |κ p j| ≤ 1 * M₀ :=
              mul_le_mul (C.abs_kcoeff_le v p) (hκ p (ne_of_mem_erase hp) j) (abs_nonneg _)
                zero_le_one
          _ = M₀ := one_mul M₀
    _ = 2 * Fintype.card C.Node * M₀ := by
        rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, card_posLeaf, nsmul_eq_mul]
        push_cast
        ring

/-- **Base shift**: if all positive-leaf momenta except `κ(p₀)` are bounded by `M₀`, the group
variable of `e(a)` lies in the translated box `maskShift(p₀, κ(p₀)) + G_a` with
`M = (2n+1) M₀`. -/
theorem decCoords_mem_maskShiftSet {e : Fin (Fintype.card C.Node) ≃ C.Node}
    {κ : C.Decoration d} {p₀ : C.PosLeaf} {M₀ : ℤ} (hκ : ∀ p, p ≠ p₀ → ∀ j, |κ p j| ≤ M₀)
    (hM₀ : 0 ≤ M₀) (a : Fin (Fintype.card C.Node)) :
    C.decCoords e κ a ∈
      C.maskShiftSet e (C.maskShift e p₀ (κ p₀) a) ((2 * Fintype.card C.Node + 1) * M₀) a := by
  rw [mem_maskShiftSet, groupSet, Fintype.mem_piFinset]
  intro i
  simp only [decCoords, maskShift, Pi.sub_apply]
  split_ifs with h
  · rw [box, Fintype.mem_piFinset]
    intro j
    refine mem_Icc.mpr (abs_le.mp ?_)
    have := C.mask_abs_vtxWave_sub_le hκ (C.child (e a) i) j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    refine this.trans ?_
    have : (0 : ℤ) ≤ (Fintype.card C.Node : ℤ) := Int.natCast_nonneg _
    nlinarith
  · simp

end Couple

end WaveTurbulence
