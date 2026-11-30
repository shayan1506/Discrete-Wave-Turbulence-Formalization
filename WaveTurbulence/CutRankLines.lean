/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.CutRankGroups

/-!
# The conditional phase of a node group along lattice lines

This file studies the conditional phase (3.15) of Section 3.2 of the paper along lattice lines in
the group of a node, the form in which the proofs of Lemmas 3.11 and 3.12 use it.

Fix a compatible order with enumeration `e`, and a node `𝔫`.
* `Couple.partner e 𝔫 i` is the partner of a free child `i` (the retained partner of
  Definition 3.10, characterized by its coefficient): the kept sibling with coefficient `-1` on
  `K_C(𝔫ᵢ)` (`coord_child_child`).
* `Couple.grpVec 𝔫 z` places a group variable `z` on the children of `𝔫`.
  - Adding it changes `K_C` at the children of `𝔫` by `∑_i c(·, 𝔫ᵢ) z_i`
    (`coordWave_grpVec`).
  - It leaves `K_C(𝔫)` unchanged (`coordWave_grpVec_nodeVtx`).
  - It leaves every later node unchanged (`coordWave_grpVec_child_later`).
* Along a lattice line `X + m Δ` in the group of `𝔫`, the tail phase is a quadratic polynomial
  `ω_𝔫(X) + h (m/L)² + b (m/L)` (`coordTail_line`), with `h = -∑_k ι_k |δ_k|²` and
  `δ_k = ∑_i c(𝔫_k, 𝔫ᵢ) Δ_i`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree Finset Torus

namespace Couple

variable (C : Couple) {d : ℕ} (e : Fin (Fintype.card C.Node) ≃ C.Node)

open Classical in
/-- The partner of a free child `i` of `𝔫`: a kept sibling with coefficient `-1` on `K_C(𝔫ᵢ)`. -/
def partner (w : C.Node) (i : Fin 5) : Fin 5 :=
  if h : ∃ i', i' ≠ i ∧ C.child w i' ∉ C.freeSet (C.edgeEnum e) ∧
      C.coord (C.edgeEnum e) (C.child w i') (C.child w i) = -1 then h.choose else i

variable {C e}

theorem partner_spec (he : e ∈ C.compatibleOrders) {w : C.Node} {i : Fin 5}
    (hi : C.child w i ∈ C.freeSet (C.edgeEnum e)) :
    C.partner e w i ≠ i ∧ C.child w (C.partner e w i) ∉ C.freeSet (C.edgeEnum e) ∧
      C.coord (C.edgeEnum e) (C.child w (C.partner e w i)) (C.child w i) = -1 := by
  obtain ⟨i', h1, h2, h3, -⟩ := C.exists_partner he hi
  have h : ∃ i', i' ≠ i ∧ C.child w i' ∉ C.freeSet (C.edgeEnum e) ∧
      C.coord (C.edgeEnum e) (C.child w i') (C.child w i) = -1 := ⟨i', h1, h2, h3⟩
  unfold partner
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

/-- The coefficients of a free child coordinate among the siblings: `1` at the child itself,
`-1` at its partner and `0` elsewhere. -/
theorem coord_child_child (he : e ∈ C.compatibleOrders) {w : C.Node} {i : Fin 5}
    (hi : C.child w i ∈ C.freeSet (C.edgeEnum e)) (k : Fin 5) :
    C.coord (C.edgeEnum e) (C.child w k) (C.child w i) =
      if k = i then 1 else if k = C.partner e w i then -1 else 0 := by
  obtain ⟨i', -, -, -, h4⟩ := C.exists_partner he hi
  obtain ⟨p1, -, p3⟩ := partner_spec he hi
  have hpi : C.partner e w i = i' := by
    by_contra hne
    have := h4 _ p1 hne
    rw [p3] at this
    exact absurd this (by decide)
  split_ifs with hki hkp
  · subst hki
    rw [C.coord_of_mem _ hi]
    simp
  · rw [hkp]
    exact p3
  · exact h4 k hki (hpi ▸ hkp)

theorem coord_nodeVtx_child (he : e ∈ C.compatibleOrders) {w : C.Node} {i : Fin 5}
    (hi : C.child w i ∈ C.freeSet (C.edgeEnum e)) :
    C.coord (C.edgeEnum e) (C.nodeVtx w) (C.child w i) = 0 := by
  rw [C.coord_eq_sum_children _ w hi]
  simp_rw [coord_child_child he hi]
  have hp := (partner_spec he hi).1
  rw [sum_ite, sum_ite]
  simp only [sum_const_zero, add_zero]
  rw [filter_eq' univ i, filter_eq' _ (C.partner e w i)]
  simp only [mem_univ, ↓reduceIte, sum_singleton, mem_filter, true_and, hp, not_false_eq_true]
  norm_num

/-! ### Group vectors -/

variable (C)

/-- A group variable `z` placed on the children of `𝔫`. -/
def grpVec (w : C.Node) (z : Fin 5 → Fin d → ℤ) : C.Vtx → Fin d → ℤ :=
  fun v ↦ match C.childOrRoot.symm v with
    | Sum.inl (w', i) => if w' = w then z i else 0
    | Sum.inr _ => 0

variable {C}

@[simp] theorem grpVec_child (w w' : C.Node) (i : Fin 5) (z : Fin 5 → Fin d → ℤ) :
    C.grpVec w z (C.child w' i) = if w' = w then z i else 0 := by
  simp [grpVec, childOrRoot_symm_child]

@[simp] theorem grpVec_rootL (w : C.Node) (z : Fin 5 → Fin d → ℤ) :
    C.grpVec w z C.rootL = 0 := by
  simp [grpVec, childOrRoot_symm_rootL]

@[simp] theorem grpVec_rootR (w : C.Node) (z : Fin 5 → Fin d → ℤ) :
    C.grpVec w z C.rootR = 0 := by
  simp [grpVec, childOrRoot_symm_rootR]

theorem grpVec_smul (w : C.Node) (c : ℤ) (z : Fin 5 → Fin d → ℤ) :
    C.grpVec w (c • z) = c • C.grpVec w z := by
  funext v
  rcases C.vtx_cases v with ⟨w', i, rfl⟩ | rfl | rfl
  · simp only [grpVec_child, Pi.smul_apply]
    split_ifs <;> simp
  · simp
  · simp

theorem grpVec_add (w : C.Node) (z z' : Fin 5 → Fin d → ℤ) :
    C.grpVec w (z + z') = C.grpVec w z + C.grpVec w z' := by
  funext v
  rcases C.vtx_cases v with ⟨w', i, rfl⟩ | rfl | rfl
  · simp only [grpVec_child, Pi.add_apply]
    split_ifs <;> simp
  · simp
  · simp

theorem assemble_update (x : Fin (Fintype.card C.Node) → Fin 5 → Fin d → ℤ)
    (a : Fin (Fintype.card C.Node)) (z : Fin 5 → Fin d → ℤ) (k : Fin d → ℤ) :
    C.assemble e (Function.update x a z) k =
      C.assemble e (Function.update x a 0) k + C.grpVec (e a) z := by
  funext v
  rcases C.vtx_cases v with ⟨w, i, rfl⟩ | rfl | rfl
  · simp only [assemble_child, grpVec_child, Pi.add_apply]
    by_cases h : e.symm w = a
    · subst h
      simp
    · have hw : w ≠ e a := fun hw ↦ h (by rw [hw, Equiv.symm_apply_apply])
      simp [Function.update_of_ne h, hw]
  · simp
  · simp

theorem coordWave_grpVec (w : C.Node) (z : Fin 5 → Fin d → ℤ) (v : C.Vtx) :
    C.coordWave (C.edgeEnum e) (C.grpVec w z) v =
      ∑ i, C.coord (C.edgeEnum e) v (C.child w i) • z i := by
  classical
  have hL : C.coordWave (C.edgeEnum e) (C.grpVec w z) v =
      ∑ g, C.coord (C.edgeEnum e) v g • C.grpVec w z g :=
    sum_subset (subset_univ _) fun g _ hg ↦ by rw [C.coord_eq_zero_of_notMem _ hg, zero_smul]
  have hR : ∑ i, C.coord (C.edgeEnum e) v (C.child w i) • z i =
      ∑ g ∈ univ.image (C.child w), C.coord (C.edgeEnum e) v g • C.grpVec w z g := by
    rw [sum_image fun i _ j _ h ↦ C.child_injective w h]
    simp
  rw [hL, hR]
  refine (sum_subset (subset_univ _) fun g _ hg ↦ ?_).symm
  rcases C.vtx_cases g with ⟨w', i, rfl⟩ | rfl | rfl
  · have hw : w' ≠ w := by
      rintro rfl
      exact hg (mem_image_of_mem _ (mem_univ i))
    simp [hw]
  · simp
  · simp

theorem coordWave_grpVec_child_free {w : C.Node} {k : Fin 5}
    (hk : C.child w k ∈ C.freeSet (C.edgeEnum e)) (z : Fin 5 → Fin d → ℤ) :
    C.coordWave (C.edgeEnum e) (C.grpVec w z) (C.child w k) = z k := by
  rw [coordWave_grpVec]
  simp_rw [C.coord_of_mem _ hk, (C.child_injective w).eq_iff]
  simp

theorem coordWave_grpVec_child_kept (he : e ∈ C.compatibleOrders) {w : C.Node} {k : Fin 5}
    (hk : C.child w k ∉ C.freeSet (C.edgeEnum e)) (z : Fin 5 → Fin d → ℤ) :
    C.coordWave (C.edgeEnum e) (C.grpVec w z) (C.child w k) =
      -∑ i ∈ univ.filter (fun i ↦ C.child w i ∈ C.freeSet (C.edgeEnum e) ∧
        C.partner e w i = k), z i := by
  classical
  rw [coordWave_grpVec, ← sum_neg_distrib, sum_filter]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hi : C.child w i ∈ C.freeSet (C.edgeEnum e)
  · rw [coord_child_child he hi]
    have hki : k ≠ i := by
      rintro rfl
      exact hk hi
    by_cases hp : C.partner e w i = k
    · simp [hki, hp, hi]
    · simp [hki, Ne.symm hp, hp, hi]
  · rw [C.coord_eq_zero_of_notMem _ hi]
    simp [hi]

theorem coordWave_grpVec_nodeVtx (he : e ∈ C.compatibleOrders) (w : C.Node)
    (z : Fin 5 → Fin d → ℤ) : C.coordWave (C.edgeEnum e) (C.grpVec w z) (C.nodeVtx w) = 0 := by
  rw [coordWave_grpVec]
  refine sum_eq_zero fun i _ ↦ ?_
  by_cases hi : C.child w i ∈ C.freeSet (C.edgeEnum e)
  · rw [coord_nodeVtx_child he hi, zero_smul]
  · rw [C.coord_eq_zero_of_notMem _ hi, zero_smul]

theorem coordWave_grpVec_child_later {w w' : C.Node} (hww : e.symm w < e.symm w')
    (z : Fin 5 → Fin d → ℤ) (k : Fin 5) :
    C.coordWave (C.edgeEnum e) (C.grpVec w z) (C.child w' k) = 0 := by
  rw [coordWave_grpVec]
  refine sum_eq_zero fun i _ ↦ ?_
  by_cases hc : C.coord (C.edgeEnum e) (C.child w' k) (C.child w i) = 0
  · rw [hc, zero_smul]
  · have := (C.coord_ne_zero _ hc).2
    rw [Fin.le_def, edgeEnum_symm_child, edgeEnum_symm_child] at this
    rw [Fin.lt_def] at hww
    omega

theorem coordWave_grpVec_nodeVtx_later {w w' : C.Node} (hww : e.symm w < e.symm w')
    (z : Fin 5 → Fin d → ℤ) :
    C.coordWave (C.edgeEnum e) (C.grpVec w z) (C.nodeVtx w') = 0 := by
  rw [coordWave_nodeVtx]
  exact sum_eq_zero fun k _ ↦ coordWave_grpVec_child_later hww z k

/-! ### The tail phase along a line -/

variable (e) (L : ℝ)

theorem coordRes_add_grpVec_later {w w' : C.Node} (hww : e.symm w < e.symm w')
    (X : C.Vtx → Fin d → ℤ) (z : Fin 5 → Fin d → ℤ) :
    C.coordRes (C.edgeEnum e) L (X + C.grpVec w z) w' = C.coordRes (C.edgeEnum e) L X w' := by
  simp only [coordRes, coordWave_add, coordWave_grpVec_child_later hww,
    coordWave_grpVec_nodeVtx_later hww, add_zero]

/-- Only the local phase of `𝔫` changes when the group variable of `𝔫` changes. -/
theorem coordTail_add_grpVec (w : C.Node) (X : C.Vtx → Fin d → ℤ) (z : Fin 5 → Fin d → ℤ) :
    C.coordTail (C.edgeEnum e) L (X + C.grpVec w z) e w = C.coordTail (C.edgeEnum e) L X e w +
      ((C.nodeSign w : ℤ) : ℝ) * (C.coordRes (C.edgeEnum e) L (X + C.grpVec w z) w -
        C.coordRes (C.edgeEnum e) L X w) := by
  classical
  have hterm : ∀ v', (if e.symm w ≤ e.symm v' then ((C.nodeSign v' : ℤ) : ℝ) *
      C.coordRes (C.edgeEnum e) L (X + C.grpVec w z) v' else 0) =
      (if e.symm w ≤ e.symm v' then ((C.nodeSign v' : ℤ) : ℝ) *
        C.coordRes (C.edgeEnum e) L X v' else 0) +
      (if v' = w then ((C.nodeSign w : ℤ) : ℝ) * (C.coordRes (C.edgeEnum e) L
        (X + C.grpVec w z) w - C.coordRes (C.edgeEnum e) L X w) else 0) := by
    intro v'
    by_cases hv : v' = w
    · subst hv
      simp
      ring
    · simp only [hv, ↓reduceIte, add_zero]
      split_ifs with hle
      · have hlt : e.symm w < e.symm v' :=
          lt_of_le_of_ne hle fun h ↦ hv (e.symm.injective h).symm
        rw [coordRes_add_grpVec_later e L hlt]
      · rfl
  simp only [coordTail]
  rw [sum_congr rfl fun v' _ ↦ hterm v', sum_add_distrib, sum_ite_eq']
  simp

/-- `|freq_L(K + mδ)|² = |freq_L K|² + 2(m/L) ∑_j (K_j/L) δ_j + (m/L)² ∑_j δ_j²`. -/
theorem sqNorm_freq_add_smul (K δ : Fin d → ℤ) (m : ℤ) (hL : L ≠ 0) :
    sqNorm (freq L (K + m • δ)) = sqNorm (freq L K) +
      2 * ((m : ℝ) / L) * ∑ j, (K j : ℝ) / L * (δ j : ℝ) +
        ((m : ℝ) / L) ^ 2 * ∑ j, ((δ j : ℤ) : ℝ) ^ 2 := by
  simp only [sqNorm, freq, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  field_simp
  ring

/-- The change `δ_k = ∑_i c(𝔫_k, 𝔫ᵢ) Δ_i` of `K_C(𝔫_k)` per unit step in direction `Δ`. -/
def lineDelta (w : C.Node) (Δ : Fin 5 → Fin d → ℤ) (k : Fin 5) : Fin d → ℤ :=
  C.coordWave (C.edgeEnum e) (C.grpVec w Δ) (C.child w k)

/-- The quadratic coefficient `h = -∑_k ι_k |δ_k|²` along direction `Δ`. -/
def lineH (w : C.Node) (Δ : Fin 5 → Fin d → ℤ) : ℝ :=
  -∑ k, ((C.vtxSign (C.child w k) : ℤ) : ℝ) * ∑ j, ((C.lineDelta e w Δ k j : ℤ) : ℝ) ^ 2

/-- The linear coefficient `b = -2 ∑_k ι_k ⟨K_C(𝔫_k)/L, δ_k⟩` at `X` along direction `Δ`. -/
def lineB (w : C.Node) (Δ : Fin 5 → Fin d → ℤ) (X : C.Vtx → Fin d → ℤ) : ℝ :=
  -2 * ∑ k, ((C.vtxSign (C.child w k) : ℤ) : ℝ) *
    ∑ j, (C.coordWave (C.edgeEnum e) X (C.child w k) j : ℝ) / L * (C.lineDelta e w Δ k j : ℝ)

theorem sq_units (ι : ℤˣ) : ((ι : ℤ) : ℝ) * ((ι : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or ι with rfl | rfl <;> simp

theorem line_algebra (A sw t : ℝ) (s Q B H : Fin 5 → ℝ) :
    (A - sw * ∑ k, s k * (Q k + 2 * t * B k + t ^ 2 * H k)) - (A - sw * ∑ k, s k * Q k) =
      sw * ((-∑ k, s k * H k) * t ^ 2 + (-2 * ∑ k, s k * B k) * t) := by
  have : ∑ k, s k * (Q k + 2 * t * B k + t ^ 2 * H k) =
      ∑ k, s k * Q k + 2 * t * ∑ k, s k * B k + t ^ 2 * ∑ k, s k * H k := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun k _ ↦ by ring
  rw [this]
  ring

/-- **The tail phase along a lattice line** in the group of `𝔫`:
`ω_𝔫(X + mΔ) = ω_𝔫(X) + h (m/L)² + b (m/L)`. -/
theorem coordTail_line (he : e ∈ C.compatibleOrders) (w : C.Node) (X : C.Vtx → Fin d → ℤ)
    (Δ : Fin 5 → Fin d → ℤ) (m : ℤ) (hL : L ≠ 0) :
    C.coordTail (C.edgeEnum e) L (X + C.grpVec w (m • Δ)) e w =
      C.coordTail (C.edgeEnum e) L X e w + C.lineH e w Δ * ((m : ℝ) / L) ^ 2 +
        C.lineB e L w Δ X * ((m : ℝ) / L) := by
  rw [coordTail_add_grpVec]
  have hnode : C.coordWave (C.edgeEnum e) (X + C.grpVec w (m • Δ)) (C.nodeVtx w) =
      C.coordWave (C.edgeEnum e) X (C.nodeVtx w) := by
    rw [coordWave_add, coordWave_grpVec_nodeVtx he, add_zero]
  have hchild : ∀ k, C.coordWave (C.edgeEnum e) (X + C.grpVec w (m • Δ)) (C.child w k) =
      C.coordWave (C.edgeEnum e) X (C.child w k) + m • C.lineDelta e w Δ k := by
    intro k
    rw [coordWave_add, grpVec_smul, coordWave_smul, lineDelta]
  have hι := sq_units (C.nodeSign w)
  have hres : C.coordRes (C.edgeEnum e) L (X + C.grpVec w (m • Δ)) w -
      C.coordRes (C.edgeEnum e) L X w = ((C.nodeSign w : ℤ) : ℝ) *
        (C.lineH e w Δ * ((m : ℝ) / L) ^ 2 + C.lineB e L w Δ X * ((m : ℝ) / L)) := by
    simp only [coordRes, hnode, hchild, sqNorm_freq_add_smul L _ _ m hL]
    exact line_algebra _ _ _ _ _ _ _
  rw [hres]
  linear_combination (C.lineH e w Δ * ((m : ℝ) / L) ^ 2 + C.lineB e L w Δ X * ((m : ℝ) / L)) * hι

end Couple

end WaveTurbulence
