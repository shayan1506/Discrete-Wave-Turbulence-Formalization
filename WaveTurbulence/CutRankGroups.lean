/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.CutRankFunctions

/-!
# Node groups of free coordinates

This file sets up the node groups of Section 3.2 of the paper: the free child coordinates are
grouped as `X_𝔫 ∈ (ℤ_L^d)^{j_𝔫}`, and, as in eq. (3.14) and the proof of Lemma 3.13, the
supported decoration fibre is enlarged to a Cartesian product of boxes.

For a compatible order with enumeration `e`, the node in position `a` carries a group variable
`x_a : Fin 5 → ℤ^d`. Its `i`-th entry is the coordinate of the child edge `(e(a), i)` when that edge
is free, and `0` otherwise.
* `Couple.assemble e x k` is the assignment of the free coordinates: `x` on the children and
  `±k` on the roots.
* `Couple.decCoords e κ` reads off the group variables of a decoration;
  `coordWave_assemble_decCoords` shows that it reproduces every wave number `K_C(𝔳)(κ)`.
* `decCoords_injective`: a decoration of output `k` is determined by its group variables.
* `decCoords_mem_groupSet`: for decorations supported in `B_R`, every group variable lies in the
  box `{0} ∪ [-M, M]^d` with `M = (2n+1)⌈RL⌉`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree Finset Torus

namespace Couple

variable (C : Couple) {d : ℕ} (e : Fin (Fintype.card C.Node) ≃ C.Node)

theorem childOrRoot_symm_child (w : C.Node) (i : Fin 5) :
    C.childOrRoot.symm (C.child w i) = Sum.inl (w, i) :=
  C.childOrRoot.symm_apply_eq.mpr rfl

theorem childOrRoot_symm_rootL : C.childOrRoot.symm C.rootL = Sum.inr 0 :=
  C.childOrRoot.symm_apply_eq.mpr (by simp [childOrRoot, childOrRootFun])

theorem childOrRoot_symm_rootR : C.childOrRoot.symm C.rootR = Sum.inr 1 :=
  C.childOrRoot.symm_apply_eq.mpr (by simp [childOrRoot, childOrRootFun])

/-- The assignment of the free coordinates from the group variables `x` and the output `k`. -/
def assemble (x : Fin (Fintype.card C.Node) → Fin 5 → Fin d → ℤ) (k : Fin d → ℤ) :
    C.Vtx → Fin d → ℤ :=
  fun v ↦ match C.childOrRoot.symm v with
    | Sum.inl (w, i) => x (e.symm w) i
    | Sum.inr r => if r = 0 then k else -k

@[simp] theorem assemble_child (x : Fin (Fintype.card C.Node) → Fin 5 → Fin d → ℤ)
    (k : Fin d → ℤ) (w : C.Node) (i : Fin 5) :
    C.assemble e x k (C.child w i) = x (e.symm w) i := by
  simp [assemble, childOrRoot_symm_child]

@[simp] theorem assemble_rootL (x : Fin (Fintype.card C.Node) → Fin 5 → Fin d → ℤ)
    (k : Fin d → ℤ) : C.assemble e x k C.rootL = k := by
  simp [assemble, childOrRoot_symm_rootL]

@[simp] theorem assemble_rootR (x : Fin (Fintype.card C.Node) → Fin 5 → Fin d → ℤ)
    (k : Fin d → ℤ) : C.assemble e x k C.rootR = -k := by
  simp [assemble, childOrRoot_symm_rootR]

theorem vtx_cases (v : C.Vtx) : (∃ w i, v = C.child w i) ∨ v = C.rootL ∨ v = C.rootR := by
  by_cases hv : v ∈ C.roots
  · right
    simpa [roots] using hv
  · left
    obtain ⟨w, i, rfl⟩ := C.exists_child_of_not_mem_roots hv
    exact ⟨w, i, rfl⟩

/-- Group variables that agree from position `a` on give assignments that agree from index `5a`
on. -/
theorem agreeFrom_assemble {x y : Fin (Fintype.card C.Node) → Fin 5 → Fin d → ℤ}
    {k : Fin d → ℤ} {a : ℕ} (h : ∀ b : Fin (Fintype.card C.Node), a ≤ b.val → x b = y b) :
    C.AgreeFrom e a (C.assemble e x k) (C.assemble e y k) := by
  intro g _ hg
  rcases C.vtx_cases g with ⟨w, i, rfl⟩ | rfl | rfl
  · rw [edgeEnum_symm_child] at hg
    simp only [assemble_child]
    rw [h (e.symm w) (by omega)]
  · simp
  · simp

/-! ### Group variables of a decoration -/

/-- The group variables of a decoration: the wave numbers of the free child edges. -/
def decCoords (κ : C.Decoration d) : Fin (Fintype.card C.Node) → Fin 5 → Fin d → ℤ :=
  fun a i ↦ if C.child (e a) i ∈ C.freeSet (C.edgeEnum e) then C.vtxWave κ (C.child (e a) i)
    else 0

theorem assemble_decCoords_eq {κ : C.Decoration d} {k : Fin d → ℤ}
    (hκ : C.vtxWave κ C.rootL = k) {g : C.Vtx} (hg : g ∈ C.freeSet (C.edgeEnum e)) :
    C.assemble e (C.decCoords e κ) k g = C.vtxWave κ g := by
  rcases C.vtx_cases g with ⟨w, i, rfl⟩ | rfl | rfl
  · simp [decCoords, hg]
  · simp [hκ]
  · rw [assemble_rootR, ← hκ]
    exact (eq_neg_of_add_eq_zero_right (C.vtxWave_rootL_add_rootR κ)).symm

/-- The assembled group variables of a decoration reproduce all its wave numbers. -/
theorem coordWave_assemble_decCoords {κ : C.Decoration d} {k : Fin d → ℤ}
    (hκ : C.vtxWave κ C.rootL = k) (v : C.Vtx) :
    C.coordWave (C.edgeEnum e) (C.assemble e (C.decCoords e κ) k) v = C.vtxWave κ v := by
  rw [← C.coordWave_vtxWave (C.edgeEnum e) κ v]
  exact C.coordWave_congr _ fun g hg _ ↦ C.assemble_decCoords_eq e hκ hg

/-- A decoration of output `k` is determined by its group variables. -/
theorem decCoords_injective {κ κ' : C.Decoration d} {k : Fin d → ℤ}
    (hκ : C.vtxWave κ C.rootL = k) (hκ' : C.vtxWave κ' C.rootL = k)
    (h : C.decCoords e κ = C.decCoords e κ') : κ = κ' := by
  funext p
  rw [← C.vtxWave_leafVtx_pos κ p, ← C.vtxWave_leafVtx_pos κ' p,
    ← C.coordWave_assemble_decCoords e hκ, ← C.coordWave_assemble_decCoords e hκ', h]

/-! ### Boxes -/

/-- The box `[-M, M]^d`. -/
def box (M : ℤ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ ↦ Icc (-M) M

/-- The set of group variables of the node in position `a`: entries in `[-M, M]^d` at free
children and `0` at the other children. -/
def groupSet (M : ℤ) (a : Fin (Fintype.card C.Node)) : Finset (Fin 5 → Fin d → ℤ) :=
  Fintype.piFinset fun i ↦
    if C.child (e a) i ∈ C.freeSet (C.edgeEnum e) then box M else {0}

theorem abs_kcoeff_le (v : C.Vtx) (p : C.PosLeaf) : |C.kcoeff v p| ≤ 1 := by
  have : C.kcoeff v p = (if p.1 ∈ C.leavesBelow v then 1 else 0) -
      (if C.σ p.1 ∈ C.leavesBelow v then 1 else 0) := C.sum_leafCoeff_finset _ p
  rw [this]
  split_ifs <;> simp

theorem abs_vtxWave_le {κ : C.Decoration d} {M : ℤ} (hκ : ∀ p j, |κ p j| ≤ M) (v : C.Vtx)
    (j : Fin d) : |C.vtxWave κ v j| ≤ (2 * Fintype.card C.Node + 1) * M := by
  have hM : 0 ≤ M := by
    by_cases h : Nonempty C.PosLeaf
    · obtain ⟨p⟩ := h
      by_cases hd : Nonempty (Fin d)
      · obtain ⟨j⟩ := hd
        exact (abs_nonneg _).trans (hκ p j)
      · exact absurd ⟨j⟩ hd
    · have : Fintype.card C.PosLeaf = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp h)
      rw [card_posLeaf] at this
      omega
  simp only [vtxWave, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc |∑ p, C.kcoeff v p * κ p j| ≤ ∑ p, |C.kcoeff v p * κ p j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p : C.PosLeaf, M := sum_le_sum fun p _ ↦ by
        rw [abs_mul]
        calc |C.kcoeff v p| * |κ p j| ≤ 1 * M :=
              mul_le_mul (C.abs_kcoeff_le v p) (hκ p j) (abs_nonneg _) zero_le_one
          _ = M := one_mul M
    _ = (2 * Fintype.card C.Node + 1) * M := by
        rw [sum_const, card_univ, card_posLeaf, nsmul_eq_mul]
        push_cast
        ring

theorem decCoords_mem_groupSet {κ : C.Decoration d} {M : ℤ} (hκ : ∀ p j, |κ p j| ≤ M)
    (a : Fin (Fintype.card C.Node)) :
    C.decCoords e κ a ∈ C.groupSet e ((2 * Fintype.card C.Node + 1) * M) a := by
  rw [groupSet, Fintype.mem_piFinset]
  intro i
  simp only [decCoords]
  split_ifs with h
  · rw [box, Fintype.mem_piFinset]
    intro j
    exact mem_Icc.mpr (abs_le.mp (C.abs_vtxWave_le hκ _ j))
  · exact mem_singleton_self 0

/-! ### Degrees -/

/-- The degree `j_𝔫` of the node in position `a`: its number of free children. -/
def groupDeg (a : Fin (Fintype.card C.Node)) : ℕ :=
  (univ.filter fun i : Fin 5 ↦ C.child (e a) i ∈ C.freeSet (C.edgeEnum e)).card

theorem groupDeg_eq_degree (a : Fin (Fintype.card C.Node)) :
    C.groupDeg e a = degree (C.freeSet (C.edgeEnum e)) (e a) := by
  classical
  rw [groupDeg, degree, children, filter_mem_eq_inter.symm.trans (by rfl)]
  rw [← card_image_of_injective _ (C.child_injective (e a))]
  congr 1
  ext v
  simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, rfl⟩, hi⟩
  · rintro ⟨⟨i, rfl⟩, hi⟩
    exact ⟨i, hi, rfl⟩

end Couple

end WaveTurbulence
