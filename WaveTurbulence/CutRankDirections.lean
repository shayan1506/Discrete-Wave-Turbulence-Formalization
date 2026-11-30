/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.CutRankLines

/-!
# Good and neutral nodes, and the lattice directions of good nodes

This file formalizes the classification of nodes into good and neutral ones (Definition 3.9 of
the paper), the neutral-node facts from the proof of Lemma 3.11 (including the slope identity
`ℓ_{𝔫,v} = -ι_v G_w`), and the two cases `H_𝔫 ≠ 0` and `H_𝔫 = 0`, `|ℓ_𝔫| ≥ ε^{1/2}` of the
proof of Lemma 3.12.

* `Couple.IsDeg e 𝔫` is `H_𝔫 = 0` in structural form.
  - Its first part says that distinct free children have distinct partners. Two free children
    with a common partner `v` give the mixed coefficient `-ι_v ≠ 0`.
  - Its second part says that each free child has sign opposite to its partner. Otherwise the
    diagonal coefficient `-ι_u - ι_{p(u)}` is nonzero.
* `Couple.mismatch e X 𝔫 i = K_C(𝔫ᵢ) + K_C(𝔫_{p(i)})` is the mismatch `G` of a free child.
  For a degenerate node it does not depend on the group of `𝔫` (`mismatch_add_grpVec`).
* A node is *neutral* at `X` (`Couple.IsNeutral`) if it is degenerate and all its mismatches have
  coordinates of size `< ε^{1/2}` (in `ℤ_L^d`); otherwise it is *good*. The paper uses the
  Euclidean norm of the slope `ℓ_𝔫`; the coordinatewise form used here is equivalent up to
  constants and is the form used in the counting arguments.
* `exists_quadDir`: at a non-degenerate node, some direction `Δ` with entries in `{0, 1}` has
  quadratic coefficient `|h| = 2`.
* `lineH_unitDir_of_deg` and `lineB_unitDir_of_deg`: at a degenerate node, the coordinate
  direction of a free child `i₀` has `h = 0` and slope `-2 ι_{i₀} G_{i₀, c₀} / L`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree Finset Torus

namespace Couple

variable (C : Couple) {d : ℕ} (e : Fin (Fintype.card C.Node) ≃ C.Node)

/-- A node is *degenerate* (`H_𝔫 = 0`): distinct free children have distinct partners, and every
free child has sign opposite to its partner. -/
def IsDeg (w : C.Node) : Prop :=
  (∀ i i', C.child w i ∈ C.freeSet (C.edgeEnum e) → C.child w i' ∈ C.freeSet (C.edgeEnum e) →
    i ≠ i' → C.partner e w i ≠ C.partner e w i') ∧
  (∀ i, C.child w i ∈ C.freeSet (C.edgeEnum e) →
    ((C.vtxSign (C.child w (C.partner e w i)) : ℤ)) = -(C.vtxSign (C.child w i) : ℤ))

/-- The mismatch `G = K_C(𝔫ᵢ) + K_C(𝔫_{p(i)})` of a free child `i` and its partner. -/
def mismatch (X : C.Vtx → Fin d → ℤ) (w : C.Node) (i : Fin 5) : Fin d → ℤ :=
  C.coordWave (C.edgeEnum e) X (C.child w i) +
    C.coordWave (C.edgeEnum e) X (C.child w (C.partner e w i))

/-- A node is *neutral* at `X`: it is degenerate and all its mismatches are small,
`|G_j / L| < ε^{1/2}` for every coordinate `j`. -/
def IsNeutral (L ε : ℝ) (X : C.Vtx → Fin d → ℤ) (w : C.Node) : Prop :=
  C.IsDeg e w ∧ ∀ i, C.child w i ∈ C.freeSet (C.edgeEnum e) → ∀ j,
    |(C.mismatch e X w i j : ℝ) / L| < Real.sqrt ε

open Classical in
noncomputable instance (L ε : ℝ) (X : C.Vtx → Fin d → ℤ) (w : C.Node) :
    Decidable (C.IsNeutral e L ε X w) :=
  Classical.dec _

/-- The coordinate direction of the `c₀`-th coordinate of the child `i₀`. -/
def unitDir (i₀ : Fin 5) (c₀ : Fin d) : Fin 5 → Fin d → ℤ := Pi.single i₀ (Pi.single c₀ 1)

variable {C e}

theorem unitDir_apply (i₀ : Fin 5) (c₀ : Fin d) (i : Fin 5) (c : Fin d) :
    unitDir i₀ c₀ i c = if i = i₀ ∧ c = c₀ then 1 else 0 := by
  unfold unitDir
  by_cases h1 : i = i₀ <;> by_cases h2 : c = c₀ <;> simp [h1, h2]

theorem sum_sq_smul_single (a : ℤ) (c₀ : Fin d) :
    ∑ j, (((a • Pi.single c₀ (1 : ℤ) : Fin d → ℤ) j : ℤ) : ℝ) ^ 2 = (a : ℝ) ^ 2 := by
  simp [Pi.single_apply]

theorem sum_smul_single_mul (a : ℤ) (c₀ : Fin d) (y : Fin d → ℝ) :
    ∑ j, y j * (((a • Pi.single c₀ (1 : ℤ) : Fin d → ℤ) j : ℤ) : ℝ) = y c₀ * a := by
  simp [Pi.single_apply]

theorem lineDelta_unitDir {w : C.Node} (i₀ k : Fin 5) (c₀ : Fin d) :
    C.lineDelta e w (unitDir i₀ c₀) k =
      C.coord (C.edgeEnum e) (C.child w k) (C.child w i₀) • Pi.single c₀ 1 := by
  rw [lineDelta, coordWave_grpVec]
  simp [unitDir, Pi.single_apply]

/-- `h = -∑_k ι_k a_k²` when each `δ_k = a_k e_{c₀}`. -/
theorem lineH_of_single {w : C.Node} {Δ : Fin 5 → Fin d → ℤ} {c₀ : Fin d} (a : Fin 5 → ℤ)
    (h : ∀ k, C.lineDelta e w Δ k = a k • (Pi.single c₀ (1 : ℤ) : Fin d → ℤ)) :
    C.lineH e w Δ = -∑ k, ((C.vtxSign (C.child w k) : ℤ) : ℝ) * (a k : ℝ) ^ 2 := by
  simp only [lineH, h, sum_sq_smul_single]

theorem lineB_of_single (L : ℝ) {w : C.Node} {Δ : Fin 5 → Fin d → ℤ} {c₀ : Fin d}
    (a : Fin 5 → ℤ) (h : ∀ k, C.lineDelta e w Δ k = a k • (Pi.single c₀ (1 : ℤ) : Fin d → ℤ))
    (X : C.Vtx → Fin d → ℤ) :
    C.lineB e L w Δ X = -2 * ∑ k, ((C.vtxSign (C.child w k) : ℤ) : ℝ) *
      ((C.coordWave (C.edgeEnum e) X (C.child w k) c₀ : ℝ) / L * (a k : ℝ)) := by
  unfold lineB
  congr 2
  funext k
  rw [h k]
  congr 1
  exact sum_smul_single_mul (a k) c₀
    (fun j ↦ (C.coordWave (C.edgeEnum e) X (C.child w k) j : ℝ) / L)

theorem sign_eq_or_eq_neg (ι ι' : ℤˣ) : (ι : ℤ) = ι' ∨ (ι : ℤ) = -(ι' : ℤ) := by
  rcases Int.units_eq_one_or ι with rfl | rfl <;> rcases Int.units_eq_one_or ι' with rfl | rfl <;>
    simp

theorem abs_units_cast (ι : ℤˣ) : |((ι : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or ι with rfl | rfl <;> simp

/-- **A quadratic direction** at a non-degenerate node: some direction with entries in `{0,1}`,
supported on the free children, with `Δ_{i₀,c₀} = 1` at a free child `i₀`, has `|h| ≥ 1`. -/
theorem exists_quadDir (he : e ∈ C.compatibleOrders) (hd : 0 < d) {w : C.Node}
    (h : ¬C.IsDeg e w) :
    ∃ Δ : Fin 5 → Fin d → ℤ, ∃ i₀ c₀, C.child w i₀ ∈ C.freeSet (C.edgeEnum e) ∧
      Δ i₀ c₀ = 1 ∧ (∀ i c, Δ i c = 0 ∨ Δ i c = 1) ∧
      (∀ i, C.child w i ∉ C.freeSet (C.edgeEnum e) → Δ i = 0) ∧ 1 ≤ |C.lineH e w Δ| := by
  classical
  set c₀ : Fin d := ⟨0, hd⟩
  set N := C.freeSet (C.edgeEnum e)
  set s : Fin 5 → ℤ := fun k ↦ (C.vtxSign (C.child w k) : ℤ)
  have hentries : ∀ i₀ : Fin 5, ∀ i c, unitDir i₀ c₀ i c = 0 ∨ unitDir i₀ c₀ i c = 1 := by
    intro i₀ i c
    rw [unitDir_apply]
    split_ifs <;> simp
  -- the diagonal case
  by_cases hdiag : ∃ i, C.child w i ∈ N ∧ s (C.partner e w i) ≠ -s i
  · obtain ⟨i, hi, hs⟩ := hdiag
    have hsame : s (C.partner e w i) = s i :=
      (sign_eq_or_eq_neg (C.vtxSign (C.child w (C.partner e w i)))
        (C.vtxSign (C.child w i))).resolve_right hs
    have hp := (partner_spec he hi).1
    refine ⟨unitDir i c₀, i, c₀, hi, by simp [unitDir], hentries i, fun i' hi' ↦ ?_, ?_⟩
    · have : i' ≠ i := fun h ↦ hi' (h ▸ hi)
      simp [unitDir, this]
    · rw [lineH_of_single (fun k ↦ C.coord (C.edgeEnum e) (C.child w k) (C.child w i))
        (fun k ↦ lineDelta_unitDir i k c₀)]
      simp_rw [coord_child_child he hi]
      rw [Fin.sum_univ_five]
      have hsi : ((s i : ℤ) : ℝ) = ((C.vtxSign (C.child w i) : ℤ) : ℝ) := rfl
      have key : -∑ k, ((C.vtxSign (C.child w k) : ℤ) : ℝ) *
          (((if k = i then 1 else if k = C.partner e w i then -1 else 0 : ℤ)) : ℝ) ^ 2 =
          -(2 * ((s i : ℤ) : ℝ)) := by
        rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _
          (mem_erase.mpr ⟨hp, mem_univ (C.partner e w i)⟩)]
        rw [sum_eq_zero fun k hk ↦ by
          obtain ⟨hk1, hk2⟩ := (mem_erase.mp hk).imp_right mem_erase.mp
          simp [hk1, hk2.1]]
        simp only [↓reduceIte, hp, Int.cast_one, one_pow, mul_one, Int.cast_neg, even_two,
          Even.neg_pow, add_zero]
        have : ((C.vtxSign (C.child w (C.partner e w i)) : ℤ) : ℝ) = ((s i : ℤ) : ℝ) := by
          exact_mod_cast hsame
        rw [this]
        ring
      rw [Fin.sum_univ_five] at key
      rw [key, abs_neg, abs_mul, hsi, abs_units_cast]
      norm_num
  · push Not at hdiag
    -- the off-diagonal case
    have hnd := h
    simp only [IsDeg, not_and_or] at hnd
    rcases hnd with hinj | hsgn
    swap
    · exact absurd (fun i hi ↦ hdiag i hi) hsgn
    push Not at hinj
    obtain ⟨i₀, i₁, h0, h1, h01, hp⟩ := hinj
    have hk0 : C.child w (C.partner e w i₀) ∉ N := (partner_spec he h0).2.1
    have hk0i0 : C.partner e w i₀ ≠ i₀ := (partner_spec he h0).1
    have hk0i1 : C.partner e w i₀ ≠ i₁ := fun h ↦ hk0 (h ▸ h1)
    set Δ : Fin 5 → Fin d → ℤ := unitDir i₀ c₀ + unitDir i₁ c₀
    set a : Fin 5 → ℤ := fun k ↦ C.coord (C.edgeEnum e) (C.child w k) (C.child w i₀) +
      C.coord (C.edgeEnum e) (C.child w k) (C.child w i₁)
    have hdelta : ∀ k, C.lineDelta e w Δ k = a k • (Pi.single c₀ (1 : ℤ) : Fin d → ℤ) := by
      intro k
      rw [lineDelta, grpVec_add, coordWave_add, ← lineDelta, ← lineDelta, lineDelta_unitDir,
        lineDelta_unitDir, ← add_smul]
    have hΔ : ∀ i c, Δ i c = (if i = i₀ ∧ c = c₀ then 1 else 0) +
        (if i = i₁ ∧ c = c₀ then 1 else 0) := fun i c ↦ by
      simp only [Δ, Pi.add_apply, unitDir_apply]
    refine ⟨Δ, i₀, c₀, h0, ?_, ?_, ?_, ?_⟩
    · rw [hΔ]
      simp [h01]
    · intro i c
      rw [hΔ]
      by_cases hi0 : i = i₀
      · subst hi0
        simp only [true_and, h01, false_and, ↓reduceIte, add_zero]
        split_ifs <;> simp
      · simp only [hi0, false_and, ↓reduceIte, zero_add]
        split_ifs <;> simp
    · intro i hi
      have h0' : i ≠ i₀ := fun h ↦ hi (h ▸ h0)
      have h1' : i ≠ i₁ := fun h ↦ hi (h ▸ h1)
      funext c
      rw [hΔ]
      simp [h0', h1']
    · rw [lineH_of_single a hdelta]
      have ha : ∀ k, a k = if k = i₀ then 1 else if k = i₁ then 1 else
          if k = C.partner e w i₀ then -2 else 0 := by
        intro k
        simp only [a, coord_child_child he h0, coord_child_child he h1, ← hp]
        by_cases hk0' : k = i₀
        · subst hk0'
          simp [h01, hk0i0.symm]
        · by_cases hk1' : k = i₁
          · subst hk1'
            simp [hk0', hk0i1.symm]
          · by_cases hkk : k = C.partner e w i₀
            · subst hkk
              simp [hk0i0, hk0i1]
            · simp [hk0', hk1', hkk]
      simp_rw [ha]
      have hs0 : ((C.vtxSign (C.child w i₀) : ℤ) : ℝ) =
          -((C.vtxSign (C.child w (C.partner e w i₀)) : ℤ) : ℝ) := by
        have := hdiag i₀ h0
        have h2 : (s (C.partner e w i₀) : ℝ) = -(s i₀ : ℝ) := by exact_mod_cast this
        have h' : (s i₀ : ℝ) = -(s (C.partner e w i₀) : ℝ) := by linarith
        exact h'
      have hs1 : ((C.vtxSign (C.child w i₁) : ℤ) : ℝ) =
          -((C.vtxSign (C.child w (C.partner e w i₀)) : ℤ) : ℝ) := by
        have := hdiag i₁ h1
        rw [← hp] at this
        have h2 : (s (C.partner e w i₀) : ℝ) = -(s i₁ : ℝ) := by exact_mod_cast this
        have h' : (s i₁ : ℝ) = -(s (C.partner e w i₀) : ℝ) := by linarith
        exact h'
      have key : -∑ k, ((C.vtxSign (C.child w k) : ℤ) : ℝ) *
          (((if k = i₀ then 1 else if k = i₁ then 1 else
            if k = C.partner e w i₀ then -2 else 0 : ℤ)) : ℝ) ^ 2 =
          -(2 * ((C.vtxSign (C.child w (C.partner e w i₀)) : ℤ) : ℝ)) := by
        rw [← add_sum_erase _ _ (mem_univ i₀), ← add_sum_erase _ _
          (mem_erase.mpr ⟨Ne.symm h01, mem_univ i₁⟩), ← add_sum_erase _ _
          (mem_erase.mpr ⟨hk0i1, mem_erase.mpr ⟨hk0i0, mem_univ (C.partner e w i₀)⟩⟩)]
        rw [sum_eq_zero fun k hk ↦ by
          obtain ⟨hk1, hk2⟩ := mem_erase.mp hk
          obtain ⟨hk3, hk4⟩ := mem_erase.mp hk2
          obtain ⟨hk5, -⟩ := mem_erase.mp hk4
          simp [hk1, hk3, hk5]]
        simp only [↓reduceIte, Ne.symm h01, hk0i0, hk0i1, Int.cast_one, one_pow, mul_one]
        rw [hs0, hs1]
        push_cast
        ring
      rw [key, abs_neg, abs_mul, abs_units_cast]
      norm_num

/-! ### Degenerate nodes -/

theorem lineDelta_unitDir_of_free (he : e ∈ C.compatibleOrders) {w : C.Node} {i₀ : Fin 5}
    (hi : C.child w i₀ ∈ C.freeSet (C.edgeEnum e)) (c₀ : Fin d) (k : Fin 5) :
    C.lineDelta e w (unitDir i₀ c₀) k =
      (if k = i₀ then 1 else if k = C.partner e w i₀ then -1 else 0) • Pi.single c₀ 1 := by
  rw [lineDelta_unitDir, coord_child_child he hi]

theorem lineH_unitDir_of_deg (he : e ∈ C.compatibleOrders) {w : C.Node} (hdeg : C.IsDeg e w)
    {i₀ : Fin 5} (hi : C.child w i₀ ∈ C.freeSet (C.edgeEnum e)) (c₀ : Fin d) :
    C.lineH e w (unitDir i₀ c₀) = 0 := by
  rw [lineH_of_single _ (lineDelta_unitDir_of_free he hi c₀)]
  have hp := (partner_spec he hi).1
  rw [← add_sum_erase _ _ (mem_univ i₀), ← add_sum_erase _ _
    (mem_erase.mpr ⟨hp, mem_univ (C.partner e w i₀)⟩)]
  rw [sum_eq_zero fun k hk ↦ by
    obtain ⟨hk1, hk2⟩ := (mem_erase.mp hk).imp_right mem_erase.mp
    simp [hk1, hk2.1]]
  have hs : ((C.vtxSign (C.child w (C.partner e w i₀)) : ℤ) : ℝ) =
      -((C.vtxSign (C.child w i₀) : ℤ) : ℝ) := by exact_mod_cast hdeg.2 i₀ hi
  simp only [↓reduceIte, hp, Int.cast_one, one_pow, mul_one, Int.cast_neg, even_two,
    Even.neg_pow, add_zero, hs]
  ring

theorem lineB_unitDir_of_deg (he : e ∈ C.compatibleOrders) (L : ℝ) {w : C.Node}
    (hdeg : C.IsDeg e w) {i₀ : Fin 5} (hi : C.child w i₀ ∈ C.freeSet (C.edgeEnum e))
    (c₀ : Fin d) (X : C.Vtx → Fin d → ℤ) :
    C.lineB e L w (unitDir i₀ c₀) X =
      -2 * ((C.vtxSign (C.child w i₀) : ℤ) : ℝ) * ((C.mismatch e X w i₀ c₀ : ℝ) / L) := by
  rw [lineB_of_single L _ (lineDelta_unitDir_of_free he hi c₀)]
  have hp := (partner_spec he hi).1
  rw [← add_sum_erase _ _ (mem_univ i₀), ← add_sum_erase _ _
    (mem_erase.mpr ⟨hp, mem_univ (C.partner e w i₀)⟩)]
  rw [sum_eq_zero fun k hk ↦ by
    obtain ⟨hk1, hk2⟩ := (mem_erase.mp hk).imp_right mem_erase.mp
    simp [hk1, hk2.1]]
  have hs : ((C.vtxSign (C.child w (C.partner e w i₀)) : ℤ) : ℝ) =
      -((C.vtxSign (C.child w i₀) : ℤ) : ℝ) := by exact_mod_cast hdeg.2 i₀ hi
  simp only [↓reduceIte, hp, Int.cast_one, mul_one, Int.cast_neg, mul_neg, add_zero, hs,
    mismatch, Pi.add_apply, Int.cast_add]
  ring

/-- For a degenerate node, the mismatch does not depend on the group variable of the node. -/
theorem mismatch_add_grpVec (he : e ∈ C.compatibleOrders) {w : C.Node} (hdeg : C.IsDeg e w)
    {i : Fin 5} (hi : C.child w i ∈ C.freeSet (C.edgeEnum e)) (X : C.Vtx → Fin d → ℤ)
    (z : Fin 5 → Fin d → ℤ) : C.mismatch e (X + C.grpVec w z) w i = C.mismatch e X w i := by
  classical
  have hk := (partner_spec he hi).2.1
  have hfilt : (univ.filter fun i' ↦ C.child w i' ∈ C.freeSet (C.edgeEnum e) ∧
      C.partner e w i' = C.partner e w i) = {i} := by
    ext i'
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨hi', hp⟩
      by_contra hne
      exact hdeg.1 i' i hi' hi hne hp
    · rintro rfl
      exact ⟨hi, rfl⟩
  simp only [mismatch, coordWave_add, coordWave_grpVec_child_free hi,
    coordWave_grpVec_child_kept he hk, hfilt, sum_singleton]
  abel

theorem mismatch_congr {w : C.Node} {X Y : C.Vtx → Fin d → ℤ}
    (h : C.AgreeFrom e (e.symm w) X Y) (i : Fin 5) : C.mismatch e X w i = C.mismatch e Y w i := by
  simp only [mismatch, coordWave_child_congr h]

theorem isNeutral_congr (L ε : ℝ) {w : C.Node} {X Y : C.Vtx → Fin d → ℤ}
    (h : C.AgreeFrom e (e.symm w) X Y) : C.IsNeutral e L ε X w ↔ C.IsNeutral e L ε Y w := by
  simp only [IsNeutral, mismatch_congr h]

theorem isNeutral_add_grpVec (he : e ∈ C.compatibleOrders) (L ε : ℝ) {w : C.Node}
    (X : C.Vtx → Fin d → ℤ) (z : Fin 5 → Fin d → ℤ) :
    C.IsNeutral e L ε (X + C.grpVec w z) w ↔ C.IsNeutral e L ε X w := by
  constructor
  · rintro ⟨hdeg, h⟩
    exact ⟨hdeg, fun i hi ↦ by rw [← mismatch_add_grpVec he hdeg hi X z]; exact h i hi⟩
  · rintro ⟨hdeg, h⟩
    exact ⟨hdeg, fun i hi ↦ by rw [mismatch_add_grpVec he hdeg hi X z]; exact h i hi⟩

end Couple

end WaveTurbulence
