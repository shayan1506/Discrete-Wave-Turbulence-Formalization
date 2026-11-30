/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.ResonantRecursion
public import WaveTurbulence.ResonantSymmetry

/-!
# Proposition 5.4: the zero order and the support of `ρ_{L,n}`

The first claim and the support claim of Proposition 5.4:
* `ρ_{L,0} = M|_{ℤ_L^d}` (`resTriple_zero`): `Res_0(+, η, η')` is the single couple
  `((⊥,+,η), (⊥,-,η'))`, whose couple term is `M^{η,η'}(k)` for every `t`;
* `ρ_{L,n}(t)` is supported in `B_R(0) ∩ ℤ_L^d` (`latSupported_resTriple`): the root wave number
  of a fully resonant couple of signed trees is `±` the decoration of a positive leaf
  (Lemma 5.1, through `exists_carried_leaf`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal ComplexConjugate
open MeasureTheory Filter Topology Set

set_option autoImplicit false

namespace WaveTurbulence

open LabelledTree Torus ResGlue

namespace Couple

variable {d : ℕ}

/-- For a fully resonant couple of signed trees the root wave number is `±` the decoration of a
positive leaf. -/
theorem exists_posLeaf_root {n n' : ℕ} {η η' : Fin 2} {ι ι' : ℤˣ} {C : Couple}
    (hCm : C ∈ couples n n' η η' ι ι') (hC : C.IsFullyResonant d) (L : ℝ)
    (κ : C.Decoration d) :
    ∃ p : C.PosLeaf, sqNorm (freq L (κ p)) = sqNorm (freq L (C.nodeWaveLeft κ [])) := by
  obtain ⟨ℓ, -, -, hm⟩ := exists_carried_leaf hCm C.rootL (fun μ _ ↦ hC μ)
  have h1 : C.momentum d C.rootL (fun m j ↦ (κ m j : ℝ)) =
      C.momentum d (C.leafVtx ℓ) (fun m j ↦ (κ m j : ℝ)) := by rw [hm]
  have e1 : C.momentum d C.rootL (fun m j ↦ (κ m j : ℝ)) =
      fun j ↦ (C.nodeWaveLeft κ [] j : ℝ) := C.momentum_inl_apply d κ _
  have e2 : C.momentum d (C.leafVtx ℓ) (fun m j ↦ (κ m j : ℝ)) =
      fun j ↦ (C.leafWave κ ℓ j : ℝ) := by
    rw [momentum_leafVtx, leafMomentum_apply_cast]
  rw [e1, e2] at h1
  have hk : C.nodeWaveLeft κ [] = C.leafWave κ ℓ := funext fun j ↦ by exact_mod_cast congrFun h1 j
  refine ⟨C.posRep ℓ, ?_⟩
  rw [hk]
  unfold leafWave posRep
  split_ifs
  · rfl
  · rw [freq_neg, sqNorm_neg]

theorem coupleTerm_eq_zero_of_far {n n' : ℕ} {η η' : Fin 2} {ι ι' : ℤˣ} {C : Couple}
    (hCm : C ∈ couples n n' η η' ι ι') (hC : C.IsFullyResonant d) (ε L : ℝ)
    (Q : Fin 2 → Multiplier d) {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ} {R : ℝ}
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) (t : ℝ) {k : Fin d → ℤ}
    (hk : R ^ 2 < sqNorm (freq L k)) : C.coupleTerm ε L Q M t k = 0 := by
  unfold coupleTerm
  rw [mul_eq_zero]
  right
  refine (tsum_congr fun κ ↦ ?_).trans tsum_zero
  obtain ⟨p, hp⟩ := exists_posLeaf_root hCm hC L κ.1
  rw [κ.2] at hp
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ p) (hM _ _ _ (hp ▸ hk)))

end Couple

theorem resonantCoeff_eq_zero_of_far {d : ℕ} (ε L : ℝ) (Q : Fin 2 → Multiplier d)
    {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ} {R : ℝ}
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) (n : ℕ) (ι : ℤˣ) (η η' : Fin 2) (t : ℝ)
    {k : Fin d → ℤ} (hk : R ^ 2 < sqNorm (freq L k)) :
    resonantCoeff d ε L Q M n ι η η' t k = 0 := by
  refine Finset.sum_eq_zero fun C hC ↦ ?_
  obtain ⟨⟨n₁, -, hCm⟩, hres⟩ := mem_resonantFinset.mp hC
  exact Couple.coupleTerm_eq_zero_of_far hCm hres ε L Q hM t hk

/-- **Support in `B_R(0) ∩ ℤ_L^d`** (Proposition 5.4). -/
theorem latSupported_resTriple {d : ℕ} (ε L : ℝ) (Q : Fin 2 → Multiplier d)
    {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ} {R : ℝ}
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) (n : ℕ) (t : ℝ) :
    LatSupported L R (resTriple d ε L Q M n t) := fun _ hk ↦
  ⟨fun η ↦ resonantCoeff_eq_zero_of_far ε L Q hM n 1 η η t hk,
    resonantCoeff_eq_zero_of_far ε L Q hM n 1 0 1 t hk⟩

/-! ### Zero order -/

theorem zeroCouple_mem {d : ℕ} (η η' : Fin 2) :
    TernTree.zeroCouple 1 η η' ∈ resonantFinset d 0 1 (-1) η η' := by
  refine mem_resonantFinset.mpr ⟨⟨0, le_refl 0, IsTree.leaf _ _, IsTree.leaf _ _⟩, ?_⟩
  rintro (⟨v, hv⟩ | ⟨v, hv⟩) <;> simp [nodeSet, TernTree.zeroCouple] at hv

theorem eq_zeroCouple_of_mem {d : ℕ} {η η' : Fin 2} {C : Couple}
    (hC : C ∈ resonantFinset d 0 1 (-1) η η') : C = TernTree.zeroCouple 1 η η' := by
  obtain ⟨⟨n₁, hn₁, hT, hT'⟩, -⟩ := mem_resonantFinset.mp hC
  obtain rfl : n₁ = 0 := by omega
  rw [mem_trees_zero] at hT hT'
  obtain ⟨T, T', σ, hσ⟩ := C
  dsimp only at hT hT'
  subst hT hT'
  set C₀ : Couple := ⟨LabelledTree.leaf 1 η, LabelledTree.leaf (-1) η', σ, hσ⟩ with hC₀
  have hsignl : ∀ l : ↥(LabelledTree.leaf (1 : ℤˣ) η).leafSet,
      coupleLeafSign (T := C₀.T) (T' := C₀.T') (Sum.inl l) = 1 :=
    fun l ↦ TernTree.signAt_leaf 1 η l.1
  have hsignr : ∀ l : ↥(LabelledTree.leaf (-1 : ℤˣ) η').leafSet,
      coupleLeafSign (T := C₀.T) (T' := C₀.T') (Sum.inr l) = -1 :=
    fun l ↦ TernTree.signAt_leaf (-1) η' l.1
  have hl : ∀ l, σ (Sum.inl l) = Sum.inr (leaf₀ (-1) η') := by
    intro l
    have hs := C₀.sign_σ (Sum.inl l)
    rcases h : C₀.σ (Sum.inl l) with x | x
    · rw [h, hsignl, hsignl] at hs
      exact absurd hs (by decide)
    · rw [show σ (Sum.inl l) = Sum.inr x from h]
      exact congrArg Sum.inr (Subsingleton.elim x _)
  have hr : ∀ r, σ (Sum.inr r) = Sum.inl (leaf₀ 1 η) := by
    intro r
    have := C₀.σ_involutive (Sum.inl (leaf₀ 1 η))
    change σ (σ (Sum.inl (leaf₀ 1 η))) = _ at this
    rw [hl, Subsingleton.elim (leaf₀ (-1) η') r] at this
    exact this
  have hσeq : σ = TernTree.zeroSwap 1 η η' := by
    funext x
    rcases x with l | r
    · rw [hl]
      change (Sum.inr (leaf₀ (-1) η') : CoupleLeaf (LabelledTree.leaf 1 η)
        (LabelledTree.leaf (-1) η')) = Sum.inr ⟨l.1, l.2⟩
      exact congrArg Sum.inr (Subsingleton.elim _ _)
    · rw [hr]
      change (Sum.inl (leaf₀ 1 η) : CoupleLeaf (LabelledTree.leaf 1 η)
        (LabelledTree.leaf (-1) η')) = Sum.inl ⟨r.1, r.2⟩
      exact congrArg Sum.inl (Subsingleton.elim _ _)
  subst hσeq
  rfl

theorem coupleTerm_zeroCouple {d : ℕ} (ε L : ℝ) (Q : Fin 2 → Multiplier d)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) (η η' : Fin 2) (t : ℝ) (k : Fin d → ℤ) :
    (TernTree.zeroCouple 1 η η').coupleTerm ε L Q M t k = M η η' (freq L k) := by
  have hE : IsEmpty (TernTree.zeroCouple 1 η η').Node := by
    refine ⟨fun v ↦ ?_⟩
    rcases v with ⟨v, hv⟩ | ⟨v, hv⟩ <;> simp [nodeSet, TernTree.zeroCouple] at hv
  have hint : ∀ κ : (TernTree.zeroCouple 1 η η').Decorations d k,
      ∫ τ in (TernTree.zeroCouple 1 η η').timeDomain t, ∏ v : (TernTree.zeroCouple 1 η η').Node,
        Complex.exp (Complex.I * (((TernTree.zeroCouple 1 η η').nodeSign v : ℤ) : ℂ) * (ε⁻¹ : ℂ) *
          ((TernTree.zeroCouple 1 η η').nodeResonance L κ.1 v : ℂ) * τ v) = 1 := by
    intro κ
    have h := (TernTree.zeroCouple 1 η η').setIntegral_timeDomain_prod t fun _ _ ↦ (1 : ℂ)
    simp only [Finset.prod_const_one] at h
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    rw [h]
    have e : ∀ (ι : ℤˣ) (η : Fin 2), ∫ _ in (LabelledTree.leaf ι η).timeDomain t, (1 : ℂ) = 1 :=
      fun ι η ↦ by
        have := timeIntegral_leaf ι η (fun _ _ ↦ (1 : ℂ)) t
        simp only [timeIntegral, Finset.prod_const_one] at this
        exact this
    rw [show (TernTree.zeroCouple 1 η η').T = LabelledTree.leaf 1 η from rfl,
      show (TernTree.zeroCouple 1 η η').T' = LabelledTree.leaf (-1) η' from rfl, e, e, one_mul]
  rw [Couple.coupleTerm_eq_mul_resCoeff _ ε L Q M t k 1 hint, one_mul,
    resonant_decoration_factorization_c Q M 1 η η' _ (zeroCouple_mem η η') k, ite_eq_left rfl]

/-- **`ρ_{L,0} = M|_{ℤ_L^d}`** (Proposition 5.4). -/
theorem resTriple_zero {d : ℕ} (ε L : ℝ) (Q : Fin 2 → Multiplier d)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) (t : ℝ) :
    resTriple d ε L Q M 0 t = latInit L M := by
  have h : ∀ (η η' : Fin 2) (k : Fin d → ℤ),
      resonantCoeff d ε L Q M 0 1 η η' t k = M η η' (freq L k) := by
    intro η η' k
    unfold resonantCoeff
    rw [Finset.sum_eq_single_of_mem _ (zeroCouple_mem η η') fun C hC hne ↦
      absurd (eq_zeroCouple_of_mem hC) hne]
    exact coupleTerm_zeroCouple ε L Q M η η' t k
  unfold resTriple latInit
  simp only [h]

end WaveTurbulence
