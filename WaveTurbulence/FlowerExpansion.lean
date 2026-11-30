/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.FlowerTrees

/-!
# Proposition 3.20: the flower-tree expansion of `𝓛^n`

Proposition 3.20 (flower tree operator representation), eq. (3.50).

* `signedFlowerIterate_eq_sum`: `𝓛^n(v)^{η,ι} = ∑_{T ∈ (𝒯_n^{ι,η})^𝔣} J^𝔣_T` on `[0, tEnd]`, for `v`
  continuous on `[0, tEnd]`. It is proved by induction on `n` simultaneously for all `(η, ι)`, using
  the conjugation relation (2.3) and multilinearity in a distinguished slot;
* continuity of `J^𝔣_T` and of the iterates `𝓛^n v` on `[0, tEnd]`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree Finset MeasureTheory Torus WienerAlgebra

variable {d : ℕ} {L : ℝ} [Fact (0 < L)]
variable (ε : ℝ) (Q : Fin 2 → Multiplier d) (fIni : Fin 2 → WienerAlgebra d L)

/-! ### Signed conjugation: sums, integrals, the signed operator -/

namespace WienerAlgebra

/-- `(∑ F_a)^ι = ∑ F_a^ι`. -/
theorem signConjugate_finsetSum {α : Type*} (ι : ℤˣ) (s : Finset α)
    (F : α → WienerAlgebra d L) :
    signConjugate ι (∑ a ∈ s, F a) = ∑ a ∈ s, signConjugate ι (F a) := by
  rcases Int.units_eq_one_or ι with rfl | rfl
  · simp
  · simp [conjugate_sum]

/-- `(∫_a^b F)^ι = ∫_a^b F^ι` (no integrability needed). -/
theorem signConjugate_intervalIntegral (ι : ℤˣ) (F : ℝ → WienerAlgebra d L) (a b : ℝ) :
    signConjugate ι (∫ τ in a..b, F τ) = ∫ τ in a..b, signConjugate ι (F τ) := by
  rcases Int.units_eq_one_or ι with rfl | rfl
  · simp
  · simp only [signConjugate_neg_one]
    exact conjugate_intervalIntegral F a b

end WienerAlgebra

/-- `(C^{η,+}(τ, g))^ι = C^{η,ι}(τ, g^ι)` (eq. (2.3)). -/
theorem signConjugate_signedOperator_one (η : Fin 2) (ι : ℤˣ) (τ : ℝ)
    (g : Fin 5 → WienerAlgebra d L) :
    signConjugate ι (signedOperator ε Q η 1 τ g) =
      signedOperator ε Q η ι τ fun j ↦ signConjugate ι (g j) := by
  rcases Int.units_eq_one_or ι with rfl | rfl
  · simp
  · simp only [signConjugate_neg_one]
    exact conjugate_signedOperator ε Q 1 τ g

theorem childSign_eq_mul (ι : ℤˣ) (j : Fin 5) : childSign ι j = ι * childSign 1 j := by
  fin_cases j <;> simp [childSign]

/-- `(\tilde C^η(τ, f))^ι = C^{η,ι}(τ, (f_j^{η_j})^{ι_j})` with the child labels
`ι_j = childSign ι j`, `η_j = childColour η j`. -/
theorem signConjugate_flowerOperator (η : Fin 2) (ι : ℤˣ) (τ : ℝ)
    (f : Fin 5 → Fin 2 → WienerAlgebra d L) :
    signConjugate ι (flowerOperator ε Q η τ f) =
      signedOperator ε Q η ι τ fun j ↦ signConjugate (childSign ι j) (f j (childColour η j)) := by
  have h : flowerOperator ε Q η τ f = signedOperator ε Q η 1 τ fun j ↦
      signConjugate (childSign 1 j) (f j (childColour η j)) := by
    unfold flowerOperator
    congr 1
    funext j
    fin_cases j <;> simp [childSign, childColour]
  rw [h, signConjugate_signedOperator_one]
  congr 1
  funext j
  rw [signConjugate_signConjugate, ← childSign_eq_mul]

/-! ### Multilinear expansion with a distinguished slot -/

/-- Expanding the slots `j ≠ i` of `C^{η,ι}` (slot `i` fixed). -/
theorem signedOperator_dite_sum_right (η : Fin 2) (ι : ℤˣ) (τ : ℝ) (i : Fin 5)
    (x : WienerAlgebra d L) {β : {j : Fin 5 // j ≠ i} → Type*} [∀ j, Fintype (β j)]
    (g : (j : {j : Fin 5 // j ≠ i}) → β j → WienerAlgebra d L) :
    signedOperator ε Q η ι τ (fun j ↦ if h : j = i then x else ∑ b, g ⟨j, h⟩ b) =
      ∑ T : (j : {j : Fin 5 // j ≠ i}) → β j,
        signedOperator ε Q η ι τ (fun j ↦ if h : j = i then x else g ⟨j, h⟩ (T ⟨j, h⟩)) := by
  have key : signedOperator ε Q η ι τ (fun j ↦ if h : j ≠ i then ∑ b, g ⟨j, h⟩ b else x) =
      ∑ T : (j : {j : Fin 5 // j ≠ i}) → β j,
        signedOperator ε Q η ι τ (fun j ↦ if h : j ≠ i then g ⟨j, h⟩ (T ⟨j, h⟩) else x) :=
    ((signedOperatorML ε Q η ι τ).domDomRestrict (fun j ↦ j ≠ i) (fun _ ↦ x)).map_sum g
  have e : ∀ (y : (j : {j : Fin 5 // j ≠ i}) → WienerAlgebra d L),
      (fun j ↦ if h : j = i then x else y ⟨j, h⟩) = fun j ↦ if h : j ≠ i then y ⟨j, h⟩ else x := by
    intro y
    funext j
    by_cases h : j = i
    · subst h
      simp
    · simp [h]
  rw [e fun j ↦ ∑ b, g j b, key]
  exact Finset.sum_congr rfl fun T _ ↦ by rw [e fun j ↦ g j (T j)]

/-- Linearity of `C^{η,ι}` in the distinguished slot `i`. -/
theorem signedOperator_dite_sum_left (η : Fin 2) (ι : ℤˣ) (τ : ℝ) (i : Fin 5) {α : Type*}
    (s : Finset α) (x : α → WienerAlgebra d L)
    (y : {j : Fin 5 // j ≠ i} → WienerAlgebra d L) :
    signedOperator ε Q η ι τ (fun j ↦ if h : j = i then ∑ a ∈ s, x a else y ⟨j, h⟩) =
      ∑ a ∈ s, signedOperator ε Q η ι τ (fun j ↦ if h : j = i then x a else y ⟨j, h⟩) := by
  have hu : ∀ z : WienerAlgebra d L, (fun j ↦ if h : j = i then z else y ⟨j, h⟩) =
      Function.update (fun j ↦ if h : j = i then 0 else y ⟨j, h⟩) i z := by
    intro z
    funext j
    by_cases h : j = i
    · subst h
      simp
    · simp [h]
  have key : signedOperator ε Q η ι τ
      (Function.update (fun j ↦ if h : j = i then 0 else y ⟨j, h⟩) i (∑ a ∈ s, x a)) =
      ∑ a ∈ s, signedOperator ε Q η ι τ
        (Function.update (fun j ↦ if h : j = i then 0 else y ⟨j, h⟩) i (x a)) :=
    (signedOperatorML ε Q η ι τ).map_update_sum s i x _
  rw [hu (∑ a ∈ s, x a), key]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [hu (x a)]

/-- Full expansion: slot `i` carries `∑_a x_a`, slot `j ≠ i` carries `∑_b g_j(b)`. -/
theorem signedOperator_dite_sum_sum (η : Fin 2) (ι : ℤˣ) (τ : ℝ) (i : Fin 5) {α : Type*}
    [Fintype α] (x : α → WienerAlgebra d L) {β : {j : Fin 5 // j ≠ i} → Type*}
    [∀ j, Fintype (β j)] (g : (j : {j : Fin 5 // j ≠ i}) → β j → WienerAlgebra d L) :
    signedOperator ε Q η ι τ (fun j ↦ if h : j = i then ∑ a, x a else ∑ b, g ⟨j, h⟩ b) =
      ∑ a, ∑ T : (j : {j : Fin 5 // j ≠ i}) → β j,
        signedOperator ε Q η ι τ (fun j ↦ if h : j = i then x a else g ⟨j, h⟩ (T ⟨j, h⟩)) := by
  rw [signedOperator_dite_sum_right]
  refine (Finset.sum_congr rfl fun T _ ↦ ?_).trans Finset.sum_comm
  exact signedOperator_dite_sum_left ε Q η ι τ i univ x fun j ↦ g j (T j)

/-! ### Continuity of `J^𝔣_T` -/

theorem ContinuousOn.signedOperator' (η : Fin 2) (ι : ℤˣ) {X : Type*} [TopologicalSpace X]
    {s : Set X} {τ : X → ℝ} {g : X → Fin 5 → WienerAlgebra d L} (hτ : ContinuousOn τ s)
    (hg : ContinuousOn g s) :
    ContinuousOn (fun x ↦ signedOperator ε Q η ι (τ x) (g x)) s :=
  (continuous_signedOperator ε Q η ι).comp_continuousOn (f := fun x ↦ (τ x, g x)) (hτ.prodMk hg)

/-- The Duhamel integrand of `J^𝔣_{•(…)}` is continuous on `[0, tEnd]` if `J^𝔣_F` is. -/
theorem continuousOn_flowerNodeIntegrand {N n : ℕ} {ι : ℤˣ} {η : Fin 2} {s : Set ℝ}
    {v : ℝ → Fin 2 → WienerAlgebra d L} (i : Fin 5)
    (F : FlowerTree N n (childSign ι i) (childColour η i))
    (T : (j : {j : Fin 5 // j ≠ i}) → ↥(treesLE N (childSign ι j) (childColour η j)))
    (hF : ContinuousOn (flowerTerm ε Q fIni v F) s) :
    ContinuousOn (fun τ ↦ signedOperator ε Q η ι τ fun j ↦
      if h : j = i then flowerTerm ε Q fIni v F τ else treeTermAux ε Q fIni (T ⟨j, h⟩).1 τ) s := by
  refine ContinuousOn.signedOperator' ε Q η ι continuousOn_id (continuousOn_pi.mpr fun j ↦ ?_)
  by_cases h : j = i
  · simp only [dite_eq_left h]
    exact hF
  · simp only [dite_eq_right h]
    exact (continuous_treeTermAux ε Q fIni _).continuousOn

/-- `t ↦ ∫_0^t g` is continuous on `[0, tEnd]` when `g` is. -/
theorem continuousOn_primitive_Icc_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {tEnd : ℝ} (hg : ContinuousOn g (Set.Icc 0 tEnd)) :
    ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..t, g τ) (Set.Icc 0 tEnd) := by
  rcases le_or_gt 0 tEnd with h0 | h0
  · rw [← Set.uIcc_of_le h0] at hg ⊢
    exact intervalIntegral.continuousOn_primitive_interval hg.integrableOn_uIcc
  · rw [Set.Icc_eq_empty (not_le.mpr h0)]
    exact continuousOn_empty _

/-- `t ↦ J^𝔣_T(t)` is continuous on `[0, tEnd]` when `v` is. -/
theorem continuousOn_flowerTerm {N : ℕ} {tEnd : ℝ} {v : ℝ → Fin 2 → WienerAlgebra d L}
    (hv : ContinuousOn v (Set.Icc 0 tEnd)) {n : ℕ} {ι : ℤˣ} {η : Fin 2}
    (F : FlowerTree N n ι η) :
    ContinuousOn (flowerTerm ε Q fIni v F) (Set.Icc 0 tEnd) := by
  induction F with
  | flower ι η =>
    exact (continuous_signConjugate ι).comp_continuousOn
      ((continuous_apply η).comp_continuousOn hv)
  | node i F T ih =>
    have h : flowerTerm ε Q fIni v (FlowerTree.node i F T) = fun t ↦
        ∫ τ in (0 : ℝ)..t, signedOperator ε Q _ _ τ fun j ↦
          if h : j = i then flowerTerm ε Q fIni v F τ else treeTermAux ε Q fIni (T ⟨j, h⟩).1 τ :=
      funext (flowerTerm_node ε Q fIni v i F T)
    rw [h]
    exact continuousOn_primitive_Icc_zero
      (continuousOn_flowerNodeIntegrand ε Q fIni i F T ih)

/-! ### Proposition 3.20 -/

/-- The inductive step of Proposition 3.20 (eq. (3.51)): if `w` satisfies eq. (3.50) at height `n`
in every child label, then `𝓛(w)` satisfies it at height `n + 1`. -/
theorem signConjugate_flowerLinear_eq_sum (N n : ℕ) {tEnd : ℝ}
    {v w : ℝ → Fin 2 → WienerAlgebra d L} (hv : ContinuousOn v (Set.Icc 0 tEnd)) (η : Fin 2)
    (ι : ℤˣ)
    (hw : ∀ i : Fin 5, ∀ τ ∈ Set.Icc 0 tEnd,
      signConjugate (childSign ι i) (w τ (childColour η i)) =
        ∑ F : FlowerTree N n (childSign ι i) (childColour η i), flowerTerm ε Q fIni v F τ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 tEnd) :
    signConjugate ι (flowerLinear ε Q fIni N w t η) =
      ∑ F : FlowerTree N (n + 1) ι η, flowerTerm ε Q fIni v F t := by
  have hsub : Set.uIcc 0 t ⊆ Set.Icc 0 tEnd := by
    rw [Set.uIcc_of_le ht.1]
    exact Set.Icc_subset_Icc le_rfl ht.2
  have hc : ∀ (i : Fin 5) (F : FlowerTree N n (childSign ι i) (childColour η i))
      (T : (j : {j : Fin 5 // j ≠ i}) → ↥(treesLE N (childSign ι j) (childColour η j))),
      ContinuousOn (fun τ ↦ signedOperator ε Q η ι τ fun j ↦
        if h : j = i then flowerTerm ε Q fIni v F τ else treeTermAux ε Q fIni (T ⟨j, h⟩).1 τ)
        (Set.Icc 0 tEnd) :=
    fun i F T ↦ continuousOn_flowerNodeIntegrand ε Q fIni i F T
      (continuousOn_flowerTerm ε Q fIni hv F)
  rw [FlowerTree.sum_succ]
  change signConjugate ι (∫ τ in (0 : ℝ)..t, ∑ i : Fin 5, flowerOperator ε Q η τ
    (Function.update (fun _ ↦ dysonPartialSum ε Q fIni N τ) i (w τ))) = _
  rw [signConjugate_intervalIntegral]
  rw [intervalIntegral.integral_congr (g := fun τ ↦ ∑ i : Fin 5,
    ∑ F : FlowerTree N n (childSign ι i) (childColour η i),
      ∑ T : (j : {j : Fin 5 // j ≠ i}) → ↥(treesLE N (childSign ι j) (childColour η j)),
        signedOperator ε Q η ι τ fun j ↦
          if h : j = i then flowerTerm ε Q fIni v F τ else treeTermAux ε Q fIni (T ⟨j, h⟩).1 τ)
    ?_]
  · rw [intervalIntegral.integral_finsetSum fun i _ ↦
      ((continuousOn_finsetSum _ fun F _ ↦ continuousOn_finsetSum _ fun T _ ↦
        hc i F T).mono hsub).intervalIntegrable]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun F _ ↦
      ((continuousOn_finsetSum _ fun T _ ↦ hc i F T).mono hsub).intervalIntegrable]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun T _ ↦ ((hc i F T).mono hsub).intervalIntegrable]
    rfl
  · intro τ hτ
    have hτ' := hsub hτ
    simp only [signConjugate_finsetSum, signConjugate_flowerOperator]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hslot : (fun j ↦ signConjugate (childSign ι j)
        (Function.update (fun _ ↦ dysonPartialSum ε Q fIni N τ) i (w τ) j (childColour η j))) =
        fun j ↦ if h : j = i then
          ∑ F : FlowerTree N n (childSign ι i) (childColour η i), flowerTerm ε Q fIni v F τ
        else ∑ T : ↥(treesLE N (childSign ι j) (childColour η j)), treeTermAux ε Q fIni T.1 τ := by
      funext j
      by_cases h : j = i
      · subst h
        rw [dite_eq_left rfl, Function.update_self]
        exact hw j τ hτ'
      · rw [dite_eq_right h, Function.update_of_ne h]
        exact signConjugate_dysonPartialSum_eq_sum ε Q fIni N _ _ τ
    rw [hslot]
    exact signedOperator_dite_sum_sum ε Q η ι τ i (fun F ↦ flowerTerm ε Q fIni v F τ)
      (β := fun j ↦ ↥(treesLE N (childSign ι j) (childColour η j)))
      (fun _ T ↦ treeTermAux ε Q fIni T.1 τ)

/-- **Proposition 3.20 (flower tree operator representation)**, eq. (3.50):
`𝓛^n(v)^{η,ι} = ∑_{T ∈ (𝒯_n^{ι,η})^𝔣} J^𝔣_T` on `[0, tEnd]`. -/
theorem signedFlowerIterate_eq_sum (N n : ℕ) (η : Fin 2) (ι : ℤˣ) {tEnd : ℝ}
    {v : ℝ → Fin 2 → WienerAlgebra d L} (hv : ContinuousOn v (Set.Icc 0 tEnd)) {t : ℝ}
    (ht : t ∈ Set.Icc 0 tEnd) :
    signedFlowerIterate ε Q fIni N n v η ι t =
      ∑ F : FlowerTree N n ι η, flowerTerm ε Q fIni v F t := by
  induction n generalizing η ι t with
  | zero =>
    rw [Fintype.sum_equiv (FlowerTree.equivZero ι η) _ (fun _ ↦ signConjugate ι (v t η))
      (by intro F; cases F; rfl)]
    simp only [univ_unique, sum_singleton]
    rfl
  | succ n ih =>
    change signConjugate ι ((flowerLinear ε Q fIni N)^[n + 1] v t η) = _
    rw [Function.iterate_succ_apply']
    exact signConjugate_flowerLinear_eq_sum ε Q fIni N n hv η ι
      (fun i τ hτ ↦ ih (childColour η i) (childSign ι i) hτ) ht

/-! ### Consequences: continuity of the flower iterates (for Proposition 3.21 and eq. (3.55)) -/

end WaveTurbulence
