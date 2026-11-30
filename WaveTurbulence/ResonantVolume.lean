/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.ResonantProps

/-!
# Volumes of time domains and Lemma 5.3

The time domains of fully resonant couples and the library's form of Lemma 5.3,
`resonant_decoration_factorization_core` (the paper's statement is
`resonant_decoration_factorization` in `WaveTurbulence.Paper.Section5Resonant`). The statements
about fully resonant couples assume `C ∈ 𝒞_{n,n'}^{η,η',ι,ι'}` (couples of signed trees), as every
couple of the paper is.

* `LabelledTree.timeIntegral_one_eq_volPoly`: `|I_T(t)| = P_T(t)` for `t ≥ 0`.
* `Couple.coupleTerm_eq_volPoly_mul_resCoeff`: for fully resonant couples of signed trees the
  phases vanish and `J_C(ε^{-1}t, k) = P_C(t) \tilde J_C(k)`.
* `Couple.volPoly_eq_integral_sideTerm`: the product rule `P_C(t) = ∫₀ᵗ ∑_τ (τ-side term)` when
  `n(C) ≥ 1`.
* `sideTerm_resGlue`: the branching-side term of a glued couple is `∏_m P_{C_m}`; with the product
  rule this gives the time decomposition eq. (5.11).
* `fully_resonant_time_integral`: eq. (5.3), with the value `|𝕄(𝒩(C))| tⁿ/n!` of the time
  integral; `resonant_decoration_factorization_core`: Lemma 5.3, parts (a)–(e).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal ComplexConjugate
open MeasureTheory Filter Topology Set

set_option autoImplicit false

namespace WaveTurbulence

open LabelledTree Torus ResGlue

/-! ### The volume of the time domain of a tree -/

/-- `|I_T(t)| = P_T(t)` (`timeIntegral_node`, `timeIntegral_leaf`, induction). -/
theorem LabelledTree.timeIntegral_one_eq_volPoly (T : LabelledTree) {t : ℝ} (ht : 0 ≤ t) :
    T.timeIntegral (fun _ _ ↦ 1) t = (T.volPoly t : ℂ) := by
  induction T generalizing t with
  | leaf ι η =>
    rw [timeIntegral_leaf]
    simp [volPoly]
  | node ι η T₀ T₁ T₂ T₃ T₄ h₀ h₁ h₂ h₃ h₄ =>
    rw [timeIntegral_node ht (fun _ ↦ continuous_const) (fun _ _ ↦ by simp)]
    refine (intervalIntegral.integral_congr (g := fun s ↦
      ((T₀.volPoly s * T₁.volPoly s * T₂.volPoly s * T₃.volPoly s * T₄.volPoly s : ℝ) : ℂ))
      fun s hs ↦ ?_).trans ?_
    · rw [Set.uIcc_of_le ht] at hs
      rw [one_mul, Fin.prod_univ_five]
      change T₀.timeIntegral (fun _ _ ↦ 1) s * T₁.timeIntegral (fun _ _ ↦ 1) s *
        T₂.timeIntegral (fun _ _ ↦ 1) s * T₃.timeIntegral (fun _ _ ↦ 1) s *
        T₄.timeIntegral (fun _ _ ↦ 1) s = _
      rw [h₀ hs.1, h₁ hs.1, h₂ hs.1, h₃ hs.1, h₄ hs.1]
      push_cast
      ring
    · rw [intervalIntegral.integral_ofReal]
      rfl

/-! ### Derivatives of the volume polynomials -/

theorem LabelledTree.hasDerivAt_volPoly (T : LabelledTree) (t : ℝ) :
    HasDerivAt T.volPoly (T.volPolyDeriv t) t := by
  induction T generalizing t with
  | leaf ι η => exact hasDerivAt_const t (1 : ℝ)
  | node ι η T₀ T₁ T₂ T₃ T₄ h₀ h₁ h₂ h₃ h₄ =>
    have hc : ∀ T' : LabelledTree, (∀ t, HasDerivAt T'.volPoly (T'.volPolyDeriv t) t) →
        Continuous T'.volPoly := fun T' h ↦
      continuous_iff_continuousAt.mpr fun t ↦ (h t).continuousAt
    have hf : Continuous fun s ↦
        T₀.volPoly s * T₁.volPoly s * T₂.volPoly s * T₃.volPoly s * T₄.volPoly s :=
      ((((hc _ h₀).mul (hc _ h₁)).mul (hc _ h₂)).mul (hc _ h₃)).mul (hc _ h₄)
    exact intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

theorem LabelledTree.continuous_volPoly (T : LabelledTree) : Continuous T.volPoly :=
  continuous_iff_continuousAt.mpr fun t ↦ (T.hasDerivAt_volPoly t).continuousAt

theorem LabelledTree.continuous_volPolyDeriv (T : LabelledTree) : Continuous T.volPolyDeriv := by
  cases T with
  | leaf ι η => exact continuous_const
  | node ι η T₀ T₁ T₂ T₃ T₄ =>
    exact (((T₀.continuous_volPoly.mul T₁.continuous_volPoly).mul T₂.continuous_volPoly).mul
      T₃.continuous_volPoly).mul T₄.continuous_volPoly

theorem LabelledTree.volPoly_zero_of_numNodes_pos {T : LabelledTree} (h : 0 < T.numNodes) :
    T.volPoly 0 = 0 := by
  cases T with
  | leaf ι η => simp [numNodes] at h
  | node ι η T₀ T₁ T₂ T₃ T₄ => exact intervalIntegral.integral_same

/-! ### The product rule -/

/-- **Product rule on time-domain volumes**: `P_C(t) = ∫₀ᵗ ∑_τ (τ-side term)`, for every couple
with `n(C) ≥ 1` (a leaf side contributes `0`). -/
theorem Couple.volPoly_eq_integral_sideTerm (C : Couple) (hC : 0 < Fintype.card C.Node) (t : ℝ) :
    C.volPoly t = ∫ s in (0 : ℝ)..t, ∑ τ : Bool, C.sideTerm τ s := by
  have hderiv : ∀ s, HasDerivAt C.volPoly (∑ τ : Bool, C.sideTerm τ s) s := by
    intro s
    have h := (C.T.hasDerivAt_volPoly s).mul (C.T'.hasDerivAt_volPoly s)
    have e : C.volPoly = fun y ↦ C.T.volPoly y * C.T'.volPoly y := rfl
    rw [e, Fintype.sum_bool]
    convert h using 1
    simp only [Couple.sideTerm, Bool.cond_true, Bool.cond_false]
    ring
  have hcont : Continuous fun s ↦ ∑ τ : Bool, C.sideTerm τ s := by
    simp only [Fintype.sum_bool, Couple.sideTerm, Bool.cond_true, Bool.cond_false]
    exact (C.T.continuous_volPoly.mul C.T'.continuous_volPolyDeriv).add
      (C.T.continuous_volPolyDeriv.mul C.T'.continuous_volPoly)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
    (hcont.intervalIntegrable _ _)]
  have h0 : C.volPoly 0 = 0 := by
    rw [card_node_eq] at hC
    change C.T.volPoly 0 * C.T'.volPoly 0 = 0
    rcases Nat.eq_zero_or_pos C.T.numNodes with h | h
    · rw [volPoly_zero_of_numNodes_pos (show 0 < C.T'.numNodes by omega), mul_zero]
    · rw [volPoly_zero_of_numNodes_pos h, zero_mul]
  rw [h0, sub_zero]

/-! ### The side term of a glued couple -/

/-- The branching-side term of a glued couple is the product of the subcouple volumes. -/
theorem sideTerm_resGlue (τ : Bool) (ι : ℤˣ) (η η' : Fin 2) (j : Fin 6) (C : Fin 3 → Couple)
    (s : ℝ) : (resGlue τ ι η η' j C).sideTerm τ s = ∏ m, (C m).volPoly s := by
  have key : (∏ i : Fin 5, (subTree C (resPattern j i)).volPoly s) * (C 2).T'.volPoly s =
      ∏ m, (C m).volPoly s :=
    (prod_slots j fun x ↦ (subTree C x).volPoly s).trans (prod_slots_pair _)
  have hbr : ∀ (ιs : ℤˣ) (ηs : Fin 2), (resBranch ιs ηs j C).volPolyDeriv s =
      ∏ i : Fin 5, (subTree C (resPattern j i)).volPoly s := by
    intro ιs ηs
    rw [Fin.prod_univ_five]
    rfl
  cases τ with
  | false =>
    change (resBranch _ _ j C).volPolyDeriv s * (C 2).T'.volPoly s = _
    rw [hbr, key]
  | true =>
    change (C 2).T'.volPoly s * (resBranch _ _ j C).volPolyDeriv s = _
    rw [hbr, mul_comm, key]

/-! ### Vanishing phases and the volume of `I_C(t)` -/

namespace Couple

variable {C : Couple} {d : ℕ}

/-- `∫_{I_C(t)} 1 = P_C(t)` for `t ≥ 0`. -/
theorem setIntegral_one_timeDomain (C : Couple) {t : ℝ} (ht : 0 ≤ t) :
    ∫ _ in C.timeDomain t, (1 : ℂ) = (C.volPoly t : ℂ) := by
  have h := C.setIntegral_timeDomain_prod t fun _ _ ↦ 1
  simp only [Finset.prod_const_one] at h
  have h1 := C.T.timeIntegral_one_eq_volPoly ht
  have h2 := C.T'.timeIntegral_one_eq_volPoly ht
  simp only [timeIntegral, Finset.prod_const_one] at h1 h2
  rw [h, h1, h2, Couple.volPoly]
  push_cast
  rfl

/-- `∫_{I_C(t)} 1 = |𝕄(𝒩(C))| tⁿ/n!` for `t ≥ 0`. -/
theorem setIntegral_one_timeDomain_eq_card (C : Couple) {t : ℝ} (ht : 0 ≤ t) :
    ∫ _ in C.timeDomain t, (1 : ℂ) =
      (C.compatibleOrders.card : ℂ) / ((Fintype.card C.Node).factorial : ℂ) *
        (t : ℂ) ^ Fintype.card C.Node := by
  have hvol := C.volume_timeDomain t
  have hfac : ((Fintype.card C.Node).factorial : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos _).ne'
  have hfac' : ((Fintype.card C.Node).factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hV : volume (C.timeDomain t) = C.compatibleOrders.card * ENNReal.ofReal t ^
      Fintype.card C.Node / ((Fintype.card C.Node).factorial : ℝ≥0∞) := by
    rw [← hvol, ENNReal.mul_div_cancel_right hfac hfac']
  rw [setIntegral_const, measureReal_def, hV, ENNReal.toReal_div, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal ht, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  simp only [Complex.real_smul, mul_one]
  push_cast
  ring

/-- The phase factor of a fully resonant couple of signed trees is `1`. -/
theorem integral_phase_eq_one {n n' : ℕ} {η η' : Fin 2} {ι ι' : ℤˣ}
    (hCm : C ∈ couples n n' η η' ι ι') (hC : C.IsFullyResonant d) (ε L t : ℝ)
    (κ : C.Decoration d) :
    ∫ τ in C.timeDomain t, ∏ v : C.Node,
        Complex.exp (Complex.I * ((C.nodeSign v : ℤ) : ℂ) * (ε⁻¹ : ℂ) *
          (C.nodeResonance L κ v : ℂ) * τ v) = ∫ _ in C.timeDomain t, (1 : ℂ) := by
  have h0 : ∀ v, C.nodeResonance L κ v = 0 := fun v ↦
    nodeResonance_eq_zero_of_isResonant hCm.1 hCm.2 (hC v) L κ
  simp only [h0, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
    Finset.prod_const_one]

/-- `J_C(ε^{-1}t, k) = c \tilde J_C(k)` whenever the time integral is `c` for every decoration. -/
theorem coupleTerm_eq_mul_resCoeff (C : Couple) (ε L : ℝ) (Q : Fin 2 → Multiplier d)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) (t : ℝ) (k : Fin d → ℤ) (c : ℂ)
    (hc : ∀ κ : C.Decorations d k, ∫ τ in C.timeDomain t, ∏ v : C.Node,
      Complex.exp (Complex.I * ((C.nodeSign v : ℤ) : ℂ) * (ε⁻¹ : ℂ) *
        (C.nodeResonance L κ.1 v : ℂ) * τ v) = c) :
    C.coupleTerm ε L Q M t k = c * C.resCoeff L Q M k := by
  unfold coupleTerm resCoeff
  simp only [hc, Finset.prod_mul_distrib]
  have e1 : ∀ κ : C.Decorations d k,
      (∏ v : C.Node, C.nodeWeight L Q κ.1 v) * c *
          ∏ l : C.PosLeaf, M (C.leafColour l.1) (C.leafColour (C.σ l.1)) (freq L (κ.1 l)) =
        c * ((∏ v : C.Node, C.nodeWeight L Q κ.1 v) *
          ∏ l : C.PosLeaf, M (C.leafColour l.1) (C.leafColour (C.σ l.1)) (freq L (κ.1 l))) :=
    fun κ ↦ by ring
  have e2 : ∀ κ : C.Decorations d k,
      (∏ v : C.Node, ((C.nodeSign v : ℤ) : ℂ)) * (∏ v : C.Node, C.nodeWeight L Q κ.1 v) *
          ∏ l : C.PosLeaf, M (C.leafColour l.1) (C.leafColour (C.σ l.1)) (freq L (κ.1 l)) =
        (∏ v : C.Node, ((C.nodeSign v : ℤ) : ℂ)) * ((∏ v : C.Node, C.nodeWeight L Q κ.1 v) *
          ∏ l : C.PosLeaf, M (C.leafColour l.1) (C.leafColour (C.σ l.1)) (freq L (κ.1 l))) :=
    fun κ ↦ by ring
  simp only [e1, e2, tsum_mul_left]
  rw [div_pow, ← pow_mul]
  ring

end Couple

/-! ### Couple terms of fully resonant couples -/

/-- Volume form of eq. (5.3): for a fully resonant couple of signed trees and `t ≥ 0`,
`J_C(ε^{-1}t, k) = P_C(t) \tilde J_C(k)` (phases vanish; Fubini `setIntegral_timeDomain_prod`). -/
theorem Couple.coupleTerm_eq_volPoly_mul_resCoeff {d : ℕ} (C : Couple) {n n' : ℕ} {η η' : Fin 2}
    {ι ι' : ℤˣ} (hCm : C ∈ couples n n' η η' ι ι') (hC : C.IsFullyResonant d)
    (ε L : ℝ) (Q : Fin 2 → Multiplier d) (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {t : ℝ}
    (ht : 0 ≤ t) (k : Fin d → ℤ) :
    C.coupleTerm ε L Q M t k = (C.volPoly t : ℂ) * C.resCoeff L Q M k :=
  C.coupleTerm_eq_mul_resCoeff ε L Q M t k _ fun κ ↦
    (Couple.integral_phase_eq_one hCm hC ε L t κ.1).trans (C.setIntegral_one_timeDomain ht)

/-! ### The time identity eq. (5.3) -/

/-- **The time identity eq. (5.3)** of Lemma 5.3, with the value of the time integral for every
decoration: for every `t ≥ 0`, every `L`, `ε`, `k` and `κ ∈ 𝒟_k(C)`, for a fully resonant couple
of signed trees. -/
theorem fully_resonant_time_integral {d : ℕ} (C : Couple) {n n' : ℕ} {η η' : Fin 2}
    {ι ι' : ℤˣ} (hCm : C ∈ couples n n' η η' ι ι') (hC : C.IsFullyResonant d)
    (ε L : ℝ) (Q : Fin 2 → Multiplier d) (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {t : ℝ}
    (ht : 0 ≤ t) (k : Fin d → ℤ) :
    (∀ κ : C.Decorations d k,
      ∫ τ in C.timeDomain t, ∏ v : C.Node,
          Complex.exp (Complex.I * ((C.nodeSign v : ℤ) : ℂ) * (ε⁻¹ : ℂ) *
            (C.nodeResonance L κ.1 v : ℂ) * τ v) =
        (C.compatibleOrders.card : ℂ) / ((Fintype.card C.Node).factorial : ℂ) *
          (t : ℂ) ^ Fintype.card C.Node) ∧
    C.coupleTerm ε L Q M t k =
      (C.compatibleOrders.card : ℂ) * (t : ℂ) ^ Fintype.card C.Node /
          ((Fintype.card C.Node).factorial : ℂ) *
        ((-Complex.I) ^ Fintype.card C.Node * ((L : ℂ) ^ (2 * d * Fintype.card C.Node))⁻¹ *
          ∑' κ : C.Decorations d k,
            (∏ v : C.Node, ((C.nodeSign v : ℤ) : ℂ) * C.nodeWeight L Q κ.1 v) *
              ∏ l : C.PosLeaf, M (C.leafColour l.1) (C.leafColour (C.σ l.1))
                (freq L (κ.1 l))) := by
  have h1 : ∀ κ : C.Decorations d k,
      ∫ τ in C.timeDomain t, ∏ v : C.Node,
          Complex.exp (Complex.I * ((C.nodeSign v : ℤ) : ℂ) * (ε⁻¹ : ℂ) *
            (C.nodeResonance L κ.1 v : ℂ) * τ v) =
        (C.compatibleOrders.card : ℂ) / ((Fintype.card C.Node).factorial : ℂ) *
          (t : ℂ) ^ Fintype.card C.Node := fun κ ↦
    (Couple.integral_phase_eq_one hCm hC ε L t κ.1).trans
      (C.setIntegral_one_timeDomain_eq_card ht)
  refine ⟨h1, ?_⟩
  rw [C.coupleTerm_eq_mul_resCoeff ε L Q M t k _ h1, Couple.resCoeff]
  ring

/-! ### Lemma 5.3 -/

set_option linter.unusedVariables false in
/-- **Lemma 5.3, part (e)**: the time identity eq. (5.3), for every fully resonant couple of signed
trees and `t ≥ 0`. -/
theorem resonant_decoration_factorization_e {d : ℕ} {L : ℝ} (Q : Fin 2 → Multiplier d)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) :
    ∀ (C : Couple) {n n' : ℕ} {η η' : Fin 2} {ι ι' : ℤˣ} (hCm : C ∈ couples n n' η η' ι ι'),
      C.IsFullyResonant d → ∀ (ε t : ℝ), 0 ≤ t → ∀ k : Fin d → ℤ,
      C.coupleTerm ε L Q M t k =
        (C.compatibleOrders.card : ℂ) * (t : ℂ) ^ Fintype.card C.Node /
          ((Fintype.card C.Node).factorial : ℂ) * C.resCoeff L Q M k :=
  fun C _ _ _ _ _ _ hCm hC ε _ ht k ↦ (fully_resonant_time_integral C hCm hC ε L Q M ht k).2

set_option linter.unusedVariables false in
/-- **Lemma 5.3, library form.** (a) restriction to the three subcouples is a bijection of
decorations (eq. (5.6)), under which `K_C(r_C) = k` iff `K_{C₃}(r_{A₃}) = k_*`; the summation
variables `k₁, k₂` of eq. (5.5) are the right-root momenta `K_C(r_{A_i'})` of `C_i`; (b) the
branching-root coefficient is `Q_{ι_*}^{η_*}(p₁,…,p₅)` with the slot momenta `resSlots`, and it
equals the slice `ζ` given by the case distinction of eq. (5.5); (c) the zero-order values
eq. (5.4); (d) the factorization eq. (5.5); (e) the time identity eq. (5.3), for every fully
resonant couple of signed trees and `t ≥ 0`. Statements (a), (b), (d) hold for arbitrary
subcouples. -/
theorem resonant_decoration_factorization_core {d : ℕ} {L : ℝ} (hL : 0 < L)
    (Q : Fin 2 → Multiplier d) (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {R : ℝ}
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) :
    -- (a)
    (∀ (τ : Bool) (ι : ℤˣ) (η η' : Fin 2) (j : Fin 6) (C : Fin 3 → Couple),
      Function.Bijective (resGlueRestrict (d := d) τ ι η η' j C) ∧
      ∀ (κ : (resGlue τ ι η η' j C).Decoration d) (k : Fin d → ℤ),
        (resGlue τ ι η η' j C).nodeWaveLeft κ [] = k ↔
          (C 2).nodeWaveLeft (resGlueRestrict τ ι η η' j C κ 2) [] = kStar τ k) ∧
    -- (b)
    (∀ (τ : Bool) (ι : ℤˣ) (η η' : Fin 2) (j : Fin 6) (C : Fin 3 → Couple)
      (κ : (resGlue τ ι η η' j C).Decoration d),
      (resGlue τ ι η η' j C).nodeWeight L Q κ (resGlueRoot τ ι η η' j C) =
        signedMultiplier (Q (rootColour τ η η')) (rootSign τ ι) (fun i ↦ freq L
          (resSlots j ((C 0).nodeWaveRight (resGlueRestrict τ ι η η' j C κ 0) [])
            ((C 1).nodeWaveRight (resGlueRestrict τ ι η η' j C κ 1) [])
            ((C 2).nodeWaveLeft (resGlueRestrict τ ι η η' j C κ 2) []) i))) ∧
    (∀ (ηs : Fin 2) (ιs : ℤˣ) (j : Fin 6) (k₁ k₂ ks : Fin d → ℤ),
      signedMultiplier (Q ηs) ιs (fun i ↦ freq L (resSlots j k₁ k₂ ks i)) =
        resLookup L Q ηs ιs j k₁ k₂ ks) ∧
    -- (c)
    (∀ (ι : ℤˣ) (η η' : Fin 2), ∀ C ∈ resonantFinset d 0 ι (-ι) η η', ∀ k : Fin d → ℤ,
      C.resCoeff L Q M k = if ι = 1 then M η η' (freq L k) else M η' η (freq L (-k))) ∧
    -- (d)
    (∀ (τ : Bool) (ι : ℤˣ) (η η' : Fin 2) (j : Fin 6) (C : Fin 3 → Couple) (k : Fin d → ℤ),
      (resGlue τ ι η η' j C).resCoeff L Q M k =
        -Complex.I * ((rootSign τ ι : ℤ) : ℂ) * ((L : ℂ) ^ (2 * d))⁻¹ *
          ∑' q : (Fin d → ℤ) × (Fin d → ℤ),
            signedMultiplier (Q (rootColour τ η η')) (rootSign τ ι)
                (fun i ↦ freq L (resSlots j q.1 q.2 (kStar τ k) i)) *
              (C 0).resCoeff L Q M (-q.1) * (C 1).resCoeff L Q M (-q.2) *
              (C 2).resCoeff L Q M (kStar τ k)) ∧
    -- (e)
    (∀ (C : Couple) {n n' : ℕ} {η η' : Fin 2} {ι ι' : ℤˣ} (hCm : C ∈ couples n n' η η' ι ι'),
      C.IsFullyResonant d → ∀ (ε t : ℝ), 0 ≤ t → ∀ k : Fin d → ℤ,
      C.coupleTerm ε L Q M t k =
        (C.compatibleOrders.card : ℂ) * (t : ℂ) ^ Fintype.card C.Node /
          ((Fintype.card C.Node).factorial : ℂ) * C.resCoeff L Q M k) :=
  ⟨resonant_decoration_factorization_a, (resonant_decoration_factorization_b Q).1,
    (resonant_decoration_factorization_b Q).2, resonant_decoration_factorization_c Q M,
    resonant_decoration_factorization_d hL Q M hM, resonant_decoration_factorization_e Q M⟩

end WaveTurbulence
