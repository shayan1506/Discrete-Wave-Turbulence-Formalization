/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.CoupleExpectation
public import WaveTurbulence.CoupleTimeVolume
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Lemma 3.2: the elementary couple bound

`|J_C(ε^{-1}t, k)| ≤ Λ #𝕄(𝒩(C)) (Λt)ⁿ/n!` (eq. (3.1)) for every couple `C` with `n = n(C)` nodes
and every box size `L ≥ 1`, with `Λ` depending only on `d`, `R` and bounds on `Q^η`, `M^{η,η'}`
(`elementary_couple_bound`).

Ingredients of the proof:
* `|I_C(t)| = #𝕄(𝒩(C)) tⁿ/n!` (`Couple.volume_timeDomain`);
* `|ℒ(C)_+| = 2n+1` (`Couple.card_posLeaf`);
* the root constraint determines one leaf momentum from the remaining `2n`. Since `|ℒ(T)| = 4n₁+1`
  is odd, some positive leaf is paired with a leaf of the other tree (`Couple.exists_cross`);
* `#(B_R ∩ ℤ_L^d) ≤ ((2R + 3/L₀) L)^d` for `L ≥ L₀ > 0` (`card_ballFinset_le_of_le`).
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree Finset MeasureTheory

theorem LabelledTree.numLeaves_eq_four_mul_add_one (T : LabelledTree) :
    T.numLeaves = 4 * T.numNodes + 1 := by
  induction T with
  | leaf => rfl
  | node ι η T₀ T₁ T₂ T₃ T₄ h₀ h₁ h₂ h₃ h₄ =>
    simp only [numLeaves, numNodes, h₀, h₁, h₂, h₃, h₄]
    ring

/-! ### Signed couplings: counting -/

theorem IsSignedCoupling.of_sign_apply {α : Type*} {sgn : α → ℤˣ} {σ : α → α}
    (hinv : Function.Involutive σ) (hs : ∀ a, sgn (σ a) = -sgn a) : IsSignedCoupling sgn σ := by
  refine ⟨hinv, Set.ext fun y ↦ ⟨?_, fun hy ↦ ⟨σ y, ?_, hinv y⟩⟩⟩
  · rintro ⟨l, hl, rfl⟩
    simp only [Set.mem_ofPred_eq] at hl ⊢
    rw [hs, hl]
  · simp only [Set.mem_ofPred_eq] at hy ⊢
    rw [hs, hy, neg_neg]

/-- A signed coupling of a finite set halves it: `|α| = 2 |{sgn = 1}|`. -/
theorem IsSignedCoupling.card_eq {α : Type*} [Fintype α] {sgn : α → ℤˣ} {σ : α → α}
    (hσ : IsSignedCoupling sgn σ) :
    Fintype.card α = 2 * Fintype.card {a // sgn a = 1} := by
  classical
  have hneg : Fintype.card {a // sgn a = 1} = Fintype.card {a // ¬sgn a = 1} :=
    Fintype.card_congr
      { toFun := fun a ↦ ⟨σ a.1, by rw [hσ.sign_of_pos a.2]; decide⟩
        invFun := fun a ↦ ⟨σ a.1, hσ.sign_of_neg
          ((Int.units_eq_one_or (sgn a.1)).resolve_left a.2)⟩
        left_inv := fun a ↦ Subtype.ext (hσ.1 a.1)
        right_inv := fun a ↦ Subtype.ext (hσ.1 a.1) }
  rw [← Fintype.card_congr (Equiv.sumCompl fun a ↦ sgn a = 1), Fintype.card_sum, ← hneg]
  ring

namespace Couple

variable (C : Couple)

/-- `|ℒ(C)_+| = 2n(C) + 1`. -/
theorem card_posLeaf : Fintype.card C.PosLeaf = 2 * Fintype.card C.Node + 1 := by
  have h := (isCouplingMap_iff.mp C.isCouplingMap).card_eq
  have hL : Fintype.card (CoupleLeaf C.T C.T') = 4 * Fintype.card C.Node + 2 := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, card_leafSet, card_leafSet,
      numLeaves_eq_four_mul_add_one, numLeaves_eq_four_mul_add_one, Fintype.card_sum,
      Fintype.card_coe, Fintype.card_coe, card_nodeSet, card_nodeSet]
    ring
  change Fintype.card (CoupleLeaf C.T C.T') =
    2 * Fintype.card {l : CoupleLeaf C.T C.T' // coupleLeafSign l = 1} at h
  unfold PosLeaf
  omega

/-- Some positive leaf is paired with a leaf of the other tree. -/
theorem exists_cross : ∃ l : C.PosLeaf, (C.σ l.1).isLeft ≠ l.1.isLeft := by
  by_contra hcon
  simp only [not_exists, ne_eq, not_not] at hcon
  have hσ := isCouplingMap_iff.mp C.isCouplingMap
  -- `σ` preserves the two trees
  have hall : ∀ x, (C.σ x).isLeft = x.isLeft := by
    intro x
    rcases C.sign_eq_one_or_neg_one x with hx | hx
    · exact hcon ⟨x, hx⟩
    · have := hcon ⟨C.σ x, C.sign_σ_of_neg hx⟩
      simp only [C.σ_involutive x] at this
      exact this.symm
  have hinl : ∀ a, ∃ a', C.σ (Sum.inl a) = Sum.inl a' := by
    intro a
    have := hall (Sum.inl a)
    rcases h : C.σ (Sum.inl a) with a' | b'
    · exact ⟨a', rfl⟩
    · rw [h] at this
      simp at this
  choose σ₁ hσ₁ using hinl
  have hinv : Function.Involutive σ₁ := by
    intro a
    have h1 := hσ₁ (σ₁ a)
    rw [← hσ₁ a, C.σ_involutive] at h1
    exact (Sum.inl_injective h1).symm
  have hsg : ∀ a, C.T.signAt (σ₁ a).1 = -C.T.signAt a.1 := by
    intro a
    have := hσ.sign_apply (Sum.inl a)
    rw [hσ₁ a] at this
    exact this
  have hcard := (IsSignedCoupling.of_sign_apply (sgn := fun a : ↥C.T.leafSet ↦ C.T.signAt a.1)
    hinv hsg).card_eq
  rw [Fintype.card_coe, card_leafSet, numLeaves_eq_four_mul_add_one] at hcard
  omega

end Couple

/-! ### Counting the bounded decorations -/

section Counting

variable (C : Couple) {d : ℕ}

theorem Couple.leafWave_eq_of_eqOn (l₀ : C.PosLeaf) {κ κ' : C.Decoration d}
    (h : ∀ l, l ≠ l₀ → κ l = κ' l) {x : CoupleLeaf C.T C.T'} (hx : x ≠ l₀.1)
    (hσx : x ≠ C.σ l₀.1) : C.leafWave κ x = C.leafWave κ' x := by
  unfold Couple.leafWave
  split_ifs with hpos
  · exact h _ fun he ↦ hx (congrArg Subtype.val he)
  · rw [h _ fun he ↦ hσx (by rw [← congrArg Subtype.val he, C.σ_involutive])]

theorem Couple.nodeWaveLeft_root (κ : C.Decoration d) :
    C.nodeWaveLeft κ [] = ∑ l : ↥C.T.leafSet, C.leafWave κ (Sum.inl l) := by
  simp [Couple.nodeWaveLeft]

/-- **The root constraint fixes one leaf momentum**: two decorations in `𝒟_k(C)` that agree
off a cross-paired positive leaf `l₀` agree everywhere. -/
theorem Couple.eq_of_eqOn_cross {l₀ : C.PosLeaf} (hl₀ : (C.σ l₀.1).isLeft ≠ l₀.1.isLeft)
    {k : Fin d → ℤ} {κ κ' : C.Decorations d k} (h : ∀ l, l ≠ l₀ → κ.1 l = κ'.1 l) :
    κ = κ' := by
  have hroot : ∑ l : ↥C.T.leafSet, (C.leafWave κ.1 (Sum.inl l) - C.leafWave κ'.1 (Sum.inl l)) =
      0 := by
    rw [sum_sub_distrib, ← C.nodeWaveLeft_root, ← C.nodeWaveLeft_root, κ.2, κ'.2, sub_self]
  have hdiff : κ.1 l₀ - κ'.1 l₀ = 0 := by
    rcases hl : l₀.1 with a | b
    · -- `l₀` lies in the left tree, `σ l₀` in the right tree
      have hσ : (C.σ l₀.1).isLeft = false := by
        have h2 : l₀.1.isLeft = true := by rw [hl]; rfl
        cases h3 : (C.σ l₀.1).isLeft
        · rfl
        · exact absurd (h3.trans h2.symm) hl₀
      rw [sum_eq_single a] at hroot
      · rw [← hl, C.leafWave_pos, C.leafWave_pos] at hroot
        exact hroot
      · intro l _ hla
        rw [sub_eq_zero]
        refine C.leafWave_eq_of_eqOn l₀ h ?_ ?_
        · rw [hl]
          exact fun he ↦ hla (Sum.inl_injective he)
        · intro he
          rw [← he] at hσ
          simp at hσ
      · exact fun h' ↦ absurd (mem_univ a) h'
    · -- `l₀` lies in the right tree, `σ l₀` in the left tree
      obtain ⟨a, ha⟩ : ∃ a, C.σ l₀.1 = Sum.inl a := by
        rcases hσl : C.σ l₀.1 with a | b'
        · exact ⟨a, rfl⟩
        · rw [hσl, hl] at hl₀
          simp at hl₀
      rw [sum_eq_single a] at hroot
      · have h1 := C.leafWave_add_leafWave_σ κ.1 l₀.1
        have h2 := C.leafWave_add_leafWave_σ κ'.1 l₀.1
        rw [ha, C.leafWave_pos] at h1
        rw [ha, C.leafWave_pos] at h2
        rw [eq_neg_of_add_eq_zero_right h1, eq_neg_of_add_eq_zero_right h2] at hroot
        linear_combination -hroot
      · intro l _ hla
        rw [sub_eq_zero]
        refine C.leafWave_eq_of_eqOn l₀ h ?_ ?_
        · rw [hl]
          simp
        · rw [ha]
          exact fun he ↦ hla (Sum.inl_injective he)
      · exact fun h' ↦ absurd (mem_univ a) h'
  refine Subtype.ext (funext fun l ↦ ?_)
  by_cases hl : l = l₀
  · rw [hl]
    exact sub_eq_zero.mp hdiff
  · exact h l hl

/-- The decorations in `𝒟_k(C)` with all positive-leaf momenta in `B_R`. -/
def Couple.boundedDecos (L R : ℝ) (k : Fin d → ℤ) : Finset (C.Decorations d k) :=
  (Fintype.piFinset fun _ : C.PosLeaf ↦ ballFinset L R d).subtype
    fun κ ↦ C.nodeWaveLeft κ [] = k

theorem Couple.card_boundedDecos_le (L R : ℝ) (k : Fin d → ℤ) :
    (C.boundedDecos L R k).card ≤ (ballFinset L R d).card ^ (2 * Fintype.card C.Node) := by
  classical
  obtain ⟨l₀, hl₀⟩ := C.exists_cross
  let φ : C.Decorations d k → (↥{l : C.PosLeaf | l ≠ l₀} → Fin d → ℤ) := fun κ l ↦ κ.1 l.1
  have hmaps : ∀ κ ∈ C.boundedDecos L R k,
      φ κ ∈ Fintype.piFinset fun _ : ↥{l : C.PosLeaf | l ≠ l₀} ↦ ballFinset L R d := by
    intro κ hκ
    simp only [Couple.boundedDecos, mem_subtype, Fintype.mem_piFinset] at hκ
    exact Fintype.mem_piFinset.mpr fun l ↦ hκ l.1
  have hinj : Set.InjOn φ (C.boundedDecos L R k) := by
    intro κ _ κ' _ he
    refine C.eq_of_eqOn_cross hl₀ fun l hl ↦ ?_
    exact congrFun he ⟨l, hl⟩
  refine (card_le_card_of_injOn φ hmaps hinj).trans_eq ?_
  rw [Fintype.card_piFinset, prod_const, card_univ, Set.card_ne_eq, C.card_posLeaf]
  congr 1

/-- `#(B_R ∩ ℤ_L^d) ≤ ((2R + 3/L₀) L)^d` for `L ≥ L₀ > 0`. -/
theorem card_ballFinset_le_of_le {L₀ L R : ℝ} (hL₀ : 0 < L₀) (hL : L₀ ≤ L) (hR : 0 ≤ R) :
    ((ballFinset L R d).card : ℝ) ≤ ((2 * R + 3 / L₀) * L) ^ d := by
  have hsub : ballFinset L R d ⊆ Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-⌈R * L⌉) ⌈R * L⌉ :=
    filter_subset _ _
  have hc := card_le_card hsub
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc] at hc
  have hL0 : 0 < L := hL₀.trans_le hL
  have hN : ((⌈R * L⌉ + 1 - -⌈R * L⌉).toNat : ℝ) ≤ (2 * R + 3 / L₀) * L := by
    have h0 : 0 ≤ ⌈R * L⌉ := Int.ceil_nonneg (mul_nonneg hR hL0.le)
    rw [show ⌈R * L⌉ + 1 - -⌈R * L⌉ = 2 * ⌈R * L⌉ + 1 by ring]
    have hcast : (((2 * ⌈R * L⌉ + 1).toNat : ℕ) : ℝ) = ((2 * ⌈R * L⌉ + 1 : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    rw [hcast]
    push_cast
    have h1 := Int.ceil_lt_add_one (R * L)
    have h3 : 3 ≤ 3 / L₀ * L := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hL₀]
      linarith
    have h4 : (2 * R + 3 / L₀) * L = 2 * (R * L) + 3 / L₀ * L := by ring
    rw [h4]
    linarith
  calc ((ballFinset L R d).card : ℝ) ≤ (((⌈R * L⌉ + 1 - -⌈R * L⌉).toNat ^ d : ℕ) : ℝ) := by
        exact_mod_cast hc
    _ ≤ ((2 * R + 3 / L₀) * L) ^ d := by
        push_cast
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hN d

/-- `#(B_R ∩ ℤ_L^d) ≤ ((2R+3)L)^d` for `L ≥ 1`. -/
theorem card_ballFinset_le {L R : ℝ} (hL : 1 ≤ L) (hR : 0 ≤ R) :
    ((ballFinset L R d).card : ℝ) ≤ ((2 * R + 3) * L) ^ d := by
  simpa using card_ballFinset_le_of_le (d := d) one_pos hL hR

end Counting

/-! ### The estimate -/

section Estimate

variable (C : Couple) {d : ℕ}

theorem norm_exp_couplePhase (ε : ℝ) (σ : ℤˣ) (Ω τ : ℝ) :
    ‖Complex.exp (Complex.I * ((σ : ℤ) : ℂ) * (ε⁻¹ : ℂ) * (Ω : ℂ) * τ)‖ = 1 := by
  have h : Complex.I * ((σ : ℤ) : ℂ) * (ε⁻¹ : ℂ) * (Ω : ℂ) * τ =
      (((σ : ℤ) * ε⁻¹ * Ω * τ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

theorem norm_units_int_cast (σ : ℤˣ) : ‖((σ : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp

theorem Couple.volume_timeDomain_lt_top (t : ℝ) : volume (C.timeDomain t) < ⊤ := by
  have hsub : C.timeDomain t ⊆ Set.pi Set.univ fun _ : C.Node ↦ Set.Icc 0 t := by
    rw [C.timeDomain_eq_orderPolytope]
    exact fun τ hτ v _ ↦ hτ.1 v
  refine (measure_mono hsub).trans_lt ?_
  rw [volume_pi_pi]
  exact ENNReal.prod_lt_top fun _ _ ↦ measure_Icc_lt_top

/-- `|I_C(t)| = |𝕄(𝒩(C))| tⁿ/n!` as a real number. -/
theorem Couple.volume_real_timeDomain {t : ℝ} (ht : 0 ≤ t) :
    volume.real (C.timeDomain t) =
      C.compatibleOrders.card * t ^ Fintype.card C.Node / (Fintype.card C.Node).factorial := by
  have h := congrArg ENNReal.toReal (C.volume_timeDomain t)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal ht] at h
  simp only [ENNReal.toReal_natCast] at h
  rw [Measure.real, eq_div_iff (by positivity), h]

/-- The norm of a summand of `J_C`. -/
theorem Couple.norm_summand_le (ε L : ℝ) {Q : Fin 2 → Multiplier d} {BQ : ℝ}
    (hQ : ∀ η, ‖Q η‖ ≤ BQ) {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ} {BM : ℝ}
    (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM) (t : ℝ) (κ : C.Decoration d) :
    ‖(∏ v : C.Node, C.nodeWeight L Q κ v) *
        (∫ τ in C.timeDomain t, ∏ v : C.Node,
          Complex.exp (Complex.I * ((C.nodeSign v : ℤ) : ℂ) * (ε⁻¹ : ℂ) *
            (C.nodeResonance L κ v : ℂ) * τ v)) *
        ∏ l : C.PosLeaf, M (C.leafColour l.1) (C.leafColour (C.σ l.1)) (Torus.freq L (κ l))‖ ≤
      BQ ^ Fintype.card C.Node * volume.real (C.timeDomain t) * BM ^ Fintype.card C.PosLeaf := by
  rw [norm_mul, norm_mul, norm_prod, norm_prod]
  have h1 : ∏ v : C.Node, ‖C.nodeWeight L Q κ v‖ ≤ BQ ^ Fintype.card C.Node := by
    rw [← Finset.card_univ, ← prod_const]
    refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun v _ ↦ ?_
    rcases v with v | v <;> exact (norm_signedMultiplier_le _ _ _).trans (hQ _)
  have h2 : ‖∫ τ in C.timeDomain t, ∏ v : C.Node,
      Complex.exp (Complex.I * ((C.nodeSign v : ℤ) : ℂ) * (ε⁻¹ : ℂ) *
        (C.nodeResonance L κ v : ℂ) * τ v)‖ ≤ volume.real (C.timeDomain t) := by
    have := norm_setIntegral_le_of_norm_le_const (C.volume_timeDomain_lt_top t)
      (f := fun τ : C.Node → ℝ ↦ ∏ v : C.Node,
        Complex.exp (Complex.I * ((C.nodeSign v : ℤ) : ℂ) * (ε⁻¹ : ℂ) *
          (C.nodeResonance L κ v : ℂ) * τ v)) (C := 1) fun τ _ ↦ by
      rw [norm_prod]
      exact (prod_eq_one fun v _ ↦ norm_exp_couplePhase _ _ _ _).le
    simpa using this
  have h3 : ∏ l : C.PosLeaf, ‖M (C.leafColour l.1) (C.leafColour (C.σ l.1)) (Torus.freq L (κ l))‖ ≤
      BM ^ Fintype.card C.PosLeaf := by
    rw [← Finset.card_univ, ← prod_const]
    exact prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun l _ ↦ hMb _ _ _
  have hBQ : 0 ≤ BQ ^ Fintype.card C.Node :=
    pow_nonneg ((norm_nonneg _).trans (hQ 0)) _
  exact mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) hBQ) h3
    (prod_nonneg fun _ _ ↦ norm_nonneg _) (mul_nonneg hBQ measureReal_nonneg)

/-- The norm estimate behind Lemma 3.2, for box sizes `L ≥ L₀ > 0`. -/
theorem Couple.norm_coupleTerm_le {L₀ L R : ℝ} (hL₀ : 0 < L₀) (hL : L₀ ≤ L) (hR : 0 < R) (ε : ℝ)
    {Q : Fin 2 → Multiplier d} {BQ : ℝ} (hQ : ∀ η, ‖Q η‖ ≤ BQ)
    {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ} {BM : ℝ} (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) {t : ℝ} (ht : 0 ≤ t) (k : Fin d → ℤ) :
    ‖C.coupleTerm ε L Q M t k‖ ≤
      (2 * R + 3 / L₀) ^ (2 * d * Fintype.card C.Node) * BQ ^ Fintype.card C.Node *
        BM ^ (2 * Fintype.card C.Node + 1) *
        (C.compatibleOrders.card * t ^ Fintype.card C.Node / (Fintype.card C.Node).factorial) := by
  have hL0 : 0 < L := hL₀.trans_le hL
  have : Fact (0 < L) := ⟨hL0⟩
  set n := Fintype.card C.Node with hn
  set f : C.Decorations d k → ℂ := fun κ ↦ (∏ v : C.Node, C.nodeWeight L Q κ.1 v) *
    (∫ τ in C.timeDomain t, ∏ v : C.Node,
      Complex.exp (Complex.I * ((C.nodeSign v : ℤ) : ℂ) * (ε⁻¹ : ℂ) *
        (C.nodeResonance L κ.1 v : ℂ) * τ v)) *
    ∏ l : C.PosLeaf, M (C.leafColour l.1) (C.leafColour (C.σ l.1)) (Torus.freq L (κ.1 l)) with hf
  have hBQ : 0 ≤ BQ := (norm_nonneg _).trans (hQ 0)
  have hBM : 0 ≤ BM := (norm_nonneg _).trans (hMb 0 0 0)
  have hzero : ∀ κ ∉ C.boundedDecos L R k, f κ = 0 := by
    intro κ hκ
    rw [Couple.boundedDecos, mem_subtype, Fintype.mem_piFinset] at hκ
    simp only [not_forall] at hκ
    obtain ⟨l, hl⟩ := hκ
    refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ l) (hM _ _ _ ?_))
    rw [mem_ballFinset hL0 hR.le] at hl
    exact lt_of_not_ge hl
  have hterm : C.coupleTerm ε L Q M t k =
      (-Complex.I / (L : ℂ) ^ (2 * d)) ^ n * (∏ v : C.Node, ((C.nodeSign v : ℤ) : ℂ)) *
        ∑ κ ∈ C.boundedDecos L R k, f κ := by
    rw [Couple.coupleTerm]
    congr 1
    exact tsum_eq_sum hzero
  have hpre : ‖(-Complex.I / (L : ℂ) ^ (2 * d)) ^ n‖ = (L ^ (2 * d * n))⁻¹ := by
    rw [norm_pow, norm_div, norm_neg, Complex.norm_I, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hL0.le, one_div, inv_pow, ← pow_mul]
  have hsign : ‖∏ v : C.Node, ((C.nodeSign v : ℤ) : ℂ)‖ = 1 := by
    rw [norm_prod]
    exact prod_eq_one fun v _ ↦ norm_units_int_cast _
  have hsum : ‖∑ κ ∈ C.boundedDecos L R k, f κ‖ ≤ ((2 * R + 3 / L₀) * L) ^ (2 * d * n) *
      (BQ ^ n * volume.real (C.timeDomain t) * BM ^ (2 * n + 1)) := by
    refine (norm_sum_le _ _).trans ?_
    have hb : ∀ κ ∈ C.boundedDecos L R k,
        ‖f κ‖ ≤ BQ ^ n * volume.real (C.timeDomain t) * BM ^ (2 * n + 1) := by
      intro κ _
      have := C.norm_summand_le ε L hQ hMb t κ.1
      rwa [C.card_posLeaf] at this
    refine (sum_le_card_nsmul _ _ _ hb).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc ((C.boundedDecos L R k).card : ℝ)
        ≤ ((ballFinset L R d).card ^ (2 * n) : ℕ) := by exact_mod_cast C.card_boundedDecos_le L R k
      _ = ((ballFinset L R d).card : ℝ) ^ (2 * n) := by push_cast; rfl
      _ ≤ (((2 * R + 3 / L₀) * L) ^ d) ^ (2 * n) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (card_ballFinset_le_of_le hL₀ hL hR.le) _
      _ = ((2 * R + 3 / L₀) * L) ^ (2 * d * n) := by rw [← pow_mul]; ring_nf
  rw [hterm, norm_mul, norm_mul, hpre, hsign, mul_one, ← C.volume_real_timeDomain ht]
  calc (L ^ (2 * d * n))⁻¹ * ‖∑ κ ∈ C.boundedDecos L R k, f κ‖
      ≤ (L ^ (2 * d * n))⁻¹ * (((2 * R + 3 / L₀) * L) ^ (2 * d * n) *
          (BQ ^ n * volume.real (C.timeDomain t) * BM ^ (2 * n + 1))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (2 * R + 3 / L₀) ^ (2 * d * n) * BQ ^ n * BM ^ (2 * n + 1) *
          volume.real (C.timeDomain t) := by
        rw [mul_pow]
        field_simp

end Estimate

/-- **Lemma 3.2** (elementary couple bound), eq. (3.1). There is `Λ > 0`, depending only on `d`,
`R` and bounds `B_Q`, `B_M` for `Q^η` and `M^{η,η'}`, such that for every box size `L ≥ 1`, every
couple `C` with `n = n(C)` nodes, every `t ≥ 0` and every `k`,
`|J_C(ε^{-1}t, k)| ≤ Λ #𝕄(𝒩(C)) (Λt)ⁿ/n!`. The paper's box of size `L` is the library's box of
size `L/(2π)`. -/
theorem elementary_couple_bound (d : ℕ) {R : ℝ} (hR : 0 < R) (BQ BM : ℝ) :
    ∃ Λ > 0, ∀ (L : ℝ), 1 ≤ L → ∀ (ε : ℝ) (Q : Fin 2 → Multiplier d),
      (∀ η, ‖Q η‖ ≤ BQ) → ∀ (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ),
      (∀ η η' ξ, ‖M η η' ξ‖ ≤ BM) → (∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) →
      ∀ (C : Couple) {t : ℝ}, 0 ≤ t → ∀ k : Fin d → ℤ,
        ‖C.coupleTerm ε (L / (2 * Real.pi)) Q M t k‖ ≤
          Λ * C.compatibleOrders.card * (Λ * t) ^ Fintype.card C.Node /
            (Fintype.card C.Node).factorial := by
  set c : ℝ := (2 * R + 3 / (1 / (2 * Real.pi))) ^ (2 * d) with hc
  refine ⟨1 + |BM| + |BQ| * BM ^ 2 * c, by positivity, ?_⟩
  intro L hL ε Q hQ M hMb hM C t ht k
  have hL₀ : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
  have hLL : 1 / (2 * Real.pi) ≤ L / (2 * Real.pi) := by gcongr
  set n := Fintype.card C.Node
  set Λ := 1 + |BM| + |BQ| * BM ^ 2 * c with hΛ
  have hBQ : 0 ≤ BQ := (norm_nonneg _).trans (hQ 0)
  have hBM : 0 ≤ BM := (norm_nonneg _).trans (hMb 0 0 0)
  have hc0 : 0 ≤ c := by positivity
  have hprod : 0 ≤ |BQ| * BM ^ 2 * c := mul_nonneg (mul_nonneg (abs_nonneg BQ) (sq_nonneg BM)) hc0
  have h1 : BM ≤ Λ := by
    rw [hΛ, abs_of_nonneg hBM]
    linarith
  have h2 : BQ * BM ^ 2 * c ≤ Λ := by
    rw [hΛ, abs_of_nonneg hBQ]
    linarith [abs_nonneg BM]
  refine (C.norm_coupleTerm_le hL₀ hLL hR ε hQ hMb hM ht k).trans ?_
  have hkey : (2 * R + 3 / (1 / (2 * Real.pi))) ^ (2 * d * n) * BQ ^ n * BM ^ (2 * n + 1) =
      BM * (BQ * BM ^ 2 * c) ^ n := by
    rw [hc, pow_mul, pow_succ, pow_mul]
    ring
  have hpow : BM * (BQ * BM ^ 2 * c) ^ n ≤ Λ * Λ ^ n :=
    mul_le_mul h1 (pow_le_pow_left₀ (by positivity) h2 n) (by positivity) (by positivity)
  rw [hkey]
  have hrest : 0 ≤ C.compatibleOrders.card * t ^ n / (n.factorial : ℝ) := by positivity
  calc BM * (BQ * BM ^ 2 * c) ^ n * (C.compatibleOrders.card * t ^ n / n.factorial)
      ≤ Λ * Λ ^ n * (C.compatibleOrders.card * t ^ n / n.factorial) :=
        mul_le_mul_of_nonneg_right hpow hrest
    _ = Λ * C.compatibleOrders.card * (Λ * t) ^ n / n.factorial := by rw [mul_pow]; ring

end WaveTurbulence
