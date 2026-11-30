/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.CoupleCentral
public import WaveTurbulence.FactorialBounds

/-!
# Summing the ordered couple terms of one class

A step of the proof of Proposition 3.16 (summed couple estimate) of the paper: the sum over the
couples of one class, as in the display before eq. (3.36) and in eq. (3.37).

* `card_couplingMaps_le`: for fixed trees there are at most `(2n+1)!` coupling maps.
* `sum_class_nonres_le`: summing a bound of the form `A ∑_λ ε^{θh(λ)} + H` over the nonresonant
  couples of one class and their node-time orders gives at most
  `|𝒯||𝒯'| (A n! 200000^n S_n(ε) + (2n+1)! n! H)`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree Finset

namespace Couple

open Classical in
/-- At most `(2n+1)!` coupling maps for fixed trees. -/
theorem card_couplingMaps_le (C : Couple) :
    Fintype.card C.CouplingMaps ≤ (2 * Fintype.card C.Node + 1).factorial := by
  calc Fintype.card C.CouplingMaps ≤ Fintype.card (C.PosLeaf ≃ C.NegLeaf) :=
        Fintype.card_le_of_injective _ C.toEquivPN_injective
    _ ≤ (Fintype.card C.PosLeaf).factorial := card_equiv_le _ _
    _ = (2 * Fintype.card C.Node + 1).factorial := by rw [card_posLeaf]

end Couple

open Classical in
/-- **The nonresonant terms of one class.** -/
theorem sum_class_nonres_le {d : ℕ} (hd : 0 < d) {n₁ n₂ : ℕ} {η η' : Fin 2} {ι ι' : ℤˣ}
    {θ ε A H : ℝ} (hε : 0 < ε) (hA : 0 ≤ A) (hH : 0 ≤ H)
    (G : ∀ C : Couple, (Fin (Fintype.card C.Node) ≃ C.Node) → ℝ)
    (hG : ∀ C ∈ coupleFinset n₁ n₂ η η' ι ι', ∀ e ∈ C.compatibleOrders,
      G C e ≤ A * C.cutWeight e θ ε + H) :
    ∑ C ∈ (coupleFinset n₁ n₂ η η' ι ι').filter (fun C ↦ Couple.resCount d C ≠ n₁ + n₂),
      ∑ e ∈ C.compatibleOrders, G C e ≤
      (treesFinset n₁ ι η).card * (treesFinset n₂ ι' η').card *
        (A * (n₁ + n₂).factorial * (200000 : ℝ) ^ (n₁ + n₂) *
          Couple.complexitySeries (n₁ + n₂) θ ε +
          (2 * (n₁ + n₂) + 1).factorial * (n₁ + n₂).factorial * H) := by
  set f : Couple → ℝ := fun C ↦ if C ∈ coupleFinset n₁ n₂ η η' ι ι' ∧
      Couple.resCount d C ≠ n₁ + n₂ then ∑ e ∈ C.compatibleOrders, (A * C.cutWeight e θ ε + H)
    else 0
  have hcw0 : ∀ (C : Couple) e, 0 ≤ C.cutWeight e θ ε := fun C e ↦
    sum_nonneg fun lab _ ↦ by split_ifs <;> positivity
  have hf0 : ∀ C, 0 ≤ f C := fun C ↦ by
    simp only [f]
    split_ifs
    · exact sum_nonneg fun e _ ↦ add_nonneg (mul_nonneg hA (hcw0 C e)) hH
    · exact le_rfl
  have hS0 := Couple.complexitySeries_nonneg (n₁ + n₂) θ hε.le
  calc ∑ C ∈ (coupleFinset n₁ n₂ η η' ι ι').filter (fun C ↦ Couple.resCount d C ≠ n₁ + n₂),
        ∑ e ∈ C.compatibleOrders, G C e
      ≤ ∑ C ∈ coupleFinset n₁ n₂ η η' ι ι', f C := by
        rw [sum_filter]
        refine sum_le_sum fun C hC ↦ ?_
        split_ifs with hres
        · simp only [f, hC, hres, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
          exact sum_le_sum fun e he ↦ hG C hC e he
        · exact hf0 C
    _ ≤ ∑ p ∈ treesFinset n₁ ι η ×ˢ treesFinset n₂ ι' η',
          ∑ σ : {σ : CoupleLeaf p.1 p.2 → CoupleLeaf p.1 p.2 // IsCouplingMap σ},
            f ⟨p.1, p.2, σ.1, σ.2⟩ := sum_coupleFinset_le f hf0
    _ ≤ ∑ _p ∈ treesFinset n₁ ι η ×ˢ treesFinset n₂ ι' η',
          (A * (n₁ + n₂).factorial * (200000 : ℝ) ^ (n₁ + n₂) *
            Couple.complexitySeries (n₁ + n₂) θ ε +
            (2 * (n₁ + n₂) + 1).factorial * (n₁ + n₂).factorial * H) := by
        refine sum_le_sum fun p hp ↦ ?_
        obtain ⟨hp1, hp2⟩ := mem_product.mp hp
        have hT := mem_treesFinset.mp hp1
        have hT' := mem_treesFinset.mp hp2
        by_cases hne : Nonempty {σ : CoupleLeaf p.1 p.2 → CoupleLeaf p.1 p.2 // IsCouplingMap σ}
        · obtain ⟨σ₀⟩ := hne
          set C₀ : Couple := ⟨p.1, p.2, σ₀.1, σ₀.2⟩
          have hn : Fintype.card C₀.Node = n₁ + n₂ := by
            simp only [C₀, Couple.Node, Fintype.card_sum, Fintype.card_coe, card_nodeSet,
              numNodes_eq_of_mem_treesFinset hp1, numNodes_eq_of_mem_treesFinset hp2]
          -- rewrite the sum over coupling maps with the base couple `C₀`
          have hsum : ∑ σ : {σ : CoupleLeaf p.1 p.2 → CoupleLeaf p.1 p.2 // IsCouplingMap σ},
              f ⟨p.1, p.2, σ.1, σ.2⟩ = ∑ σ : C₀.CouplingMaps, f (C₀.withσ σ) := rfl
          rw [hsum]
          have hmem : ∀ σ : C₀.CouplingMaps, C₀.withσ σ ∈ coupleFinset n₁ n₂ η η' ι ι' := fun σ ↦
            mem_coupleFinset.mpr ⟨hT, hT'⟩
          have hfσ : ∀ σ : C₀.CouplingMaps, f (C₀.withσ σ) =
              (if Couple.resCount d (C₀.withσ σ) ≠ Fintype.card C₀.Node then
                ∑ e ∈ C₀.compatibleOrders, (A * (C₀.withσ σ).cutWeight e θ ε + H) else 0) := by
            intro σ
            simp only [f, hmem σ, true_and, hn]
            split_ifs
            · exact Finset.sum_congr (Couple.compatibleOrders_withσ C₀ σ) fun _ _ ↦ rfl
            · rfl
          simp_rw [hfσ]
          have hsplit : ∀ σ : C₀.CouplingMaps,
              (if Couple.resCount d (C₀.withσ σ) ≠ Fintype.card C₀.Node then
                ∑ e ∈ C₀.compatibleOrders, (A * (C₀.withσ σ).cutWeight e θ ε + H) else 0) ≤
              A * ∑ e ∈ C₀.compatibleOrders, (if Couple.resCount d (C₀.withσ σ) ≠
                  Fintype.card C₀.Node then (C₀.withσ σ).cutWeight e θ ε else 0) +
                C₀.compatibleOrders.card * H := by
            intro σ
            split_ifs
            · rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
            · rw [sum_const_zero, mul_zero, zero_add]
              positivity
          calc ∑ σ : C₀.CouplingMaps, (if Couple.resCount d (C₀.withσ σ) ≠ Fintype.card C₀.Node
                then ∑ e ∈ C₀.compatibleOrders, (A * (C₀.withσ σ).cutWeight e θ ε + H) else 0)
              ≤ ∑ σ : C₀.CouplingMaps, (A * ∑ e ∈ C₀.compatibleOrders,
                  (if Couple.resCount d (C₀.withσ σ) ≠ Fintype.card C₀.Node then
                    (C₀.withσ σ).cutWeight e θ ε else 0) + C₀.compatibleOrders.card * H) :=
                sum_le_sum fun σ _ ↦ hsplit σ
            _ = A * ∑ e ∈ C₀.compatibleOrders, ∑ σ : C₀.CouplingMaps,
                  (if Couple.resCount d (C₀.withσ σ) ≠ Fintype.card C₀.Node then
                    (C₀.withσ σ).cutWeight e θ ε else 0) +
                Fintype.card C₀.CouplingMaps * (C₀.compatibleOrders.card * H) := by
                rw [sum_add_distrib, ← mul_sum, sum_comm, sum_const, card_univ, nsmul_eq_mul]
            _ ≤ A * ∑ _e ∈ C₀.compatibleOrders, (200000 : ℝ) ^ Fintype.card C₀.Node *
                  Couple.complexitySeries (Fintype.card C₀.Node) θ ε +
                (2 * Fintype.card C₀.Node + 1).factorial *
                  ((Fintype.card C₀.Node).factorial * H) := by
                refine add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun e he ↦
                  C₀.sum_couplingMaps_cutWeight_le hd he hε) hA) ?_
                have h1 : (Fintype.card C₀.CouplingMaps : ℝ) ≤
                    (2 * Fintype.card C₀.Node + 1).factorial := by
                  exact_mod_cast C₀.card_couplingMaps_le
                have h2 : (C₀.compatibleOrders.card : ℝ) ≤ (Fintype.card C₀.Node).factorial := by
                  exact_mod_cast C₀.card_compatibleOrders_le
                exact mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 hH) (by positivity)
                  (by positivity)
            _ ≤ A * ((Fintype.card C₀.Node).factorial * ((200000 : ℝ) ^ Fintype.card C₀.Node *
                  Couple.complexitySeries (Fintype.card C₀.Node) θ ε)) +
                (2 * Fintype.card C₀.Node + 1).factorial *
                  ((Fintype.card C₀.Node).factorial * H) := by
                rw [sum_const, nsmul_eq_mul]
                have h2 : (C₀.compatibleOrders.card : ℝ) ≤ (Fintype.card C₀.Node).factorial := by
                  exact_mod_cast C₀.card_compatibleOrders_le
                have hS := Couple.complexitySeries_nonneg (Fintype.card C₀.Node) θ hε.le
                exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2
                  (by positivity)) hA) le_rfl
            _ = _ := by rw [hn]; ring
        · rw [not_nonempty_iff] at hne
          rw [Fintype.sum_empty]
          positivity
    _ = (treesFinset n₁ ι η).card * (treesFinset n₂ ι' η').card *
          (A * (n₁ + n₂).factorial * (200000 : ℝ) ^ (n₁ + n₂) *
            Couple.complexitySeries (n₁ + n₂) θ ε +
            (2 * (n₁ + n₂) + 1).factorial * (n₁ + n₂).factorial * H) := by
        rw [sum_const, card_product, nsmul_eq_mul]
        push_cast
        ring

end WaveTurbulence
