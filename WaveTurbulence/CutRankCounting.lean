/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.CutRankGroups
public import Mathlib.Algebra.Order.Star.Real

/-!
# Counting in the group boxes

These counts enter the proof of Lemma 3.12 (local resolvent bounds) of the paper.

A group set `G = ∏_i G_i` has `G_i = [-M, M]^d` for the free children (`T i`) and `G_i = {0}`
otherwise; there are `q = #T · d` free scalar coordinates.

* `card_filter_close_le`: at most `(2ρL + 1)^q` points `z ∈ G` have all free coordinates
  within `ρ` of a given point after scaling by `L⁻¹`. This is the multiplicity bound of the
  lattice trace estimate behind eq. (3.20).
* `card_filter_le_lines`: decompose `G` into lattice lines in a direction `Δ` with entries in
  `{0,1}` and `Δ_{i₀,c₀} = 1`. If each line meets a set in at most `B` points, then the set has at
  most `(4M+1)^{q-1} B` points; it is stated as `# · (4M+1) ≤ (4M+1)^q B`. It is used for the
  phase sublevel count (3.22).
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open Finset

namespace Couple

variable {d : ℕ}

theorem card_Icc_ceil_floor_le {A B : ℝ} (h : A ≤ B) :
    ((Icc ⌈A⌉ ⌊B⌋).card : ℝ) ≤ B - A + 1 := by
  rw [Int.card_Icc]
  by_cases hle : ⌈A⌉ ≤ ⌊B⌋ + 1
  · have h0 : (0 : ℤ) ≤ ⌊B⌋ + 1 - ⌈A⌉ := by omega
    have hc : (((⌊B⌋ + 1 - ⌈A⌉).toNat : ℤ) : ℝ) = ((⌊B⌋ + 1 - ⌈A⌉ : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg h0]
    push_cast at hc
    rw [hc]
    linarith [Int.floor_le B, Int.le_ceil A]
  · rw [Int.toNat_of_nonpos (by omega)]
    simp only [Nat.cast_zero]
    linarith

theorem prod_ite_one_eq_pow (T : Fin 5 → Prop) [DecidablePred T] (c : ℝ) :
    ∏ i, (if T i then c else 1) = c ^ (univ.filter T).card := by
  rw [prod_ite, prod_const, prod_const_one, mul_one]

/-- **Multiplicity bound**: at most `(2ρL+1)^{#T·d}` points of a group set have all free
coordinates `ρ`-close to `y` after scaling by `L⁻¹`. -/
theorem card_filter_close_le (T : Fin 5 → Prop) [DecidablePred T] (M : ℤ) {L ρ : ℝ} (hL : 0 < L)
    (hρ : 0 < ρ) (y : Fin 5 → Fin d → ℝ) :
    (((Fintype.piFinset fun i ↦ if T i then box M else {0}).filter fun z ↦
        ∀ i, T i → ∀ c, |(z i c : ℝ) / L - y i c| < ρ).card : ℝ) ≤
      (2 * ρ * L + 1) ^ ((univ.filter T).card * d) := by
  classical
  set U : Fin 5 → Finset (Fin d → ℤ) := fun i ↦ if T i then
    Fintype.piFinset (fun c ↦ Icc ⌈(y i c - ρ) * L⌉ ⌊(y i c + ρ) * L⌋) else {0}
  have hsub : ((Fintype.piFinset fun i ↦ if T i then box M else {0}).filter fun z ↦
      ∀ i, T i → ∀ c, |(z i c : ℝ) / L - y i c| < ρ) ⊆ Fintype.piFinset U := by
    intro z hz
    rw [mem_filter, Fintype.mem_piFinset] at hz
    rw [Fintype.mem_piFinset]
    intro i
    by_cases hi : T i
    · simp only [U, hi, ↓reduceIte, Fintype.mem_piFinset, mem_Icc]
      intro c
      have h := hz.2 i hi c
      rw [abs_lt] at h
      have h1 : (y i c - ρ) * L < z i c := by
        rw [← lt_div_iff₀ hL]
        linarith [h.1]
      have h2 : (z i c : ℝ) < (y i c + ρ) * L := by
        rw [← div_lt_iff₀ hL]
        linarith [h.2]
      exact ⟨Int.ceil_le.mpr h1.le, Int.le_floor.mpr h2.le⟩
    · have := hz.1 i
      simp only [hi, ↓reduceIte, mem_singleton] at this
      simp [U, hi, this]
  have hcard : ((Fintype.piFinset U).card : ℝ) ≤ ∏ i : Fin 5,
      (if T i then (2 * ρ * L + 1) ^ d else 1) := by
    rw [Fintype.card_piFinset, Nat.cast_prod]
    refine prod_le_prod₀ (fun i _ ↦ Nat.cast_nonneg _) fun i _ ↦ ?_
    by_cases hi : T i
    · simp only [U, hi, ↓reduceIte, Fintype.card_piFinset, Nat.cast_prod]
      calc ∏ c : Fin d, ((Icc ⌈(y i c - ρ) * L⌉ ⌊(y i c + ρ) * L⌋).card : ℝ)
          ≤ ∏ _c : Fin d, (2 * ρ * L + 1) := prod_le_prod₀ (fun c _ ↦ Nat.cast_nonneg _)
            fun c _ ↦ by
              have := card_Icc_ceil_floor_le (A := (y i c - ρ) * L) (B := (y i c + ρ) * L)
                (by nlinarith)
              linarith
        _ = (2 * ρ * L + 1) ^ d := by rw [prod_const, card_univ, Fintype.card_fin]
    · simp [U, hi]
  calc _ ≤ ((Fintype.piFinset U).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ ∏ i : Fin 5, (if T i then (2 * ρ * L + 1) ^ d else 1) := hcard
    _ = ((2 * ρ * L + 1) ^ d) ^ (univ.filter T).card := prod_ite_one_eq_pow T _
    _ = (2 * ρ * L + 1) ^ ((univ.filter T).card * d) := by rw [← pow_mul, Nat.mul_comm d]

/-- **Line decomposition** of a group set in a direction `Δ` with entries in `{0, 1}`,
supported on the free children, with `Δ_{i₀,c₀} = 1` at a free child `i₀`. -/
theorem card_filter_le_lines (T : Fin 5 → Prop) [DecidablePred T] {M : ℤ} (hM : 0 ≤ M)
    {Δ : Fin 5 → Fin d → ℤ} {i₀ : Fin 5} {c₀ : Fin d} (hT : T i₀) (hΔ : Δ i₀ c₀ = 1)
    (hΔ01 : ∀ i c, Δ i c = 0 ∨ Δ i c = 1) (hΔT : ∀ i, ¬T i → Δ i = 0)
    (Q : (Fin 5 → Fin d → ℤ) → Prop) [DecidablePred Q] {B : ℝ}
    (hB : ∀ Y : Fin 5 → Fin d → ℤ, (((Icc (-M) M).filter fun m ↦ Q (Y + m • Δ)).card : ℝ) ≤ B) :
    (((Fintype.piFinset fun i ↦ if T i then box M else {0}).filter Q).card : ℝ) * (4 * M + 1) ≤
      ((4 * M + 1 : ℤ) : ℝ) ^ ((univ.filter T).card * d) * B := by
  classical
  set G := Fintype.piFinset fun i ↦ if T i then box M else {0}
  set rep : (Fin 5 → Fin d → ℤ) → (Fin 5 → Fin d → ℤ) := fun z ↦ z - (z i₀ c₀) • Δ
  set R := G.image rep
  have hB0 : 0 ≤ B := (Nat.cast_nonneg _).trans (hB 0)
  have hmemG : ∀ z ∈ G, ∀ i c, (T i → z i c ∈ Icc (-M) M) ∧ (¬T i → z i c = 0) := by
    intro z hz i c
    have := (Fintype.mem_piFinset.mp hz) i
    by_cases hi : T i
    · simp only [hi, ↓reduceIte, box, Fintype.mem_piFinset] at this
      exact ⟨fun _ ↦ this c, fun h ↦ absurd hi h⟩
    · simp only [hi, ↓reduceIte, mem_singleton] at this
      exact ⟨fun h ↦ absurd h hi, fun _ ↦ by rw [this]; rfl⟩
  -- (a) fibres over the representatives
  have hfib : (((G.filter Q).card : ℕ) : ℝ) ≤ R.card * B := by
    rw [card_eq_sum_card_fiberwise (f := rep) (t := R)
      fun z hz ↦ mem_image_of_mem rep (mem_filter.mp hz).1]
    push_cast
    calc ∑ Y ∈ R, (((G.filter Q).filter fun z ↦ rep z = Y).card : ℝ)
        ≤ ∑ _Y ∈ R, B := sum_le_sum fun Y _ ↦ by
          refine le_trans ?_ (hB Y)
          refine Nat.cast_le.mpr (card_le_card_of_injOn (fun z ↦ z i₀ c₀) ?_ ?_)
          · intro z hz
            obtain ⟨⟨hzG, hzQ⟩, hzY⟩ := by simpa only [coe_filter, Set.mem_ofPred_eq,
              mem_filter] using hz
            refine mem_filter.mpr ⟨(hmemG z hzG i₀ c₀).1 hT, ?_⟩
            have : Y + z i₀ c₀ • Δ = z := by rw [← hzY]; simp [rep]
            rw [this]
            exact hzQ
          · intro z hz z' hz' h
            obtain ⟨-, hzY⟩ := mem_filter.mp hz
            obtain ⟨-, hzY'⟩ := mem_filter.mp hz'
            have e1 : z = Y + z i₀ c₀ • Δ := by rw [← hzY]; simp [rep]
            have e2 : z' = Y + z' i₀ c₀ • Δ := by rw [← hzY']; simp [rep]
            simp only at h
            rw [e1, e2, h]
      _ = R.card * B := by rw [sum_const, nsmul_eq_mul]
  -- (b) the representatives
  set E : Fin 5 → Fin d → ℤ := Pi.single i₀ (Pi.single c₀ 1)
  set G₂ := Fintype.piFinset fun i ↦ if T i then box (2 * M) else ({0} : Finset (Fin d → ℤ))
  have hrep0 : ∀ Y ∈ R, Y i₀ c₀ = 0 := by
    intro Y hY
    obtain ⟨z, -, rfl⟩ := mem_image.mp hY
    simp [rep, hΔ]
  have hR : ((R ×ˢ Icc (-(2 * M)) (2 * M)).card : ℝ) ≤ G₂.card := by
    refine Nat.cast_le.mpr (card_le_card_of_injOn (fun p ↦ p.1 + p.2 • E) ?_ ?_)
    · intro p hp
      obtain ⟨hY, ht⟩ := mem_product.mp hp
      obtain ⟨z, hz, hzY⟩ := mem_image.mp hY
      change p.1 + p.2 • E ∈ G₂
      rw [Fintype.mem_piFinset]
      intro i
      by_cases hi : T i
      · simp only [hi, ↓reduceIte, box, Fintype.mem_piFinset, mem_Icc]
        intro c
        have hzc := mem_Icc.mp ((hmemG z hz i c).1 hi)
        have hz0 := mem_Icc.mp ((hmemG z hz i₀ c₀).1 hT)
        have htt := mem_Icc.mp ht
        rw [← hzY]
        simp only [rep, E, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hic : i = i₀ ∧ c = c₀
        · obtain ⟨rfl, rfl⟩ := hic
          simp [hΔ]
          omega
        · have hE : (Pi.single i₀ (Pi.single c₀ 1 : Fin d → ℤ) : Fin 5 → Fin d → ℤ) i c = 0 := by
            by_cases h1 : i = i₀
            · subst h1
              have h2 : c ≠ c₀ := fun h2 ↦ hic ⟨rfl, h2⟩
              simp [h2]
            · simp [h1]
          rw [hE, mul_zero, add_zero]
          rcases hΔ01 i c with h | h <;> rw [h] <;> constructor <;> nlinarith
      · simp only [hi, ↓reduceIte, mem_singleton]
        funext c
        rw [← hzY]
        have hi0 : i ≠ i₀ := fun h ↦ hi (h ▸ hT)
        simp [rep, E, (hmemG z hz i c).2 hi, hΔT i hi, hi0]
    · intro p hp p' hp' h
      obtain ⟨hY, -⟩ := mem_product.mp hp
      obtain ⟨hY', -⟩ := mem_product.mp hp'
      simp only at h
      have ht : p.2 = p'.2 := by
        have := congrFun (congrFun h i₀) c₀
        simpa [E, hrep0 _ hY, hrep0 _ hY'] using this
      have hY : p.1 = p'.1 := by
        rw [ht] at h
        exact add_right_cancel h
      exact Prod.ext hY ht
  have hcardR : ((R ×ˢ Icc (-(2 * M)) (2 * M)).card : ℝ) = R.card * (4 * M + 1) := by
    rw [card_product, Int.card_Icc, Nat.cast_mul]
    congr 1
    rw [show 2 * M + 1 - -(2 * M) = 4 * M + 1 by ring]
    have h0 : (0 : ℤ) ≤ 4 * M + 1 := by omega
    have h1 : (((4 * M + 1).toNat : ℤ) : ℝ) = ((4 * M + 1 : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg h0]
    push_cast at h1
    exact h1
  have hcardG₂ : (G₂.card : ℝ) = ((4 * M + 1 : ℤ) : ℝ) ^ ((univ.filter T).card * d) := by
    rw [Fintype.card_piFinset, Nat.cast_prod]
    have : ∀ i, (((if T i then box (2 * M) else ({0} : Finset (Fin d → ℤ))).card : ℕ) : ℝ) =
        if T i then ((4 * M + 1 : ℤ) : ℝ) ^ d else 1 := by
      intro i
      by_cases hi : T i
      · simp only [hi, ↓reduceIte, box, Fintype.card_piFinset, Int.card_Icc, prod_const,
          card_univ, Fintype.card_fin, Nat.cast_pow]
        congr 1
        rw [show 2 * M + 1 - -(2 * M) = 4 * M + 1 by ring]
        have h0 : (0 : ℤ) ≤ 4 * M + 1 := by omega
        rw [show (((4 * M + 1).toNat : ℕ) : ℝ) = (((4 * M + 1).toNat : ℤ) : ℝ) by norm_cast,
          Int.toNat_of_nonneg h0]
      · simp [hi]
    rw [prod_congr rfl fun i _ ↦ this i, prod_ite_one_eq_pow, ← pow_mul, mul_comm d]
  have h4 : (0 : ℝ) < 4 * M + 1 := by
    have : (0 : ℤ) < 4 * M + 1 := by omega
    exact_mod_cast this
  calc (((G.filter Q).card : ℕ) : ℝ) * (4 * M + 1)
      ≤ R.card * B * (4 * M + 1) := mul_le_mul_of_nonneg_right hfib h4.le
    _ = R.card * (4 * M + 1) * B := by ring
    _ ≤ G₂.card * B := by
        rw [← hcardR]
        exact mul_le_mul_of_nonneg_right hR hB0
    _ = _ := by rw [hcardG₂]

end Couple

end WaveTurbulence
