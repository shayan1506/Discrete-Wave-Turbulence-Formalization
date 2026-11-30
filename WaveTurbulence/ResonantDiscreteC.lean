/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.ResonantDiscreteA

/-!
# Proposition 5.4: the lattice cubic bound and the Catalan bounds

The bounds of Proposition 5.4, for box sizes `L ≥ L₀ > 0` (the `_of_le` forms; the plain forms
are the case `L₀ = 1`):
* the lattice cubic bound eq. (5.14) (`latBound_latTri_of_le`, `latBound_latTri`): for `u, v`
  supported in `B_R`, `‖ℬ_L(u,v,w)‖ ≤ Λ ‖u‖ ‖v‖ ‖w‖` with `Λ = latConstAt L₀ d R Q`, since
  `L^{-2d} |B_R ∩ ℤ_L^d|² ≤ (2R+3/L₀)^{2d}`;
* the Catalan bound (`latBound_of_recursion_of_le`, `latBound_of_recursion`): from the recursion,
  the support and the cubic bound, `‖ρ_{L,n}(t)‖ ≤ M_* (Λ M_*² δ)ⁿ C_n ≤ M_* (8 Λ M_*² δ)ⁿ` on
  `[0, δ]`; with `δ = t` this gives eq. (5.10).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal ComplexConjugate
open MeasureTheory Filter Topology Set

set_option autoImplicit false

namespace WaveTurbulence

open LabelledTree Torus ResGlue

/-- The lattice cubic constant for box sizes `L ≥ L₀`:
`Λ = max(1, 12 (2R+3/L₀)^{2d} max(‖Q⁰‖, ‖Q¹‖))`. -/
def latConstAt (L₀ : ℝ) (d : ℕ) (R : ℝ) (Q : Fin 2 → Multiplier d) : ℝ :=
  max 1 (12 * (2 * R + 3 / L₀) ^ (2 * d) * max ‖Q 0‖ ‖Q 1‖)

/-- The lattice cubic constant `Λ = max(1, 12 (2R+3)^{2d} max(‖Q⁰‖, ‖Q¹‖))` for box sizes
`L ≥ 1`. -/
def latConst (d : ℕ) (R : ℝ) (Q : Fin 2 → Multiplier d) : ℝ :=
  max 1 (12 * (2 * R + 3) ^ (2 * d) * max ‖Q 0‖ ‖Q 1‖)

theorem one_le_latConstAt (L₀ : ℝ) (d : ℕ) (R : ℝ) (Q : Fin 2 → Multiplier d) :
    1 ≤ latConstAt L₀ d R Q :=
  le_max_left _ _

theorem one_le_latConst (d : ℕ) (R : ℝ) (Q : Fin 2 → Multiplier d) : 1 ≤ latConst d R Q :=
  le_max_left _ _

theorem latConstAt_one (d : ℕ) (R : ℝ) (Q : Fin 2 → Multiplier d) :
    latConstAt 1 d R Q = latConst d R Q := by
  simp only [latConstAt, latConst, div_one]

theorem card_sq_mul_le {d : ℕ} {L₀ L R K : ℝ} (hL₀ : 0 < L₀) (hL : L₀ ≤ L) (hR : 0 ≤ R)
    (hK : 0 ≤ K) :
    (L ^ (2 * d))⁻¹ * (((ballFinset L R d ×ˢ ballFinset L R d).card : ℝ) * K) ≤
      (2 * R + 3 / L₀) ^ (2 * d) * K := by
  have hL0 : 0 < L := hL₀.trans_le hL
  have hcard := card_ballFinset_le_of_le (d := d) hL₀ hL hR
  rw [Finset.card_product, Nat.cast_mul]
  have h2 : ((ballFinset L R d).card : ℝ) * (ballFinset L R d).card ≤
      (2 * R + 3 / L₀) ^ (2 * d) * L ^ (2 * d) := by
    calc ((ballFinset L R d).card : ℝ) * (ballFinset L R d).card
        ≤ ((2 * R + 3 / L₀) * L) ^ d * ((2 * R + 3 / L₀) * L) ^ d :=
          mul_le_mul hcard hcard (by positivity) (by positivity)
      _ = (2 * R + 3 / L₀) ^ (2 * d) * L ^ (2 * d) := by
          rw [← pow_add, show d + d = 2 * d by ring, mul_pow]
  calc (L ^ (2 * d))⁻¹ * (((ballFinset L R d).card : ℝ) * (ballFinset L R d).card * K)
      ≤ (L ^ (2 * d))⁻¹ * ((2 * R + 3 / L₀) ^ (2 * d) * L ^ (2 * d) * K) := by gcongr
    _ = (2 * R + 3 / L₀) ^ (2 * d) * K := by
        field_simp

/-- The real lattice sums of `ℬ_L` are bounded by `(2R+3/L₀)^{2d} K` for `L ≥ L₀ > 0`. -/
theorem abs_lat_tsum_le {d : ℕ} {L₀ L R K : ℝ} (hL₀ : 0 < L₀) (hL : L₀ ≤ L) (hR : 0 ≤ R)
    (hK : 0 ≤ K) {f : (Fin d → ℤ) × (Fin d → ℤ) → ℝ}
    (h0 : ∀ p, (p.1 ∉ ballFinset L R d ∨ p.2 ∉ ballFinset L R d) → f p = 0)
    (hb : ∀ p, |f p| ≤ K) :
    |(L ^ (2 * d))⁻¹ * ∑' p, f p| ≤ (2 * R + 3 / L₀) ^ (2 * d) * K := by
  classical
  have hL0 : 0 < L := hL₀.trans_le hL
  rw [tsum_eq_sum (s := ballFinset L R d ×ˢ ballFinset L R d) fun p hp ↦ h0 p (by
    rw [Finset.mem_product, not_and_or] at hp
    exact hp), abs_mul, abs_of_pos (by positivity)]
  refine le_trans ?_ (card_sq_mul_le hL₀ hL hR hK)
  gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ K fun p _ ↦ hb p).trans ?_
  rw [nsmul_eq_mul]

/-- The complex lattice sums of `ℬ_L` are bounded by `(2R+3/L₀)^{2d} K` for `L ≥ L₀ > 0`. -/
theorem norm_lat_tsum_le {d : ℕ} {L₀ L R K : ℝ} (hL₀ : 0 < L₀) (hL : L₀ ≤ L) (hR : 0 ≤ R)
    (hK : 0 ≤ K) {f : (Fin d → ℤ) × (Fin d → ℤ) → ℂ}
    (h0 : ∀ p, (p.1 ∉ ballFinset L R d ∨ p.2 ∉ ballFinset L R d) → f p = 0)
    (hb : ∀ p, ‖f p‖ ≤ K) :
    ‖((L : ℂ) ^ (2 * d))⁻¹ * ∑' p, f p‖ ≤ (2 * R + 3 / L₀) ^ (2 * d) * K := by
  classical
  have hL0 : 0 < L := hL₀.trans_le hL
  rw [tsum_eq_sum (s := ballFinset L R d ×ˢ ballFinset L R d) fun p hp ↦ h0 p (by
    rw [Finset.mem_product, not_and_or] at hp
    exact hp), norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hL0.le]
  refine le_trans ?_ (card_sq_mul_le hL₀ hL hR hK)
  gcongr
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ K fun p _ ↦ hb p).trans ?_
  rw [nsmul_eq_mul]

theorem norm_latCrossOrient_le {d : ℕ} {u : (Fin d → ℤ) → ℂ} {a : ℝ} (h : ∀ k, ‖u k‖ ≤ a)
    (η : Fin 2) (k : Fin d → ℤ) : ‖latCrossOrient η u k‖ ≤ a := by
  unfold latCrossOrient
  split_ifs
  · exact h k
  · rw [Complex.norm_conj]
    exact h k

theorem latCrossOrient_eq_zero {d : ℕ} {u : (Fin d → ℤ) → ℂ} {k : Fin d → ℤ} (h : u k = 0)
    (η : Fin 2) : latCrossOrient η u k = 0 := by
  unfold latCrossOrient
  split_ifs
  · exact h
  · simp [h]

/-- **Eq. (5.14)** (the lattice cubic norm bound), for box sizes `L ≥ L₀ > 0`: for `u, v`
supported in `B_R(0)`, `‖𝓑_L(u,v,w)‖ ≤ Λ ‖u‖ ‖v‖ ‖w‖` with `Λ = latConstAt L₀ d R Q`. -/
theorem latBound_latTri_of_le {d : ℕ} {L₀ L R : ℝ} (hL₀ : 0 < L₀) (hL : L₀ ≤ L) (hR : 0 < R)
    (Q : Fin 2 → Multiplier d) (u v w : LatFun d) (a b c : ℝ) (hu : LatSupported L R u)
    (hv : LatSupported L R v) (hua : LatBound u a) (hvb : LatBound v b) (hwc : LatBound w c) :
    LatBound (latTri L Q u v w) (latConstAt L₀ d R Q * a * b * c) := by
  have hL0 : 0 < L := hL₀.trans_le hL
  have ha : 0 ≤ a := (norm_nonneg _).trans (hua.2 0)
  have hb : 0 ≤ b := (norm_nonneg _).trans (hvb.2 0)
  have hc : 0 ≤ c := (norm_nonneg _).trans (hwc.2 0)
  set B := max ‖Q 0‖ ‖Q 1‖ with hB
  set K₀ := (2 * R + 3 / L₀) ^ (2 * d) with hK₀
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (le_max_left _ _)
  have hK0 : 0 ≤ K₀ := by positivity
  have hQ : ∀ η x, ‖Q η x‖ ≤ B := fun η x ↦
    (BoundedContinuousFunction.norm_coe_le_norm _ _).trans (by
      fin_cases η
      · exact le_max_left _ _
      · exact le_max_right _ _)
  have hout : ∀ p : Fin d → ℤ, p ∉ ballFinset L R d → R ^ 2 < sqNorm (freq L p) := fun p hp ↦ by
    rw [mem_ballFinset hL0 hR.le] at hp
    exact lt_of_not_ge hp
  have hneg : ∀ p : Fin d → ℤ, p ∉ ballFinset L R d → -p ∉ ballFinset L R d := fun p hp h ↦
    hp ((neg_mem_ballFinset_iff hL0 hR.le).mp h)
  have hu2 : ∀ p, p ∉ ballFinset L R d → u.2 (-p) = 0 := fun p hp ↦ (hu _ (hout _ (hneg p hp))).2
  have hv2 : ∀ p, p ∉ ballFinset L R d → v.2 (-p) = 0 := fun p hp ↦ (hv _ (hout _ (hneg p hp))).2
  have hu1 : ∀ p η, p ∉ ballFinset L R d → u.1 η p = 0 := fun p η hp ↦ (hu _ (hout _ hp)).1 η
  have hcard2 : ∀ x : ℝ, ({0, 1} : Finset (Fin 6)).card • x = 2 * x := fun x ↦ by
    rw [show ({0, 1} : Finset (Fin 6)).card = 2 from rfl, nsmul_eq_mul]
    norm_num
  have hcard4 : ∀ x : ℝ, ({2, 3, 4, 5} : Finset (Fin 6)).card • x = 4 * x := fun x ↦ by
    rw [show ({2, 3, 4, 5} : Finset (Fin 6)).card = 4 from rfl, nsmul_eq_mul]
    norm_num
  have hfinal : 2 * (2 * (c * (K₀ * (B * a * b))) + 4 * (K₀ * (c * B * a * b))) ≤
      latConstAt L₀ d R Q * a * b * c := by
    have h12 : 12 * K₀ * B ≤ latConstAt L₀ d R Q := le_max_right _ _
    have habc : 0 ≤ a * b * c := by positivity
    calc 2 * (2 * (c * (K₀ * (B * a * b))) + 4 * (K₀ * (c * B * a * b)))
        = 12 * K₀ * B * (a * b * c) := by ring
      _ ≤ latConstAt L₀ d R Q * (a * b * c) := mul_le_mul_of_nonneg_right h12 habc
      _ = latConstAt L₀ d R Q * a * b * c := by ring
  refine ⟨fun η k ↦ ?_, fun k ↦ ?_⟩
  · change ‖latDiagTri L Q η u v w k‖ ≤ _
    unfold latDiagTri
    refine le_trans ?_ hfinal
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    gcongr
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ _ fun l _ ↦ ?_).trans (le_of_eq (hcard2 _))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul (hwc.1 η k) ?_ (abs_nonneg _) hc
      refine abs_lat_tsum_le hL₀ hL hR.le (by positivity) (fun p hp ↦ ?_) fun p ↦ ?_
      · rcases hp with hp | hp
        · rw [latCrossOrient_eq_zero (hu2 _ hp)]
          simp
        · rw [latCrossOrient_eq_zero (hv2 _ hp)]
          simp
      · refine (Complex.abs_im_le_norm _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
        exact mul_le_mul (mul_le_mul (hQ _ _) (norm_latCrossOrient_le hua.2 _ _) (norm_nonneg _)
          hB0) (norm_latCrossOrient_le hvb.2 _ _) (norm_nonneg _) (by positivity)
    · refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ _ fun l _ ↦ ?_).trans (le_of_eq (hcard4 _))
      rw [Complex.norm_real, Real.norm_eq_abs]
      refine abs_lat_tsum_le hL₀ hL hR.le (by positivity) (fun p hp ↦ ?_) fun p ↦ ?_
      · rcases hp with hp | hp
        · rw [hu1 _ η hp]
          simp
        · rw [latCrossOrient_eq_zero (hv2 _ hp)]
          simp
      · refine (Complex.abs_im_le_norm _).trans ?_
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
        calc ‖latCrossOrient η w.2 k‖ * ‖Q η (msSlice l (freq L p.1) (freq L p.2) (freq L k))‖ *
              ‖u.1 η p.1‖ * ‖latCrossOrient η v.2 (-p.2)‖ ≤ c * B * a * b := by
              gcongr
              · exact norm_latCrossOrient_le hwc.2 _ _
              · exact hQ _ _
              · exact hua.1 _ _
              · exact norm_latCrossOrient_le hvb.2 _ _
          _ = c * B * a * b := rfl
  · change ‖latCrossTri L Q u v w k‖ ≤ _
    unfold latCrossTri
    refine le_trans ?_ hfinal
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
    have hcomb : 2 * (c * (K₀ * (2 * B * a * b))) + 4 * (K₀ * (2 * B * c * a * b)) ≤
        2 * (2 * (c * (K₀ * (B * a * b))) + 4 * (K₀ * (c * B * a * b))) := le_of_eq (by ring)
    refine le_trans ?_ hcomb
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ _ fun l _ ↦ ?_).trans (le_of_eq (hcard2 _))
      rw [norm_mul]
      refine mul_le_mul (hwc.2 k) ?_ (norm_nonneg _) hc
      refine norm_lat_tsum_le hL₀ hL hR.le (by positivity) (fun p hp ↦ ?_) fun p ↦ ?_
      · rcases hp with hp | hp
        · rw [hu2 _ hp]
          simp
        · rw [hv2 _ hp]
          simp
      · rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
        refine mul_le_mul (mul_le_mul ((norm_sub_le _ _).trans ?_) (hua.2 _) (norm_nonneg _)
          (by positivity)) (hvb.2 _) (norm_nonneg _) (by positivity)
        rw [Complex.norm_conj]
        linarith [hQ 0 (msSlice l (freq L p.1) (freq L p.2) (freq L k)),
          hQ 1 (msSlice l (freq L p.1) (freq L p.2) (freq L k))]
    · refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ _ fun l _ ↦ ?_).trans (le_of_eq (hcard4 _))
      refine norm_lat_tsum_le hL₀ hL hR.le (by positivity) (fun p hp ↦ ?_) fun p ↦ ?_
      · rcases hp with hp | hp
        · rw [hu1 _ 0 hp, hu1 _ 1 hp]
          simp
        · rw [hv2 _ hp]
          simp
      · rw [norm_mul, Complex.norm_conj]
        refine mul_le_mul ((norm_sub_le _ _).trans ?_) (hvb.2 _) (norm_nonneg _) (by positivity)
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_conj]
        have e1 : ‖w.1 1 k‖ * ‖Q 0 (msSlice l (freq L p.1) (freq L p.2) (freq L k))‖ *
            ‖u.1 0 p.1‖ ≤ c * B * a := by
          gcongr
          · exact hwc.1 _ _
          · exact hQ _ _
          · exact hua.1 _ _
        have e2 : ‖w.1 0 k‖ * ‖Q 1 (msSlice l (freq L p.1) (freq L p.2) (freq L k))‖ *
            ‖u.1 1 p.1‖ ≤ c * B * a := by
          gcongr
          · exact hwc.1 _ _
          · exact hQ _ _
          · exact hua.1 _ _
        linarith

/-- **Eq. (5.14)** (the lattice cubic norm bound), for box sizes `L ≥ 1`, with
`Λ = latConst d R Q`. -/
theorem latBound_latTri {d : ℕ} {L R : ℝ} (hL : 1 ≤ L) (hR : 0 < R)
    (Q : Fin 2 → Multiplier d) (u v w : LatFun d) (a b c : ℝ) (hu : LatSupported L R u)
    (hv : LatSupported L R v) (hua : LatBound u a) (hvb : LatBound v b) (hwc : LatBound w c) :
    LatBound (latTri L Q u v w) (latConst d R Q * a * b * c) := by
  rw [← latConstAt_one]
  exact latBound_latTri_of_le one_pos hL hR Q u v w a b c hu hv hua hvb hwc

/-! ### The Catalan bounds -/

theorem norm_sum_integral_le (n : ℕ) {t Λ : ℝ} (ht : 0 ≤ t)
    (g : (Fin 3 → ℕ) → ℝ → ℂ) (a : ℕ → ℝ)
    (hg : ∀ p ∈ Finset.Nat.antidiagonalTuple 3 n, ∀ s ∈ Set.Ioc 0 t,
      ‖g p s‖ ≤ Λ * (a (p 0) * a (p 1) * a (p 2))) :
    ‖∑ p ∈ Finset.Nat.antidiagonalTuple 3 n, ∫ s in (0 : ℝ)..t, g p s‖ ≤
      t * Λ * ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n, a (p 0) * a (p 1) * a (p 2) := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := Λ * (a (p 0) * a (p 1) * a (p 2))) fun s hs ↦ ?_).trans ?_
  · rw [Set.uIoc_of_le ht] at hs
    exact hg p hp s hs
  · rw [sub_zero, abs_of_nonneg ht]
    exact le_of_eq (by ring)

/-- **The Catalan bound** for box sizes `L ≥ L₀ > 0`: from the recursion, the support and the
cubic bound with `Λ = latConstAt L₀ d R Q`,
`‖ρ_{L,n}(t)‖ ≤ M_* (Λ M_*² δ)ⁿ C_n ≤ M_* (8 Λ M_*² δ)ⁿ` on `[0, δ]`. -/
theorem latBound_of_recursion_of_le {d : ℕ} {L₀ L R : ℝ} (hL₀ : 0 < L₀) (hL : L₀ ≤ L)
    (hR : 0 < R) (Q : Fin 2 → Multiplier d) (ρ : ℕ → ℝ → LatFun d)
    (hrec : ∀ (n : ℕ) (t : ℝ), 0 ≤ t → ∀ k : Fin d → ℤ,
      (∀ η, (ρ (n + 1) t).1 η k =
        ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n, ∫ s in (0 : ℝ)..t,
          (latTri L Q (ρ (p 0) s) (ρ (p 1) s) (ρ (p 2) s)).1 η k) ∧
      (ρ (n + 1) t).2 k =
        ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n, ∫ s in (0 : ℝ)..t,
          (latTri L Q (ρ (p 0) s) (ρ (p 1) s) (ρ (p 2) s)).2 k)
    (hsupp : ∀ (n : ℕ) (t : ℝ), LatSupported L R (ρ n t)) {Ms : ℝ} (hMs : 1 ≤ Ms)
    (h0 : ∀ t, LatBound (ρ 0 t) Ms) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ (n : ℕ), ∀ t ∈ Icc 0 δ,
      LatBound (ρ n t) (Ms * (latConstAt L₀ d R Q * Ms ^ 2 * δ) ^ n * ternCatalan n) ∧
      LatBound (ρ n t) (Ms * (8 * latConstAt L₀ d R Q * Ms ^ 2 * δ) ^ n) := by
  set Λ := latConstAt L₀ d R Q with hΛ
  have hΛ0 : 0 ≤ Λ := (zero_le_one.trans (one_le_latConstAt L₀ d R Q))
  set X := Λ * Ms ^ 2 * δ with hX
  have hX0 : 0 ≤ X := by positivity
  set a : ℕ → ℝ := fun m ↦ Ms * X ^ m * ternCatalan m with ha
  have ha0 : ∀ m, 0 ≤ a m := fun m ↦ by positivity
  have hmain : ∀ n, ∀ t ∈ Icc 0 δ, LatBound (ρ n t) (a n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      intro t ht
      rcases n with _ | n
      · simpa [ha, ternCatalan_zero] using h0 t
      · have hstep : ∀ p ∈ Finset.Nat.antidiagonalTuple 3 n, ∀ s ∈ Set.Ioc 0 t,
            LatBound (latTri L Q (ρ (p 0) s) (ρ (p 1) s) (ρ (p 2) s))
              (Λ * (a (p 0) * a (p 1) * a (p 2))) := by
          intro p hp s hs
          have hsδ : s ∈ Icc 0 δ := ⟨hs.1.le, hs.2.trans ht.2⟩
          have hpi : ∀ i, p i < n + 1 := fun i ↦ by
            have := Finset.Nat.mem_antidiagonalTuple.mp hp
            rw [Fin.sum_univ_three] at this
            fin_cases i <;> simp <;> omega
          have h := latBound_latTri_of_le hL₀ hL hR Q _ _ _ _ _ _ (hsupp _ s) (hsupp _ s)
            (IH _ (hpi 0) s hsδ) (IH _ (hpi 1) s hsδ) (IH _ (hpi 2) s hsδ)
          rwa [show Λ * (a (p 0) * a (p 1) * a (p 2)) =
            latConstAt L₀ d R Q * a (p 0) * a (p 1) * a (p 2) by rw [hΛ]; ring]
        have hsum : ∀ c : ℝ, (∀ p ∈ Finset.Nat.antidiagonalTuple 3 n,
            ∀ s ∈ Set.Ioc 0 t, c = c) → t * Λ * ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n,
              a (p 0) * a (p 1) * a (p 2) ≤ a (n + 1) := by
          intro _ _
          have hprod : ∀ p ∈ Finset.Nat.antidiagonalTuple 3 n,
              a (p 0) * a (p 1) * a (p 2) =
                Ms ^ 3 * X ^ n *
                  (ternCatalan (p 0) * ternCatalan (p 1) * ternCatalan (p 2) : ℕ) := by
            intro p hp
            have hs := Finset.Nat.mem_antidiagonalTuple.mp hp
            rw [Fin.sum_univ_three] at hs
            simp only [ha]
            rw [← hs]
            push_cast
            ring
          rw [Finset.sum_congr rfl hprod, ← Finset.mul_sum]
          simp only [ha]
          rw [ternCatalan_succ]
          push_cast
          have ht' : t ≤ δ := ht.2
          have hC0 : (0 : ℝ) ≤ ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n,
              (ternCatalan (p 0) : ℝ) * ternCatalan (p 1) * ternCatalan (p 2) := by positivity
          calc t * Λ * (Ms ^ 3 * X ^ n * ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n,
                (ternCatalan (p 0) : ℝ) * ternCatalan (p 1) * ternCatalan (p 2))
              ≤ δ * Λ * (Ms ^ 3 * X ^ n * ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n,
                (ternCatalan (p 0) : ℝ) * ternCatalan (p 1) * ternCatalan (p 2)) := by
                gcongr
            _ = Ms * X ^ (n + 1) * ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n,
                (ternCatalan (p 0) : ℝ) * ternCatalan (p 1) * ternCatalan (p 2) := by
                rw [hX]
                ring
        have hfin := hsum 0 fun _ _ _ _ ↦ rfl
        refine ⟨fun η k ↦ ?_, fun k ↦ ?_⟩
        · rw [(hrec n t ht.1 k).1 η]
          exact (norm_sum_integral_le n ht.1 _ a fun p hp s hs ↦
            (hstep p hp s hs).1 η k).trans hfin
        · rw [(hrec n t ht.1 k).2]
          exact (norm_sum_integral_le n ht.1 _ a fun p hp s hs ↦
            (hstep p hp s hs).2 k).trans hfin
  intro n t ht
  refine ⟨hmain n t ht, ?_⟩
  have h := hmain n t ht
  have hle : a n ≤ Ms * (8 * Λ * Ms ^ 2 * δ) ^ n := by
    simp only [ha]
    calc Ms * X ^ n * (ternCatalan n : ℝ) ≤ Ms * X ^ n * 8 ^ n :=
          mul_le_mul_of_nonneg_left (ternCatalan_le n) (by positivity)
      _ = Ms * (8 * Λ * Ms ^ 2 * δ) ^ n := by rw [hX, mul_assoc, ← mul_pow]; ring
  exact ⟨fun η k ↦ (h.1 η k).trans hle, fun k ↦ (h.2 k).trans hle⟩

/-- **The Catalan bound** for box sizes `L ≥ 1`, with `Λ = latConst d R Q`. -/
theorem latBound_of_recursion {d : ℕ} {L R : ℝ} (hL : 1 ≤ L) (hR : 0 < R)
    (Q : Fin 2 → Multiplier d) (ρ : ℕ → ℝ → LatFun d)
    (hrec : ∀ (n : ℕ) (t : ℝ), 0 ≤ t → ∀ k : Fin d → ℤ,
      (∀ η, (ρ (n + 1) t).1 η k =
        ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n, ∫ s in (0 : ℝ)..t,
          (latTri L Q (ρ (p 0) s) (ρ (p 1) s) (ρ (p 2) s)).1 η k) ∧
      (ρ (n + 1) t).2 k =
        ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n, ∫ s in (0 : ℝ)..t,
          (latTri L Q (ρ (p 0) s) (ρ (p 1) s) (ρ (p 2) s)).2 k)
    (hsupp : ∀ (n : ℕ) (t : ℝ), LatSupported L R (ρ n t)) {Ms : ℝ} (hMs : 1 ≤ Ms)
    (h0 : ∀ t, LatBound (ρ 0 t) Ms) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ (n : ℕ), ∀ t ∈ Icc 0 δ,
      LatBound (ρ n t) (Ms * (latConst d R Q * Ms ^ 2 * δ) ^ n * ternCatalan n) ∧
      LatBound (ρ n t) (Ms * (8 * latConst d R Q * Ms ^ 2 * δ) ^ n) := by
  rw [← latConstAt_one]
  exact latBound_of_recursion_of_le one_pos hL hR Q ρ hrec hsupp hMs h0 hδ

end WaveTurbulence
