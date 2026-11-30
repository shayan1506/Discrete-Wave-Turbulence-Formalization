/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.DysonDerivativeL2
public import WaveTurbulence.SummedCoupleEstimate

/-!
# Moment bounds for the time derivatives of the Dyson iterates

`dysonDerivativeMomentBounds` (`d ≥ 1`, every `β > 0`): under the hypotheses of Proposition 3.16
(summed couple estimate), there is `Λ > 0` such that for `δ ∈ (0, δ₀]`, all large `L`, `j ≥ 1`
with `2j ≤ |ln ε|³`, `t ∈ [0, δ]` and all `k`:
`E|d/dt \widehat{F_j^η}(ε^{-1}t,k)|² ≤ Λ L^{4d} (Λδ)^{2j-2}` and
`E|(∂_s \widehat{F_j^η})(ε^{-1}t,k)|² ≤ Λ ε² L^{4d} (Λδ)^{2j-2}` (with differentiability and
integrability).

These bounds are not stated in the paper. The library's proof of the high-probability estimate
(3.43) of Corollary 3.17 (`DysonSobolev.lean`) uses them through a temporal Sobolev inequality,
where the paper argues pathwise with the fundamental theorem of calculus and eq. (3.42).

The constants: `Λ₁` from Proposition 3.16 (the input bound
`E|\widehat{F_r^{η,ι}}|² ≤ Λ₁(Λ₁δ)^{2r}` for `r ≥ 1`, eq. (3.33)), `B_M` for `r = 0`,
`Λ₂ = max(Λ₁, B_M, 1)`, and `Λ = max(a, b, 1)` with
`a = (2R+3)^{8d} B_Q² 9⁵ Λ₂⁵`, `b = 1024 · 5^{8d} · 9⁴ · Λ₂²`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open MeasureTheory ProbabilityTheory Finset Torus LabelledTree WienerAlgebra

theorem card_antidiagonalTuple_le (n : ℕ) :
    ((Nat.antidiagonalTuple 5 n).card : ℝ) ≤ ((n : ℝ) + 1) ^ 5 := by
  have hsub : Nat.antidiagonalTuple 5 n ⊆ Fintype.piFinset fun _ : Fin 5 ↦ range (n + 1) := by
    intro m hm
    have h := Nat.mem_antidiagonalTuple.mp hm
    refine Fintype.mem_piFinset.mpr fun i ↦ mem_range.mpr (Nat.lt_succ_of_le ?_)
    rw [← h]
    exact single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
  have := card_le_card hsub
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, card_range] at this
  exact_mod_cast this

theorem prod_nine_pow_mul {n : ℕ} {m : Fin 5 → ℕ} (hm : m ∈ Nat.antidiagonalTuple 5 n)
    (Λ₂ δ : ℝ) :
    ∏ i, ((9 : ℝ) ^ (4 * m i + 1) * (Λ₂ * (Λ₂ * δ) ^ (2 * m i))) =
      9 ^ (4 * n + 5) * Λ₂ ^ 5 * (Λ₂ * δ) ^ (2 * n) := by
  have h := Nat.mem_antidiagonalTuple.mp hm
  rw [prod_mul_distrib, prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, prod_const,
    card_univ, Fintype.card_fin, ← mul_sum, sum_add_distrib, ← mul_sum, h]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  ring

/-- The count `|{(n_a)}| · |box_n|^4 ≤ 2^{5n} (5^n(2R+3))^{4d} L^{4d}`. -/
theorem count_le {d : ℕ} {R L : ℝ} (hR : 0 < R) (hL1 : 1 ≤ L) (n : ℕ) :
    (((Nat.antidiagonalTuple 5 n).card * (boxF (d := d) ⌈R * L⌉ n).card ^ 4 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (5 * n) * ((5 : ℝ) ^ n * (2 * R + 3)) ^ (4 * d) * L ^ (4 * d) := by
  have hL0 : 0 < L := by linarith
  have hc0 : 0 ≤ ⌈R * L⌉ := Int.ceil_nonneg (by positivity)
  have hcL : (2 * (⌈R * L⌉ : ℝ) + 1) ≤ (2 * R + 3) * L := by
    have := (Int.ceil_lt_add_one (R * L)).le
    nlinarith
  have hn1 : (n : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
  have hn4 : (4 * (n : ℝ) + 1) ≤ 5 ^ n := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 4 by norm_num) n
    norm_num at this ⊢
    linarith
  push_cast
  have h1 := card_antidiagonalTuple_le n
  have h2 := card_boxF_le (d := d) hc0 n
  have hx : (4 * n + 1 : ℝ) * (2 * ⌈R * L⌉ + 1) ≤ (5 : ℝ) ^ n * (2 * R + 3) * L := by
    calc (4 * n + 1 : ℝ) * (2 * ⌈R * L⌉ + 1) ≤ 5 ^ n * ((2 * R + 3) * L) :=
          mul_le_mul hn4 hcL (by positivity) (by positivity)
      _ = 5 ^ n * (2 * R + 3) * L := by ring
  have h3 : ((boxF (d := d) ⌈R * L⌉ n).card : ℝ) ^ 4 ≤
      (((5 : ℝ) ^ n * (2 * R + 3)) * L) ^ (4 * d) := by
    calc ((boxF (d := d) ⌈R * L⌉ n).card : ℝ) ^ 4
        ≤ (((4 * n + 1 : ℝ) * (2 * ⌈R * L⌉ + 1)) ^ d) ^ 4 :=
          pow_le_pow_left₀ (by positivity) h2 4
      _ ≤ ((((5 : ℝ) ^ n * (2 * R + 3)) * L) ^ d) ^ 4 :=
          pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hx d) 4
      _ = (((5 : ℝ) ^ n * (2 * R + 3)) * L) ^ (4 * d) := by rw [← pow_mul, mul_comm d 4]
  calc ((Nat.antidiagonalTuple 5 n).card : ℝ) * ((boxF (d := d) ⌈R * L⌉ n).card : ℝ) ^ 4
      ≤ ((n : ℝ) + 1) ^ 5 * (((5 : ℝ) ^ n * (2 * R + 3)) * L) ^ (4 * d) :=
        mul_le_mul h1 h3 (by positivity) (by positivity)
    _ ≤ ((2 : ℝ) ^ n) ^ 5 * (((5 : ℝ) ^ n * (2 * R + 3)) * L) ^ (4 * d) := by gcongr
    _ = (2 : ℝ) ^ (5 * n) * ((5 : ℝ) ^ n * (2 * R + 3)) ^ (4 * d) * L ^ (4 * d) := by
        rw [mul_pow ((5 : ℝ) ^ n * (2 * R + 3)) L, ← pow_mul, mul_comm n 5]
        ring

/-- The constant: `(2^{5n}(5^n(2R+3))^{4d})² B_Q² 9^{4n+5} Λ₂^{2n+5} ≤ Λ^{2n+1}`. -/
theorem poly_le {d n : ℕ} {R BQ Λ₂ : ℝ} (hR : 0 ≤ R) (hΛ₂ : 1 ≤ Λ₂) :
    ((2 : ℝ) ^ (5 * n) * ((5 : ℝ) ^ n * (2 * R + 3)) ^ (4 * d)) ^ 2 * BQ ^ 2 *
        (9 ^ (4 * n + 5) * Λ₂ ^ 5 * Λ₂ ^ (2 * n)) ≤
      (max (max ((2 * R + 3) ^ (8 * d) * BQ ^ 2 * 9 ^ 5 * Λ₂ ^ 5)
        (2 ^ 10 * 5 ^ (8 * d) * 9 ^ 4 * Λ₂ ^ 2)) 1) ^ (2 * n + 1) := by
  set a : ℝ := (2 * R + 3) ^ (8 * d) * BQ ^ 2 * 9 ^ 5 * Λ₂ ^ 5 with ha
  set b : ℝ := 2 ^ 10 * 5 ^ (8 * d) * 9 ^ 4 * Λ₂ ^ 2 with hb
  set Λ : ℝ := max (max a b) 1 with hΛ
  have hΛ1 : 1 ≤ Λ := le_max_right _ _
  have e_b : b ^ n = ((2 : ℝ) ^ n) ^ 10 * ((5 : ℝ) ^ n) ^ (8 * d) * ((9 : ℝ) ^ n) ^ 4 *
      (Λ₂ ^ n) ^ 2 := by
    rw [hb, mul_pow, mul_pow, mul_pow]
    simp only [← pow_mul]
    ring
  have e_L : ((2 : ℝ) ^ (5 * n) * ((5 : ℝ) ^ n * (2 * R + 3)) ^ (4 * d)) ^ 2 * BQ ^ 2 *
      (9 ^ (4 * n + 5) * Λ₂ ^ 5 * Λ₂ ^ (2 * n)) =
      a * (((2 : ℝ) ^ n) ^ 10 * ((5 : ℝ) ^ n) ^ (8 * d) * ((9 : ℝ) ^ n) ^ 4 * (Λ₂ ^ n) ^ 2) := by
    rw [ha, mul_pow ((5 : ℝ) ^ n) (2 * R + 3), pow_add]
    simp only [← pow_mul]
    ring
  rw [e_L, ← e_b]
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  calc a * b ^ n ≤ Λ * Λ ^ n :=
        mul_le_mul ((le_max_left _ _).trans (le_max_left _ _))
          (pow_le_pow_left₀ hb0 ((le_max_right _ _).trans (le_max_left _ _)) n)
          (by positivity) (by positivity)
    _ ≤ Λ * (Λ ^ 2) ^ n := by
        gcongr
        nlinarith
    _ = Λ ^ (2 * n + 1) := by ring

/-- The final arithmetic. -/
theorem final_bound {d n : ℕ} {ε L BQ qn Λ₂ δ X C Λ : ℝ} (hε : 0 < ε) (hL : 0 < L)
    (hq0 : 0 ≤ qn) (hq : qn ≤ BQ) (hΛ₂ : 0 ≤ Λ₂) (hδ : 0 ≤ δ) (hX0 : 0 ≤ X)
    (hX : X ≤ C * L ^ (4 * d))
    (hpoly : C ^ 2 * BQ ^ 2 * (9 ^ (4 * n + 5) * Λ₂ ^ 5 * Λ₂ ^ (2 * n)) ≤ Λ ^ (2 * n + 1)) :
    X ^ 2 * (|ε| / L ^ (2 * d) * qn) ^ 2 * (9 ^ (4 * n + 5) * Λ₂ ^ 5 * (Λ₂ * δ) ^ (2 * n)) ≤
      Λ * ε ^ 2 * L ^ (4 * d) * (Λ * δ) ^ (2 * n) := by
  have hC0 : 0 ≤ C * L ^ (4 * d) := hX0.trans hX
  calc X ^ 2 * (|ε| / L ^ (2 * d) * qn) ^ 2 * (9 ^ (4 * n + 5) * Λ₂ ^ 5 * (Λ₂ * δ) ^ (2 * n))
      ≤ (C * L ^ (4 * d)) ^ 2 * (ε / L ^ (2 * d) * BQ) ^ 2 *
          (9 ^ (4 * n + 5) * Λ₂ ^ 5 * (Λ₂ * δ) ^ (2 * n)) := by
        rw [abs_of_pos hε]
        gcongr
    _ = ε ^ 2 * L ^ (4 * d) * δ ^ (2 * n) *
          (C ^ 2 * BQ ^ 2 * (9 ^ (4 * n + 5) * Λ₂ ^ 5 * Λ₂ ^ (2 * n))) := by
        rw [mul_pow Λ₂ δ]
        field_simp
        ring
    _ ≤ ε ^ 2 * L ^ (4 * d) * δ ^ (2 * n) * Λ ^ (2 * n + 1) := by gcongr
    _ = Λ * ε ^ 2 * L ^ (4 * d) * (Λ * δ) ^ (2 * n) := by ring

/-- Chain rule for `t ↦ f(c t)`. -/
theorem hasDerivAt_comp_mul {f : ℝ → ℂ} {D : ℂ} {c t : ℝ} (hc : 0 < c)
    (h : HasDerivAt f D (c * t)) :
    HasDerivAt (fun t' ↦ f (c * t')) (c • D) t ∧
      ‖deriv (fun t' ↦ f (c * t')) t‖ ^ 2 = c ^ 2 * ‖D‖ ^ 2 := by
  have hlin : HasDerivAt (fun t' : ℝ ↦ c * t') c t := by
    simpa using (hasDerivAt_id t).const_mul c
  have hcomp : HasDerivAt (fun t' ↦ f (c * t')) (c • D) t := h.scomp t hlin
  refine ⟨hcomp, ?_⟩
  rw [hcomp.deriv, norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_pow]

/-- **The moment bounds for the time derivatives of the Dyson iterates**, for `d ≥ 1` and every
`β > 0`: `E|d/dt \widehat{F_j^η}(ε^{-1}t,k)|² ≤ Λ L^{4d} (Λδ)^{2j-2}` and
`E|(∂_s \widehat{F_j^η})(ε^{-1}t,k)|² ≤ Λ ε² L^{4d} (Λδ)^{2j-2}`, with differentiability and
integrability. -/
theorem dysonDerivativeMomentBounds {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    (Q : Fin 2 → Multiplier d) (hQint : ∀ η, Integrable fun p ↦ Q η p)
    (hQlip : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {R BM : ℝ} (hR : 0 < R)
    (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) :
    ∃ Λ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ L₀ > (0 : ℝ), ∀ L, L₀ ≤ L →
      ∀ [Fact (0 < L)] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        (fIni : Ω → Fin 2 → WienerAlgebra d L),
        IsGaussianInitialData P L (fun k η ω ↦ Torus.fourierHat (fIni ω η) k) M →
        ∀ j : ℕ, 1 ≤ j → (2 * j : ℝ) ≤ |Real.log (L ^ (-1 / β))| ^ 3 →
        ∀ (η : Fin 2) (t : ℝ), t ∈ Set.Icc 0 δ → ∀ k : Fin d → ℤ,
          (∀ ω, DifferentiableAt ℝ (fun t' ↦ Torus.fourierHat (dysonCoeff (L ^ (-1 / β)) Q
            (fIni ω) j η ((L ^ (-1 / β))⁻¹ * t')) k) t) ∧
          Integrable (fun ω ↦ ‖deriv (fun t' ↦ Torus.fourierHat (dysonCoeff (L ^ (-1 / β)) Q
            (fIni ω) j η ((L ^ (-1 / β))⁻¹ * t')) k) t‖ ^ 2) P ∧
          ∫ ω, ‖deriv (fun t' ↦ Torus.fourierHat (dysonCoeff (L ^ (-1 / β)) Q
            (fIni ω) j η ((L ^ (-1 / β))⁻¹ * t')) k) t‖ ^ 2 ∂P ≤
            Λ * L ^ (4 * d) * (Λ * δ) ^ (2 * j - 2) ∧
          Integrable (fun ω ↦ ‖deriv (fun s ↦ Torus.fourierHat (dysonCoeff (L ^ (-1 / β)) Q
            (fIni ω) j η s) k) ((L ^ (-1 / β))⁻¹ * t)‖ ^ 2) P ∧
          ∫ ω, ‖deriv (fun s ↦ Torus.fourierHat (dysonCoeff (L ^ (-1 / β)) Q
            (fIni ω) j η s) k) ((L ^ (-1 / β))⁻¹ * t)‖ ^ 2 ∂P ≤
            Λ * (L ^ (-1 / β)) ^ 2 * L ^ (4 * d) * (Λ * δ) ^ (2 * j - 2) := by
  obtain ⟨Λ₁, hΛ₁, ν, hν, δ₀, hδ₀, hE1⟩ :=
    summedOrdinaryCoupleEstimate hd hβ Q hQint hQlip M hR hMb hM
  have hBM0 : 0 ≤ BM := (norm_nonneg _).trans (hMb 0 0 0)
  set BQ : ℝ := ‖Q 0‖ + ‖Q 1‖ with hBQdef
  have hBQ : ∀ η, ‖Q η‖ ≤ BQ := Fin.forall_fin_two.mpr
    ⟨le_add_of_nonneg_right (norm_nonneg _), le_add_of_nonneg_left (norm_nonneg _)⟩
  have hBQ0 : 0 ≤ BQ := by positivity
  set Λ₂ : ℝ := max Λ₁ (max BM 1) with hΛ₂
  have hΛ₂1 : 1 ≤ Λ₂ := (le_max_right _ _).trans (le_max_right _ _)
  have hΛ₂0 : 0 < Λ₂ := by linarith
  set Λ : ℝ := max (max ((2 * R + 3) ^ (8 * d) * BQ ^ 2 * 9 ^ 5 * Λ₂ ^ 5)
    (2 ^ 10 * 5 ^ (8 * d) * 9 ^ 4 * Λ₂ ^ 2)) 1 with hΛ
  have hΛ1 : 1 ≤ Λ := le_max_right _ _
  have hΛ0 : 0 < Λ := by linarith
  refine ⟨Λ, hΛ0, δ₀, hδ₀, fun δ hδ hδ₀' ↦ ?_⟩
  obtain ⟨L₀₁, hL₀₁, hL⟩ := hE1 δ hδ hδ₀'
  refine ⟨max L₀₁ 1, by positivity, fun L hLL ↦ ?_⟩
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hLL
  intro hFact Ω mΩ P fIni hdata j hj hjl η t ht k
  have hLL' : L₀₁ ≤ L := (le_max_left _ _).trans hLL
  have hL0 : 0 < L := by linarith
  set ε : ℝ := L ^ (-1 / β) with hεdef
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hL0 _
  set s : ℝ := ε⁻¹ * t with hsdef
  have hs : 0 ≤ s := mul_nonneg (inv_nonneg.mpr hε0.le) ht.1
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  -- the input second moments
  have hZ2 : ∀ r : ℕ, r ≤ n → ∀ (η' : Fin 2) (ι' : ℤˣ) (p : Fin d → ℤ),
      ∫ ω, ‖fourierHat (signedDysonCoeff ε Q (fIni ω) r η' ι' s) p‖ ^ 2 ∂P ≤
        Λ₂ * (Λ₂ * δ) ^ (2 * r) := by
    intro r hr η' ι' p
    rcases Nat.eq_zero_or_pos r with rfl | hr1
    · simp only [mul_zero, pow_zero, mul_one]
      exact (integral_sq_fourierHat_signedDysonCoeff_zero_le ε Q hMb fIni hdata η' ι' s p).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · set q : Fin d → ℤ := if ι' = 1 then p else -p with hq
      have hnorm : ∀ ω, ‖fourierHat (signedDysonCoeff ε Q (fIni ω) r η' ι' s) p‖ =
          ‖fourierHat (dysonCoeff ε Q (fIni ω) r η' s) q‖ := by
        intro ω
        rw [signedDysonCoeff, hq]
        by_cases hι : ι' = 1
        · simp [hι, signConjugate_one]
        · rw [show signConjugate ι' (dysonCoeff ε Q (fIni ω) r η' s) =
              conjugate (dysonCoeff ε Q (fIni ω) r η' s) by simp [signConjugate, hι],
            WienerAlgebra.fourierHat_conj, Complex.norm_conj]
          simp [hι]
      simp_rw [hnorm]
      have hr2 : (2 * r : ℝ) ≤ |Real.log ε| ^ 3 := by
        have : (2 * r : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by
          push_cast
          have : (r : ℝ) ≤ n := by exact_mod_cast hr
          linarith
        exact this.trans hjl
      have hE := ((hL L hLL').2 P fIni hdata r hr1 hr2 η' t ht q).2
      refine hE.trans ?_
      have hΛ₁₂ : Λ₁ ≤ Λ₂ := le_max_left _ _
      gcongr
  -- the core bound
  have hW0 : (0 : ℝ) ≤ 9 ^ (4 * n + 5) * Λ₂ ^ 5 * (Λ₂ * δ) ^ (2 * n) := by positivity
  have hW : ∀ m ∈ Nat.antidiagonalTuple 5 n, ∀ p : Fin 5 → Fin d → ℤ,
      ∏ i, ((2 * 5 - 1 : ℝ) ^ (4 * m i + 1) *
        ∫ ω, ‖fourierHat (signedDysonCoeff ε Q (fIni ω) (m i) (childColour η i)
          (childSign 1 i) s) (p i)‖ ^ 2 ∂P) ≤ 9 ^ (4 * n + 5) * Λ₂ ^ 5 * (Λ₂ * δ) ^ (2 * n) := by
    intro m hm p
    have hmle : ∀ i, m i ≤ n := fun i ↦ by
      have h := Nat.mem_antidiagonalTuple.mp hm
      rw [← h]
      exact single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
    rw [← prod_nine_pow_mul hm Λ₂ δ]
    refine prod_le_prod₀ (fun i _ ↦ mul_nonneg (by norm_num) (integral_nonneg fun ω ↦
      by positivity)) fun i _ ↦ ?_
    rw [show (2 * 5 - 1 : ℝ) = 9 by norm_num]
    exact mul_le_mul_of_nonneg_left (hZ2 _ (hmle i) _ _ _) (by positivity)
  obtain ⟨hDint, hDle⟩ := integral_sq_fourierHat_dysonIntegrand_le ε Q hR hM fIni hdata n η hs k
    hW0 hW
  -- the bound on `E|∂_s F̂|²`
  have hmain : ∫ ω, ‖fourierHat (dysonIntegrand ε Q (fIni ω) n η s) k‖ ^ 2 ∂P ≤
      Λ * ε ^ 2 * L ^ (4 * d) * (Λ * δ) ^ (2 * n) :=
    hDle.trans (final_bound hε0 hL0 (norm_nonneg _) (hBQ η) hΛ₂0.le hδ.le (by positivity)
      (count_le hR hL1 n) (poly_le hR.le hΛ₂1))
  -- the derivatives
  have hderiv : ∀ ω, HasDerivAt
      (fun t' ↦ fourierHat (dysonCoeff ε Q (fIni ω) (n + 1) η (ε⁻¹ * t')) k)
      (ε⁻¹ • fourierHat (dysonIntegrand ε Q (fIni ω) n η s) k) t ∧
      ‖deriv (fun t' ↦ fourierHat (dysonCoeff ε Q (fIni ω) (n + 1) η (ε⁻¹ * t')) k) t‖ ^ 2 =
        ε⁻¹ ^ 2 * ‖fourierHat (dysonIntegrand ε Q (fIni ω) n η s) k‖ ^ 2 := fun ω ↦
    hasDerivAt_comp_mul (inv_pos.mpr hε0)
      (hasDerivAt_fourierHat_dysonCoeff_succ ε Q (fIni ω) n η s k)
  have hfun_t : (fun ω ↦
      ‖deriv (fun t' ↦ fourierHat (dysonCoeff ε Q (fIni ω) (n + 1) η (ε⁻¹ * t')) k) t‖ ^ 2) =
      fun ω ↦ ε⁻¹ ^ 2 * ‖fourierHat (dysonIntegrand ε Q (fIni ω) n η s) k‖ ^ 2 :=
    funext fun ω ↦ (hderiv ω).2
  have hfun_s : (fun ω ↦
      ‖deriv (fun s' ↦ fourierHat (dysonCoeff ε Q (fIni ω) (n + 1) η s') k) s‖ ^ 2) =
      fun ω ↦ ‖fourierHat (dysonIntegrand ε Q (fIni ω) n η s) k‖ ^ 2 :=
    funext fun ω ↦ by rw [(hasDerivAt_fourierHat_dysonCoeff_succ ε Q (fIni ω) n η s k).deriv]
  have h2n : 2 * (n + 1) - 2 = 2 * n := by omega
  rw [h2n, hfun_t, hfun_s]
  refine ⟨fun ω ↦ (hderiv ω).1.differentiableAt, hDint.const_mul _, ?_, hDint, hmain⟩
  rw [integral_const_mul]
  calc ε⁻¹ ^ 2 * ∫ ω, ‖fourierHat (dysonIntegrand ε Q (fIni ω) n η s) k‖ ^ 2 ∂P
      ≤ ε⁻¹ ^ 2 * (Λ * ε ^ 2 * L ^ (4 * d) * (Λ * δ) ^ (2 * n)) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = Λ * L ^ (4 * d) * (Λ * δ) ^ (2 * n) := by
        rw [inv_pow]
        field_simp

end WaveTurbulence
