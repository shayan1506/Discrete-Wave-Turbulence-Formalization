/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.SignedOperator
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The lattice bound for the flower-frequency envelope

The envelope `𝔮` of eq. (3.62) and its lattice bound `L^{-d} ∑_z 𝔮(z)^P ≤ Λ` in the proof of
Proposition 3.24. The library proves the bound with the exponent `5d + 2` by a disjoint-box
argument; the paper takes `P = 6d + 2` and deduces the bound from Lemma A.3 (uniform coordinate
slice sampling). Since `𝔮` is bounded, the exponent `5d + 2` gives the bound for every larger
exponent.

For a vertex coefficient `Q` and a slot `j`, the envelope
`q(z) = sup_{(y_i)_{i ≠ j}} |Q(y_1, …, y_{j-1}, z, y_{j+1}, …, y_5)|` (`slotEnv`) satisfies
`L^{-d} ∑_{z ∈ ℤ_L^d} q(z)^{5d+2} ≤ Λ` uniformly in `L ≥ 1`, when `Q` is bounded, Lipschitz and
integrable (`lattice_slotEnv_bound`). The envelope `𝔮(z)` of eq. (3.62) is the maximum over
the colour `η'`, the sign `ι'`, the slot `j` and the reflection `ς` of the slot envelopes of the
signed coefficients `Q_{ι'}^{η'}` at `ςz` (`flowerEnv`), and `lattice_flowerEnv_bound` gives
the lattice bound for it.

Proof: for each lattice point `z` pick `p` with `|Q(p)| > q(z)/2`, where `p` has `z` in slot `j`.
With `ρ = q(z)/(4B)` (`B ≥` the Lipschitz constant) and `r = min(h/2, ρ)` (`h = 1/L`), the box
`R_z` (slot `j` in the half-open cube of radius `r` around `z`, the other slots within `ρ` of `p`)
carries `|Q| ≥ q(z)/4`. The boxes are disjoint, so `∑_z (q(z)/4) |R_z| ≤ ∫ |Q|`. The two cases
`r = h/2` and `r = ρ` are handled together by `envelope_arith`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open MeasureTheory Finset Torus

variable {d : ℕ}

/-- The slot envelope `q(z) = sup_{(y_i)_{i ≠ j}} |Q(y_1, …, z, …, y_5)|`. -/
def slotEnv (Q : (Fin 5 → Fin d → ℝ) → ℂ) (j : Fin 5) (z : Fin d → ℝ) : ℝ :=
  ⨆ p : Fin 5 → Fin d → ℝ, ‖Q (Function.update p j z)‖

theorem bddAbove_slotEnv {Q : (Fin 5 → Fin d → ℝ) → ℂ} {BQ : ℝ} (hQb : ∀ p, ‖Q p‖ ≤ BQ)
    (j : Fin 5) (z : Fin d → ℝ) :
    BddAbove (Set.range fun p : Fin 5 → Fin d → ℝ ↦ ‖Q (Function.update p j z)‖) :=
  ⟨BQ, by rintro _ ⟨p, rfl⟩; exact hQb _⟩

theorem slotEnv_le {Q : (Fin 5 → Fin d → ℝ) → ℂ} {BQ : ℝ} (hQb : ∀ p, ‖Q p‖ ≤ BQ)
    (j : Fin 5) (z : Fin d → ℝ) : slotEnv Q j z ≤ BQ :=
  ciSup_le fun _ ↦ hQb _

theorem slotEnv_nonneg {Q : (Fin 5 → Fin d → ℝ) → ℂ} {BQ : ℝ} (hQb : ∀ p, ‖Q p‖ ≤ BQ)
    (j : Fin 5) (z : Fin d → ℝ) : 0 ≤ slotEnv Q j z :=
  (norm_nonneg _).trans (le_ciSup (bddAbove_slotEnv hQb j z) 0)

/-- The pointwise arithmetic: with `x = 2Ba` (`a = q/(2B)`),
`h^d x^{5d+2} ≤ C · (x/4) · min(h, a)^d · a^{4d}`. -/
theorem envelope_arith {h B BQ a : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) (hB : 0 < B) (ha : 0 ≤ a)
    (haQ : 2 * B * a ≤ BQ) :
    h ^ d * (2 * B * a) ^ (5 * d + 2) ≤
      4 * (2 * B) ^ (4 * d) * max (BQ ^ (d + 1)) ((2 * B) ^ d * BQ) *
        (2 * B * a / 4 * (min h a ^ d * a ^ (4 * d))) := by
  set M := max (BQ ^ (d + 1)) ((2 * B) ^ d * BQ) with hM
  set x := 2 * B * a with hx
  have hx0 : 0 ≤ x := by positivity
  have hBQ : 0 ≤ BQ := hx0.trans haQ
  have hxa : (2 * B) ^ (4 * d) * a ^ (4 * d) = x ^ (4 * d) := by rw [hx, mul_pow (2 * B) a]
  rcases le_total h a with hha | hha
  · rw [min_eq_left hha]
    have hR : 4 * (2 * B) ^ (4 * d) * M * (x / 4 * (h ^ d * a ^ (4 * d))) =
        M * (h ^ d * x ^ (4 * d + 1)) := by
      rw [pow_succ, ← hxa]; ring
    have hL : h ^ d * x ^ (5 * d + 2) = x ^ (d + 1) * (h ^ d * x ^ (4 * d + 1)) := by
      rw [show 5 * d + 2 = (d + 1) + (4 * d + 1) by ring, pow_add]; ring
    rw [hR, hL]
    refine mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hx0 haQ _).trans (le_max_left _ _))
      (by positivity)
  · rw [min_eq_right hha]
    have hR : 4 * (2 * B) ^ (4 * d) * M * (x / 4 * (a ^ d * a ^ (4 * d))) =
        M * (x * a ^ (5 * d)) * ((2 * B) ^ (4 * d)) := by
      rw [show 5 * d = d + 4 * d by ring, pow_add]; ring
    have hxpow : x ^ (5 * d + 1) = (2 * B) ^ d * (2 * B) ^ (4 * d) * (x * a ^ (5 * d)) := by
      rw [hx, show 5 * d + 1 = 1 + (d + 4 * d) by ring, pow_add, mul_pow, pow_add, mul_pow]
      rw [show 5 * d = d + 4 * d by ring, pow_add]; ring
    have hhd : h ^ d ≤ 1 := pow_le_one₀ hh0.le hh1
    calc h ^ d * x ^ (5 * d + 2) ≤ 1 * (x ^ (5 * d + 1) * BQ) := by
          rw [pow_succ]
          exact mul_le_mul hhd (mul_le_mul_of_nonneg_left haQ (by positivity)) (by positivity)
            zero_le_one
      _ = (2 * B) ^ d * BQ * (x * a ^ (5 * d)) * ((2 * B) ^ (4 * d)) := by rw [hxpow]; ring
      _ ≤ M * (x * a ^ (5 * d)) * ((2 * B) ^ (4 * d)) := by
          gcongr
          exact le_max_right _ _
      _ = _ := hR.symm

/-- The box `R`: slot `j` in the half-open cube of radius `r` around `z`, every other slot `i`
in the open cube of radius `ρ` around `p i`. -/
def envBox (j : Fin 5) (z : Fin d → ℝ) (p : Fin 5 → Fin d → ℝ) (r ρ : ℝ) :
    Set (Fin 5 → Fin d → ℝ) :=
  Set.univ.pi fun i ↦ if i = j then Set.univ.pi fun k ↦ Set.Ico (z k - r) (z k + r)
    else Set.univ.pi fun k ↦ Set.Ioo (p i k - ρ) (p i k + ρ)

theorem measurableSet_envBox (j : Fin 5) (z : Fin d → ℝ) (p : Fin 5 → Fin d → ℝ) (r ρ : ℝ) :
    MeasurableSet (envBox j z p r ρ) :=
  MeasurableSet.univ_pi fun i ↦ by
    split_ifs
    · exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
    · exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo

theorem volume_envBox (j : Fin 5) (z : Fin d → ℝ) (p : Fin 5 → Fin d → ℝ) {r ρ : ℝ}
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) :
    volume (envBox j z p r ρ) =
      ENNReal.ofReal ((2 * r) ^ d) * ENNReal.ofReal ((2 * ρ) ^ d) ^ 4 := by
  have hI : ∀ (c : Fin d → ℝ) (t : ℝ), 0 ≤ t →
      volume (Set.univ.pi fun k ↦ Set.Ico (c k - t) (c k + t)) = ENNReal.ofReal ((2 * t) ^ d) := by
    intro c t ht
    rw [volume_pi_pi]
    simp only [Real.volume_Ico, show ∀ k, c k + t - (c k - t) = 2 * t from fun k ↦ by ring,
      prod_const, card_univ, Fintype.card_fin]
    rw [ENNReal.ofReal_pow (by positivity)]
  have hO : ∀ (c : Fin d → ℝ) (t : ℝ), 0 ≤ t →
      volume (Set.univ.pi fun k ↦ Set.Ioo (c k - t) (c k + t)) = ENNReal.ofReal ((2 * t) ^ d) := by
    intro c t ht
    rw [volume_pi_pi]
    simp only [Real.volume_Ioo, show ∀ k, c k + t - (c k - t) = 2 * t from fun k ↦ by ring,
      prod_const, card_univ, Fintype.card_fin]
    rw [ENNReal.ofReal_pow (by positivity)]
  rw [envBox, volume_pi_pi]
  have hv : ∀ i, volume (if i = j then Set.univ.pi (fun k ↦ Set.Ico (z k - r) (z k + r))
      else Set.univ.pi fun k ↦ Set.Ioo (p i k - ρ) (p i k + ρ)) =
      if i = j then ENNReal.ofReal ((2 * r) ^ d) else ENNReal.ofReal ((2 * ρ) ^ d) := by
    intro i
    split_ifs
    · exact hI z r hr
    · exact hO (p i) ρ hρ
  simp only [hv]
  fin_cases j <;> simp [Fin.prod_univ_five] <;> ring

theorem volume_envBox_ne_top (j : Fin 5) (z : Fin d → ℝ) (p : Fin 5 → Fin d → ℝ) {r ρ : ℝ}
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) : volume (envBox j z p r ρ) ≠ ⊤ := by
  rw [volume_envBox j z p hr hρ]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

theorem volume_real_envBox (j : Fin 5) (z : Fin d → ℝ) (p : Fin 5 → Fin d → ℝ) {r ρ : ℝ}
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) :
    volume.real (envBox j z p r ρ) = (2 * r) ^ d * (2 * ρ) ^ (4 * d) := by
  rw [Measure.real, volume_envBox j z p hr hρ, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity), ← pow_mul,
    mul_comm d 4]

/-- On the box, `|Q| ≥ |Q(p with z in slot j)| - Kρ`. -/
theorem norm_sub_le_of_mem_envBox {Q : (Fin 5 → Fin d → ℝ) → ℂ} {K : NNReal}
    (hQlip : LipschitzWith K Q) {j : Fin 5} {z : Fin d → ℝ} {p : Fin 5 → Fin d → ℝ} {r ρ : ℝ}
    (hrρ : r ≤ ρ) (hρ : 0 ≤ ρ) {x : Fin 5 → Fin d → ℝ} (hx : x ∈ envBox j z p r ρ) :
    ‖Q (Function.update p j z)‖ - K * ρ ≤ ‖Q x‖ := by
  have hdist : dist x (Function.update p j z) ≤ ρ := by
    rw [dist_eq_norm, pi_norm_le_iff_of_nonneg hρ]
    intro i
    have hxi := (Set.mem_univ_pi.mp hx) i
    rw [pi_norm_le_iff_of_nonneg hρ]
    intro k
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte] at hxi
      have hk := (Set.mem_univ_pi.mp hxi) k
      simp only [Pi.sub_apply, Function.update_self, Real.norm_eq_abs]
      rw [abs_le]
      constructor <;> linarith [hk.1, hk.2]
    · simp only [hij, ↓reduceIte] at hxi
      have hk := (Set.mem_univ_pi.mp hxi) k
      simp only [Pi.sub_apply, Function.update_of_ne hij, Real.norm_eq_abs]
      rw [abs_le]
      constructor <;> linarith [hk.1, hk.2]
  have h1 := hQlip.dist_le_mul x (Function.update p j z)
  rw [dist_eq_norm] at h1
  have h2 : ‖Q (Function.update p j z)‖ ≤ ‖Q x‖ + ‖Q x - Q (Function.update p j z)‖ := by
    have := norm_sub_norm_le (Q (Function.update p j z)) (Q x)
    rw [norm_sub_rev] at this
    linarith
  have h3 : (K : ℝ) * dist x (Function.update p j z) ≤ K * ρ :=
    mul_le_mul_of_nonneg_left hdist K.2
  linarith

/-- Boxes around distinct lattice points with `r ≤ 1/(2L)` are disjoint. -/
theorem disjoint_envBox {L : ℝ} (hL : 0 < L) (j : Fin 5) {n n' : Fin d → ℤ} (hnn : n ≠ n')
    {p p' : Fin 5 → Fin d → ℝ} {r r' ρ ρ' : ℝ} (hr : r ≤ 1 / (2 * L)) (hr' : r' ≤ 1 / (2 * L)) :
    Disjoint (envBox j (freq L n) p r ρ) (envBox j (freq L n') p' r' ρ') := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hnn
  refine Set.disjoint_left.mpr fun x hx hx' ↦ ?_
  have h1 := (Set.mem_univ_pi.mp hx) j
  have h2 := (Set.mem_univ_pi.mp hx') j
  simp only [↓reduceIte] at h1 h2
  have hk1 := (Set.mem_univ_pi.mp h1) k
  have hk2 := (Set.mem_univ_pi.mp h2) k
  simp only [freq] at hk1 hk2
  have hhalf : 1 / (2 * L) = (1 / L) / 2 := by ring
  rcases lt_or_gt_of_ne hk with hlt | hlt
  · have hle : (n k : ℝ) + 1 ≤ n' k := by exact_mod_cast hlt
    have : (n k : ℝ) / L + 1 / L ≤ (n' k : ℝ) / L := by
      rw [← add_div]; exact div_le_div_of_nonneg_right hle hL.le
    linarith [hk1.2, hk2.1]
  · have hle : (n' k : ℝ) + 1 ≤ n k := by exact_mod_cast hlt
    have : (n' k : ℝ) / L + 1 / L ≤ (n k : ℝ) / L := by
      rw [← add_div]; exact div_le_div_of_nonneg_right hle hL.le
    linarith [hk1.1, hk2.2]

/-- **The lattice bound for the slot envelope** (one coefficient, one slot):
`L^{-d} ∑_{z ∈ ℤ_L^d} q(z)^{5d+2} ≤ Λ` for all `L ≥ 1`. -/
theorem lattice_slotEnv_bound {Q : (Fin 5 → Fin d → ℝ) → ℂ} {K : NNReal}
    (hQlip : LipschitzWith K Q) (hQint : Integrable Q) {BQ : ℝ} (hQb : ∀ p, ‖Q p‖ ≤ BQ)
    (j : Fin 5) :
    ∃ Λ : ℝ, ∀ L : ℝ, 1 ≤ L →
      Summable (fun n : Fin d → ℤ ↦ slotEnv Q j (freq L n) ^ (5 * d + 2)) ∧
        (L ^ d)⁻¹ * ∑' n : Fin d → ℤ, slotEnv Q j (freq L n) ^ (5 * d + 2) ≤ Λ := by
  set B : ℝ := K + 1 with hBdef
  have hB : 0 < B := by positivity
  have hKB : (K : ℝ) ≤ B := by linarith
  set C : ℝ := 4 * (2 * B) ^ (4 * d) * max (BQ ^ (d + 1)) ((2 * B) ^ d * BQ) with hC
  set I : ℝ := ∫ x, ‖Q x‖ with hI
  refine ⟨C * I, fun L hL1 ↦ ?_⟩
  have hL0 : 0 < L := by linarith
  set h : ℝ := L⁻¹ with hh
  have hh0 : 0 < h := inv_pos.mpr hL0
  have hh1 : h ≤ 1 := inv_le_one_of_one_le₀ hL1
  set q : (Fin d → ℤ) → ℝ := fun n ↦ slotEnv Q j (freq L n) with hq
  have hq0 : ∀ n, 0 ≤ q n := fun n ↦ slotEnv_nonneg hQb j _
  have hqB : ∀ n, q n ≤ BQ := fun n ↦ slotEnv_le hQb j _
  -- near-maximal points
  have hp : ∀ n, ∃ p : Fin 5 → Fin d → ℝ, 0 < q n →
      q n / 2 < ‖Q (Function.update p j (freq L n))‖ := by
    intro n
    by_cases hpos : 0 < q n
    · obtain ⟨p, hp⟩ := exists_lt_of_lt_ciSup (show q n / 2 < q n by linarith)
      exact ⟨p, fun _ ↦ hp⟩
    · exact ⟨0, fun h ↦ absurd h hpos⟩
  choose P hP using hp
  set ρ : (Fin d → ℤ) → ℝ := fun n ↦ q n / (4 * B) with hρ
  set r : (Fin d → ℤ) → ℝ := fun n ↦ min (h / 2) (ρ n) with hr
  have hρ0 : ∀ n, 0 ≤ ρ n := fun n ↦ div_nonneg (hq0 n) (by positivity)
  have hr0 : ∀ n, 0 ≤ r n := fun n ↦ le_min (by positivity) (hρ0 n)
  have hrρ : ∀ n, r n ≤ ρ n := fun n ↦ min_le_right _ _
  have hrh : ∀ n, r n ≤ 1 / (2 * L) := fun n ↦ (min_le_left _ _).trans_eq (by rw [hh]; ring)
  set R : (Fin d → ℤ) → Set (Fin 5 → Fin d → ℝ) := fun n ↦ envBox j (freq L n) (P n) (r n) (ρ n)
    with hR
  -- `|Q| ≥ q/4` on the box
  have hlow : ∀ n, ∀ x ∈ R n, q n / 4 ≤ ‖Q x‖ := by
    intro n x hx
    rcases (hq0 n).lt_or_eq with hpos | hzero
    · have h1 := norm_sub_le_of_mem_envBox hQlip (hrρ n) (hρ0 n) hx
      have h2 := hP n hpos
      have h3 : (K : ℝ) * ρ n ≤ q n / 4 := by
        calc (K : ℝ) * ρ n ≤ B * ρ n := mul_le_mul_of_nonneg_right hKB (hρ0 n)
          _ = q n / 4 := by rw [hρ]; field_simp
      linarith
    · rw [← hzero]; simp
  have hC0 : 0 ≤ C := by
    rw [hC]
    have : 0 ≤ BQ := (norm_nonneg _).trans (hQb 0)
    positivity
  -- one box
  have hbox : ∀ n, h ^ d * q n ^ (5 * d + 2) ≤ C * ∫ x in R n, ‖Q x‖ := by
    intro n
    have hge := setIntegral_ge_of_const_le (measurableSet_envBox j _ (P n) (r n) (ρ n))
      (volume_envBox_ne_top j _ (P n) (hr0 n) (hρ0 n)) (hlow n) hQint.norm.integrableOn
    rw [volume_real_envBox j _ (P n) (hr0 n) (hρ0 n), smul_eq_mul] at hge
    set a : ℝ := q n / (2 * B) with ha
    have hxa : 2 * B * a = q n := by rw [ha]; field_simp
    have h2r : 2 * r n = min h a := by
      rw [hr, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      · ring
      · rw [hρ, ha]; field_simp; ring
    have h2ρ : 2 * ρ n = a := by rw [hρ, ha]; field_simp; ring
    have harith := envelope_arith (d := d) hh0 hh1 hB (div_nonneg (hq0 n) (by positivity))
      (hxa.trans_le (hqB n))
    rw [hxa] at harith
    rw [h2r, h2ρ] at hge
    calc h ^ d * q n ^ (5 * d + 2) ≤ C * (q n / 4 * (min h a ^ d * a ^ (4 * d))) := harith
      _ ≤ C * ∫ x in R n, ‖Q x‖ := by
          exact mul_le_mul_of_nonneg_left (by linarith) hC0
  -- finite sums
  have hfin : ∀ u : Finset (Fin d → ℤ), ∑ n ∈ u, h ^ d * q n ^ (5 * d + 2) ≤ C * I := by
    intro u
    calc ∑ n ∈ u, h ^ d * q n ^ (5 * d + 2) ≤ ∑ n ∈ u, C * ∫ x in R n, ‖Q x‖ :=
          sum_le_sum fun n _ ↦ hbox n
      _ = C * ∫ x in ⋃ n ∈ u, R n, ‖Q x‖ := by
          rw [← mul_sum, integral_biUnion_finset u
            (fun n _ ↦ measurableSet_envBox j _ _ _ _)
            (fun n _ n' _ hne ↦ disjoint_envBox hL0 j hne (hrh n) (hrh n'))
            (fun n _ ↦ hQint.norm.integrableOn)]
      _ ≤ C * I := mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hQint.norm (Filter.Eventually.of_forall fun x ↦ norm_nonneg _))
          hC0
  have hnn : 0 ≤ fun n ↦ h ^ d * q n ^ (5 * d + 2) := fun n ↦ by
    have := hq0 n
    positivity
  have hsum := summable_of_sum_le hnn hfin
  have hhd : h ^ d ≠ 0 := pow_ne_zero _ hh0.ne'
  refine ⟨(summable_mul_left_iff hhd).mp hsum, ?_⟩
  rw [← inv_pow, ← hh, ← tsum_mul_left]
  exact Real.tsum_le_of_sum_le hnn hfin

/-! ### The envelope `𝔮` of eq. (3.62) -/

/-- The envelope `𝔮(z) = max_{η', ι', j, ς} sup_{(y_i)_{i ≠ j}} |Q_{ι'}^{η'}(y_1, …, ςz, …, y_5)|`
of eq. (3.62) (`ς = +` for `true`). -/
def flowerEnv (Q : Fin 2 → Multiplier d) (z : Fin d → ℝ) : ℝ :=
  ⨆ c : Fin 2 × ℤˣ × Fin 5 × Bool,
    slotEnv (signedMultiplier (Q c.1) c.2.1) c.2.2.1 (if c.2.2.2 then z else -z)

/-- The reflected signed coefficient `y ↦ Q_ι(ς y)`. -/
def reflSigned (Q : Multiplier d) (ι : ℤˣ) (b : Bool) (p : Fin 5 → Fin d → ℝ) : ℂ :=
  signedMultiplier Q ι (if b then p else -p)

theorem slotEnv_neg (G : (Fin 5 → Fin d → ℝ) → ℂ) (j : Fin 5) (z : Fin d → ℝ) :
    slotEnv G j (-z) = slotEnv (fun p ↦ G (-p)) j z := by
  unfold slotEnv
  have e : ∀ p : Fin 5 → Fin d → ℝ, -Function.update p j z = Function.update (-p) j (-z) := by
    intro p
    funext i
    by_cases hij : i = j
    · subst hij; simp
    · simp [Function.update_of_ne hij]
  simp only [e]
  exact ((Equiv.neg (Fin 5 → Fin d → ℝ)).iSup_comp
    (g := fun p ↦ ‖G (Function.update p j (-z))‖)).symm

theorem slotEnv_reflSigned (Q : Multiplier d) (ι : ℤˣ) (b : Bool) (j : Fin 5)
    (z : Fin d → ℝ) :
    slotEnv (signedMultiplier Q ι) j (if b then z else -z) = slotEnv (reflSigned Q ι b) j z := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [slotEnv_neg]
    rfl
  · simp only [↓reduceIte]
    rfl

theorem lipschitzWith_reflSigned {Q : Multiplier d} {K : NNReal}
    (hK : LipschitzWith K fun p ↦ Q p) (ι : ℤˣ) (b : Bool) :
    LipschitzWith K (reflSigned Q ι b) := by
  refine LipschitzWith.of_dist_le_mul fun p p' ↦ ?_
  have hneg : dist (Q (-p)) (Q (-p')) ≤ K * dist p p' :=
    (hK.dist_le_mul (-p) (-p')).trans_eq (by rw [dist_neg_neg])
  have hpos : dist (Q p) (Q p') ≤ K * dist p p' := hK.dist_le_mul p p'
  cases b <;> rcases Int.units_eq_one_or ι with rfl | rfl <;>
    simp [reflSigned, signedMultiplier, Complex.dist_conj_conj, hneg, hpos]

theorem integrable_reflSigned {Q : Multiplier d} (hQ : Integrable fun p ↦ Q p) (ι : ℤˣ)
    (b : Bool) : Integrable (reflSigned Q ι b) := by
  have hconj : ∀ {f : (Fin 5 → Fin d → ℝ) → ℂ}, Integrable f →
      Integrable fun p ↦ (starRingEnd ℂ) (f p) := fun {f} hf ↦
    hf.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hf.1)
      (Filter.Eventually.of_forall fun p ↦ by simp)
  have hneg : Integrable fun p ↦ Q (-p) := hQ.comp_neg
  unfold reflSigned signedMultiplier
  cases b <;> rcases Int.units_eq_one_or ι with rfl | rfl
  · simpa using hneg
  · simpa using hconj hQ
  · simpa using hQ
  · simpa using hconj hneg

theorem norm_reflSigned_le (Q : Multiplier d) (ι : ℤˣ) (b : Bool) (p : Fin 5 → Fin d → ℝ) :
    ‖reflSigned Q ι b p‖ ≤ ‖Q‖ :=
  norm_signedMultiplier_le Q ι _

/-- **The lattice bound for `𝔮`** (the bound in the proof of Proposition 3.24, with the exponent
`5d + 2`): `L^{-d} ∑_{z ∈ ℤ_L^d} 𝔮(z)^{5d+2} ≤ Λ` for all `L ≥ 1`. -/
theorem lattice_flowerEnv_bound (Q : Fin 2 → Multiplier d)
    (hQint : ∀ η, Integrable fun p ↦ Q η p) (hQlip : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p) :
    ∃ Λ : ℝ, ∀ L : ℝ, 1 ≤ L →
      Summable (fun n : Fin d → ℤ ↦ flowerEnv Q (freq L n) ^ (5 * d + 2)) ∧
        (L ^ d)⁻¹ * ∑' n : Fin d → ℤ, flowerEnv Q (freq L n) ^ (5 * d + 2) ≤ Λ := by
  set G : Fin 2 × ℤˣ × Fin 5 × Bool → (Fin 5 → Fin d → ℝ) → ℂ :=
    fun c ↦ reflSigned (Q c.1) c.2.1 c.2.2.2 with hG
  set a : Fin 2 × ℤˣ × Fin 5 × Bool → (Fin d → ℝ) → ℝ :=
    fun c z ↦ slotEnv (G c) c.2.2.1 z with ha
  have hbd : ∀ c p, ‖G c p‖ ≤ ‖Q c.1‖ := fun c p ↦ norm_reflSigned_le _ _ _ _
  have ha0 : ∀ c z, 0 ≤ a c z := fun c z ↦ slotEnv_nonneg (hbd c) _ _
  have henv : ∀ z, flowerEnv Q z = ⨆ c, a c z := fun z ↦
    iSup_congr fun c ↦ slotEnv_reflSigned _ _ _ _ _
  have hpt : ∀ z, flowerEnv Q z ^ (5 * d + 2) ≤ ∑ c, a c z ^ (5 * d + 2) := by
    intro z
    obtain ⟨c₀, hc₀⟩ := exists_eq_ciSup_of_finite (f := fun c ↦ a c z)
    rw [henv, ← hc₀]
    exact single_le_sum (f := fun c ↦ a c z ^ (5 * d + 2))
      (fun c _ ↦ pow_nonneg (ha0 c z) _) (mem_univ c₀)
  have hc : ∀ c, ∃ Λ : ℝ, ∀ L : ℝ, 1 ≤ L →
      Summable (fun n : Fin d → ℤ ↦ a c (freq L n) ^ (5 * d + 2)) ∧
        (L ^ d)⁻¹ * ∑' n : Fin d → ℤ, a c (freq L n) ^ (5 * d + 2) ≤ Λ := by
    intro c
    obtain ⟨K, hK⟩ := hQlip c.1
    exact lattice_slotEnv_bound (lipschitzWith_reflSigned hK c.2.1 c.2.2.2)
      (integrable_reflSigned (hQint c.1) c.2.1 c.2.2.2) (hbd c) c.2.2.1
  choose Λc hΛc using hc
  refine ⟨∑ c, Λc c, fun L hL ↦ ?_⟩
  have hsum : Summable fun n : Fin d → ℤ ↦ ∑ c, a c (freq L n) ^ (5 * d + 2) :=
    summable_sum fun c _ ↦ (hΛc c L hL).1
  have hS : Summable fun n : Fin d → ℤ ↦ flowerEnv Q (freq L n) ^ (5 * d + 2) :=
    hsum.of_nonneg_of_le (fun n ↦ pow_nonneg ((ha0 (0, 1, 0, true) _).trans
      (henv _ ▸ le_ciSup (Set.finite_range _).bddAbove (0, 1, 0, true))) _) fun n ↦ hpt _
  refine ⟨hS, ?_⟩
  have hL0 : 0 ≤ (L ^ d)⁻¹ := by have : (0 : ℝ) < L := by linarith
                                 positivity
  calc (L ^ d)⁻¹ * ∑' n, flowerEnv Q (freq L n) ^ (5 * d + 2)
      ≤ (L ^ d)⁻¹ * ∑' n, ∑ c, a c (freq L n) ^ (5 * d + 2) :=
        mul_le_mul_of_nonneg_left (hS.tsum_le_tsum (fun n ↦ hpt _) hsum) hL0
    _ = ∑ c, (L ^ d)⁻¹ * ∑' n, a c (freq L n) ^ (5 * d + 2) := by
        rw [Summable.tsum_finsetSum fun c _ ↦ (hΛc c L hL).1, mul_sum]
    _ ≤ ∑ c, Λc c := sum_le_sum fun c _ ↦ (hΛc c L hL).2

end WaveTurbulence
