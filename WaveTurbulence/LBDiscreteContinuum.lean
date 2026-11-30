/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.ResonantDefs
public import WaveTurbulence.LipschitzQuadrature

/-!
# The truncated resonant sums against the solution of the effective system

`lb_discrete_continuum_of_recursion`: from the discrete cubic recursion of the fully resonant
coefficients (the conclusion of `resonant_discrete_cubic_recursion_core`, the library's form of
Proposition 5.4), the truncated sums `∑_{n ≤ N} ρ_{L,n}` stay within `C₃((1/2)^N + 1/L)` of the
solution `ρ` of (MS) at the lattice points, uniformly for `t ∈ [0,δ]`. `lb_discrete_continuum`
(`WaveTurbulence.LBContinuumLimit`) applies it to `resonant_discrete_cubic_recursion_core`.

The two ingredients are the quadrature error of the lattice cubic map on lattice restrictions
(`dcAux_quadrature`, the diagonal case of eq. (5.15)) and a contraction argument on `[0,δ]` for
the truncated sums (`dcAux_core`). The paper instead compares the resonant coefficients with the
Taylor coefficients of `ρ` order by order (Proposition 5.5).

Helpers carry the prefix `dcAux_`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal ComplexConjugate BoundedContinuousFunction
open MeasureTheory Filter Topology Set

set_option autoImplicit false

namespace WaveTurbulence

open Torus

variable {d : ℕ}

/-! ## Part 1. Lattice quadrature on `ℝ^d × ℝ^d` and bounded Lipschitz functions -/

theorem dcAux_sq_lt_sqNorm {R : ℝ} (hR : 0 ≤ R) {x : Fin d → ℝ} {j : Fin d} (hj : R < |x j|) :
    R ^ 2 < sqNorm x := by
  have h1 : R ^ 2 < x j ^ 2 := by
    rw [← sq_abs (x j)]
    exact pow_lt_pow_left₀ hj hR two_ne_zero
  exact h1.trans_le (Finset.single_le_sum (f := fun j ↦ x j ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ j))

/-- **Lattice quadrature on `ℝ^d × ℝ^d`** (`norm_tsum_sub_integral_le_of_lipschitz_of_le`,
`i = 2`), for box sizes `L ≥ L₀ > 0`. -/
theorem dcAux_quad_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {L₀ L : ℝ} (hL₀ : 0 < L₀) (hL : L₀ ≤ L) {f : (Fin d → ℝ) × (Fin d → ℝ) → E} {K : ℝ≥0}
    (hf : LipschitzWith K f) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ p : (Fin d → ℝ) × (Fin d → ℝ), R ^ 2 < sqNorm p.1 ∨ R ^ 2 < sqNorm p.2 →
      f p = 0) :
    ‖(L ^ (2 * d))⁻¹ • (∑' p : (Fin d → ℤ) × (Fin d → ℤ), f (freq L p.1, freq L p.2)) -
        ∫ p, f p‖ ≤ (2 * R + 5 / L₀) ^ (2 * d) * K / (2 * L) := by
  set g : (Fin 2 → Fin d → ℝ) → E := fun X ↦ f (X 0, X 1) with hgdef
  have h01 : LipschitzWith 1 (fun X : Fin 2 → Fin d → ℝ ↦ (X 0, X 1)) := by
    have := (LipschitzWith.eval (α := fun _ : Fin 2 ↦ Fin d → ℝ) 0).prodMk
      (LipschitzWith.eval (α := fun _ : Fin 2 ↦ Fin d → ℝ) 1)
    simpa using this
  have hg : LipschitzWith K g := by
    have := hf.comp h01
    rwa [mul_one] at this
  have hgs : ∀ X, X ∉ cubeSet R → g X = 0 := by
    intro X hX
    simp only [cubeSet, mem_ofPred_eq, not_forall, not_le] at hX
    obtain ⟨a, j, hj⟩ := hX
    refine hsupp _ ?_
    fin_cases a
    · exact Or.inl (dcAux_sq_lt_sqNorm hR hj)
    · exact Or.inr (dcAux_sq_lt_sqNorm hR hj)
  obtain ⟨-, h⟩ := norm_tsum_sub_integral_le_of_lipschitz_of_le (i := 2) hL₀ hL hg hR hgs
  have e1 : ∑' k : Fin 2 → Fin d → ℤ, g (latticePt L k) =
      ∑' p : (Fin d → ℤ) × (Fin d → ℤ), f (freq L p.1, freq L p.2) :=
    (finTwoArrowEquiv (Fin d → ℤ)).tsum_eq (fun p ↦ f (freq L p.1, freq L p.2))
  have e2 : ∫ X, g X = ∫ p, f p :=
    (volume_preserving_finTwoArrow (Fin d → ℝ)).integral_comp' f
  rw [e1, e2] at h
  exact h

/-- **Lattice quadrature on `ℝ^d × ℝ^d`** (`norm_tsum_sub_integral_le_of_lipschitz`, `i = 2`), for
`L ≥ 1`. -/
theorem dcAux_quad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {L : ℝ} (hL1 : 1 ≤ L) {f : (Fin d → ℝ) × (Fin d → ℝ) → E} {K : ℝ≥0}
    (hf : LipschitzWith K f) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ p : (Fin d → ℝ) × (Fin d → ℝ), R ^ 2 < sqNorm p.1 ∨ R ^ 2 < sqNorm p.2 →
      f p = 0) :
    ‖(L ^ (2 * d))⁻¹ • (∑' p : (Fin d → ℤ) × (Fin d → ℤ), f (freq L p.1, freq L p.2)) -
        ∫ p, f p‖ ≤ (2 * R + 5) ^ (2 * d) * K / (2 * L) := by
  simpa only [div_one] using dcAux_quad_of_le one_pos hL1 hf hR hsupp

/-- `f` is bounded by `B` and `K`-Lipschitz. -/
def BddLip {X : Type*} [PseudoMetricSpace X] (f : X → ℂ) (B K : ℝ≥0) : Prop :=
  (∀ x, ‖f x‖ ≤ B) ∧ LipschitzWith K f

namespace BddLip

variable {X : Type*} [PseudoMetricSpace X]

theorem mul {f g : X → ℂ} {Bf Kf Bg Kg : ℝ≥0} (hf : BddLip f Bf Kf) (hg : BddLip g Bg Kg) :
    BddLip (fun x ↦ f x * g x) (Bf * Bg) (Bf * Kg + Kf * Bg) := by
  refine ⟨fun x ↦ ?_, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  · rw [norm_mul, NNReal.coe_mul]
    exact mul_le_mul (hf.1 x) (hg.1 x) (norm_nonneg _) Bf.2
  · rw [dist_eq_norm]
    have e : f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y := by ring
    rw [e]
    have h1 : ‖g x - g y‖ ≤ Kg * dist x y := by rw [← dist_eq_norm]; exact hg.2.dist_le_mul x y
    have h2 : ‖f x - f y‖ ≤ Kf * dist x y := by rw [← dist_eq_norm]; exact hf.2.dist_le_mul x y
    calc ‖f x * (g x - g y) + (f x - f y) * g y‖
        ≤ ‖f x‖ * ‖g x - g y‖ + ‖f x - f y‖ * ‖g y‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ Bf * (Kg * dist x y) + (Kf * dist x y) * Bg := by
          gcongr
          · exact hf.1 x
          · exact hg.1 y
      _ = ↑(Bf * Kg + Kf * Bg) * dist x y := by push_cast; ring

theorem add {f g : X → ℂ} {Bf Kf Bg Kg : ℝ≥0} (hf : BddLip f Bf Kf) (hg : BddLip g Bg Kg) :
    BddLip (fun x ↦ f x + g x) (Bf + Bg) (Kf + Kg) :=
  ⟨fun x ↦ (norm_add_le _ _).trans (by push_cast; exact add_le_add (hf.1 x) (hg.1 x)),
    hf.2.add hg.2⟩

theorem sub {f g : X → ℂ} {Bf Kf Bg Kg : ℝ≥0} (hf : BddLip f Bf Kf) (hg : BddLip g Bg Kg) :
    BddLip (fun x ↦ f x - g x) (Bf + Bg) (Kf + Kg) :=
  ⟨fun x ↦ (norm_sub_le _ _).trans (by push_cast; exact add_le_add (hf.1 x) (hg.1 x)),
    hf.2.sub hg.2⟩

theorem cconj {f : X → ℂ} {B K : ℝ≥0} (hf : BddLip f B K) :
    BddLip (fun x ↦ conj (f x)) B K := by
  refine ⟨fun x ↦ by rw [Complex.norm_conj]; exact hf.1 x, ?_⟩
  have h : LipschitzWith 1 (fun z : ℂ ↦ conj z) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, Complex.norm_conj, NNReal.coe_one, one_mul]
  have := h.comp hf.2
  rwa [one_mul] at this

theorem const (c : ℂ) {B : ℝ≥0} (hc : ‖c‖ ≤ B) : BddLip (fun _ : X ↦ c) B 0 :=
  ⟨fun _ ↦ hc, LipschitzWith.const c⟩

theorem comp {Y : Type*} [PseudoMetricSpace Y] {f : X → ℂ} {B K : ℝ≥0} (hf : BddLip f B K)
    {h : Y → X} {K' : ℝ≥0} (hh : LipschitzWith K' h) : BddLip (fun y ↦ f (h y)) B (K * K') :=
  ⟨fun y ↦ hf.1 (h y), hf.2.comp hh⟩

theorem mono {f : X → ℂ} {B K B' K' : ℝ≥0} (hf : BddLip f B K) (hB : B ≤ B') (hK : K ≤ K') :
    BddLip f B' K' :=
  ⟨fun x ↦ (hf.1 x).trans (by exact_mod_cast hB), hf.2.weaken hK⟩

end BddLip

theorem dcAux_lipschitzWith_im {X : Type*} [PseudoMetricSpace X] {f : X → ℂ} {K : ℝ≥0}
    (hf : LipschitzWith K f) : LipschitzWith K (fun x ↦ (f x).im) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, ← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (by rw [← dist_eq_norm]; exact hf.dist_le_mul x y)

/-- The slices are 1-Lipschitz in `(ξ₁, ξ₂)` (sup norms). -/
theorem dcAux_lipschitzWith_msSlice (l : Fin 6) (ξ : Fin d → ℝ) :
    LipschitzWith 1 (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ msSlice l p.1 p.2 ξ) := by
  refine LipschitzWith.of_dist_le_mul fun p p' ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  have h1 : dist p.1 p'.1 ≤ dist p p' := le_max_left _ _
  have h2 : dist p.2 p'.2 ≤ dist p p' := le_max_right _ _
  intro i
  fin_cases l <;> fin_cases i <;> simp [msSlice, h1, h2, dist_nonneg]

/-! ## Part 2. `ℬ_L` on supported data: finite sums, additivity, continuity -/

theorem dcAux_latCrossOrient_add (η : Fin 2) (f g : (Fin d → ℤ) → ℂ) (x : Fin d → ℤ) :
    latCrossOrient η (f + g) x = latCrossOrient η f x + latCrossOrient η g x := by
  unfold latCrossOrient
  split_ifs <;> simp

theorem dcAux_latCrossOrient_eq_zero (η : Fin 2) {f : (Fin d → ℤ) → ℂ} {x : Fin d → ℤ}
    (h : f x = 0) : latCrossOrient η f x = 0 := by
  unfold latCrossOrient
  split_ifs <;> simp [h]

theorem dcAux_latCrossOrient_freq (η : Fin 2) (L : ℝ) (g : (Fin d → ℝ) → ℂ) (x : Fin d → ℤ) :
    latCrossOrient η (fun k ↦ g (freq L k)) x = crossOrient η g (freq L x) := by
  unfold latCrossOrient crossOrient
  split_ifs <;> rfl

/-- `ℬ_L^η` with the lattice sums restricted to `B × B`. -/
def latDiagFin (L : ℝ) (Q : Fin 2 → Multiplier d) (B : Finset (Fin d → ℤ)) (η : Fin 2)
    (u v w : LatFun d) (k : Fin d → ℤ) : ℂ :=
  2 * (∑ l ∈ ({0, 1} : Finset (Fin 6)),
        w.1 η k * ((((L ^ (2 * d))⁻¹ * ∑ p ∈ B ×ˢ B,
          (Q η (msSlice l (freq L p.1) (freq L p.2) (freq L k)) *
            conj (latCrossOrient η u.2 (-p.1)) * conj (latCrossOrient η v.2 (-p.2))).im : ℝ)
              : ℂ)) +
      ∑ l ∈ ({2, 3, 4, 5} : Finset (Fin 6)),
        ((((L ^ (2 * d))⁻¹ * ∑ p ∈ B ×ˢ B,
          (conj (latCrossOrient η w.2 k) * Q η (msSlice l (freq L p.1) (freq L p.2) (freq L k)) *
            u.1 η p.1 * conj (latCrossOrient η v.2 (-p.2))).im : ℝ) : ℂ)))

/-- `ℬ_L^×` with the lattice sums restricted to `B × B`. -/
def latCrossFin (L : ℝ) (Q : Fin 2 → Multiplier d) (B : Finset (Fin d → ℤ))
    (u v w : LatFun d) (k : Fin d → ℤ) : ℂ :=
  -Complex.I * ((∑ l ∈ ({0, 1} : Finset (Fin 6)),
        w.2 k * (((L : ℂ) ^ (2 * d))⁻¹ * ∑ p ∈ B ×ˢ B,
          (Q 0 (msSlice l (freq L p.1) (freq L p.2) (freq L k)) -
              conj (Q 1 (msSlice l (freq L p.1) (freq L p.2) (freq L k)))) *
            conj (u.2 (-p.1)) * conj (v.2 (-p.2)))) +
      ∑ l ∈ ({2, 3, 4, 5} : Finset (Fin 6)),
        ((L : ℂ) ^ (2 * d))⁻¹ * ∑ p ∈ B ×ˢ B,
          (w.1 1 k * Q 0 (msSlice l (freq L p.1) (freq L p.2) (freq L k)) * u.1 0 p.1 -
            w.1 0 k * conj (Q 1 (msSlice l (freq L p.1) (freq L p.2) (freq L k))) * u.1 1 p.1) *
            conj (v.2 (-p.2)))

section Supported

variable {L R : ℝ}

theorem dcAux_supp (hL : 0 < L) (hR : 0 ≤ R) {u : LatFun d} (hu : LatSupported L R u)
    {k : Fin d → ℤ} (hk : k ∉ ballFinset L R d) : (∀ η, u.1 η k = 0) ∧ u.2 k = 0 :=
  hu k (lt_of_not_ge fun h ↦ hk ((mem_ballFinset hL hR).2 h))

theorem dcAux_supp_neg (hL : 0 < L) (hR : 0 ≤ R) {u : LatFun d} (hu : LatSupported L R u)
    {k : Fin d → ℤ} (hk : k ∉ ballFinset L R d) : (∀ η, u.1 η (-k) = 0) ∧ u.2 (-k) = 0 :=
  dcAux_supp hL hR hu (fun h ↦ hk ((neg_mem_ballFinset_iff hL hR).1 h))

theorem latDiagTri_eq_fin (hL : 0 < L) (hR : 0 ≤ R) (Q : Fin 2 → Multiplier d) (η : Fin 2)
    {u v : LatFun d} (hu : LatSupported L R u) (hv : LatSupported L R v) (w : LatFun d)
    (k : Fin d → ℤ) :
    latDiagTri L Q η u v w k = latDiagFin L Q (ballFinset L R d) η u v w k := by
  have hout : ∀ p : (Fin d → ℤ) × (Fin d → ℤ), p ∉ ballFinset L R d ×ˢ ballFinset L R d →
      p.1 ∉ ballFinset L R d ∨ p.2 ∉ ballFinset L R d := by
    intro p hp
    rw [Finset.mem_product, not_and_or] at hp
    exact hp
  have hA : ∀ l : Fin 6, (∑' p : (Fin d → ℤ) × (Fin d → ℤ),
      (Q η (msSlice l (freq L p.1) (freq L p.2) (freq L k)) *
        conj (latCrossOrient η u.2 (-p.1)) * conj (latCrossOrient η v.2 (-p.2))).im) =
      ∑ p ∈ ballFinset L R d ×ˢ ballFinset L R d,
      (Q η (msSlice l (freq L p.1) (freq L p.2) (freq L k)) *
        conj (latCrossOrient η u.2 (-p.1)) * conj (latCrossOrient η v.2 (-p.2))).im := by
    intro l
    refine tsum_eq_sum fun p hp ↦ ?_
    rcases hout p hp with h | h
    · simp [dcAux_latCrossOrient_eq_zero η (dcAux_supp_neg hL hR hu h).2]
    · simp [dcAux_latCrossOrient_eq_zero η (dcAux_supp_neg hL hR hv h).2]
  have hB : ∀ l : Fin 6, (∑' p : (Fin d → ℤ) × (Fin d → ℤ),
      (conj (latCrossOrient η w.2 k) * Q η (msSlice l (freq L p.1) (freq L p.2) (freq L k)) *
        u.1 η p.1 * conj (latCrossOrient η v.2 (-p.2))).im) =
      ∑ p ∈ ballFinset L R d ×ˢ ballFinset L R d,
      (conj (latCrossOrient η w.2 k) * Q η (msSlice l (freq L p.1) (freq L p.2) (freq L k)) *
        u.1 η p.1 * conj (latCrossOrient η v.2 (-p.2))).im := by
    intro l
    refine tsum_eq_sum fun p hp ↦ ?_
    rcases hout p hp with h | h
    · simp [(dcAux_supp hL hR hu h).1 η]
    · simp [dcAux_latCrossOrient_eq_zero η (dcAux_supp_neg hL hR hv h).2]
  simp only [latDiagTri, latDiagFin, hA, hB]

theorem latCrossTri_eq_fin (hL : 0 < L) (hR : 0 ≤ R) (Q : Fin 2 → Multiplier d)
    {u v : LatFun d} (hu : LatSupported L R u) (hv : LatSupported L R v) (w : LatFun d)
    (k : Fin d → ℤ) :
    latCrossTri L Q u v w k = latCrossFin L Q (ballFinset L R d) u v w k := by
  have hout : ∀ p : (Fin d → ℤ) × (Fin d → ℤ), p ∉ ballFinset L R d ×ˢ ballFinset L R d →
      p.1 ∉ ballFinset L R d ∨ p.2 ∉ ballFinset L R d := by
    intro p hp
    rw [Finset.mem_product, not_and_or] at hp
    exact hp
  have hA : ∀ l : Fin 6, (∑' p : (Fin d → ℤ) × (Fin d → ℤ),
      (Q 0 (msSlice l (freq L p.1) (freq L p.2) (freq L k)) -
          conj (Q 1 (msSlice l (freq L p.1) (freq L p.2) (freq L k)))) *
        conj (u.2 (-p.1)) * conj (v.2 (-p.2))) =
      ∑ p ∈ ballFinset L R d ×ˢ ballFinset L R d,
      (Q 0 (msSlice l (freq L p.1) (freq L p.2) (freq L k)) -
          conj (Q 1 (msSlice l (freq L p.1) (freq L p.2) (freq L k)))) *
        conj (u.2 (-p.1)) * conj (v.2 (-p.2)) := by
    intro l
    refine tsum_eq_sum fun p hp ↦ ?_
    rcases hout p hp with h | h
    · simp [(dcAux_supp_neg hL hR hu h).2]
    · simp [(dcAux_supp_neg hL hR hv h).2]
  have hB : ∀ l : Fin 6, (∑' p : (Fin d → ℤ) × (Fin d → ℤ),
      (w.1 1 k * Q 0 (msSlice l (freq L p.1) (freq L p.2) (freq L k)) * u.1 0 p.1 -
        w.1 0 k * conj (Q 1 (msSlice l (freq L p.1) (freq L p.2) (freq L k))) * u.1 1 p.1) *
        conj (v.2 (-p.2))) =
      ∑ p ∈ ballFinset L R d ×ˢ ballFinset L R d,
      (w.1 1 k * Q 0 (msSlice l (freq L p.1) (freq L p.2) (freq L k)) * u.1 0 p.1 -
        w.1 0 k * conj (Q 1 (msSlice l (freq L p.1) (freq L p.2) (freq L k))) * u.1 1 p.1) *
        conj (v.2 (-p.2)) := by
    intro l
    refine tsum_eq_sum fun p hp ↦ ?_
    rcases hout p hp with h | h
    · simp [(dcAux_supp hL hR hu h).1 0, (dcAux_supp hL hR hu h).1 1]
    · simp [(dcAux_supp_neg hL hR hv h).2]
  simp only [latCrossTri, latCrossFin, hA, hB]

end Supported

section Additive

set_option linter.unusedSimpArgs false

variable (L : ℝ) (Q : Fin 2 → Multiplier d) (B : Finset (Fin d → ℤ))

theorem latDiagFin_add_left (η : Fin 2) (u u' v w : LatFun d) (k : Fin d → ℤ) :
    latDiagFin L Q B η (u + u') v w k =
      latDiagFin L Q B η u v w k + latDiagFin L Q B η u' v w k := by
  simp only [latDiagFin, Prod.fst_add, Prod.snd_add, Pi.add_apply, dcAux_latCrossOrient_add,
    map_add, add_mul, mul_add, Complex.add_im, Finset.sum_add_distrib, Complex.ofReal_add]
  ring

theorem latDiagFin_add_mid (η : Fin 2) (u v v' w : LatFun d) (k : Fin d → ℤ) :
    latDiagFin L Q B η u (v + v') w k =
      latDiagFin L Q B η u v w k + latDiagFin L Q B η u v' w k := by
  simp only [latDiagFin, Prod.fst_add, Prod.snd_add, Pi.add_apply, dcAux_latCrossOrient_add,
    map_add, add_mul, mul_add, Complex.add_im, Finset.sum_add_distrib, Complex.ofReal_add]
  ring

theorem latDiagFin_add_right (η : Fin 2) (u v w w' : LatFun d) (k : Fin d → ℤ) :
    latDiagFin L Q B η u v (w + w') k =
      latDiagFin L Q B η u v w k + latDiagFin L Q B η u v w' k := by
  simp only [latDiagFin, Prod.fst_add, Prod.snd_add, Pi.add_apply, dcAux_latCrossOrient_add,
    map_add, add_mul, mul_add, Complex.add_im, Finset.sum_add_distrib, Complex.ofReal_add]
  ring

theorem latCrossFin_add_left (u u' v w : LatFun d) (k : Fin d → ℤ) :
    latCrossFin L Q B (u + u') v w k = latCrossFin L Q B u v w k + latCrossFin L Q B u' v w k := by
  simp only [latCrossFin, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, add_mul, mul_add,
    sub_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

theorem latCrossFin_add_mid (u v v' w : LatFun d) (k : Fin d → ℤ) :
    latCrossFin L Q B u (v + v') w k = latCrossFin L Q B u v w k + latCrossFin L Q B u v' w k := by
  simp only [latCrossFin, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, add_mul, mul_add,
    sub_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

theorem latCrossFin_add_right (u v w w' : LatFun d) (k : Fin d → ℤ) :
    latCrossFin L Q B u v (w + w') k = latCrossFin L Q B u v w k + latCrossFin L Q B u v w' k := by
  simp only [latCrossFin, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, add_mul, mul_add,
    sub_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

end Additive

/-! ### Components -/

/-- The components of a lattice triple: `some η ↦ u^η`, `none ↦ u^×`. -/
def latComp (u : LatFun d) : Option (Fin 2) → (Fin d → ℤ) → ℂ
  | none, k => u.2 k
  | some η, k => u.1 η k

/-- The components of `ℬ_L` with sums over `B × B`. -/
def latTriFin (L : ℝ) (Q : Fin 2 → Multiplier d) (B : Finset (Fin d → ℤ)) (u v w : LatFun d) :
    Option (Fin 2) → (Fin d → ℤ) → ℂ
  | none, k => latCrossFin L Q B u v w k
  | some η, k => latDiagFin L Q B η u v w k

theorem dcAux_latBound_iff (u : LatFun d) (a : ℝ) :
    LatBound u a ↔ ∀ o k, ‖latComp u o k‖ ≤ a := by
  constructor
  · rintro ⟨h1, h2⟩ (_ | η) k
    · exact h2 k
    · exact h1 η k
  · intro h
    exact ⟨fun η k ↦ h (some η) k, fun k ↦ h none k⟩

theorem dcAux_latSupported_iff {L R : ℝ} (u : LatFun d) :
    LatSupported L R u ↔ ∀ k, R ^ 2 < sqNorm (freq L k) → ∀ o, latComp u o k = 0 := by
  constructor
  · rintro h k hk (_ | η)
    · exact (h k hk).2
    · exact (h k hk).1 η
  · intro h k hk
    exact ⟨fun η ↦ h k hk (some η), h k hk none⟩

theorem dcAux_latComp_latTri {L R : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (Q : Fin 2 → Multiplier d)
    {u v : LatFun d} (hu : LatSupported L R u) (hv : LatSupported L R v) (w : LatFun d)
    (o : Option (Fin 2)) (k : Fin d → ℤ) :
    latComp (latTri L Q u v w) o k = latTriFin L Q (ballFinset L R d) u v w o k := by
  rcases o with _ | η
  · exact latCrossTri_eq_fin hL hR Q hu hv w k
  · exact latDiagTri_eq_fin hL hR Q η hu hv w k

@[simp] theorem dcAux_latComp_add (u v : LatFun d) (o : Option (Fin 2)) (k : Fin d → ℤ) :
    latComp (u + v) o k = latComp u o k + latComp v o k := by
  rcases o with _ | η <;> rfl

@[simp] theorem dcAux_latComp_sub (u v : LatFun d) (o : Option (Fin 2)) (k : Fin d → ℤ) :
    latComp (u - v) o k = latComp u o k - latComp v o k := by
  rcases o with _ | η <;> rfl

@[simp] theorem dcAux_latComp_zero (o : Option (Fin 2)) (k : Fin d → ℤ) :
    latComp (0 : LatFun d) o k = 0 := by
  rcases o with _ | η <;> rfl

theorem dcAux_latComp_sum {ι : Type*} (s : Finset ι) (u : ι → LatFun d) (o : Option (Fin 2))
    (k : Fin d → ℤ) : latComp (∑ i ∈ s, u i) o k = ∑ i ∈ s, latComp (u i) o k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, dcAux_latComp_add, ih, Finset.sum_insert ha]

theorem dcAux_latSupported_sub {L R : ℝ} {u v : LatFun d} (hu : LatSupported L R u)
    (hv : LatSupported L R v) : LatSupported L R (u - v) := by
  rw [dcAux_latSupported_iff] at *
  intro k hk o
  rw [dcAux_latComp_sub, hu k hk o, hv k hk o, sub_zero]

theorem dcAux_latSupported_sum {L R : ℝ} {ι : Type*} (s : Finset ι) {u : ι → LatFun d}
    (hu : ∀ i ∈ s, LatSupported L R (u i)) : LatSupported L R (∑ i ∈ s, u i) := by
  rw [dcAux_latSupported_iff]
  intro k hk o
  rw [dcAux_latComp_sum]
  exact Finset.sum_eq_zero fun i hi ↦ (dcAux_latSupported_iff _).1 (hu i hi) k hk o

section Multilinear

variable (L : ℝ) (Q : Fin 2 → Multiplier d) (B : Finset (Fin d → ℤ))

/-- `u ↦ ℬ_L(u, v, w)` (finite sums) as an additive map. -/
def latTriFinL (v w : LatFun d) (o : Option (Fin 2)) (k : Fin d → ℤ) : LatFun d →+ ℂ :=
  AddMonoidHom.mk' (fun u ↦ latTriFin L Q B u v w o k) fun u u' ↦ by
    rcases o with _ | η
    · exact latCrossFin_add_left L Q B u u' v w k
    · exact latDiagFin_add_left L Q B η u u' v w k

/-- `v ↦ ℬ_L(u, v, w)` (finite sums) as an additive map. -/
def latTriFinM (u w : LatFun d) (o : Option (Fin 2)) (k : Fin d → ℤ) : LatFun d →+ ℂ :=
  AddMonoidHom.mk' (fun v ↦ latTriFin L Q B u v w o k) fun v v' ↦ by
    rcases o with _ | η
    · exact latCrossFin_add_mid L Q B u v v' w k
    · exact latDiagFin_add_mid L Q B η u v v' w k

/-- `w ↦ ℬ_L(u, v, w)` (finite sums) as an additive map. -/
def latTriFinR (u v : LatFun d) (o : Option (Fin 2)) (k : Fin d → ℤ) : LatFun d →+ ℂ :=
  AddMonoidHom.mk' (fun w ↦ latTriFin L Q B u v w o k) fun w w' ↦ by
    rcases o with _ | η
    · exact latCrossFin_add_right L Q B u v w w' k
    · exact latDiagFin_add_right L Q B η u v w w' k

theorem latTriFin_sum3 {ι : Type*} (s : Finset ι) (u : ι → LatFun d) (o : Option (Fin 2))
    (k : Fin d → ℤ) :
    latTriFin L Q B (∑ i ∈ s, u i) (∑ i ∈ s, u i) (∑ i ∈ s, u i) o k =
      ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, latTriFin L Q B (u a) (u b) (u c) o k := by
  have h1 := map_sum (latTriFinL L Q B (∑ i ∈ s, u i) (∑ i ∈ s, u i) o k) u s
  have h2 : ∀ a, latTriFin L Q B (u a) (∑ i ∈ s, u i) (∑ i ∈ s, u i) o k =
      ∑ b ∈ s, latTriFin L Q B (u a) (u b) (∑ i ∈ s, u i) o k := fun a ↦
    map_sum (latTriFinM L Q B (u a) (∑ i ∈ s, u i) o k) u s
  have h3 : ∀ a b, latTriFin L Q B (u a) (u b) (∑ i ∈ s, u i) o k =
      ∑ c ∈ s, latTriFin L Q B (u a) (u b) (u c) o k := fun a b ↦
    map_sum (latTriFinR L Q B (u a) (u b) o k) u s
  simp only [latTriFinL, AddMonoidHom.mk'_apply] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [h2]
  exact Finset.sum_congr rfl fun b _ ↦ h3 a b

theorem latTriFin_sub3 (x y z x' y' z' : LatFun d) (o : Option (Fin 2)) (k : Fin d → ℤ) :
    latTriFin L Q B x y z o k - latTriFin L Q B x' y' z' o k =
      latTriFin L Q B (x - x') y z o k + latTriFin L Q B x' (y - y') z o k +
        latTriFin L Q B x' y' (z - z') o k := by
  have h1 := map_sub (latTriFinL L Q B y z o k) x x'
  have h2 := map_sub (latTriFinM L Q B x' z o k) y y'
  have h3 := map_sub (latTriFinR L Q B x' y' o k) z z'
  simp only [latTriFinL, latTriFinM, latTriFinR, AddMonoidHom.mk'_apply] at h1 h2 h3
  rw [h1, h2, h3]
  ring

end Multilinear

theorem dcAux_continuousOn_latTriFin (L : ℝ) (Q : Fin 2 → Multiplier d)
    (B : Finset (Fin d → ℤ)) {A : Set ℝ} {u v w : ℝ → LatFun d}
    (hu : ∀ o k, ContinuousOn (fun s ↦ latComp (u s) o k) A)
    (hv : ∀ o k, ContinuousOn (fun s ↦ latComp (v s) o k) A)
    (hw : ∀ o k, ContinuousOn (fun s ↦ latComp (w s) o k) A) (o : Option (Fin 2))
    (k : Fin d → ℤ) :
    ContinuousOn (fun s ↦ latTriFin L Q B (u s) (v s) (w s) o k) A := by
  have h1 : ∀ (f : ℝ → LatFun d), (∀ o k, ContinuousOn (fun s ↦ latComp (f s) o k) A) →
      ∀ η k, ContinuousOn (fun s ↦ (f s).1 η k) A := fun f hf η k ↦ hf (some η) k
  have h2 : ∀ (f : ℝ → LatFun d), (∀ o k, ContinuousOn (fun s ↦ latComp (f s) o k) A) →
      ∀ k, ContinuousOn (fun s ↦ (f s).2 k) A := fun f hf k ↦ hf none k
  have hc : ∀ (f : ℝ → LatFun d), (∀ o k, ContinuousOn (fun s ↦ latComp (f s) o k) A) →
      ∀ η k, ContinuousOn (fun s ↦ conj (latCrossOrient η (f s).2 k)) A := by
    intro f hf η k
    unfold latCrossOrient
    split_ifs
    · exact Complex.continuous_conj.comp_continuousOn (h2 f hf k)
    · simpa using h2 f hf k
  have hu1 := h1 u hu
  have hu2 := h2 u hu
  have hv2 := h2 v hv
  have hw1 := h1 w hw
  have hw2 := h2 w hw
  have hcu := hc u hu
  have hcv := hc v hv
  have hcw := hc w hw
  have hcj : ∀ (f : ℝ → LatFun d), (∀ o k, ContinuousOn (fun s ↦ latComp (f s) o k) A) →
      ∀ k, ContinuousOn (fun s ↦ conj ((f s).2 k)) A :=
    fun f hf k ↦ Complex.continuous_conj.comp_continuousOn (h2 f hf k)
  have hcju := hcj u hu
  have hcjv := hcj v hv
  rcases o with _ | η
  · simp only [latTriFin, latCrossFin]
    refine continuousOn_const.mul (ContinuousOn.add ?_ ?_)
    · exact continuousOn_finsetSum _ fun l _ ↦ (hw2 k).mul (continuousOn_const.mul
        (continuousOn_finsetSum _ fun p _ ↦ (continuousOn_const.mul (hcju _)).mul (hcjv _)))
    · exact continuousOn_finsetSum _ fun l _ ↦ continuousOn_const.mul
        (continuousOn_finsetSum _ fun p _ ↦
          ((((hw1 1 k).mul continuousOn_const).mul (hu1 0 _)).sub
            (((hw1 0 k).mul continuousOn_const).mul (hu1 1 _))).mul (hcjv _))
  · simp only [latTriFin, latDiagFin]
    refine continuousOn_const.mul (ContinuousOn.add ?_ ?_)
    · refine continuousOn_finsetSum _ fun l _ ↦ (hw1 η k).mul ?_
      refine Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul ?_)
      exact continuousOn_finsetSum _ fun p _ ↦ Complex.continuous_im.comp_continuousOn
        ((continuousOn_const.mul (hcu η _)).mul (hcv η _))
    · refine continuousOn_finsetSum _ fun l _ ↦ ?_
      refine Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul ?_)
      exact continuousOn_finsetSum _ fun p _ ↦ Complex.continuous_im.comp_continuousOn
        ((((hcw η k).mul continuousOn_const).mul (hu1 η _)).mul (hcv η _))

/-! ## Part 3. Regularity in time of a family satisfying the discrete cubic recursion -/

theorem dcAux_le_of_mem_adt {n : ℕ} {p : Fin 3 → ℕ} (hp : p ∈ Finset.Nat.antidiagonalTuple 3 n)
    (i : Fin 3) : p i ≤ n := by
  rw [Finset.Nat.mem_antidiagonalTuple] at hp
  rw [← hp]
  exact Finset.single_le_sum (f := p) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- The discrete cubic recursion eq. (5.9), componentwise. -/
def LatCubicRec (L : ℝ) (Q : Fin 2 → Multiplier d) (ρ : ℕ → ℝ → LatFun d) : Prop :=
  ∀ (n : ℕ) (t : ℝ), 0 ≤ t → ∀ o k, latComp (ρ (n + 1) t) o k =
    ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n, ∫ s in (0 : ℝ)..t,
      latComp (latTri L Q (ρ (p 0) s) (ρ (p 1) s) (ρ (p 2) s)) o k

/-- **Continuity in time**: a family with constant zeroth term, the recursion eq. (5.9) and
supports in `B_R` has components continuous on `[0,δ]`. -/
theorem dcAux_continuousOn_family {L R : ℝ} (hL : 0 < L) (hR : 0 ≤ R)
    (Q : Fin 2 → Multiplier d) {ρ : ℕ → ℝ → LatFun d} {c : LatFun d} (h0 : ∀ t, ρ 0 t = c)
    (hrec : LatCubicRec L Q ρ) (hsupp : ∀ n t, LatSupported L R (ρ n t)) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ n o k, ContinuousOn (fun t ↦ latComp (ρ n t) o k) (Icc 0 δ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro o k
  cases n with
  | zero =>
    have e : (fun t ↦ latComp (ρ 0 t) o k) = fun _ ↦ latComp c o k := funext fun t ↦ by rw [h0]
    rw [e]
    exact continuousOn_const
  | succ n =>
    have hg : ∀ p ∈ Finset.Nat.antidiagonalTuple 3 n, ContinuousOn
        (fun s ↦ latComp (latTri L Q (ρ (p 0) s) (ρ (p 1) s) (ρ (p 2) s)) o k) (Icc 0 δ) := by
      intro p hp
      have e : (fun s ↦ latComp (latTri L Q (ρ (p 0) s) (ρ (p 1) s) (ρ (p 2) s)) o k) =
          fun s ↦ latTriFin L Q (ballFinset L R d) (ρ (p 0) s) (ρ (p 1) s) (ρ (p 2) s) o k :=
        funext fun s ↦ dcAux_latComp_latTri hL hR Q (hsupp _ _) (hsupp _ _) _ o k
      rw [e]
      exact dcAux_continuousOn_latTriFin L Q _
        (ih _ (Nat.lt_succ_of_le (dcAux_le_of_mem_adt hp 0)))
        (ih _ (Nat.lt_succ_of_le (dcAux_le_of_mem_adt hp 1)))
        (ih _ (Nat.lt_succ_of_le (dcAux_le_of_mem_adt hp 2))) o k
    have hsum : ContinuousOn (fun t ↦ ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n,
        ∫ s in (0 : ℝ)..t, latComp (latTri L Q (ρ (p 0) s) (ρ (p 1) s) (ρ (p 2) s)) o k)
        (Icc 0 δ) := by
      refine continuousOn_finsetSum _ fun p hp ↦ ?_
      have hi := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := δ)
        (μ := volume) (by rw [uIcc_of_le hδ]; exact (hg p hp).integrableOn_Icc)
      rwa [uIcc_of_le hδ] at hi
    exact hsum.congr fun t ht ↦ hrec n t ht.1 o k

/-! ## Part 4. The lattice cubic map on lattice restrictions: quadrature -/

/-- The lattice restriction `((a⁰, a¹), c)|_{ℤ_L^d}`. -/
def latRestrict (L : ℝ) (a : Fin 2 → (Fin d → ℝ) → ℂ) (c : (Fin d → ℝ) → ℂ) : LatFun d :=
  (fun η k ↦ a η (freq L k), fun k ↦ c (freq L k))

/-- The components of the continuum cubic map `𝓑` (`msDiagField`, `msCrossField`). -/
def msComp (Q : Fin 2 → Multiplier d) (a : Fin 2 → (Fin d → ℝ) → ℂ) (c : (Fin d → ℝ) → ℂ) :
    Option (Fin 2) → (Fin d → ℝ) → ℂ
  | none, ξ => msCrossField Q (a 0) (a 1) c ξ
  | some η, ξ => msDiagField Q η (a η) (crossOrient η c) ξ

theorem dcAux_latDiagTri_restrict (L : ℝ) (Q : Fin 2 → Multiplier d)
    (a : Fin 2 → (Fin d → ℝ) → ℂ) (c : (Fin d → ℝ) → ℂ) (η : Fin 2) (k : Fin d → ℤ) :
    latDiagTri L Q η (latRestrict L a c) (latRestrict L a c) (latRestrict L a c) k =
      2 * (∑ l ∈ ({0, 1} : Finset (Fin 6)),
        a η (freq L k) * ((((L ^ (2 * d))⁻¹ * ∑' p : (Fin d → ℤ) × (Fin d → ℤ),
          (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦ (Q η (msSlice l q.1 q.2 (freq L k)) *
            conj (crossOrient η c (-q.1)) * conj (crossOrient η c (-q.2))).im)
              (freq L p.1, freq L p.2) : ℝ) : ℂ)) +
      ∑ l ∈ ({2, 3, 4, 5} : Finset (Fin 6)),
        ((((L ^ (2 * d))⁻¹ * ∑' p : (Fin d → ℤ) × (Fin d → ℤ),
          (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦ (conj (crossOrient η c (freq L k)) *
            Q η (msSlice l q.1 q.2 (freq L k)) * a η q.1 * conj (crossOrient η c (-q.2))).im)
              (freq L p.1, freq L p.2) : ℝ) : ℂ))) := by
  simp only [latDiagTri, latRestrict, dcAux_latCrossOrient_freq, freq_neg]

theorem dcAux_latCrossTri_restrict (L : ℝ) (Q : Fin 2 → Multiplier d)
    (a : Fin 2 → (Fin d → ℝ) → ℂ) (c : (Fin d → ℝ) → ℂ) (k : Fin d → ℤ) :
    latCrossTri L Q (latRestrict L a c) (latRestrict L a c) (latRestrict L a c) k =
      -Complex.I * ((∑ l ∈ ({0, 1} : Finset (Fin 6)),
        c (freq L k) * (((L ^ (2 * d))⁻¹ : ℝ) • ∑' p : (Fin d → ℤ) × (Fin d → ℤ),
          (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦ (Q 0 (msSlice l q.1 q.2 (freq L k)) -
              conj (Q 1 (msSlice l q.1 q.2 (freq L k)))) *
            conj (c (-q.1)) * conj (c (-q.2))) (freq L p.1, freq L p.2))) +
      ∑ l ∈ ({2, 3, 4, 5} : Finset (Fin 6)),
        ((L ^ (2 * d))⁻¹ : ℝ) • ∑' p : (Fin d → ℤ) × (Fin d → ℤ),
          (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
            (a 1 (freq L k) * Q 0 (msSlice l q.1 q.2 (freq L k)) * a 0 q.1 -
              a 0 (freq L k) * conj (Q 1 (msSlice l q.1 q.2 (freq L k))) * a 1 q.1) *
            conj (c (-q.2))) (freq L p.1, freq L p.2)) := by
  simp only [latCrossTri, latRestrict, freq_neg, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_pow]

/-- `‖c (Σ_S x + Σ_T y) - c (Σ_S x' + Σ_T y')‖ ≤ ‖c‖ (|S| α + |T| β)`. -/
theorem dcAux_norm_sub_sums {ι : Type*} (S T : Finset ι) (c : ℂ) (x x' y y' : ι → ℂ)
    {α β : ℝ} (hx : ∀ l ∈ S, ‖x l - x' l‖ ≤ α) (hy : ∀ l ∈ T, ‖y l - y' l‖ ≤ β) :
    ‖c * (∑ l ∈ S, x l + ∑ l ∈ T, y l) - c * (∑ l ∈ S, x' l + ∑ l ∈ T, y' l)‖ ≤
      ‖c‖ * (S.card * α + T.card * β) := by
  rw [← mul_sub, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have e : ∑ l ∈ S, x l + ∑ l ∈ T, y l - (∑ l ∈ S, x' l + ∑ l ∈ T, y' l) =
      ∑ l ∈ S, (x l - x' l) + ∑ l ∈ T, (y l - y' l) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ?_
    calc ∑ l ∈ S, ‖x l - x' l‖ ≤ ∑ _l ∈ S, α := Finset.sum_le_sum hx
      _ = S.card * α := by rw [Finset.sum_const, nsmul_eq_mul]
  · refine (norm_sum_le _ _).trans ?_
    calc ∑ l ∈ T, ‖y l - y' l‖ ≤ ∑ _l ∈ T, β := Finset.sum_le_sum hy
      _ = T.card * β := by rw [Finset.sum_const, nsmul_eq_mul]

theorem dcAux_lip_fst : LipschitzWith 1 (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ p.1) :=
  LipschitzWith.prod_fst

theorem dcAux_lip_neg_fst : LipschitzWith 1 (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ -p.1) :=
  LipschitzWith.of_dist_le_mul fun p q ↦ by
    rw [dist_neg_neg, NNReal.coe_one, one_mul]
    exact le_max_left _ _

theorem dcAux_lip_neg_snd : LipschitzWith 1 (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ -p.2) :=
  LipschitzWith.of_dist_le_mul fun p q ↦ by
    rw [dist_neg_neg, NNReal.coe_one, one_mul]
    exact le_max_right _ _

theorem dcAux_bddLip_crossOrient (η : Fin 2) {c : (Fin d → ℝ) → ℂ} {B K : ℝ≥0}
    (h : BddLip c B K) : BddLip (crossOrient η c) B K := by
  unfold crossOrient
  split_ifs
  · exact h
  · exact h.cconj

/-- Support of a product kernel in `B_R × B_R`. -/
theorem dcAux_sqNorm_neg {R : ℝ} {x : Fin d → ℝ} (h : R ^ 2 < sqNorm x) : R ^ 2 < sqNorm (-x) := by
  rwa [sqNorm_neg]

/-- **The cubic quadrature error** (the diagonal case of eq. (5.15)): for `L ≥ 1` and data
`a⁰, a¹, c` bounded by `B₁`, `K₁`-Lipschitz and supported in `B_R`,
`|ℬ_L(r, r, r)(k) - 𝓑(a, c)(k/L)| ≤ C_q / L` with `r` the lattice restriction; `C_q` depends only
on `Q`, `R`, `B₁`, `K₁` and `d`. -/
theorem dcAux_quadrature (Q : Fin 2 → Multiplier d)
    (hQlip : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p) {R : ℝ} (hR : 0 ≤ R) (B₁ K₁ : ℝ≥0) :
    ∃ Cq : ℝ, 0 ≤ Cq ∧ ∀ L : ℝ, 1 ≤ L → ∀ (a : Fin 2 → (Fin d → ℝ) → ℂ)
      (c : (Fin d → ℝ) → ℂ), (∀ η, BddLip (a η) B₁ K₁) → BddLip c B₁ K₁ →
      (∀ η x, R ^ 2 < sqNorm x → a η x = 0) → (∀ x, R ^ 2 < sqNorm x → c x = 0) →
      ∀ o k, ‖latComp (latTri L Q (latRestrict L a c) (latRestrict L a c) (latRestrict L a c))
        o k - msComp Q a c o (freq L k)‖ ≤ Cq / L := by
  choose KQ hKQ using hQlip
  set B₀ : ℝ≥0 := ‖Q 0‖₊ + ‖Q 1‖₊ + B₁ with hB₀
  set K₀ : ℝ≥0 := KQ 0 + KQ 1 + K₁ with hK₀
  set K3 : ℝ≥0 := B₀ * B₀ * K₀ + (B₀ * K₀ + K₀ * B₀) * B₀ with hK3
  set K4 : ℝ≥0 := B₀ * B₀ * B₀ * K₀ + K3 * B₀ with hK4
  set K5 : ℝ≥0 := (B₀ * B₀ * B₀ + B₀ * B₀ * B₀) * K₀ + (K3 + K3) * B₀ with hK5
  set C : ℝ := (2 * R + 5) ^ (2 * d) * ((K3 + K4 + K5 : ℝ≥0) : ℝ) / 2 with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨(4 * B₁ + 8) * C, by positivity, fun L hL a c ha hc has hcs o k ↦ ?_⟩
  have hLpos : 0 < L := lt_of_lt_of_le one_pos hL
  -- the quadrature error for a Lipschitz kernel with constant `≤ K3 + K4 + K5`
  have hq : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f : (Fin d → ℝ) × (Fin d → ℝ) → E) (K : ℝ≥0), LipschitzWith K f → K ≤ K3 + K4 + K5 →
      (∀ p : (Fin d → ℝ) × (Fin d → ℝ), R ^ 2 < sqNorm p.1 ∨ R ^ 2 < sqNorm p.2 → f p = 0) →
      ‖(L ^ (2 * d))⁻¹ • (∑' p : (Fin d → ℤ) × (Fin d → ℤ), f (freq L p.1, freq L p.2)) -
        ∫ p, f p‖ ≤ C / L := by
    intro E _ _ _ f K hf hK hs
    refine (dcAux_quad hL hf hR hs).trans ?_
    rw [hC, div_div, mul_comm (2 : ℝ) L]
    gcongr
  -- the factors
  have hBQ : ∀ η, ‖Q η‖₊ ≤ ‖Q 0‖₊ + ‖Q 1‖₊ := by
    intro η; fin_cases η
    · exact le_self_add
    · exact le_add_self
  have hKQη : ∀ η, KQ η ≤ KQ 0 + KQ 1 := by
    intro η; fin_cases η
    · exact le_self_add
    · exact le_add_self
  have fQ : ∀ (η : Fin 2) (l : Fin 6) (ξ : Fin d → ℝ),
      BddLip (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ Q η (msSlice l p.1 p.2 ξ)) B₀ K₀ := by
    intro η l ξ
    have h : BddLip (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ Q η (msSlice l p.1 p.2 ξ))
        ‖Q η‖₊ (KQ η * 1) :=
      ⟨fun p ↦ (Q η).norm_coe_le_norm _, (hKQ η).comp (dcAux_lipschitzWith_msSlice l ξ)⟩
    exact h.mono ((hBQ η).trans le_self_add) (by rw [mul_one]; exact (hKQη η).trans le_self_add)
  have fQc : ∀ (l : Fin 6) (ξ : Fin d → ℝ),
      BddLip (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ conj (Q 1 (msSlice l p.1 p.2 ξ))) B₀ K₀ :=
    fun l ξ ↦ (fQ 1 l ξ).cconj
  have fQd : ∀ (l : Fin 6) (ξ : Fin d → ℝ),
      BddLip (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
        Q 0 (msSlice l p.1 p.2 ξ) - conj (Q 1 (msSlice l p.1 p.2 ξ))) B₀ K₀ := by
    intro l ξ
    have h0 : BddLip (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ Q 0 (msSlice l p.1 p.2 ξ))
        ‖Q 0‖₊ (KQ 0 * 1) :=
      ⟨fun p ↦ (Q 0).norm_coe_le_norm _, (hKQ 0).comp (dcAux_lipschitzWith_msSlice l ξ)⟩
    have h1 : BddLip (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ Q 1 (msSlice l p.1 p.2 ξ))
        ‖Q 1‖₊ (KQ 1 * 1) :=
      ⟨fun p ↦ (Q 1).norm_coe_le_norm _, (hKQ 1).comp (dcAux_lipschitzWith_msSlice l ξ)⟩
    exact (h0.sub h1.cconj).mono le_self_add (by simp only [mul_one]; exact le_self_add)
  have fa : ∀ η, BddLip (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ a η p.1) B₀ K₀ := fun η ↦
    ((ha η).comp dcAux_lip_fst).mono le_add_self (by rw [mul_one]; exact le_add_self)
  have fc1 : ∀ η, BddLip (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ conj (crossOrient η c (-p.1)))
      B₀ K₀ := fun η ↦
    (((dcAux_bddLip_crossOrient η hc).comp dcAux_lip_neg_fst).cconj).mono le_add_self
      (by rw [mul_one]; exact le_add_self)
  have fc2 : ∀ η, BddLip (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ conj (crossOrient η c (-p.2)))
      B₀ K₀ := fun η ↦
    (((dcAux_bddLip_crossOrient η hc).comp dcAux_lip_neg_snd).cconj).mono le_add_self
      (by rw [mul_one]; exact le_add_self)
  have fx1 : BddLip (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ conj (c (-p.1))) B₀ K₀ := by
    simpa [crossOrient] using fc1 0
  have fx2 : BddLip (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ conj (c (-p.2))) B₀ K₀ := by
    simpa [crossOrient] using fc2 0
  have fconst : ∀ z : ℂ, ‖z‖ ≤ B₁ → BddLip (fun _ : (Fin d → ℝ) × (Fin d → ℝ) ↦ z) B₀ K₀ :=
    fun z hz ↦ (BddLip.const z hz).mono le_add_self zero_le
  have hK3le : K3 ≤ K3 + K4 + K5 := le_add_right le_self_add
  have hK4le : K4 ≤ K3 + K4 + K5 := le_add_right le_add_self
  have hK5le : K5 ≤ K3 + K4 + K5 := le_add_self
  -- vanishing of the kernels outside `B_R × B_R`
  have hc0 : ∀ η x, R ^ 2 < sqNorm x → crossOrient η c (-x) = 0 := by
    intro η x hx
    unfold crossOrient
    split_ifs <;> simp [hcs _ (dcAux_sqNorm_neg hx)]
  have hcx0 : ∀ x, R ^ 2 < sqNorm x → c (-x) = 0 := fun x hx ↦ hcs _ (dcAux_sqNorm_neg hx)
  have hBξ : ∀ η (ξ : Fin d → ℝ), ‖conj (crossOrient η c ξ)‖ ≤ B₁ := fun η ξ ↦ by
    rw [Complex.norm_conj]; exact (dcAux_bddLip_crossOrient η hc).1 ξ
  rcases o with _ | η
  · -- the cross component
    change ‖latCrossTri L Q _ _ _ k - msCrossField Q (a 0) (a 1) c (freq L k)‖ ≤ _
    rw [dcAux_latCrossTri_restrict]
    refine (dcAux_norm_sub_sums _ _ _ _ _ _ _ (α := B₁ * (C / L)) (β := C / L) ?_ ?_).trans ?_
    · intro l _
      rw [← mul_sub, norm_mul]
      refine mul_le_mul ((hc.1 _)) ?_ (norm_nonneg _) B₁.2
      have hb := ((fQd l (freq L k)).mul fx1).mul fx2
      refine hq _ _ hb.2 hK3le fun p hp ↦ ?_
      rcases hp with h | h
      · simp [hcx0 _ h]
      · simp [hcx0 _ h]
    · intro l _
      have hb := ((((fconst _ ((ha 1).1 (freq L k))).mul (fQ 0 l (freq L k))).mul (fa 0)).sub
        (((fconst _ ((ha 0).1 (freq L k))).mul (fQc l (freq L k))).mul (fa 1))).mul fx2
      refine hq _ _ hb.2 hK5le fun p hp ↦ ?_
      rcases hp with h | h
      · simp [has 0 _ h, has 1 _ h]
      · simp [hcx0 _ h]
    · have h2 : (({0, 1} : Finset (Fin 6)).card : ℝ) = 2 := by rfl
      have h4 : (({2, 3, 4, 5} : Finset (Fin 6)).card : ℝ) = 4 := by rfl
      rw [h2, h4, norm_neg, Complex.norm_I, one_mul]
      have hCL : 0 ≤ C / L := div_nonneg hC0 hLpos.le
      have : 2 * (↑B₁ * (C / L)) + 4 * (C / L) ≤ (4 * ↑B₁ + 8) * C / L := by
        rw [mul_div_assoc]
        nlinarith [B₁.2]
      exact this
  · -- the diagonal components
    change ‖latDiagTri L Q η _ _ _ k - msDiagField Q η (a η) (crossOrient η c) (freq L k)‖ ≤ _
    rw [dcAux_latDiagTri_restrict]
    refine (dcAux_norm_sub_sums _ _ _ _ _ _ _ (α := B₁ * (C / L)) (β := C / L) ?_ ?_).trans ?_
    · intro l _
      rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul ((ha η).1 _) ?_ (abs_nonneg _) B₁.2
      have hb := ((fQ η l (freq L k)).mul (fc1 η)).mul (fc2 η)
      have h := hq _ _ (dcAux_lipschitzWith_im hb.2) hK3le fun p hp ↦ by
        rcases hp with h | h
        · simp [hc0 η _ h]
        · simp [hc0 η _ h]
      rw [smul_eq_mul, Real.norm_eq_abs] at h
      exact h
    · intro l _
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hb := (((fconst _ (hBξ η (freq L k))).mul (fQ η l (freq L k))).mul (fa η)).mul
        (fc2 η)
      have h := hq _ _ (dcAux_lipschitzWith_im hb.2) hK4le fun p hp ↦ by
        rcases hp with h | h
        · simp [has η _ h]
        · simp [hc0 η _ h]
      rw [smul_eq_mul, Real.norm_eq_abs] at h
      exact h
    · have h2 : (({0, 1} : Finset (Fin 6)).card : ℝ) = 2 := by rfl
      have h4 : (({2, 3, 4, 5} : Finset (Fin 6)).card : ℝ) = 4 := by rfl
      rw [h2, h4]
      have hCL : 0 ≤ C / L := div_nonneg hC0 hLpos.le
      have hn : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [hn]
      have : 2 * (2 * (↑B₁ * (C / L)) + 4 * (C / L)) ≤ (4 * ↑B₁ + 8) * C / L := by
        rw [mul_div_assoc]
        nlinarith [B₁.2]
      exact this

/-! ## Part 5. Truncation combinatorics -/

theorem dcAux_sum_cube {X : Type*} [AddCommMonoid X] (s : Finset ℕ) (F : ℕ → ℕ → ℕ → X) :
    ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, F a b c =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin 3 ↦ s), F (p 0) (p 1) (p 2) := by
  have e1 : ∀ a, ∑ b ∈ s, ∑ c ∈ s, F a b c = ∑ x ∈ s ×ˢ s, F a x.1 x.2 := fun a ↦
    (Finset.sum_product s s (fun x ↦ F a x.1 x.2)).symm
  rw [Finset.sum_congr rfl fun a _ ↦ e1 a]
  have e2 : ∑ a ∈ s, ∑ x ∈ s ×ˢ s, F a x.1 x.2 =
      ∑ y ∈ s ×ˢ (s ×ˢ s), F y.1 y.2.1 y.2.2 :=
    (Finset.sum_product s (s ×ˢ s) (fun y ↦ F y.1 y.2.1 y.2.2)).symm
  rw [e2]
  refine Finset.sum_nbij' (fun x ↦ ![x.1, x.2.1, x.2.2]) (fun p ↦ (p 0, p 1, p 2)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_product] at hx
    rw [Fintype.mem_piFinset]
    intro i
    fin_cases i
    · exact hx.1
    · exact hx.2.1
    · exact hx.2.2
  · intro p hp
    rw [Fintype.mem_piFinset] at hp
    simp only [Finset.mem_product]
    exact ⟨hp 0, hp 1, hp 2⟩
  · intro x _
    rfl
  · intro p _
    funext i
    fin_cases i <;> rfl
  · intro x _
    rfl

theorem dcAux_sum_adt {X : Type*} [AddCommMonoid X] (N : ℕ) (G : (Fin 3 → ℕ) → X) :
    ∑ n ∈ Finset.range N, ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n, G p =
      ∑ p ∈ (Fintype.piFinset (fun _ : Fin 3 ↦ Finset.range (N + 1))).filter
        (fun p ↦ ∑ i, p i < N), G p := by
  have hmaps : ∀ p ∈ (Fintype.piFinset (fun _ : Fin 3 ↦ Finset.range (N + 1))).filter
      (fun p ↦ ∑ i, p i < N), ∑ i, p i ∈ Finset.range N := by
    intro p hp
    exact Finset.mem_range.2 (Finset.mem_filter.1 hp).2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext p
  have hn' := Finset.mem_range.1 hn
  simp only [Finset.Nat.mem_antidiagonalTuple, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_range]
  constructor
  · intro h
    refine ⟨⟨fun i ↦ ?_, by omega⟩, h⟩
    have := Finset.single_le_sum (f := p) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega
  · exact fun h ↦ h.2

/-- The tail of the cube: `∑_{p ≤ N, Σp ≥ N} q^{Σp} ≤ 8 · 2^{-N}` for `0 ≤ 2q ≤ 1/2`. -/
theorem dcAux_sum_tail_le (N : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq : 2 * q ≤ 1 / 2) :
    ∑ p ∈ (Fintype.piFinset (fun _ : Fin 3 ↦ Finset.range (N + 1))).filter
        (fun p ↦ ¬ ∑ i, p i < N), q ^ (∑ i, p i) ≤ 8 * (1 / 2) ^ N := by
  have h1 : ∀ p ∈ (Fintype.piFinset (fun _ : Fin 3 ↦ Finset.range (N + 1))).filter
      (fun p ↦ ¬ ∑ i, p i < N), q ^ (∑ i, p i) ≤ (1 / 2) ^ N * (2 * q) ^ (∑ i, p i) := by
    intro p hp
    have hN : N ≤ ∑ i, p i := not_lt.1 (Finset.mem_filter.1 hp).2
    calc q ^ (∑ i, p i) = (1 / 2) ^ (∑ i, p i) * (2 * q) ^ (∑ i, p i) := by
          rw [← mul_pow]; ring_nf
      _ ≤ (1 / 2) ^ N * (2 * q) ^ (∑ i, p i) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hN)
            (pow_nonneg (by positivity) _)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  have h2 : ∑ p ∈ (Fintype.piFinset (fun _ : Fin 3 ↦ Finset.range (N + 1))).filter
      (fun p ↦ ¬ ∑ i, p i < N), (2 * q) ^ (∑ i, p i) ≤
      ∑ p ∈ Fintype.piFinset (fun _ : Fin 3 ↦ Finset.range (N + 1)), (2 * q) ^ (∑ i, p i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ pow_nonneg (by positivity) _
  have h3 : ∑ p ∈ Fintype.piFinset (fun _ : Fin 3 ↦ Finset.range (N + 1)), (2 * q) ^ (∑ i, p i) =
      (∑ a ∈ Finset.range (N + 1), (2 * q) ^ a) ^ 3 := by
    rw [show (∑ a ∈ Finset.range (N + 1), (2 * q) ^ a) ^ 3 =
        ∏ _i : Fin 3, ∑ a ∈ Finset.range (N + 1), (2 * q) ^ a by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin], Finset.prod_univ_sum]
    exact Finset.sum_congr rfl fun p _ ↦ (Finset.prod_pow_eq_pow_sum _ _ _).symm
  have h4 : ∑ a ∈ Finset.range (N + 1), (2 * q) ^ a ≤ 2 :=
    (Finset.sum_le_sum fun a _ ↦ pow_le_pow_left₀ (by positivity) hq a).trans
      (sum_geometric_two_le _)
  have h5 : (∑ a ∈ Finset.range (N + 1), (2 * q) ^ a) ^ 3 ≤ 8 := by
    have h0 : 0 ≤ ∑ a ∈ Finset.range (N + 1), (2 * q) ^ a :=
      Finset.sum_nonneg fun _ _ ↦ pow_nonneg (by positivity) _
    calc (∑ a ∈ Finset.range (N + 1), (2 * q) ^ a) ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ h0 h4 3
      _ = 8 := by norm_num
  calc (1 / 2) ^ N * ∑ p ∈ (Fintype.piFinset (fun _ : Fin 3 ↦ Finset.range (N + 1))).filter
        (fun p ↦ ¬ ∑ i, p i < N), (2 * q) ^ (∑ i, p i)
      ≤ (1 / 2) ^ N * 8 := by
        gcongr
        exact h2.trans (h3 ▸ h5)
    _ = 8 * (1 / 2) ^ N := by ring

/-! ## Part 6. The comparison (truncated contraction argument) -/

theorem dcAux_continuousOn_latTri {L R : ℝ} (hL : 0 < L) (hR : 0 ≤ R)
    (Q : Fin 2 → Multiplier d) {A : Set ℝ} {u v w : ℝ → LatFun d}
    (hus : ∀ s, LatSupported L R (u s)) (hvs : ∀ s, LatSupported L R (v s))
    (hu : ∀ o k, ContinuousOn (fun s ↦ latComp (u s) o k) A)
    (hv : ∀ o k, ContinuousOn (fun s ↦ latComp (v s) o k) A)
    (hw : ∀ o k, ContinuousOn (fun s ↦ latComp (w s) o k) A) (o : Option (Fin 2))
    (k : Fin d → ℤ) :
    ContinuousOn (fun s ↦ latComp (latTri L Q (u s) (v s) (w s)) o k) A := by
  have e : (fun s ↦ latComp (latTri L Q (u s) (v s) (w s)) o k) =
      fun s ↦ latTriFin L Q (ballFinset L R d) (u s) (v s) (w s) o k :=
    funext fun s ↦ dcAux_latComp_latTri hL hR Q (hus s) (hvs s) _ o k
  rw [e]
  exact dcAux_continuousOn_latTriFin L Q _ hu hv hw o k

/-- **The comparison at fixed `L`, `ε`, `N`**: from the recursion eq. (5.9), the supports, the
lattice cubic bound eq. (5.14) and the Catalan bound of the resonant coefficients, the integral
form of (MS), the bounds and supports of `ρ`, and the quadrature error, the truncated sum
`∑_{n ≤ N} ρ_{L,n}(t)` differs from `ρ(t)|_{ℤ_L^d}` by at most `2δ(8ΛM_*³ 2^{-N} + C_q/L)`. -/
theorem dcAux_core {L R δ Λ Ms : ℝ} (hL : 1 ≤ L) (hR : 0 < R) (hδ : 0 < δ) (hΛ : 1 ≤ Λ)
    (hMs : 1 ≤ Ms) (hδle : δ ≤ 1 / (32 * Λ * Ms ^ 2)) (Q : Fin 2 → Multiplier d)
    {ρL : ℕ → ℝ → LatFun d} {c₀ : LatFun d} (h0 : ∀ t, ρL 0 t = c₀) (hrec : LatCubicRec L Q ρL)
    (hsupp : ∀ n t, LatSupported L R (ρL n t))
    (hcub : ∀ (u v w : LatFun d) (a b c : ℝ), LatSupported L R u → LatSupported L R v →
      LatBound u a → LatBound v b → LatBound w c → LatBound (latTri L Q u v w) (Λ * a * b * c))
    (hcat : ∀ (n : ℕ), ∀ t ∈ Icc 0 δ, LatBound (ρL n t) (Ms * (8 * Λ * Ms ^ 2 * δ) ^ n))
    {a : ℝ → Fin 2 → (Fin d → ℝ) → ℂ} {c : ℝ → (Fin d → ℝ) → ℂ}
    (hint : ∀ t ∈ Icc 0 δ, ∀ o k, latComp (latRestrict L (a t) (c t)) o k =
      latComp c₀ o k + ∫ s in (0 : ℝ)..t, msComp Q (a s) (c s) o (freq L k))
    (hcont : ∀ o k, ContinuousOn (fun s ↦ msComp Q (a s) (c s) o (freq L k)) (Icc 0 δ))
    (hrb : ∀ t ∈ Icc 0 δ, LatBound (latRestrict L (a t) (c t)) (2 * Ms))
    (hrs : ∀ t ∈ Icc 0 δ, LatSupported L R (latRestrict L (a t) (c t)))
    {Cq : ℝ} (hCq0 : 0 ≤ Cq)
    (hquad : ∀ t ∈ Icc 0 δ, ∀ o k, ‖latComp (latTri L Q (latRestrict L (a t) (c t))
      (latRestrict L (a t) (c t)) (latRestrict L (a t) (c t))) o k -
        msComp Q (a t) (c t) o (freq L k)‖ ≤ Cq / L) (N : ℕ) :
    ∀ t ∈ Icc 0 δ, ∀ o k, ‖latComp (∑ n ∈ Finset.range (N + 1), ρL n t -
      latRestrict L (a t) (c t)) o k‖ ≤
        2 * δ * (8 * Λ * Ms ^ 3 * (1 / 2) ^ N + Cq / L) := by
  have hLpos : 0 < L := lt_of_lt_of_le one_pos hL
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  have hMs0 : 0 < Ms := lt_of_lt_of_le one_pos hMs
  set q : ℝ := 8 * Λ * Ms ^ 2 * δ with hqdef
  have hq0 : 0 ≤ q := by positivity
  have hq : q ≤ 1 / 4 := by
    have h1 : δ * (32 * Λ * Ms ^ 2) ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at hδle
      exact hδle
    rw [hqdef]
    nlinarith
  set K : ℝ := 12 * Λ * Ms ^ 2 with hKdef
  have hKδ : K * δ ≤ 3 / 8 := by
    have h1 : δ * (32 * Λ * Ms ^ 2) ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at hδle
      exact hδle
    rw [hKdef]
    nlinarith
  set S : ℝ → LatFun d := fun t ↦ ∑ n ∈ Finset.range (N + 1), ρL n t with hSdef
  set r : ℝ → LatFun d := fun t ↦ latRestrict L (a t) (c t) with hrdef
  have hSs : ∀ t, LatSupported L R (S t) := fun t ↦
    dcAux_latSupported_sum _ fun n _ ↦ hsupp n t
  have hSb : ∀ t ∈ Icc 0 δ, LatBound (S t) (2 * Ms) := by
    intro t ht
    rw [dcAux_latBound_iff]
    intro o k
    rw [hSdef, dcAux_latComp_sum]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ Finset.range (N + 1), ‖latComp (ρL n t) o k‖
        ≤ ∑ n ∈ Finset.range (N + 1), Ms * q ^ n :=
          Finset.sum_le_sum fun n _ ↦ (dcAux_latBound_iff _ _).1 (hcat n t ht) o k
      _ = Ms * ∑ n ∈ Finset.range (N + 1), q ^ n := by rw [Finset.mul_sum]
      _ ≤ Ms * 2 := by
          gcongr
          exact (Finset.sum_le_sum fun n _ ↦ pow_le_pow_left₀ hq0 (by linarith) n).trans
            (sum_geometric_two_le _)
      _ = 2 * Ms := by ring
  -- continuity of the recursion integrands
  have hρc := dcAux_continuousOn_family hLpos hR.le Q h0 hrec hsupp hδ.le
  have hFc : ∀ (p : Fin 3 → ℕ) o k, ContinuousOn
      (fun s ↦ latComp (latTri L Q (ρL (p 0) s) (ρL (p 1) s) (ρL (p 2) s)) o k) (Icc 0 δ) :=
    fun p o k ↦ dcAux_continuousOn_latTri hLpos hR.le Q (fun s ↦ hsupp _ s)
      (fun s ↦ hsupp _ s) (hρc _) (hρc _) (hρc _) o k
  -- the defect
  set D : ℝ → Option (Fin 2) → (Fin d → ℤ) → ℂ := fun s o k ↦
    (∑ n ∈ Finset.range N, ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n,
      latComp (latTri L Q (ρL (p 0) s) (ρL (p 1) s) (ρL (p 2) s)) o k) -
      msComp Q (a s) (c s) o (freq L k) with hDdef
  have heD : ∀ t ∈ Icc 0 δ, ∀ o k, latComp (S t - r t) o k = ∫ s in (0 : ℝ)..t, D s o k := by
    intro t ht o k
    have hsub : Icc 0 t ⊆ Icc 0 δ := Icc_subset_Icc le_rfl ht.2
    have hii : ∀ p : Fin 3 → ℕ, IntervalIntegrable
        (fun s ↦ latComp (latTri L Q (ρL (p 0) s) (ρL (p 1) s) (ρL (p 2) s)) o k) volume 0 t :=
      fun p ↦ ((hFc p o k).mono hsub).intervalIntegrable_of_Icc ht.1
    have hmi : IntervalIntegrable (fun s ↦ msComp Q (a s) (c s) o (freq L k)) volume 0 t :=
      ((hcont o k).mono hsub).intervalIntegrable_of_Icc ht.1
    have intervalIntegrable_finset_sum : ∀ {ι : Type} (u : Finset ι) {f : ι → ℝ → ℂ},
        (∀ i ∈ u, IntervalIntegrable (f i) volume 0 t) →
        IntervalIntegrable (fun x ↦ ∑ i ∈ u, f i x) volume 0 t := by
      intro ι u f hf
      have h := IntervalIntegrable.sum u hf
      convert h using 1
      funext x
      rw [Finset.sum_apply]
    rw [dcAux_latComp_sub, hSdef, hrdef]
    simp only
    rw [dcAux_latComp_sum, Finset.sum_range_succ', h0, hint t ht o k, hDdef]
    simp only
    rw [intervalIntegral.integral_sub (intervalIntegrable_finset_sum _ fun n _ ↦
      intervalIntegrable_finset_sum _ fun p _ ↦ hii p) hmi,
      intervalIntegral.integral_finsetSum fun n _ ↦
        intervalIntegrable_finset_sum _ fun p _ ↦ hii p]
    have hn : ∀ n ∈ Finset.range N, latComp (ρL (n + 1) t) o k =
        ∫ s in (0 : ℝ)..t, ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n,
          latComp (latTri L Q (ρL (p 0) s) (ρL (p 1) s) (ρL (p 2) s)) o k := by
      intro n _
      rw [hrec n t ht.1 o k, intervalIntegral.integral_finsetSum fun p _ ↦ hii p]
    rw [Finset.sum_congr rfl hn]
    ring
  -- the sup of the error on `[0,δ]`
  set E : ℝ := ⨆ z : Icc (0 : ℝ) δ × Option (Fin 2) × (Fin d → ℤ),
    ‖latComp (S z.1 - r z.1) z.2.1 z.2.2‖ with hEdef
  have hbdd : BddAbove (Set.range fun z : Icc (0 : ℝ) δ × Option (Fin 2) × (Fin d → ℤ) ↦
      ‖latComp (S z.1 - r z.1) z.2.1 z.2.2‖) := by
    refine ⟨2 * Ms + 2 * Ms, ?_⟩
    rintro _ ⟨z, rfl⟩
    change ‖latComp (S z.1 - r z.1) z.2.1 z.2.2‖ ≤ _
    rw [dcAux_latComp_sub]
    exact (norm_sub_le _ _).trans (add_le_add
      ((dcAux_latBound_iff _ _).1 (hSb z.1 z.1.2) _ _)
      ((dcAux_latBound_iff _ _).1 (hrb z.1 z.1.2) _ _))
  have hle : ∀ t ∈ Icc 0 δ, ∀ o k, ‖latComp (S t - r t) o k‖ ≤ E := fun t ht o k ↦
    le_ciSup hbdd (⟨⟨t, ht⟩, o, k⟩ : Icc (0 : ℝ) δ × Option (Fin 2) × (Fin d → ℤ))
  have hE0 : 0 ≤ E := (norm_nonneg _).trans (hle 0 ⟨le_rfl, hδ.le⟩ none 0)
  have heb : ∀ t ∈ Icc 0 δ, LatBound (S t - r t) E := fun t ht ↦
    (dcAux_latBound_iff _ _).2 (hle t ht)
  -- the defect bound
  set a₀ : ℝ := 8 * Λ * Ms ^ 3 * (1 / 2) ^ N + Cq / L with ha₀
  have hDb : ∀ s ∈ Icc 0 δ, ∀ o k, ‖D s o k‖ ≤ a₀ + K * E := by
    intro s hs o k
    set B := ballFinset L R d with hB
    set G : (Fin 3 → ℕ) → ℂ := fun p ↦
      latComp (latTri L Q (ρL (p 0) s) (ρL (p 1) s) (ρL (p 2) s)) o k with hGdef
    have hGfin : ∀ p : Fin 3 → ℕ,
        G p = latTriFin L Q B (ρL (p 0) s) (ρL (p 1) s) (ρL (p 2) s) o k := fun p ↦
      dcAux_latComp_latTri hLpos hR.le Q (hsupp _ s) (hsupp _ s) _ o k
    -- truncation
    have hT : latComp (latTri L Q (S s) (S s) (S s)) o k =
        ∑ p ∈ (Fintype.piFinset (fun _ : Fin 3 ↦ Finset.range (N + 1))).filter
          (fun p ↦ ∑ i, p i < N), G p +
        ∑ p ∈ (Fintype.piFinset (fun _ : Fin 3 ↦ Finset.range (N + 1))).filter
          (fun p ↦ ¬ ∑ i, p i < N), G p := by
      rw [Finset.sum_filter_add_sum_filter_not,
        dcAux_latComp_latTri hLpos hR.le Q (hSs s) (hSs s), hSdef]
      simp only
      rw [latTriFin_sum3, dcAux_sum_cube (Finset.range (N + 1))
        (fun a b c ↦ latTriFin L Q B (ρL a s) (ρL b s) (ρL c s) o k)]
      exact Finset.sum_congr rfl fun p _ ↦ (hGfin p).symm
    have hX : ∑ n ∈ Finset.range N, ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n, G p =
        ∑ p ∈ (Fintype.piFinset (fun _ : Fin 3 ↦ Finset.range (N + 1))).filter
          (fun p ↦ ∑ i, p i < N), G p := dcAux_sum_adt N G
    have hrem : ‖∑ p ∈ (Fintype.piFinset (fun _ : Fin 3 ↦ Finset.range (N + 1))).filter
        (fun p ↦ ¬ ∑ i, p i < N), G p‖ ≤ 8 * Λ * Ms ^ 3 * (1 / 2) ^ N := by
      refine (norm_sum_le _ _).trans ?_
      have hGb : ∀ p : Fin 3 → ℕ, ‖G p‖ ≤ Λ * Ms ^ 3 * q ^ (∑ i, p i) := by
        intro p
        have h := (dcAux_latBound_iff _ _).1 (hcub _ _ _ _ _ _ (hsupp _ s) (hsupp _ s)
          (hcat (p 0) s hs) (hcat (p 1) s hs) (hcat (p 2) s hs)) o k
        refine h.trans (le_of_eq ?_)
        rw [Fin.sum_univ_three, pow_add, pow_add]
        ring
      calc ∑ p ∈ (Fintype.piFinset (fun _ : Fin 3 ↦ Finset.range (N + 1))).filter
            (fun p ↦ ¬ ∑ i, p i < N), ‖G p‖
          ≤ ∑ p ∈ (Fintype.piFinset (fun _ : Fin 3 ↦ Finset.range (N + 1))).filter
            (fun p ↦ ¬ ∑ i, p i < N), Λ * Ms ^ 3 * q ^ (∑ i, p i) :=
            Finset.sum_le_sum fun p _ ↦ hGb p
        _ = Λ * Ms ^ 3 * ∑ p ∈ (Fintype.piFinset (fun _ : Fin 3 ↦ Finset.range (N + 1))).filter
            (fun p ↦ ¬ ∑ i, p i < N), q ^ (∑ i, p i) := by rw [Finset.mul_sum]
        _ ≤ Λ * Ms ^ 3 * (8 * (1 / 2) ^ N) := by
            gcongr
            exact dcAux_sum_tail_le N hq0 (by linarith)
        _ = 8 * Λ * Ms ^ 3 * (1 / 2) ^ N := by ring
    -- the cubic difference
    have hdiff : ‖latComp (latTri L Q (S s) (S s) (S s)) o k -
        latComp (latTri L Q (r s) (r s) (r s)) o k‖ ≤ K * E := by
      have hrs' := hrs s hs
      have hes : LatSupported L R (S s - r s) := dcAux_latSupported_sub (hSs s) hrs'
      rw [dcAux_latComp_latTri hLpos hR.le Q (hSs s) (hSs s),
        dcAux_latComp_latTri hLpos hR.le Q hrs' hrs', latTriFin_sub3,
        ← dcAux_latComp_latTri hLpos hR.le Q hes (hSs s),
        ← dcAux_latComp_latTri hLpos hR.le Q hrs' hes,
        ← dcAux_latComp_latTri hLpos hR.le Q hrs' hrs']
      have h1 := (dcAux_latBound_iff _ _).1
        (hcub _ _ _ _ _ _ hes (hSs s) (heb s hs) (hSb s hs) (hSb s hs)) o k
      have h2 := (dcAux_latBound_iff _ _).1
        (hcub _ _ _ _ _ _ hrs' hes (hrb s hs) (heb s hs) (hSb s hs)) o k
      have h3 := (dcAux_latBound_iff _ _).1
        (hcub _ _ _ _ _ _ hrs' hrs' (hrb s hs) (hrb s hs) (heb s hs)) o k
      calc _ ≤ _ := norm_add₃_le
        _ ≤ Λ * E * (2 * Ms) * (2 * Ms) + Λ * (2 * Ms) * E * (2 * Ms) +
            Λ * (2 * Ms) * (2 * Ms) * E := add_le_add (add_le_add h1 h2) h3
        _ = K * E := by rw [hKdef]; ring
    have hq' := hquad s hs o k
    have e : D s o k = (∑ n ∈ Finset.range N, ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n, G p -
        latComp (latTri L Q (S s) (S s) (S s)) o k) +
        (latComp (latTri L Q (S s) (S s) (S s)) o k -
          latComp (latTri L Q (r s) (r s) (r s)) o k) +
        (latComp (latTri L Q (r s) (r s) (r s)) o k - msComp Q (a s) (c s) o (freq L k)) := by
      rw [hDdef]
      ring
    have hXT : ‖∑ n ∈ Finset.range N, ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n, G p -
        latComp (latTri L Q (S s) (S s) (S s)) o k‖ ≤ 8 * Λ * Ms ^ 3 * (1 / 2) ^ N := by
      have e2 : ∀ x y : ℂ, x - (x + y) = -y := fun x y ↦ by ring
      rw [hX, hT, e2, norm_neg]
      exact hrem
    rw [e]
    calc _ ≤ _ := norm_add₃_le
      _ ≤ 8 * Λ * Ms ^ 3 * (1 / 2) ^ N + K * E + Cq / L :=
          add_le_add (add_le_add hXT hdiff) hq'
      _ = a₀ + K * E := by rw [ha₀]; ring
  -- contraction
  have hstep : ∀ t ∈ Icc 0 δ, ∀ o k, ‖latComp (S t - r t) o k‖ ≤ δ * (a₀ + K * E) := by
    intro t ht o k
    rw [heD t ht o k]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (C := a₀ + K * E) (f := fun s ↦ D s o k) fun s hs ↦ by
        rw [Set.uIoc_of_le ht.1] at hs
        exact hDb s ⟨hs.1.le, hs.2.trans ht.2⟩ o k
    refine h.trans ?_
    rw [sub_zero, abs_of_nonneg ht.1, mul_comm]
    have : 0 ≤ a₀ + K * E := by
      have : 0 ≤ a₀ := by positivity
      have : 0 ≤ K * E := mul_nonneg (by positivity) hE0
      linarith
    exact mul_le_mul_of_nonneg_right ht.2 this
  have hne : Nonempty (Icc (0 : ℝ) δ × Option (Fin 2) × (Fin d → ℤ)) :=
    ⟨⟨⟨0, le_rfl, hδ.le⟩, none, 0⟩⟩
  have hEle : E ≤ δ * (a₀ + K * E) := ciSup_le fun z ↦ hstep z.1 z.1.2 z.2.1 z.2.2
  have ha₀0 : 0 ≤ a₀ := by positivity
  have hEfin : E ≤ 2 * δ * a₀ := by nlinarith
  intro t ht o k
  exact (hle t ht o k).trans hEfin

set_option linter.unusedVariables false in
/-- **The truncated resonant sums against the solution of (MS)**: the conclusion of
`lb_discrete_continuum` under its hypotheses and `hRec`, the conclusion of
`resonant_discrete_cubic_recursion_core hd Q hR` (the library's form of Proposition 5.4);
`lb_discrete_continuum hd Q hQlip M hR hM hMs hMd hMx` is
`lb_discrete_continuum_of_recursion hd Q hQlip M hR hM hMs hMd hMx
  (resonant_discrete_cubic_recursion_core hd Q hR)`.
Here `δ₁ = 1/(32 Λ M_*²)` with the `Λ` of `hRec`; the proof is a contraction on `[0,δ]` (the sup of
the error satisfies `E ≤ δ a + (3/8) E`) in place of a Grönwall argument. -/
theorem lb_discrete_continuum_of_recursion {d : ℕ} (hd : 0 < d) (Q : Fin 2 → Multiplier d)
    (hQlip : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p) (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ)
    {R : ℝ} (hR : 0 < R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) {Ms : ℝ} (hMs : 1 ≤ Ms)
    (hMd : ∀ η ξ, ‖M η η ξ‖ ≤ Ms) (hMx : ∀ ξ, ‖M 0 1 ξ‖ ≤ Ms)
    (hRec : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ (L : ℝ), 0 < L → ∀ (ε : ℝ) (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ),
      (∀ (η η' : Fin 2) (k : Fin d → ℤ), M η' η (freq L k) = conj (M η η' (freq L k))) →
      (∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) →
      -- `ρ_{L,0} = M|_{ℤ_L^d}`
      (∀ t, resTriple d ε L Q M 0 t = latInit L M) ∧
      -- eq. (5.9)
      (∀ (n : ℕ) (t : ℝ), 0 ≤ t → ∀ k : Fin d → ℤ,
        (∀ η, (resTriple d ε L Q M (n + 1) t).1 η k =
          ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n, ∫ s in (0 : ℝ)..t,
            (latTri L Q (resTriple d ε L Q M (p 0) s) (resTriple d ε L Q M (p 1) s)
              (resTriple d ε L Q M (p 2) s)).1 η k) ∧
        (resTriple d ε L Q M (n + 1) t).2 k =
          ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n, ∫ s in (0 : ℝ)..t,
            (latTri L Q (resTriple d ε L Q M (p 0) s) (resTriple d ε L Q M (p 1) s)
              (resTriple d ε L Q M (p 2) s)).2 k) ∧
      -- support in `B_R(0) ∩ ℤ_L^d`
      (∀ (n : ℕ) (t : ℝ), LatSupported L R (resTriple d ε L Q M n t)) ∧
      (1 ≤ L →
        -- eq. (5.14) (summed slots supported in `B_R`)
        (∀ (u v w : LatFun d) (a b c : ℝ), LatSupported L R u → LatSupported L R v →
          LatBound u a → LatBound v b → LatBound w c →
            LatBound (latTri L Q u v w) (Λ * a * b * c)) ∧
        -- the Catalan bound on `[0,δ]` (compare eq. (5.10))
        ∀ Ms : ℝ, 1 ≤ Ms → (∀ η ξ, ‖M η η ξ‖ ≤ Ms) → (∀ ξ, ‖M 0 1 ξ‖ ≤ Ms) →
          ∀ δ : ℝ, 0 ≤ δ → ∀ (n : ℕ), ∀ t ∈ Icc 0 δ,
            LatBound (resTriple d ε L Q M n t) (Ms * (Λ * Ms ^ 2 * δ) ^ n * ternCatalan n) ∧
            LatBound (resTriple d ε L Q M n t) (Ms * (8 * Λ * Ms ^ 2 * δ) ^ n))) :
    ∃ δ₁ > (0 : ℝ), ∀ δ, 0 < δ → δ ≤ δ₁ →
      ∀ (ρ : Fin 2 → ℝ → (Fin d → ℝ) → ℂ) (ρx : ℝ → (Fin d → ℝ) → ℂ),
      IsMSSolutionLib Q M δ ρ ρx →
      (∀ t ∈ Icc 0 δ,
        (∀ η, (∀ ξ, ‖ρ η t ξ‖ ≤ 2 * Ms) ∧ LipschitzWith (2 * Ms).toNNReal (ρ η t) ∧
          ∀ ξ, R ^ 2 < sqNorm ξ → ρ η t ξ = 0) ∧
        (∀ ξ, ‖ρx t ξ‖ ≤ 2 * Ms) ∧ LipschitzWith (2 * Ms).toNNReal (ρx t) ∧
          ∀ ξ, R ^ 2 < sqNorm ξ → ρx t ξ = 0) →
      ∃ C₃ > (0 : ℝ), ∀ L, 1 ≤ L → ∀ ε : ℝ,
        (∀ (η η' : Fin 2) (k : Fin d → ℤ), M η' η (freq L k) = conj (M η η' (freq L k))) →
        ∀ (N : ℕ), ∀ t ∈ Icc 0 δ, ∀ k : Fin d → ℤ,
          (∀ η, ‖∑ n ∈ Finset.range (N + 1), resonantCoeff d ε L Q M n 1 η η t k -
              ρ η t (freq L k)‖ ≤ C₃ * ((1 / 2) ^ N + 1 / L)) ∧
          ‖∑ n ∈ Finset.range (N + 1), resonantCoeff d ε L Q M n 1 0 1 t k -
              ρx t (freq L k)‖ ≤ C₃ * ((1 / 2) ^ N + 1 / L) := by
  obtain ⟨Λ, hΛ1, hRec'⟩ := hRec
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ1
  have hMs0 : 0 < Ms := lt_of_lt_of_le one_pos hMs
  refine ⟨1 / (32 * Λ * Ms ^ 2), by positivity, fun δ hδ hδle ρ ρx hρ hρb ↦ ?_⟩
  obtain ⟨Cq, hCq0, hquad⟩ :=
    dcAux_quadrature Q hQlip hR.le (2 * Ms).toNNReal (2 * Ms).toNNReal
  refine ⟨2 * δ * (8 * Λ * Ms ^ 3 + Cq) + 1, by positivity, fun L hL ε hherm N t ht k ↦ ?_⟩
  have hLpos : 0 < L := lt_of_lt_of_le one_pos hL
  obtain ⟨h0, hrec, hsupp, hbig⟩ := hRec' L hLpos ε M hherm hM
  obtain ⟨hcub, hcat⟩ := hbig hL
  obtain ⟨hdc, hcc, hid, hic⟩ := (isMSSolutionLib_iff_integral Q M hδ.le ρ ρx).1 hρ
  have h2M : ((2 * Ms).toNNReal : ℝ) = 2 * Ms := Real.coe_toNNReal _ (by positivity)
  -- the data of the comparison
  have hrec' : LatCubicRec L Q (fun n t ↦ resTriple d ε L Q M n t) := by
    intro n t ht o k
    rcases o with _ | η
    · exact (hrec n t ht k).2
    · exact (hrec n t ht k).1 η
  have hint : ∀ t ∈ Icc 0 δ, ∀ o k,
      latComp (latRestrict L ((fun t η ↦ ρ η t) t) (ρx t)) o k =
        latComp (latInit L M) o k + ∫ s in (0 : ℝ)..t,
          msComp Q ((fun t η ↦ ρ η t) s) (ρx s) o (freq L k) := by
    intro t ht o k
    rcases o with _ | η
    · exact hic (freq L k) t ht
    · exact hid η (freq L k) t ht
  have hcont : ∀ o k, ContinuousOn
      (fun s ↦ msComp Q ((fun t η ↦ ρ η t) s) (ρx s) o (freq L k)) (Icc 0 δ) := by
    intro o k
    rcases o with _ | η
    · exact charAux_continuousOn_msCrossField Q (hdc 0) (hdc 1) hcc (freq L k)
    · exact charAux_continuousOn_msDiagField Q η (hdc η) hcc (freq L k)
  have hrb : ∀ t ∈ Icc 0 δ, LatBound (latRestrict L ((fun t η ↦ ρ η t) t) (ρx t)) (2 * Ms) :=
    fun t ht ↦ ⟨fun η k ↦ ((hρb t ht).1 η).1 _, fun k ↦ (hρb t ht).2.1 _⟩
  have hrs : ∀ t ∈ Icc 0 δ, LatSupported L R (latRestrict L ((fun t η ↦ ρ η t) t) (ρx t)) :=
    fun t ht k hk ↦ ⟨fun η ↦ ((hρb t ht).1 η).2.2 _ hk, (hρb t ht).2.2.2 _ hk⟩
  have hquad' : ∀ t ∈ Icc 0 δ, ∀ o k,
      ‖latComp (latTri L Q (latRestrict L ((fun t η ↦ ρ η t) t) (ρx t))
        (latRestrict L ((fun t η ↦ ρ η t) t) (ρx t))
        (latRestrict L ((fun t η ↦ ρ η t) t) (ρx t))) o k -
          msComp Q ((fun t η ↦ ρ η t) t) (ρx t) o (freq L k)‖ ≤ Cq / L := by
    intro t ht o k
    refine hquad L hL _ _ (fun η ↦ ⟨fun x ↦ ?_, ((hρb t ht).1 η).2.1⟩)
      ⟨fun x ↦ ?_, (hρb t ht).2.2.1⟩ (fun η x hx ↦ ((hρb t ht).1 η).2.2 x hx)
      (fun x hx ↦ (hρb t ht).2.2.2 x hx) o k
    · rw [h2M]; exact ((hρb t ht).1 η).1 x
    · rw [h2M]; exact (hρb t ht).2.1 x
  have hcore := dcAux_core hL hR hδ hΛ1 hMs hδle Q (ρL := fun n t ↦ resTriple d ε L Q M n t)
    h0 hrec' hsupp hcub (fun n t ht ↦ (hcat Ms hMs hMd hMx δ hδ.le n t ht).2) hint hcont hrb
    hrs hCq0 hquad' N t ht
  -- the final constant
  have hfin : 2 * δ * (8 * Λ * Ms ^ 3 * (1 / 2) ^ N + Cq / L) ≤
      (2 * δ * (8 * Λ * Ms ^ 3 + Cq) + 1) * ((1 / 2) ^ N + 1 / L) := by
    have h1 : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
    have h2 : 0 ≤ 1 / L := by positivity
    have h3 : Cq / L = Cq * (1 / L) := by ring
    rw [h3]
    have h4 : 0 ≤ 2 * δ * (8 * Λ * Ms ^ 3) := by positivity
    have h5 : 0 ≤ 2 * δ * Cq := by positivity
    nlinarith [mul_nonneg h4 h2, mul_nonneg h5 h1]
  refine ⟨fun η ↦ ?_, ?_⟩
  · have h := hcore (some η) k
    rw [dcAux_latComp_sub, dcAux_latComp_sum] at h
    exact h.trans hfin
  · have h := hcore none k
    rw [dcAux_latComp_sub, dcAux_latComp_sum] at h
    exact h.trans hfin

end WaveTurbulence
