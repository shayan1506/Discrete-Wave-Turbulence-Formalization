/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.EffectiveSystem
public import WaveTurbulence.TernaryCatalan

/-!
# The Taylor coefficients of the effective system (Proposition 4.1)

The Taylor coefficients `ρ_n` of the solution of the effective system (MS), defined by the
recursion eq. (4.3), and the estimates of Proposition 4.1 on them. Everything is stated in the
library's setting: complex triples in `B³` and the library's trilinear map `ℬ = effTri`.

* `effCoeff`: the Taylor coefficients `ρ_n` (eq. (4.3)).
* `effCoeffAux_main`: by strong induction, continuity on `[0,δ]`, support in `B_R` (every term of
  `ℬ` carries the output factor, `effCoeffAux_effTri_eq_zero`) and the bound
  `‖ρ_n‖ ≤ M_*(KM_*²δ)ⁿ c_n` (eq. (4.5)), with the Catalan numbers `c_n ≤ 8ⁿ` of eq. (4.4).
* `hasSum_effCoeff`: the triple Cauchy product through the trilinear map
  (`effCoeffAux_hasSum_antidiag`) and the resummation under the integral by dominated convergence
  show that `∑ ρ_n` solves the integral form eq. (4.2); it equals the given solution by
  `eqOn_of_effIntegral` and `IsMSSolutionLib.exists_effPath`; the tail bound eq. (4.6) sums the
  geometric estimate.

Helpers carry the prefix `effCoeffAux_`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal ComplexConjugate
open MeasureTheory Filter Topology Set

set_option autoImplicit false

namespace WaveTurbulence

variable {d : ℕ}

/-! ## The Taylor coefficients -/

/-- The Taylor coefficients `ρ_n` of eq. (4.3): `ρ_0 = M` and
`ρ_n(t) = ∑_{n₁+n₂+n₃=n-1} ∫_0^t ℬ(ρ_{n₁}(s), ρ_{n₂}(s), ρ_{n₃}(s)) ds`, Bochner integrals in
`B³`. -/
def effCoeff (Q : Fin 2 → Multiplier d) (hQ : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p)
    (M₀ : EffSpace d) : ℕ → ℝ → EffSpace d
  | 0 => fun _ ↦ M₀
  | n + 1 => fun t ↦ ∑ p ∈ (Finset.Nat.antidiagonalTuple 3 n).attach,
      ∫ s in (0 : ℝ)..t,
        effTri Q hQ (effCoeff Q hQ M₀ (p.1 0) s) (effCoeff Q hQ M₀ (p.1 1) s)
          (effCoeff Q hQ M₀ (p.1 2) s)
decreasing_by
  all_goals
    have h := (Finset.Nat.mem_antidiagonalTuple.mp p.2)
    simp only [Fin.sum_univ_three] at h
    omega

/-! ### The coefficient bound -/

theorem effCoeffAux_zero (Q : Fin 2 → Multiplier d)
    (hQ : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p) (M₀ : EffSpace d) (t : ℝ) :
    effCoeff Q hQ M₀ 0 t = M₀ := by
  rw [effCoeff]

/-- The recursion eq. (4.3) as a sum over the antidiagonal. -/
theorem effCoeffAux_succ (Q : Fin 2 → Multiplier d)
    (hQ : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p) (M₀ : EffSpace d) (n : ℕ) (t : ℝ) :
    effCoeff Q hQ M₀ (n + 1) t = ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n,
      ∫ s in (0 : ℝ)..t, effTri Q hQ (effCoeff Q hQ M₀ (p 0) s) (effCoeff Q hQ M₀ (p 1) s)
        (effCoeff Q hQ M₀ (p 2) s) := by
  rw [effCoeff]
  exact Finset.sum_attach (Finset.Nat.antidiagonalTuple 3 n) (fun p ↦ ∫ s in (0 : ℝ)..t,
    effTri Q hQ (effCoeff Q hQ M₀ (p 0) s) (effCoeff Q hQ M₀ (p 1) s) (effCoeff Q hQ M₀ (p 2) s))

theorem effCoeffAux_sum_eq {p : Fin 3 → ℕ} {n : ℕ} (hp : p ∈ Finset.Nat.antidiagonalTuple 3 n) :
    p 0 + p 1 + p 2 = n := by
  have := Finset.Nat.mem_antidiagonalTuple.mp hp
  simpa [Fin.sum_univ_three] using this

/-- Telescoping for the trilinear map. -/
theorem effCoeffAux_effTri_sub_sub (Q : Fin 2 → Multiplier d)
    (hQ : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p) (u v w u' v' w' : EffSpace d) :
    effTri Q hQ u v w - effTri Q hQ u' v' w' =
      effTri Q hQ (u - u') v w + effTri Q hQ u' (v - v') w + effTri Q hQ u' v' (w - w') := by
  rw [effTri_sub_left, effTri_sub_mid, effTri_sub_right]
  abel

/-- `ℬ` is jointly continuous on `B³ × B³ × B³` (bounded trilinear). -/
theorem effCoeffAux_continuous_effTri (Q : Fin 2 → Multiplier d)
    (hQ : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p) :
    Continuous fun x : EffSpace d × EffSpace d × EffSpace d ↦ effTri Q hQ x.1 x.2.1 x.2.2 := by
  obtain ⟨K, hK1, hK⟩ := exists_norm_effTri_le Q hQ
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  have hball : ∀ x ∈ Metric.ball x₀ 1,
      ‖x.1‖ ≤ ‖x₀‖ + 1 ∧ ‖x.2.1‖ ≤ ‖x₀‖ + 1 ∧ ‖x.2.2‖ ≤ ‖x₀‖ + 1 := fun x hx ↦ by
    have h1 : ‖x‖ ≤ ‖x₀‖ + 1 := by
      have := mem_ball_iff_norm.1 hx
      have := norm_sub_norm_le x x₀
      linarith
    exact ⟨(norm_fst_le x).trans h1, ((norm_fst_le x.2).trans (norm_snd_le x)).trans h1,
      ((norm_snd_le x.2).trans (norm_snd_le x)).trans h1⟩
  have hlip : LipschitzOnWith (Real.toNNReal (3 * K * (‖x₀‖ + 1) ^ 2))
      (fun x : EffSpace d × EffSpace d × EffSpace d ↦ effTri Q hQ x.1 x.2.1 x.2.2)
      (Metric.ball x₀ 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    obtain ⟨hx1, hx2, hx3⟩ := hball x hx
    obtain ⟨hy1, hy2, hy3⟩ := hball y hy
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity),
      effCoeffAux_effTri_sub_sub]
    have n1 : ‖x.1 - y.1‖ ≤ ‖x - y‖ := norm_fst_le (x - y)
    have n2 : ‖x.2.1 - y.2.1‖ ≤ ‖x - y‖ := (norm_fst_le (x - y).2).trans (norm_snd_le (x - y))
    have n3 : ‖x.2.2 - y.2.2‖ ≤ ‖x - y‖ := (norm_snd_le (x - y).2).trans (norm_snd_le (x - y))
    calc _ ≤ ‖effTri Q hQ (x.1 - y.1) x.2.1 x.2.2‖ + ‖effTri Q hQ y.1 (x.2.1 - y.2.1) x.2.2‖ +
          ‖effTri Q hQ y.1 y.2.1 (x.2.2 - y.2.2)‖ := norm_add₃_le
      _ ≤ K * ‖x.1 - y.1‖ * ‖x.2.1‖ * ‖x.2.2‖ + K * ‖y.1‖ * ‖x.2.1 - y.2.1‖ * ‖x.2.2‖ +
          K * ‖y.1‖ * ‖y.2.1‖ * ‖x.2.2 - y.2.2‖ := by
          gcongr <;> exact hK _ _ _
      _ ≤ K * ‖x - y‖ * (‖x₀‖ + 1) * (‖x₀‖ + 1) + K * (‖x₀‖ + 1) * ‖x - y‖ * (‖x₀‖ + 1) +
          K * (‖x₀‖ + 1) * (‖x₀‖ + 1) * ‖x - y‖ := by gcongr
      _ = 3 * K * (‖x₀‖ + 1) ^ 2 * ‖x - y‖ := by ring
  exact hlip.continuousOn.continuousAt (Metric.ball_mem_nhds x₀ one_pos)

theorem effCoeffAux_continuousOn_effTri (Q : Fin 2 → Multiplier d)
    (hQ : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p) {s : Set ℝ} {a b c : ℝ → EffSpace d}
    (ha : ContinuousOn a s) (hb : ContinuousOn b s) (hc : ContinuousOn c s) :
    ContinuousOn (fun t ↦ effTri Q hQ (a t) (b t) (c t)) s := by
  have h := (effCoeffAux_continuous_effTri Q hQ).comp_continuousOn (ha.prodMk (hb.prodMk hc))
  simpa only [Function.comp_def] using h

theorem effCoeffAux_crossOrient_eq_zero (η : Fin 2) {f : (Fin d → ℝ) → ℂ} {ξ : Fin d → ℝ}
    (hf : f ξ = 0) : crossOrient η f ξ = 0 := by
  unfold crossOrient
  split_ifs <;> simp [hf]

/-- Every term of `ℬ` carries the output factor `w(ξ)`. -/
theorem effCoeffAux_effTri_eq_zero (Q : Fin 2 → Multiplier d)
    (hQ : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p) (u v w : EffSpace d) {ξ : Fin d → ℝ}
    (hw : (∀ η, w.1 η ξ = 0) ∧ w.2 ξ = 0) :
    (∀ η, (effTri Q hQ u v w).1 η ξ = 0) ∧ (effTri Q hQ u v w).2 ξ = 0 := by
  obtain ⟨hw1, hw2⟩ := hw
  refine ⟨fun η ↦ ?_, ?_⟩
  · change effDiagTri Q η u.toFun v.toFun w.toFun ξ = 0
    have hc : crossOrient η ⇑w.2 ξ = 0 := effCoeffAux_crossOrient_eq_zero η hw2
    simp only [effDiagTri, EffSpace.toFun, hw1, hc, map_zero, zero_mul, Complex.zero_im,
      integral_zero, Complex.ofReal_zero, Finset.sum_const_zero, mul_zero, add_zero]
  · change effCrossTri Q u.toFun v.toFun w.toFun ξ = 0
    simp only [effCrossTri, EffSpace.toFun, hw1, hw2, zero_mul, sub_self, integral_zero,
      Finset.sum_const_zero, mul_zero, add_zero]

/-- Point evaluation commutes with finite sums of interval integrals. -/
theorem effCoeffAux_eval_sum_integral {ι : Type*} (s : Finset ι) (F : ι → ℝ → EffSpace d)
    {t : ℝ} (hF : ∀ i ∈ s, IntervalIntegrable (F i) volume 0 t) (ξ : Fin d → ℝ) :
    (∀ η, (∑ i ∈ s, ∫ r in (0 : ℝ)..t, F i r).1 η ξ =
      ∑ i ∈ s, ∫ r in (0 : ℝ)..t, (F i r).1 η ξ) ∧
    (∑ i ∈ s, ∫ r in (0 : ℝ)..t, F i r).2 ξ = ∑ i ∈ s, ∫ r in (0 : ℝ)..t, (F i r).2 ξ := by
  refine ⟨fun η ↦ ?_, ?_⟩
  · let L : EffSpace d →L[ℝ] ℂ := (BSpace.evalCLM ξ).comp ((ContinuousLinearMap.proj η).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → BSpace d) (BSpace d)))
    calc (∑ i ∈ s, ∫ r in (0 : ℝ)..t, F i r).1 η ξ = L (∑ i ∈ s, ∫ r in (0 : ℝ)..t, F i r) := rfl
      _ = ∑ i ∈ s, L (∫ r in (0 : ℝ)..t, F i r) := map_sum L _ _
      _ = ∑ i ∈ s, ∫ r in (0 : ℝ)..t, L (F i r) :=
          Finset.sum_congr rfl fun i hi ↦ (L.intervalIntegral_comp_comm (hF i hi)).symm
      _ = _ := rfl
  · let L : EffSpace d →L[ℝ] ℂ := (BSpace.evalCLM ξ).comp
      (ContinuousLinearMap.snd ℝ (Fin 2 → BSpace d) (BSpace d))
    calc (∑ i ∈ s, ∫ r in (0 : ℝ)..t, F i r).2 ξ = L (∑ i ∈ s, ∫ r in (0 : ℝ)..t, F i r) := rfl
      _ = ∑ i ∈ s, L (∫ r in (0 : ℝ)..t, F i r) := map_sum L _ _
      _ = ∑ i ∈ s, ∫ r in (0 : ℝ)..t, L (F i r) :=
          Finset.sum_congr rfl fun i hi ↦ (L.intervalIntegral_comp_comm (hF i hi)).symm
      _ = _ := rfl

theorem effCoeffAux_mul3_le {K a b c A B C : ℝ} (hK : 0 ≤ K) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hc0 : 0 ≤ c) (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C) : K * a * b * c ≤ K * A * B * C :=
  mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ha hK) hb hb0 (mul_nonneg hK (ha0.trans ha)))
    hc hc0 (mul_nonneg (mul_nonneg hK (ha0.trans ha)) (hb0.trans hb))

/-- **The coefficient bound of Proposition 4.1**, by strong induction: continuity on `[0,δ]`,
vanishing on every frequency set `Z` where the data vanish (support in `B_R` for
`Z = {R² < |ξ|²}`), and the Catalan bound `‖ρ_n(t)‖ ≤ M_* (K M_*² δ)ⁿ c_n` (eq. (4.5)), where
`‖M‖ ≤ M_*` and `K` bounds the trilinear map. -/
theorem effCoeffAux_main (Q : Fin 2 → Multiplier d)
    (hQ : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p) (M₀ : EffSpace d) {Ms K δ : ℝ}
    {Z : Set (Fin d → ℝ)} (hMs : ‖M₀‖ ≤ Ms) (hK0 : 0 ≤ K)
    (hK : ∀ u v w : EffSpace d, ‖effTri Q hQ u v w‖ ≤ K * ‖u‖ * ‖v‖ * ‖w‖) (hδ : 0 ≤ δ)
    (hM₀Z : ∀ ξ ∈ Z, (∀ η, M₀.1 η ξ = 0) ∧ M₀.2 ξ = 0) (n : ℕ) :
    ContinuousOn (effCoeff Q hQ M₀ n) (Icc 0 δ) ∧ ∀ t ∈ Icc 0 δ,
      (∀ ξ ∈ Z,
        (∀ η, (effCoeff Q hQ M₀ n t).1 η ξ = 0) ∧ (effCoeff Q hQ M₀ n t).2 ξ = 0) ∧
      ‖effCoeff Q hQ M₀ n t‖ ≤ Ms * (K * Ms ^ 2 * δ) ^ n * ternCatalan n := by
  have hMs0 : 0 ≤ Ms := (norm_nonneg _).trans hMs
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases n with _ | n
  · have hfun : effCoeff Q hQ M₀ 0 = fun _ ↦ M₀ := funext (effCoeffAux_zero Q hQ M₀)
    refine ⟨by rw [hfun]; exact continuousOn_const, fun t _ ↦ ⟨fun ξ hξ ↦ ?_, ?_⟩⟩
    · rw [effCoeffAux_zero]
      exact hM₀Z ξ hξ
    · rw [effCoeffAux_zero, pow_zero, mul_one, ternCatalan_zero, Nat.cast_one, mul_one]
      exact hMs
  · have hIH := fun k (hk : k ≤ n) ↦ ih k (Nat.lt_succ_of_le hk)
    have hle : ∀ p ∈ Finset.Nat.antidiagonalTuple 3 n, p 0 ≤ n ∧ p 1 ≤ n ∧ p 2 ≤ n :=
      fun p hp ↦ by
        have := effCoeffAux_sum_eq hp
        omega
    have hF : ∀ p ∈ Finset.Nat.antidiagonalTuple 3 n, ContinuousOn (fun s ↦
        effTri Q hQ (effCoeff Q hQ M₀ (p 0) s) (effCoeff Q hQ M₀ (p 1) s)
          (effCoeff Q hQ M₀ (p 2) s)) (Icc 0 δ) := fun p hp ↦
      effCoeffAux_continuousOn_effTri Q hQ (hIH _ (hle p hp).1).1 (hIH _ (hle p hp).2.1).1
        (hIH _ (hle p hp).2.2).1
    have hFi : ∀ t ∈ Icc 0 δ, ∀ p ∈ Finset.Nat.antidiagonalTuple 3 n, IntervalIntegrable
        (fun s ↦ effTri Q hQ (effCoeff Q hQ M₀ (p 0) s) (effCoeff Q hQ M₀ (p 1) s)
          (effCoeff Q hQ M₀ (p 2) s)) volume 0 t := fun t ht p hp ↦ by
      refine ContinuousOn.intervalIntegrable ((hF p hp).mono ?_)
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc le_rfl ht.2
    have hfun : effCoeff Q hQ M₀ (n + 1) = fun t ↦ ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n,
        ∫ s in (0 : ℝ)..t, effTri Q hQ (effCoeff Q hQ M₀ (p 0) s) (effCoeff Q hQ M₀ (p 1) s)
          (effCoeff Q hQ M₀ (p 2) s) := funext (effCoeffAux_succ Q hQ M₀ n)
    refine ⟨?_, fun t ht ↦ ⟨fun ξ hξ ↦ ?_, ?_⟩⟩
    · rw [hfun]
      refine continuousOn_finsetSum _ fun p hp ↦ ?_
      have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := δ)
        (by rw [uIcc_of_le hδ]; exact (hF p hp).integrableOn_Icc)
      rwa [uIcc_of_le hδ] at h
    · rw [effCoeffAux_succ]
      obtain ⟨h1, h2⟩ := effCoeffAux_eval_sum_integral _ _ (hFi t ht) ξ
      have hz : ∀ p ∈ Finset.Nat.antidiagonalTuple 3 n, ∀ s ∈ uIcc 0 t,
          (∀ η, (effTri Q hQ (effCoeff Q hQ M₀ (p 0) s) (effCoeff Q hQ M₀ (p 1) s)
            (effCoeff Q hQ M₀ (p 2) s)).1 η ξ = 0) ∧
          (effTri Q hQ (effCoeff Q hQ M₀ (p 0) s) (effCoeff Q hQ M₀ (p 1) s)
            (effCoeff Q hQ M₀ (p 2) s)).2 ξ = 0 := fun p hp s hs ↦ by
        rw [uIcc_of_le ht.1] at hs
        exact effCoeffAux_effTri_eq_zero Q hQ _ _ _
          (((hIH _ (hle p hp).2.2).2 s ⟨hs.1, hs.2.trans ht.2⟩).1 ξ hξ)
      refine ⟨fun η ↦ ?_, ?_⟩
      · rw [h1 η]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℂ))
          fun s hs ↦ (hz p hp s hs).1 η, intervalIntegral.integral_zero]
      · rw [h2]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℂ))
          fun s hs ↦ (hz p hp s hs).2, intervalIntegral.integral_zero]
    · rw [effCoeffAux_succ]
      have hb : ∀ k ≤ n, ∀ s ∈ Icc 0 δ,
          ‖effCoeff Q hQ M₀ k s‖ ≤ Ms * (K * Ms ^ 2 * δ) ^ k * ternCatalan k :=
        fun k hk s hs ↦ ((hIH k hk).2 s hs).2
      calc _ ≤ ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n, ‖∫ s in (0 : ℝ)..t,
            effTri Q hQ (effCoeff Q hQ M₀ (p 0) s) (effCoeff Q hQ M₀ (p 1) s)
              (effCoeff Q hQ M₀ (p 2) s)‖ := norm_sum_le _ _
        _ ≤ ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n,
            K * (Ms * (K * Ms ^ 2 * δ) ^ (p 0) * ternCatalan (p 0)) *
              (Ms * (K * Ms ^ 2 * δ) ^ (p 1) * ternCatalan (p 1)) *
                (Ms * (K * Ms ^ 2 * δ) ^ (p 2) * ternCatalan (p 2)) * δ := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          refine (intervalIntegral.norm_integral_le_of_norm_le_const
            (C := K * (Ms * (K * Ms ^ 2 * δ) ^ (p 0) * ternCatalan (p 0)) *
              (Ms * (K * Ms ^ 2 * δ) ^ (p 1) * ternCatalan (p 1)) *
                (Ms * (K * Ms ^ 2 * δ) ^ (p 2) * ternCatalan (p 2))) fun s hs ↦ ?_).trans ?_
          · rw [uIoc_of_le ht.1] at hs
            have hs' : s ∈ Icc 0 δ := ⟨hs.1.le, hs.2.trans ht.2⟩
            exact (hK _ _ _).trans (effCoeffAux_mul3_le hK0 (norm_nonneg _) (norm_nonneg _)
              (norm_nonneg _) (hb _ (hle p hp).1 s hs') (hb _ (hle p hp).2.1 s hs')
              (hb _ (hle p hp).2.2 s hs'))
          · rw [sub_zero, abs_of_nonneg ht.1]
            exact mul_le_mul_of_nonneg_left ht.2 (by positivity)
        _ = Ms * (K * Ms ^ 2 * δ) ^ (n + 1) * ternCatalan (n + 1) := by
          rw [ternCatalan_succ, Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [← effCoeffAux_sum_eq hp]
          push_cast
          ring

/-! ### The triple Cauchy product through `ℬ` -/

/- `ℬ` is only ever used through its API below; keeping it irreducible stops the unifier from
unfolding the slice integrals. -/
attribute [local irreducible] effTri

theorem effCoeffAux_effTri_add_left (Q : Fin 2 → Multiplier d)
    (hQ : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p) (u u' v w : EffSpace d) :
    effTri Q hQ (u + u') v w = effTri Q hQ u v w + effTri Q hQ u' v w := by
  have h := effTri_sub_left Q hQ (u + u') u' v w
  rw [add_sub_cancel_right] at h
  rw [h, sub_add_cancel]

theorem effCoeffAux_effTri_add_mid (Q : Fin 2 → Multiplier d)
    (hQ : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p) (u v v' w : EffSpace d) :
    effTri Q hQ u (v + v') w = effTri Q hQ u v w + effTri Q hQ u v' w := by
  have h := effTri_sub_mid Q hQ u (v + v') v' w
  rw [add_sub_cancel_right] at h
  rw [h, sub_add_cancel]

theorem effCoeffAux_effTri_add_right (Q : Fin 2 → Multiplier d)
    (hQ : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p) (u v w w' : EffSpace d) :
    effTri Q hQ u v (w + w') = effTri Q hQ u v w + effTri Q hQ u v w' := by
  have h := effTri_sub_right Q hQ u v (w + w') w'
  rw [add_sub_cancel_right] at h
  rw [h, sub_add_cancel]

theorem effCoeffAux_hasSum_left (Q : Fin 2 → Multiplier d)
    (hQ : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p) {f : ℕ → EffSpace d} {S : EffSpace d}
    (hf : HasSum f S) (v w : EffSpace d) :
    HasSum (fun i ↦ effTri Q hQ (f i) v w) (effTri Q hQ S v w) := by
  have hg : Continuous (fun u ↦ effTri Q hQ u v w) := by
    have h := (effCoeffAux_continuous_effTri Q hQ).comp
      (continuous_id.prodMk (continuous_const : Continuous fun _ : EffSpace d ↦ (v, w)))
    simpa only [Function.comp_def, id_eq] using h
  exact hf.map (AddMonoidHom.mk' (fun u ↦ effTri Q hQ u v w)
    (fun u u' ↦ effCoeffAux_effTri_add_left Q hQ u u' v w)) hg

theorem effCoeffAux_hasSum_mid (Q : Fin 2 → Multiplier d)
    (hQ : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p) {f : ℕ → EffSpace d} {S : EffSpace d}
    (hf : HasSum f S) (u w : EffSpace d) :
    HasSum (fun i ↦ effTri Q hQ u (f i) w) (effTri Q hQ u S w) := by
  have hg : Continuous (fun v ↦ effTri Q hQ u v w) := by
    have h := (effCoeffAux_continuous_effTri Q hQ).comp
      ((continuous_const : Continuous fun _ : EffSpace d ↦ u).prodMk
      (continuous_id.prodMk (continuous_const : Continuous fun _ : EffSpace d ↦ w)))
    simpa only [Function.comp_def, id_eq] using h
  exact hf.map (AddMonoidHom.mk' (fun v ↦ effTri Q hQ u v w)
    (fun v v' ↦ effCoeffAux_effTri_add_mid Q hQ u v v' w)) hg

theorem effCoeffAux_hasSum_right (Q : Fin 2 → Multiplier d)
    (hQ : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p) {f : ℕ → EffSpace d} {S : EffSpace d}
    (hf : HasSum f S) (u v : EffSpace d) :
    HasSum (fun i ↦ effTri Q hQ u v (f i)) (effTri Q hQ u v S) := by
  have hg : Continuous (fun w ↦ effTri Q hQ u v w) := by
    have h := (effCoeffAux_continuous_effTri Q hQ).comp
      ((continuous_const : Continuous fun _ : EffSpace d ↦ u).prodMk
      ((continuous_const : Continuous fun _ : EffSpace d ↦ v).prodMk continuous_id))
    simpa only [Function.comp_def, id_eq] using h
  exact hf.map (AddMonoidHom.mk' (fun w ↦ effTri Q hQ u v w)
    (fun w w' ↦ effCoeffAux_effTri_add_right Q hQ u v w w')) hg

/-- `ℬ(∑ a, ∑ a, ∑ a) = ∑_{(i,j,k)} ℬ(a_i, a_j, a_k)`, absolutely summable over `ℕ³`. -/
theorem effCoeffAux_hasSum_triple (Q : Fin 2 → Multiplier d)
    (hQ : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p) {K : ℝ}
    (hK : ∀ u v w : EffSpace d, ‖effTri Q hQ u v w‖ ≤ K * ‖u‖ * ‖v‖ * ‖w‖)
    {a : ℕ → EffSpace d} (ha : Summable fun n ↦ ‖a n‖) :
    HasSum (fun x : ℕ × ℕ × ℕ ↦ effTri Q hQ (a x.1) (a x.2.1) (a x.2.2))
      (effTri Q hQ (∑' n, a n) (∑' n, a n) (∑' n, a n)) := by
  have hS : HasSum a (∑' n, a n) := ha.of_norm.hasSum
  have hn : Summable fun n ↦ ‖‖a n‖‖ := by simpa using ha
  have h3 : Summable fun x : ℕ × ℕ × ℕ ↦ ‖a x.1‖ * (‖a x.2.1‖ * ‖a x.2.2‖) := by
    have h2 : Summable fun x : ℕ × ℕ ↦ ‖a x.1‖ * ‖a x.2‖ :=
      summable_mul_of_summable_norm (f := fun n ↦ ‖a n‖) (g := fun n ↦ ‖a n‖) hn hn
    exact summable_mul_of_summable_norm (f := fun n ↦ ‖a n‖)
      (g := fun x : ℕ × ℕ ↦ ‖a x.1‖ * ‖a x.2‖) hn (by simpa using h2)
  have hsum : Summable fun x : ℕ × ℕ × ℕ ↦ effTri Q hQ (a x.1) (a x.2.1) (a x.2.2) := by
    refine Summable.of_norm_bounded (h3.mul_left K) fun x ↦ ?_
    calc _ ≤ K * ‖a x.1‖ * ‖a x.2.1‖ * ‖a x.2.2‖ := hK _ _ _
      _ = K * (‖a x.1‖ * (‖a x.2.1‖ * ‖a x.2.2‖)) := by ring
  have hfib : ∀ i, HasSum (fun jk : ℕ × ℕ ↦ effTri Q hQ (a i) (a jk.1) (a jk.2))
      (effTri Q hQ (a i) (∑' n, a n) (∑' n, a n)) := by
    intro i
    have hs2 : Summable fun jk : ℕ × ℕ ↦ effTri Q hQ (a i) (a jk.1) (a jk.2) :=
      hsum.prod_factor i
    have e := (effCoeffAux_hasSum_mid Q hQ hS (a i) (∑' n, a n)).unique
      (hs2.hasSum.prod_fiberwise fun j ↦ effCoeffAux_hasSum_right Q hQ hS (a i) (a j))
    rw [e]
    exact hs2.hasSum
  have e := (effCoeffAux_hasSum_left Q hQ hS (∑' n, a n) (∑' n, a n)).unique
    (hsum.hasSum.prod_fiberwise hfib)
  rw [e]
  exact hsum.hasSum

/-- `(Fin 3 → ℕ) ≃ ℕ × ℕ × ℕ`. -/
def effCoeffAux_fin3Equiv : (Fin 3 → ℕ) ≃ ℕ × ℕ × ℕ where
  toFun p := (p 0, p 1, p 2)
  invFun x := ![x.1, x.2.1, x.2.2]
  left_inv p := by
    ext i
    fin_cases i <;> rfl
  right_inv _ := rfl

/-- **Triple Cauchy product**: regrouping by total order,
`∑ₙ ∑_{n₁+n₂+n₃=n} ℬ(a_{n₁}, a_{n₂}, a_{n₃}) = ℬ(∑ a, ∑ a, ∑ a)`. -/
theorem effCoeffAux_hasSum_antidiag (Q : Fin 2 → Multiplier d)
    (hQ : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p) {K : ℝ}
    (hK : ∀ u v w : EffSpace d, ‖effTri Q hQ u v w‖ ≤ K * ‖u‖ * ‖v‖ * ‖w‖)
    {a : ℕ → EffSpace d} (ha : Summable fun n ↦ ‖a n‖) :
    HasSum (fun n ↦ ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n,
        effTri Q hQ (a (p 0)) (a (p 1)) (a (p 2)))
      (effTri Q hQ (∑' n, a n) (∑' n, a n) (∑' n, a n)) := by
  have h3 := effCoeffAux_hasSum_triple Q hQ hK ha
  have h4 := (effCoeffAux_fin3Equiv.hasSum_iff).2 h3
  have h5 := ((Finset.Nat.sigmaAntidiagonalTupleEquivTuple 3).hasSum_iff).2 h4
  exact h5.sigma fun n ↦ Finset.hasSum (Finset.Nat.antidiagonalTuple 3 n)
    (fun p ↦ effTri Q hQ (a (p 0)) (a (p 1)) (a (p 2)))

/-- `∑_{n₁+n₂+n₃=n} c_{n₁} c_{n₂} c_{n₃} r^{n₁+n₂+n₃} M³ = M³ rⁿ c_{n+1}`. -/
theorem effCoeffAux_sum_bound (Ms r : ℝ) (n : ℕ) :
    ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n,
        (Ms * r ^ (p 0) * ternCatalan (p 0)) * (Ms * r ^ (p 1) * ternCatalan (p 1)) *
          (Ms * r ^ (p 2) * ternCatalan (p 2)) =
      Ms ^ 3 * r ^ n * ternCatalan (n + 1) := by
  rw [ternCatalan_succ, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [← effCoeffAux_sum_eq hp]
  push_cast
  ring

/-- **The Taylor series converges to the solution** (Proposition 4.1): for `16 K M_*² δ ≤ 1`
with `M_* = max 1 ‖M‖`, `∑ ρ_n` converges absolutely to the solution of (MS), with the uniform
tail bound `M_* q^{N+1}/(1-q) ≤ 2M_* q^{N+1}`, `q = 8 K M_*² δ` (eq. (4.6)). -/
theorem hasSum_effCoeff (Q : Fin 2 → Multiplier d)
    (hQ : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) (hMd : ∀ η, MemW1InfW11 (M η η))
    (hMx : MemW1InfW11 (M 0 1)) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ u v w : EffSpace d, ‖effTri Q hQ u v w‖ ≤ K * ‖u‖ * ‖v‖ * ‖w‖)
    {δ : ℝ} (hδ : 0 < δ) (hδK : 16 * K * (max 1 ‖effInit M hMd hMx‖) ^ 2 * δ ≤ 1)
    {ρ : Fin 2 → ℝ → (Fin d → ℝ) → ℂ} {ρx : ℝ → (Fin d → ℝ) → ℂ}
    (hρ : IsMSSolutionLib Q M δ ρ ρx) :
    ∀ t ∈ Icc 0 δ,
      Summable (fun n ↦ ‖effCoeff Q hQ (effInit M hMd hMx) n t‖) ∧
      (∀ η, ⇑((∑' n, effCoeff Q hQ (effInit M hMd hMx) n t).1 η) = ρ η t) ∧
      ⇑(∑' n, effCoeff Q hQ (effInit M hMd hMx) n t).2 = ρx t ∧
      ∀ N : ℕ,
        ‖(∑' n, effCoeff Q hQ (effInit M hMd hMx) n t) -
            ∑ n ∈ Finset.range (N + 1), effCoeff Q hQ (effInit M hMd hMx) n t‖ ≤
          max 1 ‖effInit M hMd hMx‖ * (8 * K * (max 1 ‖effInit M hMd hMx‖) ^ 2 * δ) ^ (N + 1) /
            (1 - 8 * K * (max 1 ‖effInit M hMd hMx‖) ^ 2 * δ) ∧
        max 1 ‖effInit M hMd hMx‖ * (8 * K * (max 1 ‖effInit M hMd hMx‖) ^ 2 * δ) ^ (N + 1) /
            (1 - 8 * K * (max 1 ‖effInit M hMd hMx‖) ^ 2 * δ) ≤
          2 * max 1 ‖effInit M hMd hMx‖ *
            (8 * K * (max 1 ‖effInit M hMd hMx‖) ^ 2 * δ) ^ (N + 1) := by
  intro t ht
  set Ms := max 1 ‖effInit M hMd hMx‖ with hMs_def
  set M₀ := effInit M hMd hMx with hM₀_def
  have hMs0 : 0 ≤ Ms := zero_le_one.trans (le_max_left _ _)
  set q := 8 * K * Ms ^ 2 * δ with hq_def
  have hq0 : 0 ≤ q := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK0) (sq_nonneg _)) hδ.le
  have hq1 : q < 1 := by
    have : q ≤ 1 / 2 := by rw [hq_def]; linarith
    linarith
  have hr0 : 0 ≤ K * Ms ^ 2 * δ := mul_nonneg (mul_nonneg hK0 (sq_nonneg _)) hδ.le
  have hq' : q = 8 * (K * Ms ^ 2 * δ) := by rw [hq_def]; ring
  -- the coefficient bound without the support hypothesis (`Z = ∅`)
  have hcb := fun n ↦ effCoeffAux_main Q hQ M₀ (Ms := Ms) (Z := ∅) (le_max_right _ _) hK0 hK
    hδ.le (fun ξ hξ ↦ absurd hξ (Set.notMem_empty ξ)) n
  have hcat : ∀ n, ∀ s ∈ Icc 0 δ,
      ‖effCoeff Q hQ M₀ n s‖ ≤ Ms * (K * Ms ^ 2 * δ) ^ n * ternCatalan n :=
    fun n s hs ↦ ((hcb n).2 s hs).2
  have hgeo : ∀ n, ∀ s ∈ Icc 0 δ, ‖effCoeff Q hQ M₀ n s‖ ≤ Ms * q ^ n := fun n s hs ↦ by
    calc _ ≤ Ms * (K * Ms ^ 2 * δ) ^ n * ternCatalan n := hcat n s hs
      _ ≤ Ms * (K * Ms ^ 2 * δ) ^ n * 8 ^ n :=
          mul_le_mul_of_nonneg_left (ternCatalan_le n) (mul_nonneg hMs0 (pow_nonneg hr0 n))
      _ = Ms * q ^ n := by rw [hq', mul_pow]; ring
  have hgsum : Summable fun n ↦ Ms * q ^ n :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left Ms
  have hsumN : ∀ s ∈ Icc 0 δ, Summable fun n ↦ ‖effCoeff Q hQ M₀ n s‖ := fun s hs ↦
    Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ hgeo n s hs) hgsum
  set S : ℝ → EffSpace d := fun s ↦ ∑' n, effCoeff Q hQ M₀ n s with hS_def
  have hSc : ContinuousOn S (Icc 0 δ) :=
    continuousOn_tsum (fun n ↦ (hcb n).1) hgsum fun n s hs ↦ hgeo n s hs
  have hS0 : S 0 = M₀ := by
    change ∑' n, effCoeff Q hQ M₀ n 0 = M₀
    rw [tsum_eq_single 0 fun n hn ↦ ?_, effCoeffAux_zero]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [effCoeffAux_succ]
    simp
  -- the integrand family and its domination
  have hFc : ∀ n, ContinuousOn (fun r ↦ ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n,
      effTri Q hQ (effCoeff Q hQ M₀ (p 0) r) (effCoeff Q hQ M₀ (p 1) r)
        (effCoeff Q hQ M₀ (p 2) r)) (Icc 0 δ) := fun n ↦
    continuousOn_finsetSum _ fun p _ ↦
      effCoeffAux_continuousOn_effTri Q hQ (hcb _).1 (hcb _).1 (hcb _).1
  have hFb : ∀ n, ∀ r ∈ Icc 0 δ, ‖∑ p ∈ Finset.Nat.antidiagonalTuple 3 n,
      effTri Q hQ (effCoeff Q hQ M₀ (p 0) r) (effCoeff Q hQ M₀ (p 1) r)
        (effCoeff Q hQ M₀ (p 2) r)‖ ≤ 8 * K * Ms ^ 3 * q ^ n := fun n r hr ↦ by
    calc _ ≤ ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n, ‖effTri Q hQ (effCoeff Q hQ M₀ (p 0) r)
          (effCoeff Q hQ M₀ (p 1) r) (effCoeff Q hQ M₀ (p 2) r)‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n,
          K * (Ms * (K * Ms ^ 2 * δ) ^ (p 0) * ternCatalan (p 0)) *
            (Ms * (K * Ms ^ 2 * δ) ^ (p 1) * ternCatalan (p 1)) *
              (Ms * (K * Ms ^ 2 * δ) ^ (p 2) * ternCatalan (p 2)) :=
          Finset.sum_le_sum fun p _ ↦ (hK _ _ _).trans (effCoeffAux_mul3_le hK0 (norm_nonneg _)
            (norm_nonneg _) (norm_nonneg _) (hcat _ r hr) (hcat _ r hr) (hcat _ r hr))
      _ = K * (Ms ^ 3 * (K * Ms ^ 2 * δ) ^ n * ternCatalan (n + 1)) := by
          rw [← effCoeffAux_sum_bound, Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ ↦ by ring
      _ ≤ K * (Ms ^ 3 * (K * Ms ^ 2 * δ) ^ n * 8 ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ternCatalan_le _)
            (mul_nonneg (pow_nonneg hMs0 3) (pow_nonneg hr0 n))) hK0
      _ = 8 * K * Ms ^ 3 * q ^ n := by rw [hq', mul_pow, pow_succ]; ring
  have hFi : ∀ s ∈ Icc 0 δ, ∀ n, ∀ p ∈ Finset.Nat.antidiagonalTuple 3 n, IntervalIntegrable
      (fun r ↦ effTri Q hQ (effCoeff Q hQ M₀ (p 0) r) (effCoeff Q hQ M₀ (p 1) r)
        (effCoeff Q hQ M₀ (p 2) r)) volume 0 s := fun s hs n p _ ↦ by
    refine ContinuousOn.intervalIntegrable ((effCoeffAux_continuousOn_effTri Q hQ (hcb _).1
      (hcb _).1 (hcb _).1).mono ?_)
    rw [uIcc_of_le hs.1]
    exact Icc_subset_Icc le_rfl hs.2
  have hlim : ∀ r ∈ Icc 0 δ, HasSum (fun n ↦ ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n,
      effTri Q hQ (effCoeff Q hQ M₀ (p 0) r) (effCoeff Q hQ M₀ (p 1) r)
        (effCoeff Q hQ M₀ (p 2) r)) (effTri Q hQ (S r) (S r) (S r)) := fun r hr ↦
    effCoeffAux_hasSum_antidiag Q hQ hK (a := fun k ↦ effCoeff Q hQ M₀ k r) (hsumN r hr)
  -- resummation: `S` solves the Bochner form
  have hSi : ∀ s ∈ Icc 0 δ, S s = S 0 + ∫ r in (0 : ℝ)..s, effTri Q hQ (S r) (S r) (S r) := by
    intro s hs
    have hsub : uIoc 0 s ⊆ Icc 0 δ := fun r hr ↦ by
      rw [uIoc_of_le hs.1] at hr
      exact ⟨hr.1.le, hr.2.trans hs.2⟩
    have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence (a := 0) (b := s)
      (μ := volume) (F := fun n r ↦ ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n,
        effTri Q hQ (effCoeff Q hQ M₀ (p 0) r) (effCoeff Q hQ M₀ (p 1) r)
          (effCoeff Q hQ M₀ (p 2) r))
      (f := fun r ↦ effTri Q hQ (S r) (S r) (S r)) (fun n _ ↦ 8 * K * Ms ^ 3 * q ^ n)
      (fun n ↦ ((hFc n).mono hsub).aestronglyMeasurable measurableSet_uIoc)
      (fun n ↦ Eventually.of_forall fun r hr ↦ hFb n r (hsub hr))
      (Eventually.of_forall fun _ _ ↦ (summable_geometric_of_lt_one hq0 hq1).mul_left _)
      intervalIntegrable_const
      (Eventually.of_forall fun r hr ↦ hlim r (hsub hr))
    have hsucc : (fun n ↦ effCoeff Q hQ M₀ (n + 1) s) = fun n ↦ ∫ r in (0 : ℝ)..s,
        ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n, effTri Q hQ (effCoeff Q hQ M₀ (p 0) r)
          (effCoeff Q hQ M₀ (p 1) r) (effCoeff Q hQ M₀ (p 2) r) := by
      funext n
      rw [effCoeffAux_succ, intervalIntegral.integral_finsetSum (hFi s hs n)]
    have hdom' : HasSum (fun n ↦ effCoeff Q hQ M₀ (n + 1) s)
        (∫ r in (0 : ℝ)..s, effTri Q hQ (S r) (S r) (S r)) := by
      rw [hsucc]
      exact hdom
    rw [hS0]
    change ∑' n, effCoeff Q hQ M₀ n s = M₀ + ∫ r in (0 : ℝ)..s, effTri Q hQ (S r) (S r) (S r)
    rw [(hsumN s hs).of_norm.tsum_eq_zero_add, effCoeffAux_zero, hdom'.tsum_eq]
  -- identification by uniqueness
  obtain ⟨β, hβc, hβρ, hβi⟩ := hρ.exists_effPath hQ
  have h0mem : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ.le⟩
  have hβ0 : β 0 = M₀ := by
    refine Prod.ext (funext fun η ↦ BSpace.ext fun ξ ↦ ?_) (BSpace.ext fun ξ ↦ ?_)
    · rw [congrFun ((hβρ 0 h0mem).1 η) ξ, hρ.initial_diag η]
      rfl
    · rw [congrFun (hβρ 0 h0mem).2 ξ, hρ.initial_cross]
      rfl
  have heq := eqOn_of_effIntegral Q hQ hK0 hK hSc hβc (hS0.trans hβ0.symm) hSi hβi
  have hSt : S t = β t := heq ht
  refine ⟨hsumN t ht, fun η ↦ ?_, ?_, fun N ↦ ⟨?_, ?_⟩⟩
  · change ⇑((S t).1 η) = ρ η t
    rw [hSt]
    exact (hβρ t ht).1 η
  · change ⇑(S t).2 = ρx t
    rw [hSt]
    exact (hβρ t ht).2
  · have hs := (hsumN t ht).of_norm
    have htail : (∑' n, effCoeff Q hQ M₀ n t) -
        ∑ n ∈ Finset.range (N + 1), effCoeff Q hQ M₀ n t =
          ∑' n, effCoeff Q hQ M₀ (n + (N + 1)) t := by
      rw [← hs.sum_add_tsum_nat_add (N + 1)]
      abel
    rw [htail]
    have hsn : Summable fun n ↦ ‖effCoeff Q hQ M₀ (n + (N + 1)) t‖ :=
      (summable_nat_add_iff (f := fun n ↦ ‖effCoeff Q hQ M₀ n t‖) (N + 1)).2 (hsumN t ht)
    calc ‖∑' n, effCoeff Q hQ M₀ (n + (N + 1)) t‖
        ≤ ∑' n, ‖effCoeff Q hQ M₀ (n + (N + 1)) t‖ := norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' n, Ms * q ^ (N + 1) * q ^ n := by
          refine hsn.tsum_le_tsum (fun n ↦ (hgeo _ t ht).trans (le_of_eq ?_))
            (hgsum.mul_left (q ^ (N + 1)) |>.congr fun n ↦ by ring)
          rw [pow_add]
          ring
      _ = Ms * q ^ (N + 1) / (1 - q) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]
  · rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ Ms * q ^ (N + 1) := mul_nonneg hMs0 (pow_nonneg hq0 _)
    nlinarith

end WaveTurbulence
