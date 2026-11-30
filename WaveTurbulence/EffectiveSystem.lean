/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.EffectiveTrilinear
public import WaveTurbulence.EffectiveBSpaceComplete
public import WaveTurbulence.EffectiveSupport
public import WaveTurbulence.IntegralGronwall
public import WaveTurbulence.MainCharacterizations
public import Mathlib.Analysis.ODE.ExistUnique

/-!
# Well-posedness of the effective system

Existence and uniqueness of the solution of the effective system (MS) (Proposition 4.1 and
part (ii) of Theorem 1.1), in the library's setting: complex triples in `B³` and the library's
trilinear map `ℬ`. Existence is proved by Picard–Lindelöf in `B³` (`exists_isMSSolutionLib_of_le`,
`exists_isMSSolutionLib`) rather than through the Taylor series. A `C([0,δ],B)³` solution lifts to a
`B³`-valued solution of the integral form eq. (4.2) (`IsMSSolutionLib.exists_effPath`); Gronwall in
`B³` (`eqOn_of_effIntegral`) then gives uniqueness (`IsMSSolutionLib.unique`). Two examples close
the file. The support statement `IsMSSolutionLib.eq_zero_of_sq_lt` is imported from
`WaveTurbulence.EffectiveSupport`.

Helpers carry the prefix `effSysAux_`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal ComplexConjugate
open MeasureTheory Filter Topology Set

set_option autoImplicit false

namespace WaveTurbulence

variable {d : ℕ}

/-! ## Existence and uniqueness -/

/-- The initial value `M = (M^{0,0}, M^{1,1}, M^{0,1}) ∈ B³` (Section 1.2.2). -/
def effInit (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) (hMd : ∀ η, MemW1InfW11 (M η η))
    (hMx : MemW1InfW11 (M 0 1)) : EffSpace d :=
  (fun η ↦ BSpace.mk (M η η) (hMd η), BSpace.mk (M 0 1) hMx)

/-- **Existence with explicit constants**: for every `K` satisfying the cubic bound (the
library's form of eq. (4.1)) and every `δ > 0` with `16 K M_*² δ ≤ 1` (`M_* = max{1, ‖M‖}`),
(MS) has a solution in `C([0,δ], B)³` with `‖ρ(t)‖_B ≤ 2M_*` on `[0,δ]`. -/
theorem exists_isMSSolutionLib_of_le (Q : Fin 2 → Multiplier d)
    (hQ : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) (hMd : ∀ η, MemW1InfW11 (M η η))
    (hMx : MemW1InfW11 (M 0 1)) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ u v w : EffSpace d, ‖effTri Q hQ u v w‖ ≤ K * ‖u‖ * ‖v‖ * ‖w‖)
    {δ : ℝ} (hδ : 0 < δ) (hδK : 16 * K * (max 1 ‖effInit M hMd hMx‖) ^ 2 * δ ≤ 1) :
    ∃ (ρ : Fin 2 → ℝ → (Fin d → ℝ) → ℂ) (ρx : ℝ → (Fin d → ℝ) → ℂ),
      IsMSSolutionLib Q M δ ρ ρx ∧
      ∀ t ∈ Icc 0 δ,
        (∀ η, bNorm (ρ η t) ≤ ENNReal.ofReal (2 * max 1 ‖effInit M hMd hMx‖)) ∧
        bNorm (ρx t) ≤ ENNReal.ofReal (2 * max 1 ‖effInit M hMd hMx‖) := by
  -- Picard–Lindelöf in `B³` (Mathlib `IsPicardLindelof`), with the 2M_* ball.
  set x₀ := effInit M hMd hMx with hx₀
  set Ms := max 1 ‖x₀‖ with hMs
  have hMs1 : 1 ≤ Ms := le_max_left _ _
  have hMs0 : 0 ≤ Ms := zero_le_one.trans hMs1
  have hx₀Ms : ‖x₀‖ ≤ Ms := le_max_right _ _
  set V : EffSpace d → EffSpace d := fun x ↦ effTri Q hQ x x x with hV
  have hball : ∀ x ∈ Metric.closedBall x₀ Ms, ‖x‖ ≤ 2 * Ms := fun x hx ↦ by
    have := norm_le_of_mem_closedBall hx
    linarith
  have hnorm : ∀ x ∈ Metric.closedBall x₀ Ms, ‖V x‖ ≤ 8 * K * Ms ^ 3 := by
    intro x hx
    have hx2 := hball x hx
    have hxn := norm_nonneg x
    calc ‖V x‖ ≤ K * ‖x‖ * ‖x‖ * ‖x‖ := hK x x x
      _ ≤ K * (2 * Ms) * (2 * Ms) * (2 * Ms) := by gcongr
      _ = 8 * K * Ms ^ 3 := by ring
  have hlip : LipschitzOnWith (Real.toNNReal (12 * K * Ms ^ 2)) V (Metric.closedBall x₀ Ms) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    calc _ ≤ 3 * K * (2 * Ms) ^ 2 * ‖x - y‖ :=
          norm_effTri_self_sub_le Q hQ hK0 hK (hball x hx) (hball y hy)
      _ = 12 * K * Ms ^ 2 * ‖x - y‖ := by ring
  have hPL : IsPicardLindelof (fun _ ↦ V) (tmin := 0) (tmax := δ) ⟨0, le_rfl, hδ.le⟩ x₀
      (Real.toNNReal Ms) 0 (Real.toNNReal (8 * K * Ms ^ 3))
      (Real.toNNReal (12 * K * Ms ^ 2)) := by
    apply IsPicardLindelof.of_time_independent
    · intro x hx
      rw [Real.coe_toNNReal _ (by positivity)]
      rw [Real.coe_toNNReal _ hMs0] at hx
      exact hnorm x hx
    · rw [Real.coe_toNNReal _ hMs0]
      exact hlip
    · rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ hMs0]
      simp only [sub_zero, NNReal.coe_zero, max_eq_left hδ.le]
      nlinarith [mul_le_mul_of_nonneg_left hδK hMs0]
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hPL (Metric.mem_closedBall_self le_rfl)
  set β : ℝ → EffSpace d := α.compProj with hβ
  have hβball : ∀ t, ‖β t‖ ≤ 2 * Ms := fun t ↦ by
    have h := α.compProj_mem_closedBall hPL.mul_max_le (t := t)
    rw [Real.coe_toNNReal _ hMs0] at h
    exact hball _ h
  have hβ0 : β 0 = x₀ := by
    change α.compProj ((⟨0, le_rfl, hδ.le⟩ : Icc (0 : ℝ) δ) : ℝ) = x₀
    rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀]
  have hβd : ∀ t ∈ Icc 0 δ, HasDerivWithinAt β (V (β t)) (Icc 0 δ) t := by
    intro t ht
    refine ODE.hasDerivWithinAt_picard_Icc (⟨le_rfl, hδ.le⟩ : (0 : ℝ) ∈ Icc 0 δ)
      hPL.continuousOn_uncurry α.continuous_compProj.continuousOn
      (fun _ _ ↦ α.compProj_mem_closedBall hPL.mul_max_le) x₀ ht |>.congr_of_mem ?_ ht
    intro t' ht'
    have h1 : β t' = (ODE.FunSpace.next hPL (Metric.mem_closedBall_self le_rfl) α).compProj t' := by
      rw [hα]
    rw [h1, ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]
  have hβc : Continuous β := α.continuous_compProj
  refine ⟨fun η t ↦ ⇑((β t).1 η), fun t ↦ ⇑(β t).2, ?_, fun t _ ↦ ⟨fun η ↦ ?_, ?_⟩⟩
  · exact
      { continuous_diag := fun η ↦ BSpace.isContinuousW1InfW11Path_of_continuousOn
          (((continuous_apply η).comp continuous_fst).comp hβc).continuousOn
        continuous_cross := BSpace.isContinuousW1InfW11Path_of_continuousOn
          (continuous_snd.comp hβc).continuousOn
        initial_diag := fun η ↦ by simp only [hβ0]; rfl
        initial_cross := by simp only [hβ0]; rfl
        hasDerivWithinAt_diag := fun η ξ t ht ↦
          ((BSpace.evalCLM ξ).comp ((ContinuousLinearMap.proj η).comp
            (ContinuousLinearMap.fst ℝ (Fin 2 → BSpace d)
              (BSpace d)))).hasFDerivAt.comp_hasDerivWithinAt t (hβd t ht)
        hasDerivWithinAt_cross := fun ξ t ht ↦
          ((BSpace.evalCLM ξ).comp
            (ContinuousLinearMap.snd ℝ (Fin 2 → BSpace d)
              (BSpace d))).hasFDerivAt.comp_hasDerivWithinAt t (hβd t ht) }
  · rw [BSpace.bNorm_coe]
    exact ENNReal.ofReal_le_ofReal
      (((norm_le_pi_norm _ η).trans (norm_fst_le _)).trans (hβball t))
  · rw [BSpace.bNorm_coe]
    exact ENNReal.ofReal_le_ofReal ((norm_snd_le _).trans (hβball t))

/-- **Existence for small `δ`**, with `δ₀` depending only on `Q` and `M`, hence not on `A` or `L`
(in Theorem 1.1, `δ` is chosen before `A` and `L`). -/
theorem exists_isMSSolutionLib (Q : Fin 2 → Multiplier d)
    (hQ : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) (hMd : ∀ η, MemW1InfW11 (M η η))
    (hMx : MemW1InfW11 (M 0 1)) :
    ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀,
      ∃ (ρ : Fin 2 → ℝ → (Fin d → ℝ) → ℂ) (ρx : ℝ → (Fin d → ℝ) → ℂ),
        IsMSSolutionLib Q M δ ρ ρx ∧
        ∀ t ∈ Icc 0 δ,
          (∀ η, bNorm (ρ η t) ≤ ENNReal.ofReal (2 * max 1 ‖effInit M hMd hMx‖)) ∧
          bNorm (ρx t) ≤ ENNReal.ofReal (2 * max 1 ‖effInit M hMd hMx‖) := by
  obtain ⟨K, hK1, hK⟩ := exists_norm_effTri_le Q hQ
  set Ms := max 1 ‖effInit M hMd hMx‖
  have hMs : 0 < Ms := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨1 / (16 * K * Ms ^ 2), by positivity, fun δ hδ ↦
    exists_isMSSolutionLib_of_le Q hQ M hMd hMx (by linarith) hK hδ.1 ?_⟩
  have h16 : 0 < 16 * K * Ms ^ 2 := by positivity
  calc 16 * K * Ms ^ 2 * δ ≤ 16 * K * Ms ^ 2 * (1 / (16 * K * Ms ^ 2)) :=
        mul_le_mul_of_nonneg_left hδ.2 h16.le
    _ = 1 := by field_simp

/-! ### The integral form and Gronwall in `B³` -/

/-- The vector field `V(x) = ℬ(x,x,x)` is continuous on `B³` (locally Lipschitz by
`norm_effTri_self_sub_le`). -/
theorem effSysAux_continuous_effTri_self (Q : Fin 2 → Multiplier d)
    (hQ : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p) :
    Continuous fun x : EffSpace d ↦ effTri Q hQ x x x := by
  obtain ⟨K, hK1, hK⟩ := exists_norm_effTri_le Q hQ
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  have hball : ∀ x ∈ Metric.ball x₀ 1, ‖x‖ ≤ ‖x₀‖ + 1 := fun x hx ↦ by
    have h1 := mem_ball_iff_norm.1 hx
    have h2 := norm_sub_norm_le x x₀
    linarith
  have hlip : LipschitzOnWith (Real.toNNReal (3 * K * (‖x₀‖ + 1) ^ 2))
      (fun x : EffSpace d ↦ effTri Q hQ x x x) (Metric.ball x₀ 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    exact norm_effTri_self_sub_le Q hQ (by linarith) hK (hball x hx) (hball y hy)
  exact hlip.continuousOn.continuousAt (Metric.ball_mem_nhds x₀ one_pos)

/-- `s ↦ ℬ(β s, β s, β s)` is interval integrable on `[0,t] ⊆ [0,δ]` for `β` continuous on
`[0,δ]`. -/
theorem effSysAux_intervalIntegrable (Q : Fin 2 → Multiplier d)
    (hQ : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p) {δ : ℝ} {β : ℝ → EffSpace d}
    (hβ : ContinuousOn β (Icc 0 δ)) {t : ℝ} (ht : t ∈ Icc 0 δ) :
    IntervalIntegrable (fun s ↦ effTri Q hQ (β s) (β s) (β s)) volume 0 t := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le ht.1]
  exact ((effSysAux_continuous_effTri_self Q hQ).comp_continuousOn hβ).mono
    (Icc_subset_Icc le_rfl ht.2)

/-- A `C([0,δ],B)³` solution lifts to a `B³`-valued path solving the integral form
`β(t) = β(0) + ∫₀ᵗ ℬ(β,β,β)` of eq. (4.2) (via `isMSSolutionLib_iff_integral` and `evalCLM`
commuting with the interval integral). -/
theorem IsMSSolutionLib.exists_effPath {Q : Fin 2 → Multiplier d}
    (hQ : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p)
    {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ} {δ : ℝ}
    {ρ : Fin 2 → ℝ → (Fin d → ℝ) → ℂ} {ρx : ℝ → (Fin d → ℝ) → ℂ}
    (h : IsMSSolutionLib Q M δ ρ ρx) :
    ∃ β : ℝ → EffSpace d, ContinuousOn β (Icc 0 δ) ∧
      (∀ t ∈ Icc 0 δ, (∀ η, ⇑((β t).1 η) = ρ η t) ∧ ⇑(β t).2 = ρx t) ∧
      ∀ t ∈ Icc 0 δ, β t = β 0 + ∫ s in (0 : ℝ)..t, effTri Q hQ (β s) (β s) (β s) := by
  have hl := fun η ↦ BSpace.exists_continuousOn_of_isContinuousW1InfW11Path (h.continuous_diag η)
  choose u hu huρ using hl
  obtain ⟨ux, hux, huxρ⟩ :=
    BSpace.exists_continuousOn_of_isContinuousW1InfW11Path h.continuous_cross
  set β : ℝ → EffSpace d := fun t ↦ (fun η ↦ u η t, ux t) with hβ_def
  have hβc : ContinuousOn β (Icc 0 δ) := (continuousOn_pi.2 fun η ↦ hu η).prodMk hux
  refine ⟨β, hβc, fun t ht ↦ ⟨fun η ↦ huρ η t ht, huxρ t ht⟩, fun t ht ↦ ?_⟩
  have hδ : 0 ≤ δ := ht.1.trans ht.2
  have h0 : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ⟩
  obtain ⟨-, -, hid, hic⟩ := (isMSSolutionLib_iff_integral Q M hδ ρ ρx).1 h
  have hFi := effSysAux_intervalIntegrable Q hQ hβc ht
  have hsub : uIcc 0 t ⊆ Icc 0 δ := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc le_rfl ht.2
  refine Prod.ext (funext fun η ↦ BSpace.ext fun ξ ↦ ?_) (BSpace.ext fun ξ ↦ ?_)
  · let L : EffSpace d →L[ℝ] ℂ := (BSpace.evalCLM ξ).comp ((ContinuousLinearMap.proj η).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → BSpace d) (BSpace d)))
    have eI : ∫ s in (0 : ℝ)..t, L (effTri Q hQ (β s) (β s) (β s)) =
        ∫ τ in (0 : ℝ)..t, msDiagField Q η (ρ η τ) (crossOrient η (ρx τ)) ξ := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs' := hsub hs
      change msDiagField Q η ⇑(u η s) (crossOrient η ⇑(ux s)) ξ =
        msDiagField Q η (ρ η s) (crossOrient η (ρx s)) ξ
      rw [huρ η s hs', huxρ s hs']
    change L (β t) = L (β 0 + ∫ s in (0 : ℝ)..t, effTri Q hQ (β s) (β s) (β s))
    rw [map_add, ← L.intervalIntegral_comp_comm hFi, eI]
    change u η t ξ = u η 0 ξ + _
    rw [huρ η t ht, huρ η 0 h0, h.initial_diag η, hid η ξ t ht]
  · let L : EffSpace d →L[ℝ] ℂ := (BSpace.evalCLM ξ).comp
      (ContinuousLinearMap.snd ℝ (Fin 2 → BSpace d) (BSpace d))
    have eI : ∫ s in (0 : ℝ)..t, L (effTri Q hQ (β s) (β s) (β s)) =
        ∫ τ in (0 : ℝ)..t, msCrossField Q (ρ 0 τ) (ρ 1 τ) (ρx τ) ξ := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs' := hsub hs
      change msCrossField Q ⇑(u 0 s) ⇑(u 1 s) ⇑(ux s) ξ = msCrossField Q (ρ 0 s) (ρ 1 s) (ρx s) ξ
      rw [huρ 0 s hs', huρ 1 s hs', huxρ s hs']
    change L (β t) = L (β 0 + ∫ s in (0 : ℝ)..t, effTri Q hQ (β s) (β s) (β s))
    rw [map_add, ← L.intervalIntegral_comp_comm hFi, eI]
    change ux t ξ = ux 0 ξ + _
    rw [huxρ t ht, huxρ 0 h0, h.initial_cross, hic ξ t ht]

/-- Gronwall in `B³` (`le_mul_exp_of_le_add_integral` with `a = 0`, Lipschitz
constant `3KR²` from `norm_effTri_self_sub_le`, `R` a bound of both paths on `[0,δ]`). -/
theorem eqOn_of_effIntegral (Q : Fin 2 → Multiplier d)
    (hQ : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ u v w : EffSpace d, ‖effTri Q hQ u v w‖ ≤ K * ‖u‖ * ‖v‖ * ‖w‖) {δ : ℝ}
    {β β' : ℝ → EffSpace d} (hβ : ContinuousOn β (Icc 0 δ)) (hβ' : ContinuousOn β' (Icc 0 δ))
    (h0 : β 0 = β' 0)
    (hi : ∀ t ∈ Icc 0 δ, β t = β 0 + ∫ s in (0 : ℝ)..t, effTri Q hQ (β s) (β s) (β s))
    (hi' : ∀ t ∈ Icc 0 δ, β' t = β' 0 + ∫ s in (0 : ℝ)..t, effTri Q hQ (β' s) (β' s) (β' s)) :
    EqOn β β' (Icc 0 δ) := by
  intro t ht
  obtain ⟨R₀, hR₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hβ
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hβ'
  have hR0 : 0 ≤ max (max R₀ R₁) 0 := le_max_right _ _
  have hRβ : ∀ s ∈ Icc 0 δ, ‖β s‖ ≤ max (max R₀ R₁) 0 := fun s hs ↦
    (hR₀ s hs).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hRβ' : ∀ s ∈ Icc 0 δ, ‖β' s‖ ≤ max (max R₀ R₁) 0 := fun s hs ↦
    (hR₁ s hs).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hLc0 : 0 ≤ 3 * K * (max (max R₀ R₁) 0) ^ 2 := by positivity
  have hwc : ContinuousOn (fun s ↦ ‖β s - β' s‖) (Icc 0 δ) := (hβ.sub hβ').norm
  have hkey : ∀ s ∈ Icc 0 δ, ‖β s - β' s‖ ≤
      0 + 3 * K * (max (max R₀ R₁) 0) ^ 2 * ∫ r in (0 : ℝ)..s, ‖β r - β' r‖ := by
    intro s hs
    have hI := effSysAux_intervalIntegrable Q hQ hβ hs
    have hI' := effSysAux_intervalIntegrable Q hQ hβ' hs
    have hdiff : β s - β' s = ∫ r in (0 : ℝ)..s,
        (effTri Q hQ (β r) (β r) (β r) - effTri Q hQ (β' r) (β' r) (β' r)) := by
      rw [intervalIntegral.integral_sub hI hI', hi s hs, hi' s hs, h0]
      abel
    have hwi : IntervalIntegrable (fun r ↦ ‖β r - β' r‖) volume 0 s := by
      refine ContinuousOn.intervalIntegrable (hwc.mono ?_)
      rw [uIcc_of_le hs.1]
      exact Icc_subset_Icc le_rfl hs.2
    rw [zero_add, hdiff, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le hs.1
      (Eventually.of_forall fun r hr ↦ ?_) (hwi.const_mul _)
    have hr' : r ∈ Icc 0 δ := ⟨hr.1.le, hr.2.trans hs.2⟩
    exact norm_effTri_self_sub_le Q hQ hK0 hK (hRβ r hr') (hRβ' r hr')
  have hg := le_mul_exp_of_le_add_integral (u := fun s ↦ ‖β s - β' s‖) le_rfl hLc0 hwc
    (fun s _ ↦ norm_nonneg _) hkey t ht
  rw [zero_mul] at hg
  exact sub_eq_zero.1 (norm_le_zero_iff.1 hg)

/-- **Uniqueness among all `C([0,δ],B)³` solutions**, for every `δ` (Gronwall on `[0,δ]`; the
local Lipschitz constant on the compact range). -/
theorem IsMSSolutionLib.unique {Q : Fin 2 → Multiplier d}
    (hQ : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p)
    {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ} {δ : ℝ}
    {ρ ρ' : Fin 2 → ℝ → (Fin d → ℝ) → ℂ} {ρx ρx' : ℝ → (Fin d → ℝ) → ℂ}
    (h : IsMSSolutionLib Q M δ ρ ρx) (h' : IsMSSolutionLib Q M δ ρ' ρx') :
    ∀ t ∈ Icc 0 δ, (∀ η, ρ' η t = ρ η t) ∧ ρx' t = ρx t := by
  intro t ht
  obtain ⟨K, hK1, hK⟩ := exists_norm_effTri_le Q hQ
  obtain ⟨β, hβc, hβρ, hβi⟩ := h.exists_effPath hQ
  obtain ⟨β', hβc', hβρ', hβi'⟩ := h'.exists_effPath hQ
  have h0mem : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, ht.1.trans ht.2⟩
  have h0 : β 0 = β' 0 := by
    refine Prod.ext (funext fun η ↦ BSpace.ext fun ξ ↦ ?_) (BSpace.ext fun ξ ↦ ?_)
    · rw [congrFun ((hβρ 0 h0mem).1 η) ξ, congrFun ((hβρ' 0 h0mem).1 η) ξ,
        h.initial_diag η, h'.initial_diag η]
    · rw [congrFun (hβρ 0 h0mem).2 ξ, congrFun (hβρ' 0 h0mem).2 ξ, h.initial_cross,
        h'.initial_cross]
  have heq := eqOn_of_effIntegral Q hQ (zero_le_one.trans hK1) hK hβc hβc' h0 hβi hβi' ht
  refine ⟨fun η ↦ ?_, ?_⟩
  · rw [← (hβρ t ht).1 η, ← (hβρ' t ht).1 η, heq]
  · rw [← (hβρ t ht).2, ← (hβρ' t ht).2, heq]

/-! The support statement `IsMSSolutionLib.eq_zero_of_sq_lt` is proved in
`WaveTurbulence.EffectiveSupport`. -/

/-- **Example**: a unique solution of (MS) on some `[0,δ]`, `δ > 0` (part (ii) of Theorem 1.1 in
the library's setting), from `exists_isMSSolutionLib` and `IsMSSolutionLib.unique`. -/
example (Q : Fin 2 → Multiplier d) (hQlip : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) (hMB : ∀ η η', MemW1InfW11 (M η η')) :
    ∃ δ > (0 : ℝ), ∃ (ρ : Fin 2 → ℝ → (Fin d → ℝ) → ℂ) (ρx : ℝ → (Fin d → ℝ) → ℂ),
      IsMSSolutionLib Q M δ ρ ρx ∧
        ∀ ρ' ρx', IsMSSolutionLib Q M δ ρ' ρx' →
          ∀ t ∈ Icc 0 δ, (∀ η, ρ' η t = ρ η t) ∧ ρx' t = ρx t := by
  obtain ⟨δ₀, hδ₀, hex⟩ := exists_isMSSolutionLib Q hQlip M (fun η ↦ hMB η η) (hMB 0 1)
  obtain ⟨ρ, ρx, hρ, -⟩ := hex δ₀ ⟨hδ₀, le_rfl⟩
  exact ⟨δ₀, hδ₀, ρ, ρx, hρ, fun ρ' ρx' h' ↦ IsMSSolutionLib.unique hQlip hρ h'⟩

/-- **Example**: the properties of the solution used in the large-box comparison of the proof of
Theorem 1.1 (`section5_interface`): on `[0,δ]`, `ρ(t)` is bounded by `2M_*`, `2M_*`-Lipschitz,
and supported in `B_R`. -/
example (Q : Fin 2 → Multiplier d) (hQ : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) (hMd : ∀ η, MemW1InfW11 (M η η))
    (hMx : MemW1InfW11 (M 0 1)) {R : ℝ}
    (hMR : ∀ ξ, R ^ 2 < sqNorm ξ → (∀ η, M η η ξ = 0) ∧ M 0 1 ξ = 0) :
    ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀,
      ∃ (ρ : Fin 2 → ℝ → (Fin d → ℝ) → ℂ) (ρx : ℝ → (Fin d → ℝ) → ℂ),
        IsMSSolutionLib Q M δ ρ ρx ∧ ∀ t ∈ Icc 0 δ, ∀ η,
          (∀ ξ, ‖ρ η t ξ‖ ≤ (2 * max 1 ‖effInit M hMd hMx‖).toNNReal) ∧
          LipschitzWith (2 * max 1 ‖effInit M hMd hMx‖).toNNReal (ρ η t) ∧
          ∀ ξ, R ^ 2 < sqNorm ξ → ρ η t ξ = 0 := by
  obtain ⟨δ₀, hδ₀, hex⟩ := exists_isMSSolutionLib Q hQ M hMd hMx
  refine ⟨δ₀, hδ₀, fun δ hδ ↦ ?_⟩
  obtain ⟨ρ, ρx, hρ, hb⟩ := hex δ hδ
  refine ⟨ρ, ρx, hρ, fun t ht η ↦ ?_⟩
  obtain ⟨g, hg, -⟩ := hρ.continuous_diag η
  have hmem : MemW1InfW11 (ρ η t) := ⟨g t, hg t ht⟩
  obtain ⟨h1, h2⟩ := norm_le_and_lipschitzWith_of_bNorm_le hmem ((hb t ht).1 η)
  exact ⟨h1, h2, fun ξ hξ ↦ ((hρ.eq_zero_of_sq_lt hMR t ht ξ hξ).1 η)⟩

end WaveTurbulence

