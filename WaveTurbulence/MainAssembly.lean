/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.FlowerNormEstimates
public import WaveTurbulence.EffectiveWellposed
public import WaveTurbulence.LBAnalysis
public import WaveTurbulence.LBMeasurable

/-!
# The solution of the effective system in the proof of the main theorem

`section5_interface`: the properties of the solution of the effective system (MS) that the proof of
Theorem 1.1 in the library's convention (`mainTheoremLib`) uses, with
`M_* = max{1, ‖M⁰⁰‖_B, ‖M¹¹‖_B, ‖M⁰¹‖_B}`. For `δ ≤ δ₀`, (MS) has a unique solution in
`C([0,δ], B)³`, and on `[0,δ]` its components are bounded by `2M_*`, `2M_*`-Lipschitz and vanish
outside `B_R`. It combines `effectiveSystemWellposed` (existence, the `2M_*` bound in `B`,
uniqueness), `norm_le_and_lipschitzWith_of_bNorm_le` and `IsMSSolutionLib.eq_zero_of_sq_lt`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal ComplexConjugate
open MeasureTheory Filter Topology Set

set_option autoImplicit false

namespace WaveTurbulence

open LabelledTree Torus

/-! ## The solution of the effective system -/

/-- **The solution of the effective system**, with `M_* = max{1, ‖M⁰⁰‖_B, ‖M¹¹‖_B, ‖M⁰¹‖_B}`: `M`
is bounded by `M_*`, and for `δ ≤ δ₀` the unique solution of (MS) in `C([0,δ], B)³` is bounded by
`2M_*`, `2M_*`-Lipschitz and supported in `B_R` on `[0,δ]`. From `effectiveSystemWellposed`
(existence, the `2M_*` bound in `B`, uniqueness), `bAux_norm_le_bNorm`,
`norm_le_and_lipschitzWith_of_bNorm_le` and `IsMSSolutionLib.eq_zero_of_sq_lt`. -/
theorem section5_interface {d : ℕ} (Q : Fin 2 → Multiplier d)
    (hQlip : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) (hMB : ∀ η η', MemW1InfW11 (M η η')) {R : ℝ}
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) :
    ∃ Ms : ℝ, 1 ≤ Ms ∧ (∀ η ξ, ‖M η η ξ‖ ≤ Ms) ∧ (∀ ξ, ‖M 0 1 ξ‖ ≤ Ms) ∧
    ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀,
      ∃ (ρ : Fin 2 → ℝ → (Fin d → ℝ) → ℂ) (ρx : ℝ → (Fin d → ℝ) → ℂ),
        IsMSSolutionLib Q M δ ρ ρx ∧
        (∀ ρ' ρx', IsMSSolutionLib Q M δ ρ' ρx' →
          ∀ t ∈ Icc 0 δ, (∀ η, ρ' η t = ρ η t) ∧ ρx' t = ρx t) ∧
        ∀ t ∈ Icc 0 δ,
          (∀ η, (∀ ξ, ‖ρ η t ξ‖ ≤ 2 * Ms) ∧ LipschitzWith (2 * Ms).toNNReal (ρ η t) ∧
            ∀ ξ, R ^ 2 < sqNorm ξ → ρ η t ξ = 0) ∧
          (∀ ξ, ‖ρx t ξ‖ ≤ 2 * Ms) ∧ LipschitzWith (2 * Ms).toNNReal (ρx t) ∧
            ∀ ξ, R ^ 2 < sqNorm ξ → ρx t ξ = 0 := by
  obtain ⟨Ms, hMs⟩ : ∃ Ms : ℝ, Ms = max 1
      (max (max (bNorm (M 0 0)).toReal (bNorm (M 1 1)).toReal) (bNorm (M 0 1)).toReal) :=
    ⟨_, rfl⟩
  have hMs1 : 1 ≤ Ms := hMs ▸ le_max_left _ _
  have h00 : (bNorm (M 0 0)).toReal ≤ Ms :=
    hMs ▸ (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have h11 : (bNorm (M 1 1)).toReal ≤ Ms :=
    hMs ▸ (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have h01 : (bNorm (M 0 1)).toReal ≤ Ms := hMs ▸ (le_max_right _ _).trans (le_max_right _ _)
  have hMd : ∀ η ξ, ‖M η η ξ‖ ≤ Ms := by
    intro η ξ
    fin_cases η
    · exact (bAux_norm_le_bNorm (hMB 0 0) ξ).trans h00
    · exact (bAux_norm_le_bNorm (hMB 1 1) ξ).trans h11
  have hMx : ∀ ξ, ‖M 0 1 ξ‖ ≤ Ms := fun ξ ↦ (bAux_norm_le_bNorm (hMB 0 1) ξ).trans h01
  have hMR : ∀ ξ, R ^ 2 < sqNorm ξ → (∀ η, M η η ξ = 0) ∧ M 0 1 ξ = 0 :=
    fun ξ hξ ↦ ⟨fun η ↦ hM η η ξ hξ, hM 0 1 ξ hξ⟩
  obtain ⟨δ₀, hδ₀, H⟩ := effectiveSystemWellposed Q hQlip M (fun η ↦ hMB η η) (hMB 0 1)
  refine ⟨Ms, hMs1, hMd, hMx, δ₀, hδ₀, fun δ hδ ↦ ?_⟩
  obtain ⟨ρ, ρx, hρ, hb, huniq⟩ := H δ hδ
  rw [← hMs] at hb
  have h2Ms : ((2 * Ms).toNNReal : ℝ) = 2 * Ms := Real.coe_toNNReal _ (by positivity)
  refine ⟨ρ, ρx, hρ, huniq, fun t ht ↦ ⟨fun η ↦ ?_, ?_⟩⟩
  · obtain ⟨g, hg, -⟩ := hρ.continuous_diag η
    obtain ⟨h1, h2⟩ := norm_le_and_lipschitzWith_of_bNorm_le ⟨g t, hg t ht⟩ ((hb t ht).1 η)
    exact ⟨fun ξ ↦ h2Ms ▸ h1 ξ, h2, fun ξ hξ ↦ (hρ.eq_zero_of_sq_lt hMR t ht ξ hξ).1 η⟩
  · obtain ⟨g, hg, -⟩ := hρ.continuous_cross
    obtain ⟨h1, h2⟩ := norm_le_and_lipschitzWith_of_bNorm_le ⟨g t, hg t ht⟩ (hb t ht).2
    exact ⟨fun ξ ↦ h2Ms ▸ h1 ξ, h2, fun ξ hξ ↦ (hρ.eq_zero_of_sq_lt hMR t ht ξ hξ).2⟩

end WaveTurbulence
