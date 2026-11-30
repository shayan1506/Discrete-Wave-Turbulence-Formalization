/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.EffectiveSystem

/-!
# Well-posedness of the effective system in `C([0,δ], B)³`

`effectiveSystemWellposed`: existence for small `δ` (`exists_isMSSolutionLib`, with the `B³` norm of
`effInit` rewritten as the max of the three `bNorm`s) together with uniqueness
(`IsMSSolutionLib.unique`). This is the existence and uniqueness statement of Proposition 4.1 and
part (ii) of Theorem 1.1, in the library's setting.
-/

@[expose] public section

open MeasureTheory Set

namespace WaveTurbulence

/-- **Well-posedness of the effective system (MS)** in `C([0,δ], B)³`. With
`M_* = max{1, ‖M⁰⁰‖_B, ‖M¹¹‖_B, ‖M⁰¹‖_B}` (sum norm `‖u‖_B = ‖u‖_∞ + ‖u‖₁ + Σⱼ(‖∂ⱼu‖_∞ +
‖∂ⱼu‖₁)`), there is `δ₀ > 0` (depending only on `Q`, `M`) such that for every `δ ∈ (0, δ₀]`,
(MS) has a solution in `C([0,δ], B)³` bounded by `2M_*` in `B`, and it is the only solution in
`C([0,δ], B)³`. -/
theorem effectiveSystemWellposed {d : ℕ} (Q : Fin 2 → Multiplier d)
    (hQ : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) (hMd : ∀ η, MemW1InfW11 (M η η))
    (hMx : MemW1InfW11 (M 0 1)) :
    ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀,
      ∃ (ρ : Fin 2 → ℝ → (Fin d → ℝ) → ℂ) (ρx : ℝ → (Fin d → ℝ) → ℂ),
        IsMSSolutionLib Q M δ ρ ρx ∧
        (∀ t ∈ Icc 0 δ,
          (∀ η, bNorm (ρ η t) ≤ ENNReal.ofReal (2 * max 1
            (max (max (bNorm (M 0 0)).toReal (bNorm (M 1 1)).toReal) (bNorm (M 0 1)).toReal))) ∧
          bNorm (ρx t) ≤ ENNReal.ofReal (2 * max 1
            (max (max (bNorm (M 0 0)).toReal (bNorm (M 1 1)).toReal) (bNorm (M 0 1)).toReal))) ∧
        ∀ (ρ' : Fin 2 → ℝ → (Fin d → ℝ) → ℂ) (ρx' : ℝ → (Fin d → ℝ) → ℂ),
          IsMSSolutionLib Q M δ ρ' ρx' → ∀ t ∈ Icc 0 δ, (∀ η, ρ' η t = ρ η t) ∧ ρx' t = ρx t := by
  have hn : ‖effInit M hMd hMx‖ =
      max (max (bNorm (M 0 0)).toReal (bNorm (M 1 1)).toReal) (bNorm (M 0 1)).toReal := by
    have hk : ∀ (u : (Fin d → ℝ) → ℂ) (hu : MemW1InfW11 u), ‖BSpace.mk u hu‖ = (bNorm u).toReal :=
      fun u hu ↦ rfl
    have hpi : ‖(effInit M hMd hMx).1‖ = max (bNorm (M 0 0)).toReal (bNorm (M 1 1)).toReal := by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun η ↦ ?_) ?_
      · fin_cases η
        · exact (hk _ _).le.trans (le_max_left _ _)
        · exact (hk _ _).le.trans (le_max_right _ _)
      · exact max_le ((hk _ _).symm.le.trans (norm_le_pi_norm (effInit M hMd hMx).1 0))
          ((hk _ _).symm.le.trans (norm_le_pi_norm (effInit M hMd hMx).1 1))
    rw [Prod.norm_def, hpi]
    rfl
  obtain ⟨δ₀, hδ₀, H⟩ := exists_isMSSolutionLib Q hQ M hMd hMx
  refine ⟨δ₀, hδ₀, fun δ hδ ↦ ?_⟩
  obtain ⟨ρ, ρx, hρ, hb⟩ := H δ hδ
  rw [hn] at hb
  exact ⟨ρ, ρx, hρ, hb, fun ρ' ρx' h' t ht ↦ IsMSSolutionLib.unique hQ hρ h' t ht⟩

end WaveTurbulence
