/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.EffectiveSystemX
public import WaveTurbulence.TernaryCatalanClosed

/-!
# Proposition 4.1: well-posedness and Taylor expansion of the effective system

Proposition 4.1 of the paper (Section 4), in the library's convention (the torus `(ℝ/2πLℤ)^d`,
frequencies `n/L`, spatial measure `(2π)^{-d}` times Lebesgue measure).

Objects:
* `X_eff` is the library's `X = {(u⁰, u¹, u^×) ∈ B³ : u⁰, u¹ real-valued}`, `B = W^{1,∞} ∩ W^{1,1}`,
  with the maximum norm (`EffSpace` and the real-diagonal condition,
  `WaveTurbulence.EffectiveSystemX`);
* `𝓑` is the library's `effTri` (without the factor `(2π)^{-2d}`); it puts `u^η(ξ₁)` inside `Im`
  and agrees with the paper's `𝓑` of eq. (1.9) on `X_eff`;
* `ρ_n` is `effCoeff` (eq. (4.3)), `c_n` is `ternCatalan` (eq. (4.4):
  `c_n = binom(3n,n)/(2n+1) ≤ 8^n`, `ternCatalan_eq_choose`, `ternCatalan_le`).

`effective_well_posedness_and_taylor_expansion` is assembled from `effCoeffAux_main` (supports and
the Catalan bound), `hasSum_effCoeff` (the tail bound), `effective_series_converges_in_X`, the
existence theorem `exists_isMSSolutionLib_of_le` and the Grönwall uniqueness `eqOn_of_effIntegral`,
with `Λ = max(2M_*, 8KM_*²)`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Set

set_option autoImplicit false

namespace WaveTurbulence

variable {d : ℕ}

/-- `M_*(K M_*² δ)ⁿ c_n ≤ Λ(Λδ)ⁿ c_n` and `2M_* q^{N+1} ≤ Λ(Λδ)^{N+1}` (`q = 8KM_*²δ`) for
`Λ = max(2M_*, 8KM_*²)`. -/
theorem effAux_le_Lambda {Ms K δ : ℝ} (hMs : 0 ≤ Ms) (hK : 0 ≤ K) (hδ : 0 ≤ δ) (n : ℕ) :
    Ms * (K * Ms ^ 2 * δ) ^ n ≤
        max (2 * Ms) (8 * K * Ms ^ 2) * (max (2 * Ms) (8 * K * Ms ^ 2) * δ) ^ n ∧
      2 * Ms * (8 * K * Ms ^ 2 * δ) ^ n ≤
        max (2 * Ms) (8 * K * Ms ^ 2) * (max (2 * Ms) (8 * K * Ms ^ 2) * δ) ^ n := by
  set Λ := max (2 * Ms) (8 * K * Ms ^ 2)
  have h1 : 2 * Ms ≤ Λ := le_max_left _ _
  have h2 : 8 * K * Ms ^ 2 ≤ Λ := le_max_right _ _
  have hKM : 0 ≤ K * Ms ^ 2 * δ := by positivity
  have hKM8 : 0 ≤ 8 * K * Ms ^ 2 * δ := by positivity
  have hKs : 0 ≤ K * Ms ^ 2 := mul_nonneg hK (sq_nonneg Ms)
  refine ⟨?_, ?_⟩
  · have hb : K * Ms ^ 2 * δ ≤ Λ * δ := mul_le_mul_of_nonneg_right (by linarith) hδ
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ hKM hb n) (pow_nonneg hKM n)
      (by linarith)
  · have hb : 8 * K * Ms ^ 2 * δ ≤ Λ * δ := mul_le_mul_of_nonneg_right h2 hδ
    exact mul_le_mul h1 (pow_le_pow_left₀ hKM8 hb n) (pow_nonneg hKM8 n) (by linarith)

/-- **Proposition 4.1 (effective well-posedness and Taylor expansion)**, in the library's
convention. Let `Q^η` be Lipschitz, and let `M = (M^{0,0}, M^{1,1}, M^{0,1}) ∈ X_eff`
(`M^{η,η'} ∈ W^{1,∞} ∩ W^{1,1}`, `M^{η,η}` real-valued) be supported in `B_R(0)` (read as `M = 0`
outside the closed ball). There exists `Λ < ∞` such that, for sufficiently small `δ > 0`
(`0 < δ ≤ δ₀`):
* every `ρ_n` lies in `C([0,δ], X_eff)` (continuous on `[0,δ]` into `B³`, real diagonal parts);
* for every `n ≥ 0`, `⋆ ∈ {0,1,×}` and `t ∈ [0,δ]`, `supp ρ_n^⋆(t) ⊆ B_R(0)` and
  `‖ρ_n(t)‖_{X_eff} ≤ Λ(Λδ)ⁿ c_n` (eq. (4.5); the sup over
  `t ∈ [0,δ]` is the norm of `C([0,δ], X_eff)`);
* `ρ = ∑_{n ≥ 0} ρ_n` converges absolutely in `C([0,δ], X_eff)`: `∑ₙ sup_{[0,δ]} ‖ρ_n‖ < ∞`, and
  the partial sums converge uniformly on `[0,δ]`;
* `ρ` lies in `C([0,δ], X_eff)` and solves eq. (4.2)
  `ρ(t) = M + ∫_0^t 𝓑(ρ(s), ρ(s), ρ(s)) ds` (Bochner integral in `B³`) on `[0,δ]`;
* it is the unique solution: every continuous solution `ρ' : [0,δ] → B³` of the fixed point
  equation equals `ρ` (uniqueness in `C([0,δ], B³)`, which contains `C([0,δ], X_eff)`);
* for every `N ≥ 0`, `‖ρ - ρ_{≤N}‖_{C([0,δ], X_eff)} ≤ Λ(Λδ)^{N+1}` (eq. (4.6)).

The constants depend only on `Q` and `M` (here `Λ = max(2M_*, 8KM_*²)`, `δ₀ = 1/(16KM_*²)`). -/
theorem effective_well_posedness_and_taylor_expansion (Q : Fin 2 → Multiplier d)
    (hQ : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) (hMd : ∀ η, MemW1InfW11 (M η η))
    (hMx : MemW1InfW11 (M 0 1)) (hMr : ∀ η ξ, (M η η ξ).im = 0) {R : ℝ}
    (hMR : ∀ ξ, R ^ 2 < sqNorm ξ → (∀ η, M η η ξ = 0) ∧ M 0 1 ξ = 0) :
    ∃ Λ : ℝ, ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀,
      (∀ n, ContinuousOn (effCoeff Q hQ (effInit M hMd hMx) n) (Icc 0 δ) ∧
        ∀ t ∈ Icc 0 δ, ∀ η ξ, ((effCoeff Q hQ (effInit M hMd hMx) n t).1 η ξ).im = 0) ∧
      (∀ n, ∀ t ∈ Icc 0 δ,
        (∀ ξ, R ^ 2 < sqNorm ξ →
          (∀ η, (effCoeff Q hQ (effInit M hMd hMx) n t).1 η ξ = 0) ∧
            (effCoeff Q hQ (effInit M hMd hMx) n t).2 ξ = 0) ∧
        ‖effCoeff Q hQ (effInit M hMd hMx) n t‖ ≤ Λ * (Λ * δ) ^ n * ternCatalan n) ∧
      Summable (fun n ↦ ⨆ t : Icc 0 δ, ‖effCoeff Q hQ (effInit M hMd hMx) n t‖) ∧
      TendstoUniformlyOn
        (fun N t ↦ ∑ n ∈ Finset.range N, effCoeff Q hQ (effInit M hMd hMx) n t)
        (fun t ↦ ∑' n, effCoeff Q hQ (effInit M hMd hMx) n t) atTop (Icc 0 δ) ∧
      (ContinuousOn (fun t ↦ ∑' n, effCoeff Q hQ (effInit M hMd hMx) n t) (Icc 0 δ) ∧
        (∀ t ∈ Icc 0 δ, ∀ η ξ, ((∑' n, effCoeff Q hQ (effInit M hMd hMx) n t).1 η ξ).im = 0) ∧
        ∀ t ∈ Icc 0 δ, ∑' n, effCoeff Q hQ (effInit M hMd hMx) n t =
          effInit M hMd hMx + ∫ s in (0 : ℝ)..t,
            effTri Q hQ (∑' n, effCoeff Q hQ (effInit M hMd hMx) n s)
              (∑' n, effCoeff Q hQ (effInit M hMd hMx) n s)
              (∑' n, effCoeff Q hQ (effInit M hMd hMx) n s)) ∧
      (∀ ρ' : ℝ → EffSpace d, ContinuousOn ρ' (Icc 0 δ) →
        (∀ t ∈ Icc 0 δ, ρ' t = effInit M hMd hMx + ∫ s in (0 : ℝ)..t,
          effTri Q hQ (ρ' s) (ρ' s) (ρ' s)) →
        ∀ t ∈ Icc 0 δ, ρ' t = ∑' n, effCoeff Q hQ (effInit M hMd hMx) n t) ∧
      ∀ N : ℕ, ∀ t ∈ Icc 0 δ,
        ‖(∑' n, effCoeff Q hQ (effInit M hMd hMx) n t) -
            ∑ n ∈ Finset.range (N + 1), effCoeff Q hQ (effInit M hMd hMx) n t‖ ≤
          Λ * (Λ * δ) ^ (N + 1) := by
  obtain ⟨K, hK1, hK⟩ := exists_norm_effTri_le Q hQ
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  set M₀ := effInit M hMd hMx with hM₀
  set Ms := max 1 ‖M₀‖ with hMs
  have hMs1 : 1 ≤ Ms := le_max_left _ _
  have hMs0 : 0 ≤ Ms := zero_le_one.trans hMs1
  set Λ := max (2 * Ms) (8 * K * Ms ^ 2) with hΛ
  have h16 : 0 < 16 * K * Ms ^ 2 := by positivity
  refine ⟨Λ, 1 / (16 * K * Ms ^ 2), by positivity, fun δ hδ ↦ ?_⟩
  have hδK : 16 * K * Ms ^ 2 * δ ≤ 1 := by
    calc 16 * K * Ms ^ 2 * δ ≤ 16 * K * Ms ^ 2 * (1 / (16 * K * Ms ^ 2)) :=
          mul_le_mul_of_nonneg_left hδ.2 h16.le
      _ = 1 := by field_simp
  obtain ⟨ρ, ρx, hρ, -⟩ := exists_isMSSolutionLib_of_le Q hQ M hMd hMx hK0 hK hδ.1 hδK
  obtain ⟨hcX, -, hsum, hunif, hident, -⟩ :=
    effective_series_converges_in_X Q hQ M hMd hMx hMr hK0 hK hδ.1 hδK hρ
  -- the supports and the Catalan bound
  have hmain := fun n ↦ effCoeffAux_main Q hQ M₀ (Ms := Ms) (Z := {ξ | R ^ 2 < sqNorm ξ})
    (le_max_right _ _) hK0 hK hδ.1.le (fun ξ hξ ↦ hMR ξ hξ) n
  -- the sum `S` is the Bochner path of the solution
  set S : ℝ → EffSpace d := fun t ↦ ∑' n, effCoeff Q hQ M₀ n t with hS
  obtain ⟨β, hβc, hβρ, hβi⟩ := hρ.exists_effPath hQ
  have hSβ : ∀ t ∈ Icc 0 δ, S t = β t := by
    intro t ht
    obtain ⟨h1, h2, -⟩ := hident t ht
    refine Prod.ext (funext fun η ↦ BSpace.ext fun ξ ↦ ?_) (BSpace.ext fun ξ ↦ ?_)
    · rw [congrFun (h1 η) ξ, congrFun ((hβρ t ht).1 η) ξ]
    · rw [congrFun h2 ξ, congrFun (hβρ t ht).2 ξ]
  have h0mem : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ.1.le⟩
  have hβ0 : β 0 = M₀ := by
    refine Prod.ext (funext fun η ↦ BSpace.ext fun ξ ↦ ?_) (BSpace.ext fun ξ ↦ ?_)
    · rw [congrFun ((hβρ 0 h0mem).1 η) ξ, hρ.initial_diag η]
      rfl
    · rw [congrFun (hβρ 0 h0mem).2 ξ, hρ.initial_cross]
      rfl
  have hSc : ContinuousOn S (Icc 0 δ) := hβc.congr fun t ht ↦ hSβ t ht
  have hSi : ∀ t ∈ Icc 0 δ, S t = M₀ + ∫ s in (0 : ℝ)..t, effTri Q hQ (S s) (S s) (S s) := by
    intro t ht
    rw [hSβ t ht, hβi t ht, hβ0]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    have hs' : s ∈ Icc 0 δ := ⟨hs.1, hs.2.trans ht.2⟩
    simp only [hSβ s hs']
  have hS0 : S 0 = M₀ := (hSβ 0 h0mem).trans hβ0
  refine ⟨hcX, fun n t ht ↦ ⟨fun ξ hξ ↦ ((hmain n).2 t ht).1 ξ hξ, ?_⟩, hsum, hunif,
    ⟨hSc, fun t ht η ξ ↦ ?_, hSi⟩, fun ρ' hρ'c hρ'i t ht ↦ ?_, fun N t ht ↦ ?_⟩
  · -- the Taylor coefficient bound
    refine ((hmain n).2 t ht).2.trans ?_
    have hc0 : (0 : ℝ) ≤ ternCatalan n := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_right (effAux_le_Lambda hMs0 hK0 hδ.1.le n).1 hc0
  · -- the sum has real diagonal parts
    have h := congrFun ((hident t ht).1 η) ξ
    rw [h]
    exact (hident t ht).2.2 η ξ
  · -- uniqueness by Grönwall
    have h0' : ρ' 0 = M₀ := by
      rw [hρ'i 0 h0mem, intervalIntegral.integral_same, add_zero]
    have hρ'i' : ∀ t ∈ Icc 0 δ, ρ' t = ρ' 0 + ∫ s in (0 : ℝ)..t,
        effTri Q hQ (ρ' s) (ρ' s) (ρ' s) := fun t ht ↦ by rw [h0']; exact hρ'i t ht
    have hSi' : ∀ t ∈ Icc 0 δ, S t = S 0 + ∫ s in (0 : ℝ)..t,
        effTri Q hQ (S s) (S s) (S s) := fun t ht ↦ by rw [hS0]; exact hSi t ht
    exact eqOn_of_effIntegral Q hQ hK0 hK hρ'c hSc (h0'.trans hS0.symm) hρ'i' hSi' ht
  · -- the tail bound
    obtain ⟨-, -, -, htail⟩ := hasSum_effCoeff Q hQ M hMd hMx hK0 hK hδ.1 hδK hρ t ht
    exact ((htail N).1.trans (htail N).2).trans (effAux_le_Lambda hMs0 hK0 hδ.1.le (N + 1)).2

end WaveTurbulence
