/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# The space `B = W^{1,∞} ∩ W^{1,1}(ℝ^d; ℂ)`

The space in which the paper takes the covariances `M^{η,η'}` and the solutions of (MS)
(`𝒳_eff = (W^{1,∞} ∩ W^{1,1})(ℝ^d; ℝ² × ℂ)` in Section 1.2.2). Here: the weak-derivative
definition with the continuous representative (`MemW1InfW11`), the sum norm, and continuous paths
`C([0,δ], B)`. Weak derivatives are unique almost everywhere (`IsWeakPartialDeriv.ae_eq`); the
characterization by bounded Lipschitz functions (`memW1InfW11_iff`) is proved in
`SobolevW11Char`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal ComplexConjugate
open MeasureTheory Filter Topology Set

set_option autoImplicit false

namespace WaveTurbulence

section SpaceB

variable {d : ℕ}

/-- `g` is the weak partial derivative `∂_j u` of `u : ℝ^d → ℂ`: for every real test function
`φ ∈ C_c^∞(ℝ^d)`, `∫ (∂_j φ) u dx = -∫ φ g dx` (Lebesgue measure). -/
def IsWeakPartialDeriv (u g : (Fin d → ℝ) → ℂ) (j : Fin d) : Prop :=
  ∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
    ∫ x, fderiv ℝ φ x (Pi.single j 1) • u x = -∫ x, φ x • g x

/-- `u` is the continuous representative of an element of `W^{1,∞}(ℝ^d;ℂ) ∩ W^{1,1}(ℝ^d;ℂ)`,
and `g = (∂_1 u, …, ∂_d u)` is its weak gradient: `u, ∂_j u ∈ L^∞ ∩ L^1`. -/
structure IsW1InfW11Grad (u : (Fin d → ℝ) → ℂ) (g : Fin d → (Fin d → ℝ) → ℂ) : Prop where
  continuous : Continuous u
  memLp_top : MemLp u ⊤ volume
  memLp_one : MemLp u 1 volume
  grad_memLp_top : ∀ j, MemLp (g j) ⊤ volume
  grad_memLp_one : ∀ j, MemLp (g j) 1 volume
  isWeakPartialDeriv : ∀ j, IsWeakPartialDeriv u (g j) j

/-- `u ∈ (W^{1,∞} ∩ W^{1,1})(ℝ^d; ℂ)` (as its continuous representative). -/
def MemW1InfW11 (u : (Fin d → ℝ) → ℂ) : Prop :=
  ∃ g, IsW1InfW11Grad u g

/-- The sum norm `‖u‖_{W^{1,∞}} + ‖u‖_{W^{1,1}}`, with `‖u‖_{W^{1,p}} = ‖u‖_p + ∑_j ‖∂_j u‖_p`,
computed from a weak gradient `g` (independent of the choice: `w1InfW11Norm_congr`). -/
def w1InfW11Norm (u : (Fin d → ℝ) → ℂ) (g : Fin d → (Fin d → ℝ) → ℂ) : ℝ≥0∞ :=
  eLpNorm u ⊤ volume + eLpNorm u 1 volume +
    ∑ j, (eLpNorm (g j) ⊤ volume + eLpNorm (g j) 1 volume)

/-- `t ↦ ρ(t)` belongs to `C([0,δ], W^{1,∞} ∩ W^{1,1}(ℝ^d;ℂ))`: each `ρ(t)`, `t ∈ [0,δ]`, lies in
`B` with weak gradient `g(t)`, and `t ↦ ρ(t)` is continuous on `[0,δ]` for the sum norm.
(Values outside `[0,δ]` are not constrained.) -/
def IsContinuousW1InfW11Path (δ : ℝ) (ρ : ℝ → (Fin d → ℝ) → ℂ) : Prop :=
  ∃ g : ℝ → Fin d → (Fin d → ℝ) → ℂ,
    (∀ t ∈ Icc 0 δ, IsW1InfW11Grad (ρ t) (g t)) ∧
    ∀ t₀ ∈ Icc 0 δ,
      Tendsto (fun t ↦ w1InfW11Norm (ρ t - ρ t₀) (g t - g t₀)) (𝓝[Icc 0 δ] t₀) (𝓝 0)

/-- Weak partial derivatives are unique almost everywhere. -/
theorem IsWeakPartialDeriv.ae_eq {u g g' : (Fin d → ℝ) → ℂ} {j : Fin d}
    (hg : LocallyIntegrable g volume) (hg' : LocallyIntegrable g' volume)
    (h : IsWeakPartialDeriv u g j) (h' : IsWeakPartialDeriv u g' j) : g =ᵐ[volume] g' :=
  ae_eq_of_integral_contDiff_smul_eq hg hg' fun φ hφ hφc ↦
    neg_injective ((h φ hφ hφc).symm.trans (h' φ hφ hφc))

/-- Choice independence: the sum norm does not depend on the weak gradient used. -/
theorem w1InfW11Norm_congr {u : (Fin d → ℝ) → ℂ} {g g' : Fin d → (Fin d → ℝ) → ℂ}
    (hg : IsW1InfW11Grad u g) (hg' : IsW1InfW11Grad u g') :
    w1InfW11Norm u g = w1InfW11Norm u g' := by
  have hae : ∀ j, g j =ᵐ[volume] g' j := fun j ↦
    IsWeakPartialDeriv.ae_eq (memLp_one_iff_integrable.1 (hg.grad_memLp_one j)).locallyIntegrable
      (memLp_one_iff_integrable.1 (hg'.grad_memLp_one j)).locallyIntegrable
      (hg.isWeakPartialDeriv j) (hg'.isWeakPartialDeriv j)
  unfold w1InfW11Norm
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eLpNorm_congr_ae (hae j), eLpNorm_congr_ae (hae j)]

end SpaceB

end WaveTurbulence
