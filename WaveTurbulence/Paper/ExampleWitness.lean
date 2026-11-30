/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.Paper.Example
public import WaveTurbulence.Paper.MainTheorem
public import WaveTurbulence.GaussianWitness
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Example 1.2 satisfies the hypotheses of Theorem 1.1

* `example_mainTheorem_hypotheses`: the Example's `Q` and `M` satisfy every hypothesis of
  `mainTheorem` (integrable, Lipschitz, `M^{η,η'} ∈ W^{1,∞} ∩ W^{1,1}`, real diagonal, support in
  the closed ball of radius `R`); `M(ξ)` is Hermitian positive semidefinite at every `ξ ∈ ℝ^d`; and
  Gaussian initial data with covariance `M` in the paper's convention exist for every `L > 0`.
  The model is rank one: `μ_k^0 = √(m(k)) Z_k`, `μ_k^1 = e^{iσπ/4} μ_k^0`, with independent
  standard proper complex Gaussians `Z_k` (on the probability space of
  `WaveTurbulence.GaussianWitness`, namespace `BumpWitness`).
* `example_mainTheorem_convergence`: `mainTheorem` applies to the Example; the `δ` of its part (ii)
  satisfies `24σδ < 1`, and the limit in its part (iii) is the solution `M/√(1 - 24σt)` of (MS) on
  `[0,δ]`, which is not stationary.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate Real ComplexOrder
open MeasureTheory ProbabilityTheory Filter Topology Set

set_option autoImplicit false

namespace WaveTurbulence

open Torus BumpWitness

variable {d : ℕ}

/-! ### Signed conjugation -/

theorem signConj_mul_aux (ι : ℤˣ) (z w : ℂ) : signConj ι (z * w) = signConj ι z * signConj ι w := by
  by_cases h : ι = 1 <;> simp [signConj, h]

theorem signConj_ofReal_aux (ι : ℤˣ) (r : ℝ) : signConj ι (r : ℂ) = r := by
  by_cases h : ι = 1 <;> simp [signConj, h]

theorem signConj_neg_aux (ι : ℤˣ) (z : ℂ) : signConj (-ι) z = signConj ι (conj z) := by
  have h1 : ((-1 : ℤˣ) = 1) ↔ False := by decide
  rcases Int.units_eq_one_or ι with rfl | rfl <;> simp [signConj, h1]

theorem integral_signConj_witAux_Z (ι : ℤˣ) :
    ∫ x, signConj ι (witAux_Z 0 x) ∂(stdGaussian witAux_E) = 0 := by
  have h := witAux_integral_signConj ι 1 0
  simpa only [Complex.ofReal_one, one_mul] using h

/-! ### A rank-one Gaussian model -/

/-- The rank-one modes `μ_k^η(ω) = e_η √(g(k)) Z(ω_k)` on the probability space
`(witAux_Ω d, witAux_P d)` of `WaveTurbulence.GaussianWitness`, with `Z = witAux_Z 0` a standard
proper complex Gaussian (`E Z = E Z² = 0`, `E |Z|² = 1`), independent over the lattice points. -/
def rankOneMode (g : (Fin d → ℝ) → ℝ) (e : Fin 2 → ℂ) (L : ℝ) (k : Fin d → ℤ) (η : Fin 2)
    (ω : witAux_Ω d) : ℂ :=
  e η * ((√(g (freq L k)) : ℝ) : ℂ) * witAux_Z 0 (ω k)

/-- **The rank-one model is Gaussian initial data** with covariance
`M^{η,η'}(ξ) = e_η \overline{e_{η'}} g(ξ)`, for every `g ≥ 0`. -/
theorem isGaussianInitialData_rankOneMode {g : (Fin d → ℝ) → ℝ} (hg : ∀ ξ, 0 ≤ g ξ)
    (e : Fin 2 → ℂ) (L : ℝ) :
    IsGaussianInitialData (witAux_P d) L (rankOneMode g e L)
      (fun η η' ξ ↦ e η * conj (e η') * (g ξ : ℂ)) := by
  refine ⟨fun k ↦ ?_, ?_, fun k η ↦ ?_, fun k k' η η' ι ι' ↦ ?_⟩
  · -- Gaussian law: a continuous linear image of the coordinate `ω ↦ ω k`
    have hX : HasGaussianLaw (fun ω : witAux_Ω d ↦ ω k) (witAux_P d) :=
      HasLaw.hasGaussianLaw ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩
    convert hX.map_fun (ContinuousLinearMap.pi fun η ↦
      (e η * ((√(g (freq L k)) : ℝ) : ℂ)) • witAux_Z 0) using 1
    funext ω η
    simp [rankOneMode]
  · -- independence of the coordinates of a product measure
    exact iIndepFun_infinitePi (P := fun _ ↦ stdGaussian witAux_E)
      (X := fun k x η ↦ e η * ((√(g (freq L k)) : ℝ) : ℂ) * witAux_Z 0 x)
      fun k ↦ (continuous_pi fun η ↦ continuous_const.mul (witAux_Z 0).continuous).measurable
  · -- centred
    unfold rankOneMode
    rw [witAux_integral_eval k (fun x ↦ e η * ((√(g (freq L k)) : ℝ) : ℂ) * witAux_Z 0 x)
      (continuous_const.mul (witAux_Z 0).continuous), integral_const_mul, witAux_integral_Z,
      mul_zero]
  · -- signed covariance
    simp only [signedMode_eq_signConj]
    set a := (ι : ℤ) • k with ha
    set b := (ι' : ℤ) • k' with hb
    have hfac : ∀ ω : witAux_Ω d,
        signConj ι (rankOneMode g e L a η ω) * signConj ι' (rankOneMode g e L b η' ω) =
          (signConj ι (e η) * signConj ι' (e η') *
            ((√(g (freq L a)) * √(g (freq L b)) : ℝ) : ℂ)) *
          (signConj ι (witAux_Z 0 (ω a)) * signConj ι' (witAux_Z 0 (ω b))) := by
      intro ω
      simp only [rankOneMode, signConj_mul_aux, signConj_ofReal_aux]
      push_cast
      ring
    simp only [hfac]
    rw [integral_const_mul]
    have hc : ∀ ι₀ : ℤˣ, Continuous fun x ↦ signConj ι₀ (witAux_Z 0 x) := fun ι₀ ↦
      (witAux_continuous_signConj ι₀).comp (witAux_Z 0).continuous
    by_cases hab : a = b
    · rw [← hab, witAux_integral_eval a
        (fun x ↦ signConj ι (witAux_Z 0 x) * signConj ι' (witAux_Z 0 x)) ((hc ι).mul (hc ι')),
        witAux_cov]
      have hkey : (ι' = -ι ∧ k + k' = 0) ↔ ι' = -ι := by
        refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
        subst h
        rcases Int.units_eq_one_or ι with rfl | rfl
        · simp only [ha, hb, Units.val_one, one_smul, Units.val_neg, neg_smul] at hab
          rw [hab]
          simp
        · simp only [ha, hb, Units.val_neg, Units.val_one, neg_smul, one_smul, neg_neg] at hab
          rw [← hab]
          simp
      by_cases h1 : ι' = -ι
      · rw [ite_eq_left ⟨h1, rfl⟩, ite_eq_left (hkey.2 h1), mul_one, h1, signConj_neg_aux,
          signConj_mul_aux, signConj_mul_aux, signConj_ofReal_aux, Real.mul_self_sqrt (hg _)]
      · rw [ite_eq_right fun h ↦ h1 h.1, ite_eq_right fun h ↦ h1 (hkey.1 h), mul_zero]
    · rw [witAux_integral_eval_mul hab _ _ (hc ι) (hc ι'), integral_signConj_witAux_Z, zero_mul,
        mul_zero]
      refine (ite_eq_right ?_).symm
      rintro ⟨rfl, hk⟩
      apply hab
      have hk' : k' = -k := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hk
      rw [ha, hb, hk', Units.val_neg, neg_smul, smul_neg, neg_neg]

/-! ### The Example's covariance -/

section Covariance

variable {R : ℝ} {m : (Fin d → ℝ) → ℝ} {χ : (Fin d → ℝ) → ℂ}

/-- The Example's covariance is the rank-one covariance with `g = m`, `e = (1, e^{iσπ/4})`. -/
theorem exampleCov_eq_rankOne (σ : ℝ) :
    (fun η η' ξ ↦ ![1, conj (examplePhase σ)] η * conj (![1, conj (examplePhase σ)] η') *
      (m ξ : ℂ)) = exampleCov m σ := by
  have h := conj_examplePhase_mul σ
  funext η η' ξ
  fin_cases η <;> fin_cases η' <;> simp [exampleCov, h, mul_comm]

/-- **`M(ξ)` is Hermitian positive semidefinite at every `ξ ∈ ℝ^d`**: `M(ξ) = v v^*` with
`v = √(m(ξ)) (1, e^{iσπ/4})` (so `M ∈ X_eff` and the standing assumptions of Section 1.2.1
hold). -/
theorem IsExampleData.posSemidef_exampleCov (hdata : IsExampleData R m χ) (σ : ℝ)
    (ξ : Fin d → ℝ) : (Matrix.of fun η η' ↦ exampleCov m σ η η' ξ).PosSemidef := by
  set v : Fin 2 → ℂ := ![((√(m ξ) : ℝ) : ℂ), ((√(m ξ) : ℝ) : ℂ) * conj (examplePhase σ)]
  have hsq : ((√(m ξ) : ℝ) : ℂ) * ((√(m ξ) : ℝ) : ℂ) = (m ξ : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hdata.nonneg_m ξ)]
  have h := conj_examplePhase_mul σ
  have hM : (Matrix.of fun η η' ↦ exampleCov m σ η η' ξ) = Matrix.vecMulVec v (star v) := by
    ext η η'
    fin_cases η <;> fin_cases η' <;> simp [exampleCov, Matrix.vecMulVec_apply, v, ← hsq]
    · ring
    · ring
    · linear_combination (-(((√(m ξ) : ℝ) : ℂ) * ((√(m ξ) : ℝ) : ℂ))) * h
  rw [hM]
  exact Matrix.posSemidef_vecMulVec_self_star v

theorem IsExampleData.memW1InfW11_exampleCov (hdata : IsExampleData R m χ) (σ : ℝ)
    (η η' : Fin 2) : MemW1InfW11 (exampleCov m σ η η') :=
  hdata.memW1InfW11_mul _

theorem exampleCov_diag_im (σ : ℝ) (η : Fin 2) (ξ : Fin d → ℝ) :
    (exampleCov m σ η η ξ).im = 0 := by
  fin_cases η <;> simp [exampleCov]

theorem IsExampleData.exampleCov_eq_zero (hdata : IsExampleData R m χ) (σ : ℝ) (η η' : Fin 2)
    {ξ : Fin d → ℝ} (hξ : R ^ 2 < sqNorm ξ) : exampleCov m σ η η' ξ = 0 := by
  simp [exampleCov, hdata.eq_zero_of_le hξ.le]

/-- Gaussian initial data with covariance `M`, in the paper's convention, for every `L > 0`:
`μ_k^0 = √(m(k)) Z_k`, `μ_k^1 = e^{iσπ/4} μ_k^0`; the initial data are the trigonometric
polynomials (finitely many `m(k) ≠ 0`) with `\hat{f_{ini}^η}(k) = μ_k^η`. -/
theorem IsExampleData.exists_gaussianInitialData (hdata : IsExampleData R m χ) (σ : ℝ) (L : ℝ)
    [Fact (0 < L)] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (fIni : Ω → Fin 2 → WienerAlgebra d (L / (2 * π))),
      IsProbabilityMeasure P ∧
        IsGaussianInitialData P (L / (2 * π)) (fun k η ω ↦ fourierHatL L (fIni ω η) k)
          (exampleCov m σ) := by
  set e : Fin 2 → ℂ := ![1, conj (examplePhase σ)]
  set L' := L / (2 * π) with hL'
  have hL'0 : 0 < L' := Fact.out
  set κ : ℂ := (((2 * π) ^ ((d : ℝ) / 2) : ℝ) : ℂ)
  have hκ : κ ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hsum : ∀ (ω : witAux_Ω d) (η : Fin 2), Summable fun k ↦ κ⁻¹ * rankOneMode m e L' k η ω := by
    intro ω η
    refine summable_of_ne_finset_zero
      (s := Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-⌈L' * |R|⌉) ⌈L' * |R|⌉) fun k hk ↦ ?_
    by_contra hne
    apply hk
    apply witAux_mem_box hL'0
    have h0 : m (freq L' k) ≠ 0 := by
      intro h0
      apply hne
      simp [rankOneMode, h0]
    exact mem_closedBall_zero_iff.1
      (setOf_sqNorm_lt_subset_closedBall R (hdata.sqNorm_lt_of_ne_zero h0))
  choose fIni hfIni using fun ω η ↦
    (WienerAlgebra.existsUnique_fourierHat_eq (L := L') (hsum ω η)).exists
  refine ⟨witAux_Ω d, inferInstance, witAux_P d, fIni, inferInstance, ?_⟩
  have hmode : (fun k η ω ↦ fourierHatL L (fIni ω η) k) = rankOneMode m e L' := by
    funext k η ω
    rw [fourierHatL_eq, hfIni ω η, ← mul_assoc, mul_inv_cancel₀ hκ, one_mul]
  rw [hmode, ← exampleCov_eq_rankOne σ]
  exact isGaussianInitialData_rankOneMode hdata.nonneg_m e L'

end Covariance

/-! ### Non-vacuity: the main theorem applies to the Example -/

section PartD

variable {R : ℝ} {m : (Fin d → ℝ) → ℝ} {χ : (Fin d → ℝ) → ℂ} {Q : Fin 2 → Multiplier d}

/-- **Example 1.2: the hypotheses of Theorem 1.1 hold.** For the Example's data (`R > 0` is the
standing assumption of Section 1.2.1), `Q⁰ = -Q¹ = ∏_j χ(k_j)` and
`M = m (1, 1, e^{-iσπ/4})`: `Q^η` is integrable and Lipschitz, `M^{η,η'} ∈ W^{1,∞} ∩ W^{1,1}`,
`M^{η,η}` is real, `M` vanishes outside the closed ball of radius `R`, `M(ξ)` is Hermitian positive
semidefinite at every `ξ`, and Gaussian initial data with covariance `M` (in the paper's
convention, `IsGaussianInitialData` of `fourierHatL`) exist for every `L > 0`. These are the
hypotheses of `mainTheorem`. (The statement holds for every real `σ`; the Example's
`σ ∈ {±1}` is not needed here.) -/
theorem example_mainTheorem_hypotheses (hdata : IsExampleData R m χ) (hR : 0 < R)
    (hQ0 : ∀ p, Q 0 p = ∏ j, χ (p j)) (hQ1 : ∀ p, Q 1 p = -∏ j, χ (p j)) (σ : ℝ) :
    (∀ η, Integrable fun p ↦ Q η p) ∧ (∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p) ∧
      (∀ η η', MemW1InfW11 (exampleCov m σ η η')) ∧ (∀ η ξ, (exampleCov m σ η η ξ).im = 0) ∧
      0 < R ∧ (∀ η η' ξ, R ^ 2 < sqNorm ξ → exampleCov m σ η η' ξ = 0) ∧
      (∀ ξ, (Matrix.of fun η η' ↦ exampleCov m σ η η' ξ).PosSemidef) ∧
      ∀ (L : ℝ) [Fact (0 < L)], ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (fIni : Ω → Fin 2 → WienerAlgebra d (L / (2 * π))),
        IsProbabilityMeasure P ∧
          IsGaussianInitialData P (L / (2 * π)) (fun k η ω ↦ fourierHatL L (fIni ω η) k)
            (exampleCov m σ) :=
  ⟨hdata.integrable_Q hQ0 hQ1, hdata.lipschitz_Q hQ0 hQ1, hdata.memW1InfW11_exampleCov σ,
    exampleCov_diag_im σ, hR, fun η η' _ hξ ↦ hdata.exampleCov_eq_zero σ η η' hξ,
    hdata.posSemidef_exampleCov σ, fun L _ ↦ hdata.exists_gaussianInitialData σ L⟩

/-- **The main theorem applies to the Example in full** (parts (i) and (iii), with the Gaussian
premise). For `d ≥ 1`, `β > 0`, `s > d/2` and the Example's data, let `ν`, `δ`, `Λ` be given by
`mainTheorem` (then `24σδ < 1`), and for every `A > 2d` let `L₀(A) ≥ 1` be its threshold. For
every `L ≥ L₀`, the rank-one Gaussian initial data of `example_mainTheorem_hypotheses` (a
probability space, covariance `M = exampleCov m σ` in the paper's convention) satisfy the premise of
parts (i) and (iii), and for these data:
* (i) there is a measurable event `E` with `P(E) ≥ 1 - L^{-A}` on which (qNLS) has a solution on
  `[0, δL^{1/β}]`, unique there;
* (iii) eqs. (1.10) and (1.11) hold with the limit
  `ρ(t) = M/√(1 - 24σt)` (the solution of (MS) of part (ii), `example_solution`), which is not
  stationary: the weighted errors are at most `Λ L^{-ν(A)}` for `t ∈ [0,δ]` and every `n`. -/
theorem example_mainTheorem_convergence (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) {σ : ℝ} (hdata : IsExampleData R m χ) (hR : 0 < R)
    (hσ : σ = 1 ∨ σ = -1)
    (hQ0 : ∀ p, Q 0 p = ∏ j, χ (p j)) (hQ1 : ∀ p, Q 1 p = -∏ j, χ (p j)) :
    ∃ ν : ℝ → ℝ, (∀ A : ℝ, 2 * (d : ℝ) < A → 0 < ν A) ∧
    ∃ δ > (0 : ℝ), 24 * σ * δ < 1 ∧ ∃ Λ : ℝ,
    ∀ A : ℝ, 2 * (d : ℝ) < A → ∃ L₀ ≥ (1 : ℝ), ∀ L ≥ L₀, ∀ [Fact (0 < L)],
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (fIni : Ω → Fin 2 → WienerAlgebra d (L / (2 * π))),
        IsProbabilityMeasure P ∧
        IsGaussianInitialData P (L / (2 * π)) (fun k η ω ↦ fourierHatL L (fIni ω η) k)
          (exampleCov m σ) ∧
        ∃ (E : Set Ω) (f : Ω → Fin 2 → ℝ → Sobolev d (L / (2 * π)) s hs),
          -- (i)
          MeasurableSet E ∧ ENNReal.ofReal (1 - L ^ (-A)) ≤ P E ∧
          (∀ ω ∈ E, IsQNLSSolution (L ^ (-1 / β)) Q (δ * L ^ (1 / β)) (fIni ω) (f ω) ∧
            ∀ g, IsQNLSSolution (L ^ (-1 / β)) Q (δ * L ^ (1 / β)) (fIni ω) g →
              ∀ η, EqOn (g η) (f ω η) (Icc 0 (δ * L ^ (1 / β)))) ∧
          -- (iii), with the limit `ρ(t) = M/√(1 - 24σt)`
          ∀ t ∈ Icc 0 δ, ∀ n : Fin d → ℤ,
            (∀ η,
              Integrable
                (E.indicator fun ω ↦ ‖fourierHatL L (f ω η (L ^ (1 / β) * t)) n‖ ^ 2) P ∧
              (1 + sqNorm (freq (L / (2 * π)) n)) ^ s *
                |(∫ ω, E.indicator
                    (fun ω ↦ ‖fourierHatL L (f ω η (L ^ (1 / β) * t)) n‖ ^ 2) ω ∂P)
                  - (exampleSolution m σ t).diag η (freq (L / (2 * π)) n)| ≤
                Λ * L ^ (-ν A)) ∧
            Integrable (E.indicator fun ω ↦ fourierHatL L (f ω 0 (L ^ (1 / β) * t)) n *
              conj (fourierHatL L (f ω 1 (L ^ (1 / β) * t)) n)) P ∧
            (1 + sqNorm (freq (L / (2 * π)) n)) ^ s *
              ‖(∫ ω, E.indicator (fun ω ↦ fourierHatL L (f ω 0 (L ^ (1 / β) * t)) n *
                  conj (fourierHatL L (f ω 1 (L ^ (1 / β) * t)) n)) ω ∂P)
                - (exampleSolution m σ t).cross (freq (L / (2 * π)) n)‖ ≤ Λ * L ^ (-ν A) := by
  obtain ⟨hQint, hQlip, hMB, hMr, -, hMR, -, hgauss⟩ :=
    example_mainTheorem_hypotheses hdata hR hQ0 hQ1 σ
  obtain ⟨ν, hν, H⟩ := mainTheorem.{0} hd hβ
  obtain ⟨δ, hδ, Λ, ρ, ⟨hρ, -⟩, Hrate⟩ :=
    H s hs Q hQint hQlip (exampleCov m σ) hMB hMr R hR hMR
  have hδσ : 24 * σ * δ < 1 := by
    rcases hσ with h1 | h1
    · subst h1
      by_contra hge
      exact example_not_isMSSolution_one hdata hQ0 hQ1 (by linarith) ρ hρ
    · rw [h1]
      linarith
  have hρeq : ∀ t ∈ Icc 0 δ, ρ t = exampleSolution m σ t :=
    fun t ht ↦ (example_solution hdata hσ hQ0 hQ1 hδσ).2 ρ hρ t ht
  refine ⟨ν, hν, δ, hδ, hδσ, Λ, fun A hA ↦ ?_⟩
  obtain ⟨L₀, hL₀, HL⟩ := Hrate A hA
  refine ⟨L₀, hL₀, fun L hL _ ↦ ?_⟩
  obtain ⟨Ω, _, P, fIni, hP, hG⟩ := hgauss L
  obtain ⟨E, f, hE, hPE, hsol, hconv⟩ := HL L hL P fIni hG
  refine ⟨Ω, inferInstance, P, fIni, hP, hG, E, f, hE, hPE, hsol, fun t ht n ↦ ?_⟩
  rw [← hρeq t ht]
  exact hconv t ht n

end PartD

end WaveTurbulence
