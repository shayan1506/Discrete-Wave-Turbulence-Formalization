/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.Paper.Flower
public import WaveTurbulence.Paper.Section3Dyson

/-!
# Propositions 3.24–3.26: the flower-kernel estimate, the operator powers, the contraction

Statements of Sections 3.4–3.6 of the paper, in the library's convention (the torus `(ℝ/2πLℤ)^d`,
frequencies `n/L`, spatial measure `(2π)^{-d}` times Lebesgue measure), with the paper's formulas
verbatim (`ε = L^{-1/β}`, the windows `n/2 ≤ |ln ε|³`, `2N(4N+1) ≤ |ln ε|³`, the probability
`1 − L^{-A}`, powers of `L`):

* `flower_kernel_estimate`: Proposition 3.24 (flower-kernel estimate);
* `linear_operator_power_estimates`: Proposition 3.25 (bounds on the powers of the linear
  operator);
* `microscopic_contraction_proposition`: Proposition 3.26 (microscopic well-posedness), with
  `N = ⌊12(2d+A+3) ln L⌋` and `α̃ = 8d + 4A + 14`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal ComplexConjugate
open MeasureTheory Set

namespace WaveTurbulence

open Torus Sobolev

/-! ### Proposition 3.24 (flower-kernel estimate) -/

/-- **Jensen's inequality for `x ↦ x^r`** on a probability space: `E f ≤ (E f^r)^{1/r}`
(`r ≥ 1`). -/
theorem lintegral_le_rpow_lintegral_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) {r : ℝ} (hr : 1 ≤ r) :
    ∫⁻ ω, f ω ∂P ≤ (∫⁻ ω, f ω ^ r ∂P) ^ (1 / r) := by
  rcases eq_or_lt_of_le hr with h1 | h1
  · subst h1
    simp
  · have hpq := Real.HolderConjugate.conjExponent h1
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq P hpq hf (aemeasurable_const (b := (1 : ℝ≥0∞)))
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ,
      ENNReal.one_rpow] at h
    exact h

section Meas

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ}

/-- `ω ↦ sup_{k,k_𝔣} |𝒴(t,s,k,k_𝔣)|` is a.e.-measurable (fixed microscopic times `t, s`). -/
theorem aemeasurable_iSup_flowerKernelSum_at (ε : ℝ) (Q : Fin 2 → Multiplier d) {R : ℝ}
    (hR : 0 ≤ R) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M)
    (N m n : ℕ) (hm : 1 ≤ m) (η : Fin 2) (ι : ℤˣ) (η𝔣 : Fin 2) (ι𝔣 : ℤˣ) (t s : ℝ) :
    AEMeasurable (fun ω ↦ ⨆ (k : Fin d → ℤ) (k𝔣 : Fin d → ℤ),
      ‖flowerKernelSum ε Q (fIni ω) N m n hm η ι η𝔣 ι𝔣 t s k k𝔣‖ₑ) P := by
  have hXm : AEMeasurable (modeVec R fIni) P := (hdata.hasGaussianLaw_modeFamily R).aemeasurable
  have hG : Measurable fun x : Fin (nModes L R d) → ℝ ↦ ⨆ (k : Fin d → ℤ) (k𝔣 : Fin d → ℤ),
      ‖flowerKernelPoly ε L R Q N m n hm η ι η𝔣 ι𝔣 t s k k𝔣 x‖ₑ := by
    refine Measurable.iSup fun k ↦ Measurable.iSup fun k𝔣 ↦ Measurable.enorm ?_
    have hc : Continuous fun x : Fin (nModes L R d) → ℝ ↦ ((t, s), x) := by fun_prop
    exact ((continuous_flowerKernelPoly ε L R Q N m n hm η ι η𝔣 ι𝔣 k k𝔣).comp hc).measurable
  refine (hG.comp_aemeasurable hXm).congr ?_
  filter_upwards [ae_flowerKernelSum_eq_poly ε Q hR hM fIni hdata] with ω hω
  simp only [Function.comp_apply, (hω N m n hm η ι η𝔣 ι𝔣 t s _ _).1]

end Meas

/-- **The arithmetic of the flower-kernel estimate**: with `P' = 5d + 2`, `c = 2P' + 1`,
`σ = Λ₂ ε² L^{2d} (Λ₂δ)^{2b-2}` and the box `B_{4bR}`,
`|B_{4bR}| (c^{4b} σ)^{P'} B_Q^{P'} Λ_q L^d ≤ (Λ ε² L^{3d} (Λδ)^{2b-2})^{P'}`. -/
theorem flower_arith {d b : ℕ} (hd : 0 < d) (hb : 1 ≤ b) {R L ε δ Λ₂ Λq BQ Λ : ℝ}
    (hR : 0 < R) (hL1 : 1 ≤ L) (hδ : 0 ≤ δ) (hΛ₂ : 0 ≤ Λ₂) (hΛq : 0 ≤ Λq)
    (hBQ : 0 ≤ BQ)
    (hK₀ : (8 * R + 3) ^ d * ((((2 * (5 * d + 2) : ℕ) : ℝ) + 1) ^ 4 * (max Λq 1 * ((BQ + 1) * Λ₂)))
      ≤ Λ)
    (hK₁ : 2 ^ d * ((((2 * (5 * d + 2) : ℕ) : ℝ) + 1) ^ 2 * Λ₂) ≤ Λ) :
    ((2 * ((4 * b : ℕ) * R) + 3) * L) ^ d *
        ((((2 * (5 * d + 2) : ℕ) : ℝ) + 1) ^ (4 * b) *
          (Λ₂ * ε ^ 2 * L ^ (2 * d) * (Λ₂ * δ) ^ (2 * b - 2))) ^ (5 * d + 2) *
        BQ ^ (5 * d + 2) * (Λq * L ^ d) ≤
      (Λ * ε ^ 2 * L ^ (3 * d) * (Λ * δ) ^ (2 * b - 2)) ^ (5 * d + 2) := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  rw [show 2 * (b' + 1) - 2 = 2 * b' by omega]
  set P' : ℕ := 5 * d + 2 with hP'
  set c : ℝ := (((2 * P' : ℕ) : ℝ) + 1) with hcdef
  have hc1 : 1 ≤ c := by rw [hcdef]; linarith [(Nat.cast_nonneg (2 * P') : (0 : ℝ) ≤ _)]
  have hL0 : 0 < L := by linarith
  have hP'1 : 1 ≤ P' := by omega
  have hq1 : 1 ≤ max Λq 1 := le_max_right _ _
  have hR1 : 1 ≤ 8 * R + 3 := by linarith
  -- the box
  have hb2 : ((b' + 1 : ℕ) : ℝ) ≤ 2 ^ b' := by
    have : b' + 1 ≤ 2 ^ b' := Nat.lt_two_pow_self
    exact_mod_cast this
  have hbox : (2 * (((4 * (b' + 1) : ℕ) : ℝ) * R) + 3) ≤ (8 * R + 3) * 2 ^ b' := by
    have h1 : (2 * (((4 * (b' + 1) : ℕ) : ℝ) * R) + 3) ≤ (8 * R + 3) * ((b' + 1 : ℕ) : ℝ) := by
      push_cast
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_left hb2 (by linarith))
  have hbox' : (2 * (((4 * (b' + 1) : ℕ) : ℝ) * R) + 3) ^ d ≤
      ((8 * R + 3) ^ d) ^ P' * ((2 ^ d) ^ (2 * b')) ^ P' := by
    calc (2 * (((4 * (b' + 1) : ℕ) : ℝ) * R) + 3) ^ d ≤ ((8 * R + 3) * 2 ^ b') ^ d :=
          pow_le_pow_left₀ (by positivity) hbox d
      _ = (8 * R + 3) ^ d * (2 ^ d) ^ b' := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm b' d]
      _ ≤ ((8 * R + 3) ^ d) ^ P' * ((2 ^ d) ^ (2 * b')) ^ P' := by
          gcongr
          · exact le_self_pow₀ (one_le_pow₀ hR1) (by omega)
          · calc ((2 : ℝ) ^ d) ^ b' ≤ (2 ^ d) ^ (2 * b') :=
                  pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by omega)
              _ ≤ ((2 ^ d) ^ (2 * b')) ^ P' :=
                  le_self_pow₀ (one_le_pow₀ (one_le_pow₀ (by norm_num))) (by omega)
  have hLpow : L ^ d * L ^ (2 * d * P') * L ^ d ≤ L ^ (3 * d * P') := by
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ hL1 (by nlinarith)
  have hq' : Λq ≤ (max Λq 1) ^ P' := (le_max_left _ _).trans (le_self_pow₀ hq1 (by omega))
  have hΛ0 : 0 ≤ Λ := le_trans (by positivity) hK₁
  set A : ℝ := 2 * (((4 * (b' + 1) : ℕ) : ℝ) * R) + 3 with hAdef
  set B : ℝ := BQ + 1 with hBdef
  set S : ℝ := 8 * R + 3 with hSdef
  have hBQ' : BQ ^ P' ≤ B ^ P' := pow_le_pow_left₀ hBQ (by linarith) _
  calc (A * L) ^ d *
        (c ^ (4 * (b' + 1)) * (Λ₂ * ε ^ 2 * L ^ (2 * d) * (Λ₂ * δ) ^ (2 * b'))) ^ P' *
        BQ ^ P' * (Λq * L ^ d)
      = A ^ d * (L ^ d * L ^ (2 * d * P') * L ^ d) *
          ((c ^ 4) ^ P' * ((c ^ 2) ^ (2 * b')) ^ P' * Λ₂ ^ P' * (ε ^ 2) ^ P' *
            ((Λ₂ * δ) ^ (2 * b')) ^ P') * BQ ^ P' * Λq := by
        ring_nf
    _ ≤ ((S ^ d) ^ P' * ((2 ^ d) ^ (2 * b')) ^ P') * L ^ (3 * d * P') *
          ((c ^ 4) ^ P' * ((c ^ 2) ^ (2 * b')) ^ P' * Λ₂ ^ P' * (ε ^ 2) ^ P' *
            ((Λ₂ * δ) ^ (2 * b')) ^ P') * B ^ P' * (max Λq 1) ^ P' := by
        gcongr
    _ = (S ^ d * (c ^ 4 * (max Λq 1 * (B * Λ₂))) * ε ^ 2 * L ^ (3 * d) *
          (2 ^ d * (c ^ 2 * Λ₂) * δ) ^ (2 * b')) ^ P' := by
        ring_nf
    _ ≤ (Λ * ε ^ 2 * L ^ (3 * d) * (Λ * δ) ^ (2 * b')) ^ P' := by
        gcongr

/-- **Proposition 3.24 (flower-kernel estimate)**, eq. (3.63).

There is `Λ` such that, for sufficiently small fixed `δ > 0` and sufficiently large `L`, uniformly
for `m ≥ 1`, `n ∈ 4ℕ` with `4m ≤ n ≤ 4m(4N+1)` and `n/2 ≤ |ln ε|³` (`ε = L^{-1/β}`), the colours
`η, η_𝔣` and the signs `ι, ι_𝔣`,
`sup_{0 ≤ t_𝔣 ≤ t ≤ δ} E[sup_{k,k_𝔣} |𝒴_{m,n}^{η,ι,η_𝔣,ι_𝔣}(ε⁻¹t, ε⁻¹t_𝔣, k, k_𝔣)|²] ≤
Λ ε² L^{3d} (Λδ)^{n/2-2}`.

`𝒴_{m,n}` is `flowerKernelSum` (the sum of the flower kernels over `(𝒯_{m,n})^𝔣`, `|ℒ(T)| = n + 1`);
the expectation of the supremum over the lattice is the lower integral of a `[0, ∞]`-valued
function; the supremum over the times is the bound for every `0 ≤ t_𝔣 ≤ t ≤ δ`. The paper leaves
`N` unquantified; here the bound is uniform in `N` (`N` is quantified after `L₀`). -/
theorem flower_kernel_estimate {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    (Q : Fin 2 → Multiplier d) (hQint : ∀ η, Integrable fun p ↦ Q η p)
    (hQlip : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {R BM : ℝ} (hR : 0 < R)
    (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) :
    ∃ Λ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ L₀ > (0 : ℝ), ∀ L, L₀ ≤ L →
      ∀ [Fact (0 < L)] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        (fIni : Ω → Fin 2 → WienerAlgebra d L),
        IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M →
      ∀ (N m : ℕ) (hm : 1 ≤ m) (n : ℕ), 4 ∣ n → 4 * m ≤ n → n ≤ 4 * m * (4 * N + 1) →
        (n : ℝ) / 2 ≤ |Real.log (L ^ (-1 / β))| ^ 3 →
      ∀ (η η𝔣 : Fin 2) (ι ι𝔣 : ℤˣ) (t t𝔣 : ℝ), 0 ≤ t𝔣 → t𝔣 ≤ t → t ≤ δ →
        ∫⁻ ω, ⨆ (k : Fin d → ℤ) (k𝔣 : Fin d → ℤ),
            ‖flowerKernelSum (L ^ (-1 / β)) Q (fIni ω) N m n hm η ι η𝔣 ι𝔣
              ((L ^ (-1 / β))⁻¹ * t) ((L ^ (-1 / β))⁻¹ * t𝔣) k k𝔣‖ₑ ^ 2 ∂P ≤
          ENNReal.ofReal (Λ * (L ^ (-1 / β)) ^ 2 * L ^ (3 * d) * (Λ * δ) ^ (n / 2 - 2)) := by
  obtain ⟨Λ₂, hΛ₂, δ₂, hδ₂, H2⟩ :=
    flowerKernelSum_second_moments hd hβ Q hQint hQlip M hR hMb hM
  obtain ⟨Λq, hΛq⟩ := lattice_flowerEnv_bound Q hQint hQlip
  have hΛq0 : 0 ≤ Λq := by
    obtain ⟨-, hle⟩ := hΛq 1 le_rfl
    refine le_trans ?_ hle
    simp only [one_pow, inv_one, one_mul]
    exact tsum_nonneg fun n ↦ pow_nonneg (majAux_flowerEnv_nonneg Q _) _
  set BQ : ℝ := ‖Q 0‖ + ‖Q 1‖ with hBQdef
  have hBQ0 : 0 ≤ BQ := by positivity
  set c : ℝ := ((2 * (5 * d + 2) : ℕ) : ℝ) + 1 with hcdef
  set Λ : ℝ := max ((8 * R + 3) ^ d * (c ^ 4 * (max Λq 1 * ((BQ + 1) * Λ₂))))
    (2 ^ d * (c ^ 2 * Λ₂)) with hΛdef
  have hΛ0 : 0 < Λ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨Λ, hΛ0, δ₂, hδ₂, fun δ hδ hδδ₂ ↦ ?_⟩
  obtain ⟨L₂, -, H2⟩ := H2 δ hδ hδδ₂
  refine ⟨max L₂ 1, lt_of_lt_of_le one_pos (le_max_right _ _),
    fun L hL _ Ω _ P fIni hdata N m hm n hn4 hmn _ hnl η η𝔣 ι ι𝔣 t t𝔣 ht𝔣 htt𝔣 htδ ↦ ?_⟩
  obtain ⟨b, rfl⟩ := hn4
  have hb1 : 1 ≤ b := by omega
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have hL0 : 0 < L := by linarith
  have := (hdata.hasGaussianLaw 0).isProbabilityMeasure
  set ε : ℝ := L ^ (-1 / β) with hεdef
  have hε : 0 < ε := Real.rpow_pos_of_pos hL0 _
  have hlog : ((2 * b : ℕ) : ℝ) ≤ |Real.log ε| ^ 3 := by
    have e : ((4 * b : ℕ) : ℝ) / 2 = ((2 * b : ℕ) : ℝ) := by push_cast; ring
    rw [← e]
    exact hnl
  have H2' := H2 L ((le_max_left _ _).trans hL) P fIni hdata N hm b η η𝔣 ι ι𝔣 hb1 hlog
  set σ : ℝ := Λ₂ * ε ^ 2 * L ^ (2 * d) * (Λ₂ * δ) ^ (2 * b - 2) with hσdef
  have hσ : 0 ≤ σ := by positivity
  have h2 : ∀ k z : Fin d → ℤ, ∫ ω, ‖flowerKernelSum ε Q (fIni ω) N m (4 * b) hm η ι η𝔣 ι𝔣
      (ε⁻¹ * t) (ε⁻¹ * t𝔣) k z‖ ^ 2 ∂P ≤ σ * flowerEnv Q (freq L z) ^ 2 :=
    fun k z ↦ ((H2' k z).1 t t𝔣 ht𝔣 htt𝔣 htδ).2
  have hp : (2 : ℝ) ≤ ((2 * (5 * d + 2) : ℕ) : ℝ) := by push_cast; linarith
  have hmom := majAux_moment_kernel ε Q hR.le hM fIni hdata N m (4 * b) hm η ι η𝔣 ι𝔣 (ε⁻¹ * t)
    (ε⁻¹ * t𝔣) hp hσ h2
  have htsum := majAux_tsum_env_le Q hΛq hL1 (4 * b) (c := c) (by positivity) hσ
  have hcard : ((ballFinset L ((4 * b : ℕ) * R) d).card : ℝ≥0∞) ≤
      ENNReal.ofReal (((2 * ((4 * b : ℕ) * R) + 3) * L) ^ d) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (card_ballFinset_le hL1 (by positivity))
  set Y : Ω → ℝ≥0∞ := fun ω ↦ ⨆ (k : Fin d → ℤ) (k𝔣 : Fin d → ℤ),
    ‖flowerKernelSum ε Q (fIni ω) N m (4 * b) hm η ι η𝔣 ι𝔣 (ε⁻¹ * t) (ε⁻¹ * t𝔣) k k𝔣‖ₑ
    with hYdef
  have hYm : AEMeasurable Y P := aemeasurable_iSup_flowerKernelSum_at ε Q hR.le hM fIni hdata
    N m (4 * b) hm η ι η𝔣 ι𝔣 (ε⁻¹ * t) (ε⁻¹ * t𝔣)
  have hp_mom : ∫⁻ ω, Y ω ^ ((2 * (5 * d + 2) : ℕ) : ℝ) ∂P ≤
      ENNReal.ofReal (((2 * ((4 * b : ℕ) * R) + 3) * L) ^ d *
        (c ^ (4 * b) * σ) ^ (5 * d + 2) * BQ ^ (5 * d + 2) * (Λq * L ^ d)) := by
    refine hmom.trans ?_
    calc ((ballFinset L ((4 * b : ℕ) * R) d).card : ℝ≥0∞) *
          ∑' z, ENNReal.ofReal ((c ^ (4 * b) * (σ * flowerEnv Q (freq L z) ^ 2)) ^
            (((2 * (5 * d + 2) : ℕ) : ℝ) / 2))
        ≤ ENNReal.ofReal (((2 * ((4 * b : ℕ) * R) + 3) * L) ^ d) *
          ENNReal.ofReal ((c ^ (4 * b) * σ) ^ (5 * d + 2) * BQ ^ (5 * d + 2) * (Λq * L ^ d)) :=
          mul_le_mul' hcard htsum
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
  have harith := flower_arith (b := b) hd hb1 hR hL1 hδ.le hΛ₂.le hΛq0 hBQ0
    (Λ := Λ) (ε := ε) (le_max_left _ _) (le_max_right _ _)
  set T : ℝ := Λ * ε ^ 2 * L ^ (3 * d) * (Λ * δ) ^ (2 * b - 2) with hTdef
  have hT : 0 ≤ T := by positivity
  have hP'0 : ((5 * d + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  calc ∫⁻ ω, ⨆ (k : Fin d → ℤ) (k𝔣 : Fin d → ℤ),
          ‖flowerKernelSum ε Q (fIni ω) N m (4 * b) hm η ι η𝔣 ι𝔣 (ε⁻¹ * t) (ε⁻¹ * t𝔣) k k𝔣‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, Y ω ^ 2 ∂P := by
        refine lintegral_mono fun ω ↦ iSup₂_le fun k k𝔣 ↦ ?_
        exact pow_le_pow_left₀ (by positivity) (le_iSup₂ (f := fun (k k𝔣 : Fin d → ℤ) ↦
          ‖flowerKernelSum ε Q (fIni ω) N m (4 * b) hm η ι η𝔣 ι𝔣 (ε⁻¹ * t) (ε⁻¹ * t𝔣) k k𝔣‖ₑ)
          k k𝔣) 2
    _ ≤ (∫⁻ ω, (Y ω ^ 2) ^ ((5 * d + 2 : ℕ) : ℝ) ∂P) ^ (1 / ((5 * d + 2 : ℕ) : ℝ)) :=
        lintegral_le_rpow_lintegral_rpow (hYm.pow_const 2) (by norm_cast; omega)
    _ = (∫⁻ ω, Y ω ^ ((2 * (5 * d + 2) : ℕ) : ℝ) ∂P) ^ (1 / ((5 * d + 2 : ℕ) : ℝ)) := by
        congr 1
        refine lintegral_congr fun ω ↦ ?_
        rw [ENNReal.rpow_natCast, ← pow_mul, ← ENNReal.rpow_natCast]
    _ ≤ (ENNReal.ofReal (T ^ (5 * d + 2))) ^ (1 / ((5 * d + 2 : ℕ) : ℝ)) := by
        exact ENNReal.rpow_le_rpow (hp_mom.trans (ENNReal.ofReal_le_ofReal harith))
          (by positivity)
    _ = ENNReal.ofReal T := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), one_div,
          Real.pow_rpow_inv_natCast hT (by omega)]
    _ = ENNReal.ofReal (Λ * ε ^ 2 * L ^ (3 * d) * (Λ * δ) ^ (4 * b / 2 - 2)) := by
        rw [show 4 * b / 2 - 2 = 2 * b - 2 by omega]

/-! ### Proposition 3.25 (bounds on the powers of the linear operator) -/

/-- The exponent of `normEstimatesOnOperator` is at most that of Proposition 3.25:
`d + (2d+A+2)/(5d+2) ≤ 2d + A` (`d ≥ 1`, `A ≥ 0`). -/
theorem operatorPower_exponent_le {d : ℕ} (hd : 0 < d) {A : ℝ} (hA : 0 ≤ A) :
    (d : ℝ) + (2 * d + A + 2) / (5 * d + 2) ≤ 2 * (d : ℝ) + A := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h : (2 * d + A + 2) / (5 * d + 2) ≤ (d : ℝ) + A := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-- **Proposition 3.25 (bounds on the powers of the linear operator)**, eq. (3.69).

Let `s > d/2`, `A > 0`, and let the integer `N = N(L) ≥ 1` satisfy `2N(4N+1) ≤ |ln ε|³`
(`ε = L^{-1/β}`). There is `Λ` such that, for sufficiently small fixed `δ > 0` and sufficiently
large `L`, with probability at least `1 − L^{-A}`, uniformly for `1 ≤ m ≤ N`,
`‖𝓛^m‖_{𝒳²→𝒳²} ≤ Λ(Λδ)^m L^{2d+A}`, with `𝒳 = C([0,δε⁻¹], H^s)` (`PathPair`) and
`𝓛 = flowerLinearX` the linear part of the remainder equation around `F_{≤N}`.

As in `normEstimatesOnOperator`: the operator is defined on the almost-sure event `hz` that the
initial data is supported in `B_R` (where `F_{≤N} ∈ 𝒳²`), and the bad event is
`P(¬ ∃ hz, …) ≤ L^{-A}`; `N` is quantified after `L` (uniform in the choice `N(L)`); `Λ` does not
depend on `A` (the paper's convention on `Λ`, Section 1.3).

`δ₀` is independent of `A` and `N(·)` (`∃ δ₀` before `A`). The paper does not state this, but
Theorem 1.1, which fixes `δ` before `A`, needs it through Proposition 3.26. -/
theorem linear_operator_power_estimates {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    {β : ℝ} (hβ : 0 < β)
    (Q : Fin 2 → Multiplier d) (hQint : ∀ η, Integrable fun p ↦ Q η p)
    (hQlip : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {R BM : ℝ} (hR : 0 < R)
    (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) :
    ∃ Λ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ A : ℝ, 0 < A → ∀ δ, 0 < δ → δ ≤ δ₀ →
      ∃ L₀ > (0 : ℝ), ∀ L, L₀ ≤ L → ∀ N : ℕ, 1 ≤ N →
      ((2 * N * (4 * N + 1) : ℕ) : ℝ) ≤ |Real.log (L ^ (-1 / β))| ^ 3 →
      ∀ [Fact (0 < L)] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        (fIni : Ω → Fin 2 → WienerAlgebra d L),
        IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M →
        P {ω | ¬ ∃ hz : (∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
            initialMode (fIni ω) η ι k = 0),
          ∀ m : ℕ, 1 ≤ m → m ≤ N →
            ‖flowerLinearX (L ^ (-1 / β)) Q (dysonPartialSumX hs (L ^ (-1 / β)) Q (fIni ω) hz N
                (δ * (L ^ (-1 / β))⁻¹)) ^ m‖ ≤
              Λ * (Λ * δ) ^ m * L ^ (2 * (d : ℝ) + A)} ≤
          ENNReal.ofReal (L ^ (-A)) := by
  obtain ⟨_Λ₁, _hΛ₁, Λ, hΛ, δ₀, hδ₀, H⟩ :=
    WaveTurbulence.normEstimatesOnOperator hd hs hβ Q hQint hQlip M hR hMb hM
  refine ⟨Λ, hΛ, δ₀, hδ₀, fun A hA δ hδ hδδ₀ ↦ ?_⟩
  obtain ⟨L₀, -, H⟩ := H A hA δ hδ hδδ₀
  refine ⟨max L₀ 1, lt_of_lt_of_le one_pos (le_max_right _ _),
    fun L hL N hN hNl _ Ω _ P fIni hdata ↦ ?_⟩
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  obtain ⟨-, -, h3⟩ := H L ((le_max_left _ _).trans hL) N hN hNl P fIni hdata
  refine le_trans (measure_mono fun ω hω ↦ ?_) h3
  simp only [mem_ofPred_eq] at hω ⊢
  rintro ⟨hz, hb⟩
  refine hω ⟨hz, fun m hm1 hmN ↦ (hb m hm1 hmN).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hL1 (operatorPower_exponent_le hd hA.le)) (by positivity)

/-! ### Proposition 3.26 (microscopic well-posedness) -/

/-- **Proposition 3.26 (microscopic well-posedness).**

Let `d ≥ 1`, `s > d/2`, `A > 0` and put `N = N(L) = ⌊12(2d+A+3) ln L⌋`. With
`α̃ = α̃(d,A) = 8d + 4A + 14 > 0`, for sufficiently small `δ` and sufficiently large `L` there is an
event `𝓔_{L,A}` with `P(𝓔_{L,A}) ≥ 1 − L^{-A}` on which `Id − 𝓛` is invertible on
`C([0,δε⁻¹], H^s)²` (`ε = L^{-1/β}`), `Ψ(v) = (Id − 𝓛)⁻¹(𝒲 + 𝓡(v))` (`microPsi`) is a strict
contraction of the closed ball `𝒵 = {‖v‖ ≤ L^{-α̃}}` into itself, its fixed point `v` is the unique
`v ∈ 𝒵` for which `F_{≤N} + v` solves the reformulation in momentum space, `F_{≤N} + v` is the
unique solution in `C([0,δε⁻¹], H^s)²` with the prescribed initial data, and this yields the unique
solution of (qNLS).

The statement takes the paper's explicit `N` and the value `α̃ = 8d + 4A + 14` chosen in the
proof of the proposition. The paper's "There exist `Λ < ∞`" is omitted: `Λ` does not occur in the
conclusion, so the two statements are equivalent.

The paper's "for sufficiently large `L` and sufficiently small `δ`" is stated as `∃ δ₀`
(independent of `A`) `∀ δ ≤ δ₀ ∃ L₀(A, δ)`, since Theorem 1.1 fixes `δ` before `A`. -/
theorem microscopic_contraction_proposition {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    {β : ℝ} (hβ : 0 < β)
    (Q : Fin 2 → Multiplier d) (hQint : ∀ η, Integrable fun p ↦ Q η p)
    (hQlip : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {R BM : ℝ} (hR : 0 < R)
    (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) :
    ∃ δ₀ > (0 : ℝ), ∀ A : ℝ, 0 < A → ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ L₀ > (0 : ℝ), ∀ L, L₀ ≤ L →
      ∀ [Fact (0 < L)] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        (fIni : Ω → Fin 2 → WienerAlgebra d L),
        IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M →
        ∃ E : Set Ω, MeasurableSet E ∧ ENNReal.ofReal (1 - L ^ (-A)) ≤ P E ∧
          ∀ ω ∈ E, ∃ hz : (∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
              initialMode (fIni ω) η ι k = 0),
            let ε : ℝ := L ^ (-1 / β)
            let T : ℝ := δ * ε⁻¹
            let N : ℕ := ⌊12 * (2 * d + A + 3) * Real.log L⌋₊
            let α : ℝ := 8 * d + 4 * A + 14
            let F : PathPair d L s hs T := dysonPartialSumX hs ε Q (fIni ω) hz N T
            let F₀ : PathPair d L s hs T := dysonX hs ε Q (fIni ω) hz 0 T
            let Z : Set (PathPair d L s hs T) := {v | ‖v‖ ≤ L ^ (-α)}
            -- `Id - 𝓛` is invertible on `𝒳²`
            ∃ hU : IsUnit (1 - flowerLinearX ε Q F),
              -- `Ψ` maps `𝒵` into itself and is a strict contraction there
              MapsTo (microPsi ε Q F F₀ hU) Z Z ∧
              (∃ K : ℝ≥0, K < 1 ∧ LipschitzOnWith K (microPsi ε Q F F₀ hU) Z) ∧
              -- its fixed point `v` is the unique fixed point and the unique remainder in `𝒵`
              ∃ v ∈ Z, microPsi ε Q F F₀ hU v = v ∧
                (∀ w ∈ Z, microPsi ε Q F F₀ hU w = w → w = v) ∧
                (∀ w ∈ Z, IsIPSolutionX ε Q (fIni ω) (F + w) ↔ w = v) ∧
                -- `F_{≤N} + v` is the unique solution in `𝒳²` of the interaction-picture equation
                (∀ G : PathPair d L s hs T, IsIPSolutionX ε Q (fIni ω) G ↔ G = F + v) ∧
                -- it yields the unique solution of (qNLS)
                ∃ f : Fin 2 → ℝ → Sobolev d L s hs,
                  (∀ (η : Fin 2) (t : Icc (0 : ℝ) T),
                    f η t = Sobolev.expILaplacian t ((F + v) η t)) ∧
                  IsQNLSSolution ε Q T (fIni ω) f ∧
                  ∀ g, IsQNLSSolution ε Q T (fIni ω) g → ∀ η, EqOn (g η) (f η) (Icc 0 T) := by
  obtain ⟨_Λ₁, _hΛ₁, Λ₇, hΛ₇, δ₇, hδ₇, H7⟩ :=
    WaveTurbulence.normEstimatesOnOperator hd hs hβ Q hQint hQlip M hR hMb hM
  obtain ⟨δ₃, hδ₃, H3⟩ :=
    WaveTurbulence.dysonHighProbabilityEstimate hd hβ Q hQint hQlip M hR hMb hM
  obtain ⟨Λ₃, hΛ₃, H3⟩ := H3 s hs
  obtain ⟨C₀, hC₀, hC₀b⟩ := Sobolev.exists_norm_signedOperatorHs_le hs
  obtain ⟨BQ, hBQdef⟩ : ∃ BQ : ℝ, BQ = ‖Q 0‖ + ‖Q 1‖ := ⟨_, rfl⟩
  have hBQ0 : 0 ≤ BQ := by rw [hBQdef]; positivity
  have hQ : ∀ η, ‖Q η‖ ≤ BQ := fun η ↦ by
    rw [hBQdef]
    fin_cases η
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · exact le_add_of_nonneg_left (norm_nonneg _)
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ : ℝ, Λ = max (max Λ₃ Λ₇) 1 := ⟨_, rfl⟩
  have hΛ1 : 1 ≤ Λ := hΛdef ▸ le_max_right _ _
  have hΛ3 : Λ₃ ≤ Λ := hΛdef ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hΛ7 : Λ₇ ≤ Λ := hΛdef ▸ (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨δ₀, hδ₀def⟩ : ∃ δ₀ : ℝ, δ₀ = min (min δ₃ δ₇) (Real.exp (-1) / Λ) := ⟨_, rfl⟩
  have hδ₀0 : 0 < δ₀ := hδ₀def ▸ lt_min (lt_min hδ₃ hδ₇) (by positivity)
  have hδ₀3 : δ₀ ≤ δ₃ := hδ₀def ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hδ₀7 : δ₀ ≤ δ₇ := hδ₀def ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hδ₀Λ : δ₀ ≤ Real.exp (-1) / Λ := hδ₀def ▸ min_le_right _ _
  obtain ⟨q₀, hq₀def⟩ : ∃ q₀ : ℝ, q₀ = Λ * δ₀ := ⟨_, rfl⟩
  have hq₀0 : 0 < q₀ := by rw [hq₀def]; positivity
  have hq₀e : q₀ ≤ Real.exp (-1) := by
    calc q₀ = Λ * δ₀ := hq₀def
      _ ≤ Λ * (Real.exp (-1) / Λ) := mul_le_mul_of_nonneg_left hδ₀Λ (by linarith)
      _ = Real.exp (-1) := by field_simp
  have hexp : Real.exp (-1) ≤ 1 / 2 := by
    have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h2
  have hq₀4 : q₀ ≤ 1 / 2 := hq₀e.trans hexp
  have hlogq₀ : Real.log q₀ ≤ -1 :=
    (Real.log_le_log hq₀0 hq₀e).trans (le_of_eq (Real.log_exp (-1)))
  refine ⟨δ₀, hδ₀0, fun A hA ↦ ?_⟩
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = A + 2 := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hBdef]; linarith
  -- the exponents of the paper's proof: `a = κ = 2d + A + 3`, `α̃ = κ + 3a + 2 = 8d + 4A + 14`
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = 2 * d + A + 3 := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [hadef]; positivity
  set α : ℝ := 8 * d + 4 * A + 14 with hαdef
  have hα : α = a + 3 * a + 2 := by rw [hαdef, hadef]; ring
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ, γ = a + 5 * a + α + 3 := ⟨_, rfl⟩
  set cA : ℝ := 12 * (2 * d + A + 3) with hcAdef
  have hcA0 : 0 < cA := by rw [hcAdef]; positivity
  have hcAγ : cA * Real.log q₀ ≤ -γ := by
    have hγcA : γ ≤ cA := by
      rw [hγdef, hα, hcAdef, ← hadef]
      have : (3 : ℝ) ≤ a := by rw [hadef]; linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
      linarith
    have h1 : cA * Real.log q₀ ≤ cA * (-1) := mul_le_mul_of_nonneg_left hlogq₀ hcA0.le
    linarith
  refine fun δ hδ hδδ₀ ↦ ?_
  obtain ⟨L₃, -, H3⟩ := H3 B hB0 δ hδ (hδδ₀.trans hδ₀3)
  obtain ⟨L₇, -, H7⟩ := H7 B hB0 δ hδ (hδδ₀.trans hδ₀7)
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 2 * (1 + Λ) * (C₀ * BQ * δ₀) * ((5 * cA + 1) ^ 5 *
      (√Λ ^ 5 * q₀⁻¹)) + 2 * (1 + Λ) * (C₀ * BQ * δ₀) * (156 * (2 * √Λ + 1) ^ 3) +
      2 * (1 + Λ) * (C₀ * BQ * δ₀) * (780 * (2 * √Λ + 1) ^ 3) + Λ * q₀⁻¹ + 4 := ⟨_, rfl⟩
  have hK4 : 4 ≤ K := by
    have h1 : 0 ≤ 2 * (1 + Λ) * (C₀ * BQ * δ₀) * ((5 * cA + 1) ^ 5 * (√Λ ^ 5 * q₀⁻¹)) := by
      positivity
    have h2 : 0 ≤ 2 * (1 + Λ) * (C₀ * BQ * δ₀) * (156 * (2 * √Λ + 1) ^ 3) := by positivity
    have h3 : 0 ≤ 2 * (1 + Λ) * (C₀ * BQ * δ₀) * (780 * (2 * √Λ + 1) ^ 3) := by positivity
    have h4 : 0 ≤ Λ * q₀⁻¹ := by positivity
    rw [hKdef]
    linarith
  have hev := (contrAux_eventually_N hcA0 (by linarith : (0 : ℝ) < β)).and
    ((contrAux_eventually_rpow_neg_le (K := K) (c := 2) (by norm_num)
      (by norm_num : (0 : ℝ) < 1 / 2)).and (Filter.eventually_ge_atTop (max (max L₃ L₇) 1)))
  obtain ⟨L₈, hL₈⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max L₈ 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun L hL _ Ω _ P fIni hdata ↦ ?_⟩
  obtain ⟨⟨hN1, hNlog⟩, hKL, hLmax⟩ := hL₈ L ((le_max_left _ _).trans hL)
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hLmax
  have hL0 : 0 < L := by linarith
  have hLL₃ : L₃ ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hLmax
  have hLL₇ : L₇ ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hLmax
  have hm2 : 0 ≤ L ^ (-2 : ℝ) := by positivity
  have := (hdata.hasGaussianLaw 0).isProbabilityMeasure
  have H3L := H3 L hLL₃ P fIni hdata
  obtain ⟨-, -, H7L⟩ := H7 L hLL₇ ⌊cA * Real.log L⌋₊ hN1 hNlog P fIni hdata
  have hxy : 2 * L ^ (-B) ≤ L ^ (-A) := by
    have e : L ^ (-B) = L ^ (-A) * L ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hL0, hBdef]; ring_nf
    rw [e]
    have h4 : 4 * L ^ (-2 : ℝ) ≤ K * L ^ (-2 : ℝ) := mul_le_mul_of_nonneg_right hK4 hm2
    have h2 : 2 * L ^ (-2 : ℝ) ≤ 1 := by linarith
    have hA0 : 0 ≤ L ^ (-A) := Real.rpow_nonneg hL0.le (-A)
    calc 2 * (L ^ (-A) * L ^ (-2 : ℝ)) = L ^ (-A) * (2 * L ^ (-2 : ℝ)) := by ring
      _ ≤ L ^ (-A) * 1 := mul_le_mul_of_nonneg_left h2 hA0
      _ = L ^ (-A) := mul_one _
  obtain ⟨E, hEm, hEP, hE⟩ := flowerContraction_good_event P _ _ H3L H7L (by positivity) hxy
  refine ⟨E, hEm, hEP, fun ω hω ↦ ?_⟩
  obtain ⟨hω3, hω7⟩ := hE ω hω
  simp only [mem_ofPred_eq, not_not] at hω7
  obtain ⟨hz, hLm⟩ := hω7
  simp only [mem_ofPred_eq, not_exists, not_and, not_lt] at hω3
  refine ⟨hz, ?_⟩
  have hε0 : 0 < L ^ (-1 / β) := Real.rpow_pos_of_pos hL0 _
  have hqq₀ : Λ * δ ≤ q₀ := hq₀def ▸ mul_le_mul_of_nonneg_left hδδ₀ (by linarith)
  have hqN : (Λ * δ) ^ ⌊cA * Real.log L⌋₊ ≤ q₀⁻¹ * L ^ (-γ) := by
    refine (contrAux_pow_floor_le (by positivity) hqq₀ hq₀0 (by linarith) hL1).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 hcAγ) (by positivity)
  have hNb : ((⌊cA * Real.log L⌋₊ : ℕ) : ℝ) + 1 ≤ (5 * cA + 1) * L ^ (1 / 5 : ℝ) := by
    have hlog0 : 0 ≤ cA * Real.log L := mul_nonneg hcA0.le (Real.log_nonneg hL1)
    have h1 : ((⌊cA * Real.log L⌋₊ : ℕ) : ℝ) ≤ cA * Real.log L := Nat.floor_le hlog0
    have h2 := contrAux_log_le hcA0.le hL1
    linarith
  -- the inputs with the exponents `2a` (Corollary 3.17 at `A + 2`) and `κ = a` (the operator
  -- bounds of `normEstimatesOnOperator` at `A + 2`)
  have he3 : (3 * d + 2 * B : ℝ) ≤ 2 * a := by
    rw [hBdef, hadef]
    linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hκ : (d : ℝ) + (2 * d + B + 2) / (5 * d + 2) ≤ a := by
    rw [hadef, hBdef]
    have := operatorPower_exponent_le hd (A := A + 2) (by linarith)
    linarith
  have hω3' : ∀ (η : Fin 2) (j : ℕ), (2 * j : ℝ) ≤ |Real.log (L ^ (-1 / β))| ^ 3 →
      ∀ τ ∈ Icc (0 : ℝ) (δ * (L ^ (-1 / β))⁻¹),
        hsNormSq s (dysonCoeff (L ^ (-1 / β)) Q (fIni ω) j η τ) ≤
          ENNReal.ofReal (Λ₃ * (Λ₃ * δ) ^ (2 * j) * L ^ (2 * a)) := by
    intro η j hj τ hτ
    refine (hω3 η j hj τ hτ).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 he3) (by positivity)
  have hLm' : ∀ m : ℕ, 1 ≤ m → m ≤ ⌊cA * Real.log L⌋₊ →
      ‖flowerLinearX (L ^ (-1 / β)) Q (dysonPartialSumX hs (L ^ (-1 / β)) Q (fIni ω) hz
        ⌊cA * Real.log L⌋₊ (δ * (L ^ (-1 / β))⁻¹)) ^ m‖ ≤ Λ₇ * (Λ₇ * δ) ^ m * L ^ a := by
    intro m hm1 hmN
    refine (hLm m hm1 hmN).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 hκ) (by positivity)
  obtain ⟨hLN, hball, hlip⟩ := flowerContraction_numerics hL1 hΛ1 hq₀0 (by positivity) hδ.le hδδ₀
    hC₀.le hBQ0 hcA0.le ha0 ha0 hα hγdef hqN hNb (hKdef ▸ hKL)
  have hLπ : 1 ≤ 2 * Real.pi * L :=
    hL1.trans (le_mul_of_one_le_left (by linarith) (by linarith [Real.two_le_pi]))
  exact microscopic_contraction_of_sample (L ^ (-1 / β)) Q (fIni ω) hz hN1 hε0 rfl hδ
    (hqq₀.trans (by linarith)) hL1 hΛ1 hΛ₃ hΛ3 hΛ₇ hΛ7 hC₀.le (by positivity) rfl
    (fun η t f ↦ hC₀b L hLπ _ Q η 1 t f) hQ hNlog hω3' hLm' hLN hball hlip

end WaveTurbulence
