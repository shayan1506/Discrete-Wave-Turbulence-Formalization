/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.FlowerMoments
public import WaveTurbulence.FlowerKernelFTC
public import WaveTurbulence.HyperLyapunov

/-!
# Higher moments of the flower kernel sums (abstract part)

The higher-moment step at the end of the proof of Proposition 3.24 (flower-kernel estimate): the
flower kernel sums are polynomials of bounded degree in the Gaussian initial data, so Gaussian
hypercontractivity (Lemma A.2) bounds their higher moments by their second moments.

* `momAux_rpow_iSup_le_tsum`: `(sup_{k,z} a_{k,z})^p ≤ ∑_{k,z} a_{k,z}^p`;
* `flowerKernel_lintegral_rpow_iSup_le`: hypercontractivity at the real exponent `p`, the support
  `|k - z| ≤ nR` and the second moments give `E (sup_{k,z} |Y_{k,z}|)^p ≤
  |B| ∑_z ((p+1)^n σ² q(z)²)^{p/2}`;
* `momAux_markov`: Markov's inequality with a measurable majorant.

Helpers carry the prefix `momAux_`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory Set

set_option autoImplicit false

namespace WaveTurbulence

/-- `(sup_{k,z} a)^p ≤ ∑_k ∑_z a^p` in `[0,∞]`. -/
theorem momAux_rpow_iSup_le_tsum {K Z : Type*} (a : K → Z → ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    (⨆ (k : K) (z : Z), a k z) ^ p ≤ ∑' k, ∑' z, a k z ^ p := by
  set S := ∑' k, ∑' z, a k z ^ p
  have h : (⨆ (k : K) (z : Z), a k z) ≤ S ^ p⁻¹ := iSup₂_le fun k z ↦
    (ENNReal.le_rpow_inv_iff hp).2 ((ENNReal.le_tsum (f := fun z ↦ a k z ^ p) z).trans
      (ENNReal.le_tsum (f := fun k ↦ ∑' z, a k z ^ p) k))
  calc (⨆ (k : K) (z : Z), a k z) ^ p ≤ (S ^ p⁻¹) ^ p := ENNReal.rpow_le_rpow h hp.le
    _ = S := ENNReal.rpow_inv_rpow hp.ne' S

/-- The number of `k` with `k - z ∈ B` is `|B|`. -/
theorem momAux_tsum_indicator {d : ℕ} (B : Finset (Fin d → ℤ)) (z : Fin d → ℤ) :
    ∑' k : Fin d → ℤ, (if k - z ∈ B then (1 : ℝ≥0∞) else 0) = B.card := by
  have e : ∑' k : Fin d → ℤ, (if k - z ∈ B then (1 : ℝ≥0∞) else 0) =
      ∑' x : Fin d → ℤ, (if x ∈ B then (1 : ℝ≥0∞) else 0) := by
    refine ((Equiv.addRight z).tsum_eq (fun k ↦ if k - z ∈ B then
      (1 : ℝ≥0∞) else 0)).symm.trans (tsum_congr fun x ↦ ?_)
    simp
  rw [e, tsum_eq_sum (s := B) fun x hx ↦ ite_eq_right hx, Finset.sum_ite_mem, Finset.inter_self,
    Finset.sum_const, nsmul_eq_mul, mul_one]

set_option linter.unusedVariables false in
/-- **Higher moments by hypercontractivity, abstract form**: if each `Y_{k,z}` is a.s. a
polynomial of degree `≤ n` in a centred Gaussian vector, `E|Y_{k,z}|² ≤ σ² q(z)²` for
`k - z ∈ B`, and `Y_{k,z} = 0` a.s. for `k - z ∉ B`, then
`E (sup_{k,z} |Y_{k,z}|)^p ≤ |B| ∑_z ((p+1)^n σ² q(z)²)^{p/2}` for every real `p ≥ 2`. -/
theorem flowerKernel_lintegral_rpow_iSup_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {nM : ℕ}
    {X : Fin nM → Ω → ℝ} (hX : ProbabilityTheory.HasGaussianLaw (fun ω i ↦ X i ω) P)
    (hcent : ∀ i, ∫ ω, X i ω ∂P = 0) {d : ℕ} (B : Finset (Fin d → ℤ))
    (Y : (Fin d → ℤ) → (Fin d → ℤ) → Ω → ℂ) {n : ℕ} {p σ2 : ℝ} (hp : 2 ≤ p) (hσ : 0 ≤ σ2)
    (q : (Fin d → ℤ) → ℝ)
    (hpoly : ∀ k z, ∃ f ∈ Hyper.polyFns (Fin nM → ℝ) n, ∀ᵐ ω ∂P, Y k z ω = f fun i ↦ X i ω)
    (h2 : ∀ k z, k - z ∈ B → ∫ ω, ‖Y k z ω‖ ^ 2 ∂P ≤ σ2 * q z ^ 2)
    (hsupp : ∀ k z, k - z ∉ B → ∀ᵐ ω ∂P, Y k z ω = 0) :
    ∫⁻ ω, (⨆ (k : Fin d → ℤ) (z : Fin d → ℤ), ‖Y k z ω‖ₑ) ^ p ∂P ≤
      B.card * ∑' z, ENNReal.ofReal (((p + 1) ^ n * (σ2 * q z ^ 2)) ^ (p / 2)) := by
  have hp0 : 0 < p := by linarith
  set β : (Fin d → ℤ) → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal (((p + 1) ^ n * (σ2 * q z ^ 2)) ^ (p / 2)) with hβ
  have hXm : AEMeasurable (fun ω i ↦ X i ω) P := hX.aemeasurable
  have hmeas : ∀ k z, AEMeasurable (fun ω ↦ ‖Y k z ω‖ₑ ^ p) P := by
    intro k z
    obtain ⟨f, hf, hYf⟩ := hpoly k z
    have hc := (Hyper.continuous_polyBounded_of_mem hf).1
    exact (((hc.measurable.comp_aemeasurable hXm).congr
      (hYf.mono fun ω h ↦ h.symm)).enorm).pow_const p
  have hpt : ∀ k z, ∫⁻ ω, ‖Y k z ω‖ₑ ^ p ∂P ≤ if k - z ∈ B then β z else 0 := by
    intro k z
    by_cases hB : k - z ∈ B
    · rw [ite_eq_left hB]
      obtain ⟨f, hf, hYf⟩ := hpoly k z
      obtain ⟨hint, hle⟩ := Hyper.hyper_gaussian_family_rpow hp hX hcent hf
      have e1 : ∫⁻ ω, ‖Y k z ω‖ₑ ^ p ∂P =
          ENNReal.ofReal (∫ ω, ‖f fun i ↦ X i ω‖ ^ p ∂P) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω ↦ by positivity)]
        refine lintegral_congr_ae (hYf.mono fun ω h ↦ ?_)
        dsimp only
        rw [h, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
      have e2 : ∫ ω, ‖f fun i ↦ X i ω‖ ^ 2 ∂P = ∫ ω, ‖Y k z ω‖ ^ 2 ∂P :=
        integral_congr_ae (hYf.mono fun ω h ↦ by dsimp only; rw [h])
      rw [e1, hβ]
      refine ENNReal.ofReal_le_ofReal (hle.trans (Real.rpow_le_rpow ?_ ?_ (by linarith)))
      · exact mul_nonneg (by positivity) (integral_nonneg fun ω ↦ by positivity)
      · rw [e2]; exact mul_le_mul_of_nonneg_left (h2 k z hB) (by positivity)
    · rw [ite_eq_right hB]
      have h0 : ∀ᵐ ω ∂P, ‖Y k z ω‖ₑ ^ p = 0 := (hsupp k z hB).mono fun ω h ↦ by
        rw [h, enorm_zero, ENNReal.zero_rpow_of_pos hp0]
      rw [lintegral_congr_ae h0, lintegral_zero]
  calc ∫⁻ ω, (⨆ (k : Fin d → ℤ) (z : Fin d → ℤ), ‖Y k z ω‖ₑ) ^ p ∂P
      ≤ ∫⁻ ω, ∑' k, ∑' z, ‖Y k z ω‖ₑ ^ p ∂P :=
        lintegral_mono fun ω ↦ momAux_rpow_iSup_le_tsum _ hp0
    _ = ∑' k, ∑' z, ∫⁻ ω, ‖Y k z ω‖ₑ ^ p ∂P := by
        rw [lintegral_tsum fun k ↦ AEMeasurable.tsum fun z ↦ hmeas k z]
        exact tsum_congr fun k ↦ lintegral_tsum fun z ↦ hmeas k z
    _ ≤ ∑' k, ∑' z, (if k - z ∈ B then β z else 0) :=
        ENNReal.tsum_le_tsum fun k ↦ ENNReal.tsum_le_tsum fun z ↦ hpt k z
    _ = ∑' z, ∑' k, (if k - z ∈ B then (1 : ℝ≥0∞) else 0) * β z := by
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun z ↦ tsum_congr fun k ↦ ?_
        split_ifs <;> simp
    _ = B.card * ∑' z, β z := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun z ↦ ?_
        rw [ENNReal.tsum_mul_right, momAux_tsum_indicator]

/-- **Markov's inequality with a measurable majorant**: no measurability of `X`. -/
theorem momAux_markov {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {X V : Ω → ℝ≥0∞}
    (hV : AEMeasurable V P) (hXV : ∀ᵐ ω ∂P, X ω ≤ V ω) {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ⊤)
    {p : ℝ} (hp : 0 < p) :
    P {ω | c < X ω} ≤ (∫⁻ ω, V ω ^ p ∂P) / c ^ p := by
  have hcp : c ^ p ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hc) hc').ne'
  have hcp' : c ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp.le hc'
  refine (measure_mono_ae (hXV.mono fun ω hω h ↦ ?_)).trans
    (meas_ge_le_lintegral_div (hV.pow_const p) hcp hcp')
  exact ENNReal.rpow_le_rpow ((le_of_lt h).trans hω) hp.le

end WaveTurbulence
