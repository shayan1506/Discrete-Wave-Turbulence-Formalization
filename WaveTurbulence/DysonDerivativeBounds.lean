/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.DysonTimeDerivative
public import WaveTurbulence.HolderFive

/-!
# Auxiliary bounds for the time derivatives of the Dyson iterates

Lattice counts, measurability and the zeroth-order bound used in `DysonDerivative.lean` to bound
the moments of the time derivatives of the Dyson iterates (a library step towards Corollary 3.17;
these bounds are not stated in the paper).

* `card_boxF_le`, `card_Pset_le`: `|{k₁+⋯+k₅ = k, k_a in the boxes}| ≤ |box_n|^4`;
* `aestronglyMeasurable_fourierHat_signedDysonCoeff`;
* `integral_sq_fourierHat_signedDysonCoeff_zero_le`: `E|\widehat{F_0^{η,ι}}(s,k)|² ≤ B_M`;
* `prod_le_sum_pow_five`: `∏_{i<5} a_i ≤ ∑_i a_i^5` for `a_i ≥ 0`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open MeasureTheory ProbabilityTheory Finset Torus LabelledTree WienerAlgebra Hyper
open scoped ComplexConjugate

variable {d : ℕ}

/-! ### Lattice counts -/

theorem card_Icc_neg_self {x : ℤ} (hx : 0 ≤ x) : ((Icc (-x) x).card : ℝ) = 2 * x + 1 := by
  rw [Int.card_Icc]
  have h0 : 0 ≤ x + 1 - -x := by omega
  rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
  push_cast
  ring

theorem card_boxF_le {c : ℤ} (hc : 0 ≤ c) (r : ℕ) :
    ((boxF (d := d) c r).card : ℝ) ≤ ((4 * r + 1 : ℝ) * (2 * c + 1)) ^ d := by
  unfold boxF
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow,
    card_Icc_neg_self (by positivity)]
  have hr : (1 : ℝ) ≤ 4 * r + 1 := by have := (Nat.cast_nonneg r : (0 : ℝ) ≤ r); linarith
  have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
  apply pow_le_pow_left₀ (by positivity)
  push_cast
  nlinarith

theorem boxF_mono {c : ℤ} (hc : 0 ≤ c) {r r' : ℕ} (h : r ≤ r') :
    boxF (d := d) c r ⊆ boxF c r' := by
  intro p hp
  simp only [boxF, Fintype.mem_piFinset, mem_Icc] at hp ⊢
  have hle : ((4 * r + 1 : ℕ) : ℤ) * c ≤ ((4 * r' + 1 : ℕ) : ℤ) * c :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 4 * r + 1 ≤ 4 * r' + 1)) hc
  exact fun i ↦ ⟨by linarith [(hp i).1], by linarith [(hp i).2]⟩

theorem card_Pset_le {c : ℤ} (hc : 0 ≤ c) {n : ℕ} {m : Fin 5 → ℕ} (hm : ∀ i, m i ≤ n)
    (k : Fin d → ℤ) : (Pset c m k).card ≤ (boxF (d := d) c n).card ^ 4 := by
  set φ : (Fin 5 → Fin d → ℤ) → (Fin 4 → Fin d → ℤ) := fun p i ↦ p (Fin.castSucc i)
  have hmaps : ∀ p ∈ Pset c m k, φ p ∈ Fintype.piFinset fun _ : Fin 4 ↦ boxF (d := d) c n := by
    intro p hp
    have hp' := Fintype.mem_piFinset.mp (mem_filter.mp hp).1
    exact Fintype.mem_piFinset.mpr fun i ↦ boxF_mono hc (hm _) (hp' _)
  have hinj : Set.InjOn φ (Pset c m k) := by
    intro p hp q hq hpq
    have hps := (mem_filter.mp hp).2
    have hqs := (mem_filter.mp hq).2
    have hi : ∀ i : Fin 4, p (Fin.castSucc i) = q (Fin.castSucc i) := fun i ↦ congrFun hpq i
    rw [Fin.sum_univ_castSucc] at hps hqs
    have hlast : p (Fin.last 4) = q (Fin.last 4) := by
      have : ∑ i : Fin 4, p (Fin.castSucc i) = ∑ i : Fin 4, q (Fin.castSucc i) :=
        sum_congr rfl fun i _ ↦ hi i
      rw [this] at hps
      exact add_left_cancel (hps.trans hqs.symm)
    funext i
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · exact hlast
    · exact hi i
  calc (Pset c m k).card
      ≤ (Fintype.piFinset fun _ : Fin 4 ↦ boxF (d := d) c n).card :=
        card_le_card_of_injOn φ hmaps hinj
    _ = (boxF (d := d) c n).card ^ 4 := by
        rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]

/-! ### Elementary inequality -/

theorem prod_le_sum_pow_five (a : Fin 5 → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∏ i, a i ≤ ∑ i, a i ^ 5 := by
  obtain ⟨j, -, hj⟩ := exists_max_image univ a univ_nonempty
  calc ∏ i, a i ≤ ∏ _i : Fin 5, a j :=
        prod_le_prod₀ (fun i _ ↦ ha i) fun i _ ↦ hj i (mem_univ i)
    _ = a j ^ 5 := by rw [prod_const, card_univ, Fintype.card_fin]
    _ ≤ ∑ i, a i ^ 5 := single_le_sum (f := fun i ↦ a i ^ 5) (fun i _ ↦ pow_nonneg (ha i) 5)
          (mem_univ j)

/-! ### Measurability and the zeroth order -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {L : ℝ} [hL : Fact (0 < L)]
  {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ}

theorem aestronglyMeasurable_fourierHat_signedDysonCoeff (ε : ℝ) (Q : Fin 2 → Multiplier d)
    {R : ℝ} (hR : 0 < R) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M) (r : ℕ)
    (η : Fin 2) (ι : ℤˣ) {s : ℝ} (hs : 0 ≤ s) (k : Fin d → ℤ) :
    AEStronglyMeasurable (fun ω ↦ fourierHat (signedDysonCoeff ε Q (fIni ω) r η ι s) k) P := by
  have hae := ae_fourierHat_signedDysonCoeff_eq ε Q hR hM fIni hdata r η ι hs k
  have hc := (continuous_polyBounded_of_mem (polyF_mem (L := L) ε R Q r η ι s k)).1
  have hX := (hdata.hasGaussianLaw_modeFamily R).aemeasurable
  exact (hc.measurable.comp_aemeasurable hX).aestronglyMeasurable.congr
    (hae.mono fun ω h ↦ h.symm)

theorem integral_sq_fourierHat_signedDysonCoeff_zero_le (ε : ℝ) (Q : Fin 2 → Multiplier d)
    {BM : ℝ} (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM) (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M) (η : Fin 2)
    (ι : ℤˣ) (s : ℝ) (k : Fin d → ℤ) :
    ∫ ω, ‖fourierHat (signedDysonCoeff ε Q (fIni ω) 0 η ι s) k‖ ^ 2 ∂P ≤ BM := by
  set q : Fin d → ℤ := if ι = 1 then k else -k with hq
  have hnorm : ∀ ω, ‖fourierHat (signedDysonCoeff ε Q (fIni ω) 0 η ι s) k‖ =
      ‖fourierHat (fIni ω η) q‖ := by
    intro ω
    rw [signedDysonCoeff, dysonCoeff_zero, hq]
    by_cases hι : ι = 1
    · simp [hι, signConjugate_one]
    · rw [show signConjugate ι (fIni ω η) = conjugate (fIni ω η) by
          simp [signConjugate, hι], WienerAlgebra.fourierHat_conj, Complex.norm_conj]
      simp [hι]
  simp_rw [hnorm]
  have hint : Integrable (fun ω ↦ fourierHat (fIni ω η) q * conj (fourierHat (fIni ω η) q)) P :=
    integrable_comp_of_polyBounded (hdata.hasGaussianLaw_mode q η)
      (F := fun z ↦ z * conj z) (by fun_prop)
      ((PolyBounded.of_norm_le 1 fun z ↦ by simp).mul
        (PolyBounded.of_norm_le 1 fun z ↦ by simp))
  have hre : ∀ ω, ‖fourierHat (fIni ω η) q‖ ^ 2 =
      (fourierHat (fIni ω η) q * conj (fourierHat (fIni ω η) q)).re := fun ω ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simp_rw [hre]
  have h1 := Complex.reCLM.integral_comp_comm hint
  simp only [Complex.reCLM_apply] at h1
  rw [h1, hdata.integral_mul_conj q η]
  exact (Complex.re_le_norm _).trans (hMb η η _)

end WaveTurbulence
