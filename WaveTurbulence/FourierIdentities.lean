/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.WienerAlgebra
public import WaveTurbulence.SignedOperator
public import WaveTurbulence.FourierTreeFormula
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The Fourier product identity (1.2)

`fourierHat_prod`: in the library's convention (`𝕋_L^d = (ℝ/2πLℤ)^d`, `ℤ_L^d = L^{-1}ℤ^d`, and
`dx` of total mass `L^d`; see `WaveTurbulence.Fourier`), the product formula of eq. (1.2) holds as
displayed in the paper:
`\widehat{f₁⋯fₙ}(k) = L^{-d(n-1)/2} ∑_{k₁+⋯+kₙ=k} ∏ f̂ᵢ(kᵢ)` for `n ≥ 1` continuous functions
with summable Fourier transforms.

The Fourier pair itself is `Torus.fourierHat` with inversion `Torus.hasSum_fourier_inversion`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate Real
open MeasureTheory Finset

namespace WaveTurbulence

open Torus

/-! ### Products of absolutely convergent series in a Banach algebra -/

universe u in
theorem hasSum_pi_prod_ring {R : Type*} [NormedCommRing R] [NormOneClass R] [CompleteSpace R]
    (m : ℕ) : ∀ {X : Fin m → Type u} (f : ∀ i, X i → R), (∀ i, Summable fun y ↦ ‖f i y‖) →
      HasSum (fun x : ∀ i, X i ↦ ∏ i, f i (x i)) (∏ i, ∑' y, f i y) := by
  induction m with
  | zero => intro X f _; simp
  | succ m ih =>
    intro X f hf
    have hIH := ih (X := fun i : Fin m ↦ X i.succ) (fun i : Fin m ↦ f i.succ) (fun i ↦ hf i.succ)
    set g : (∀ i : Fin m, X i.succ) → R := fun q ↦ ∏ i, f i.succ (q i) with hg
    have hnorm : Summable fun q ↦ ‖g q‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ Finset.norm_prod_le _ _)
        ?_
      exact summable_prod_pi_dep (X := fun i : Fin m ↦ X i.succ) (fun i y ↦ ‖f i.succ y‖)
        (fun _ _ ↦ norm_nonneg _) (fun i ↦ hf i.succ)
    have hsum : Summable fun x : X 0 × (∀ i : Fin m, X i.succ) ↦ f 0 x.1 * g x.2 :=
      summable_mul_of_summable_norm (hf 0) hnorm
    have hIH' : HasSum g (∏ i : Fin m, ∑' y, f i.succ y) := hIH
    have hmul := HasSum.mul (hf 0).of_norm.hasSum hIH' hsum
    have hfun : (fun x : X 0 × (∀ i : Fin m, X i.succ) ↦ f 0 x.1 * g x.2)
        = (fun x : ∀ i, X i ↦ ∏ i, f i (x i)) ∘ (Fin.consEquiv X) := by
      ext ⟨x, q⟩
      simp [hg, Fin.prod_univ_succ, Fin.consEquiv]
    rw [hfun] at hmul
    rw [Fin.prod_univ_succ]
    exact (Fin.consEquiv X).hasSum_iff.mp hmul

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]

namespace Torus

omit hL in
theorem mFourier_sum {ι : Type*} (s : Finset ι) (p : ι → Fin d → ℤ) :
    mFourier (L := L) (∑ i ∈ s, p i) = ∏ i ∈ s, mFourier (L := L) (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mFourier_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih]
    ext x
    simp [mFourier_add]

/-- Fourier coefficients of a product of finitely many functions with summable coefficients:
`c_n(f₁⋯f_m) = ∑_{p₁+⋯+p_m = n} ∏ c_{pᵢ}(fᵢ)`. -/
theorem mFourierCoeff_prod {m : ℕ} (f : Fin m → C(Torus d L, ℂ))
    (hf : ∀ i, Summable (mFourierCoeff (f i))) (n : Fin d → ℤ) :
    mFourierCoeff (⇑(∏ i, f i)) n =
      ∑' p : {p : Fin m → Fin d → ℤ // ∑ i, p i = n}, ∏ i, mFourierCoeff (f i) (p.1 i) := by
  -- the product of the Fourier series
  have hser : HasSum (fun p : Fin m → Fin d → ℤ ↦ ∏ i, mFourierCoeff (f i) (p i) • mFourier (p i))
      (∏ i, f i) := by
    have h := hasSum_pi_prod_ring m (X := fun _ : Fin m ↦ Fin d → ℤ)
      (fun i k ↦ mFourierCoeff (f i) k • mFourier (L := L) k)
      (fun i ↦ by simpa only [norm_smul, mFourier_norm, mul_one] using (hf i).norm)
    convert h using 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact ((hasSum_mFourier_series_of_summable (hf i)).tsum_eq).symm
  have hterm : ∀ p : Fin m → Fin d → ℤ, ∏ i, mFourierCoeff (f i) (p i) • mFourier (L := L) (p i) =
      (∏ i, mFourierCoeff (f i) (p i)) • mFourier (∑ i, p i) := by
    intro p
    rw [mFourier_sum, Finset.prod_smul]
  simp_rw [hterm] at hser
  have hnorm : Summable fun p : Fin m → Fin d → ℤ ↦ ‖∏ i, mFourierCoeff (f i) (p i)‖ := by
    simp_rw [norm_prod]
    exact summable_prod_pi_dep (X := fun _ : Fin m ↦ Fin d → ℤ)
      (fun i k ↦ ‖mFourierCoeff (f i) k‖) (fun _ _ ↦ norm_nonneg _) fun i ↦ (hf i).norm
  have hfib := hser.tsum_fiberwise (fun p : Fin m → Fin d → ℤ ↦ ∑ i, p i)
  have hfib' : HasSum (fun n : Fin d → ℤ ↦ (∑' p : {p : Fin m → Fin d → ℤ // ∑ i, p i = n},
      ∏ i, mFourierCoeff (f i) (p.1 i)) • mFourier n) (∏ i, f i) := by
    convert hfib using 2 with k
    have hsk : Summable fun b : ↥((fun p : Fin m → Fin d → ℤ ↦ ∑ i, p i) ⁻¹' {k}) ↦
        ∏ i, mFourierCoeff (f i) (b.1 i) := (hnorm.of_norm).subtype _
    rw [tsum_congr (β := ↥((fun p : Fin m → Fin d → ℤ ↦ ∑ i, p i) ⁻¹' {k}))
      (g := fun b ↦ (∏ i, mFourierCoeff (f i) (b.1 i)) • mFourier (L := L) k)
      fun b ↦ by rw [show (∑ i, b.1 i) = k from b.2], hsk.tsum_smul_const]
    rfl
  exact mFourierCoeff_of_hasSum hfib' n

/-- **Product formula** (eq. (1.2)) in the normalisation of eq. (1.1): for `m ≥ 1` functions with
summable Fourier transforms,
`\widehat{f₁⋯f_m}(k) = L^{-d(m-1)/2} ∑_{k₁+⋯+k_m = k} ∏ f̂ᵢ(kᵢ)`. -/
theorem fourierHat_prod {m : ℕ} (hm : 1 ≤ m) (f : Fin m → C(Torus d L, ℂ))
    (hf : ∀ i, Summable (fourierHat (f i))) (n : Fin d → ℤ) :
    fourierHat (∏ i, f i) n = ((L : ℂ) ^ ((d : ℂ) / 2))⁻¹ ^ (m - 1) *
      ∑' p : {p : Fin m → Fin d → ℤ // ∑ i, p i = n}, ∏ i, fourierHat (f i) (p.1 i) := by
  have hf' : ∀ i, Summable (mFourierCoeff (f i)) := fun i ↦ (summable_fourierHat_iff _).mp (hf i)
  set c : ℂ := (L : ℂ) ^ ((d : ℂ) / 2) with hc
  have hc0 : c ≠ 0 := cpow_half_ne_zero
  rw [fourierHat_eq_mFourierCoeff, mFourierCoeff_prod f hf' (-n)]
  simp only [fourierHat_eq_mFourierCoeff, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [tsum_mul_left]
  -- reindex `p ↦ -p` between the fibres over `-n` and `n`
  let e : {p : Fin m → Fin d → ℤ // ∑ i, p i = n} ≃ {p : Fin m → Fin d → ℤ // ∑ i, p i = -n} :=
    (Equiv.neg _).subtypeEquiv fun p ↦ by
      simp only [Equiv.neg_apply, Pi.neg_apply, Finset.sum_neg_distrib, neg_inj]
  rw [← e.tsum_eq]
  have hpow : c⁻¹ ^ (m - 1) * c ^ m = c := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc0, one_pow,
      one_mul]
  rw [← mul_assoc, hpow]
  rfl

end Torus

end WaveTurbulence
