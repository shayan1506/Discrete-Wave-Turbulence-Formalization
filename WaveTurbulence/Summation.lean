/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Summability of products over finite tuples

If `a₀, …, a_{m-1} : X → ℝ` are nonnegative and summable, then so is
`p ↦ ∏ i, a i (p i)` on `Fin m → X`. This is the absolute-convergence estimate behind the
multilinear Fourier convolutions of the paper (e.g. the quintic operator `C_η^ι` of
Definition 2.1). We also record
the value `∑_p ∏_i a_i(p_i) = ∏_i ∑_x a_i(x)` and the fibrewise `ℓ¹` bound
`∑_c ‖∑_{g b = c} H b‖ ≤ ∑_b ‖H b‖`.
-/

@[expose] public section

namespace WaveTurbulence

theorem summable_prod_pi_of_nonneg {X : Type*} :
    ∀ (m : ℕ) (a : Fin m → X → ℝ), (∀ i x, 0 ≤ a i x) → (∀ i, Summable (a i)) →
      Summable (fun p : Fin m → X ↦ ∏ i, a i (p i))
  | 0, _, _, _ => .of_finite
  | m + 1, a, h0, hs => by
    rw [← (Fin.consEquiv fun _ : Fin (m + 1) ↦ X).summable_iff]
    have := (hs 0).mul_of_nonneg
      (summable_prod_pi_of_nonneg m (fun i ↦ a i.succ) (fun i x ↦ h0 _ x) (fun i ↦ hs _))
      (fun x ↦ h0 0 x) (fun q ↦ Finset.prod_nonneg fun i _ ↦ h0 _ _)
    convert this using 2 with q
    simp [Fin.prod_univ_succ, Fin.consEquiv]

theorem hasSum_prod_pi_of_nonneg {X : Type*} (m : ℕ) :
    ∀ (a : Fin m → X → ℝ), (∀ i x, 0 ≤ a i x) → (∀ i, Summable (a i)) →
      HasSum (fun p : Fin m → X ↦ ∏ i, a i (p i)) (∏ i, ∑' x, a i x) := by
  induction m with
  | zero => intro a _ _; simp
  | succ m ih =>
    intro a h0 hs
    have hIH := ih (fun i ↦ a i.succ) (fun i x ↦ h0 _ x) (fun i ↦ hs _)
    have hsum : Summable fun x : X × (Fin m → X) ↦ a 0 x.1 * ∏ i : Fin m, a i.succ (x.2 i) :=
      Summable.mul_of_nonneg (f := a 0) (g := fun q : Fin m → X ↦ ∏ i : Fin m, a i.succ (q i))
        (hs 0) hIH.summable (fun x ↦ h0 0 x) (fun q ↦ Finset.prod_nonneg fun i _ ↦ h0 _ _)
    have hmul : HasSum (fun x : X × (Fin m → X) ↦ a 0 x.1 * ∏ i : Fin m, a i.succ (x.2 i))
        ((∑' x, a 0 x) * ∏ i : Fin m, ∑' x, a i.succ x) :=
      HasSum.mul (f := a 0) (g := fun q : Fin m → X ↦ ∏ i : Fin m, a i.succ (q i))
        (hs 0).hasSum hIH hsum
    have hfun : (fun x : X × (Fin m → X) ↦ a 0 x.1 * ∏ i : Fin m, a i.succ (x.2 i)) =
        (fun p : Fin (m + 1) → X ↦ ∏ i, a i (p i)) ∘ (Fin.consEquiv fun _ ↦ X) := by
      ext ⟨x, q⟩
      simp [Fin.prod_univ_succ, Fin.consEquiv]
    rw [hfun] at hmul
    rw [Fin.prod_univ_succ]
    exact (Fin.consEquiv _).hasSum_iff.mp hmul

/-- Fibrewise `ℓ¹` bound: summing a norm-summable family over the fibres of a map `g` and then
over the base does not increase the `ℓ¹` norm. -/
theorem summable_norm_tsum_fiberwise {β γ E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (g : β → γ) {H : β → E} (hH : Summable fun b ↦ ‖H b‖) :
    Summable (fun c ↦ ‖∑' b : g ⁻¹' {c}, H b‖) ∧
      ∑' c, ‖∑' b : g ⁻¹' {c}, H b‖ ≤ ∑' b, ‖H b‖ := by
  have hN := hH.hasSum.tsum_fiberwise g
  have hle : ∀ c, ‖∑' b : g ⁻¹' {c}, H b‖ ≤ ∑' b : g ⁻¹' {c}, ‖H b‖ :=
    fun c ↦ norm_tsum_le_tsum_norm (hH.subtype _)
  have hs : Summable (fun c ↦ ‖∑' b : g ⁻¹' {c}, H b‖) :=
    hN.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  exact ⟨hs, (hs.tsum_le_tsum hle hN.summable).trans hN.tsum_eq.le⟩

end WaveTurbulence
