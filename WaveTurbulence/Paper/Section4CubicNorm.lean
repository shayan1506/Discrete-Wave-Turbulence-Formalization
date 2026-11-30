/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.EffectiveTrilinear

/-!
# The cubic norm bound (4.1), with the `L¹` norms of `u` and `v`

Eq. (4.1) of the paper, which follows from eq. (1.9) and the bounds on `Q_ι^η`:
`‖𝓑(u,v,w)‖_{X_eff} ≤ Λ ‖u‖_{(L¹)³} ‖v‖_{(L¹)³} ‖w‖_{X_eff}`
`≤ Λ ‖u‖_{X_eff} ‖v‖_{X_eff} ‖w‖_{X_eff}`.

Objects (in the library's convention, as in `WaveTurbulence.Paper.Section4`):
* `𝓑` is the library's `effTri` (without the factor `(2π)^{-2d}`) on `B³` (`EffSpace`,
  `B = W^{1,∞} ∩ W^{1,1}`); it puts `u^η(ξ₁)` inside `Im` and agrees with the paper's `𝓑` on
  `X_eff` (real diagonal parts). The bound is proved on all of `B³`.
* `‖·‖_{X_eff}` is the maximum `B`-norm of `EffSpace`, as in `WaveTurbulence.Paper.Section4`.
* `‖u‖_{(L¹)³}` is `effL1Norm u`, the maximum of the `L¹` norms `∫ |u^⋆|` of the three
  components. The paper does not define the norm of `(L¹)³`; the maximum matches the norm of
  `X_eff`, and it makes the first inequality stronger than the sum would.
* `Λ = 12 (A + d K)` for a bound `|Q^η| ≤ A` and a common Lipschitz constant `K` of `Q⁰`, `Q¹`
  (sup norm on `(ℝ^d)^5`): `Λ` depends only on `d` and the `W^{1,∞}` bounds of `Q`, as the paper's
  convention for `Λ` says (end of Section 1.3).

The proof is that of `exists_norm_effTri_le` (`WaveTurbulence.EffectiveTrilinear`), which uses the
norms of `u` and `v` only through `∫ |u^⋆| ≤ ‖u‖` and `∫ |v^×| ≤ ‖v‖`. Every term of `𝓑^⋆` is, up
to `Im` (which does not increase the `B`-norm), a product `f(ξ) J(ξ)` of a component `f` of `w`
(or its conjugate) and a slice integral `J(ξ) = ∫∫ G(k_l(ξ₁,ξ₂,ξ)) a(ξ₁) b(ξ₂)`, where `G` is
`Q^η`, `conj Q¹` or `Q⁰ - conj Q¹` and `a`, `b` are components of `u`, `v` (reflected or
conjugated).
The product rule in `B` (`effAux_BB.mul`) gives `‖f J‖_B ≤ (sup |J| + d Lip J) ‖f‖_B`, and
`sup |J| ≤ sup |G| ‖a‖₁ ‖b‖₁`, `Lip J ≤ Lip G ‖a‖₁ ‖b‖₁` (`effAux_norm_sliceInt_le`,
`effAux_lipschitzWith_sliceInt`).

The printed display needs no further hypothesis: it holds for every `u, v, w ∈ X_eff` (indeed
`B³`) under the standing assumptions on `Q` (bounded and Lipschitz).
-/

@[expose] public section

noncomputable section

open scoped NNReal ComplexConjugate
open MeasureTheory

set_option autoImplicit false

namespace WaveTurbulence

variable {d : ℕ}

/-- `‖u‖_{(L¹)³}` for `u = ((u⁰, u¹), u^×) ∈ B³`: the maximum of the `L¹` norms of the three
components. -/
def effL1Norm (u : EffSpace d) : ℝ :=
  max (max (∫ x, ‖u.1 0 x‖) (∫ x, ‖u.1 1 x‖)) (∫ x, ‖u.2 x‖)

theorem effL1Norm_nonneg (u : EffSpace d) : 0 ≤ effL1Norm u :=
  (integral_nonneg fun _ ↦ norm_nonneg _).trans (le_max_right _ _)

theorem integral_norm_fst_le_effL1Norm (u : EffSpace d) (η : Fin 2) :
    ∫ x, ‖u.1 η x‖ ≤ effL1Norm u := by
  fin_cases η
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)

theorem integral_norm_snd_le_effL1Norm (u : EffSpace d) : ∫ x, ‖u.2 x‖ ≤ effL1Norm u :=
  le_max_right _ _

/-- `‖u‖_{(L¹)³} ≤ ‖u‖_{X_eff}`. -/
theorem effL1Norm_le_norm (u : EffSpace d) : effL1Norm u ≤ ‖u‖ :=
  max_le (max_le ((effAux_integral_norm_le _).trans (effAux_norm_fst_le u 0))
    ((effAux_integral_norm_le _).trans (effAux_norm_fst_le u 1)))
    ((effAux_integral_norm_le _).trans (norm_snd_le u))

/-- `‖𝓑^η(u,v,w)‖_B ≤ 12 (‖Q^η‖ + d K_η) α β ‖w‖` for `∫ |u^η|, ∫ |u^×| ≤ α` and
`∫ |v^×| ≤ β`: the proof of `effAux_BB_effDiagTri` with `α`, `β` in place of `‖u‖`, `‖v‖`. -/
theorem effAux_BB_effDiagTri_L1 (Q : Fin 2 → Multiplier d) (η : Fin 2) {Kη : ℝ≥0}
    (hK : LipschitzWith Kη fun p ↦ Q η p) {α β : ℝ} (u v w : EffSpace d)
    (hu : ∫ x, ‖u.1 η x‖ ≤ α) (hu' : ∫ x, ‖u.2 x‖ ≤ α) (hv' : ∫ x, ‖v.2 x‖ ≤ β) :
    effAux_BB (effDiagTri Q η u.toFun v.toFun w.toFun)
      (12 * ((‖Q η‖ + d * Kη) * α * β * ‖w‖)) := by
  have hw0 := norm_nonneg w
  have hα0 : 0 ≤ α := (integral_nonneg fun _ ↦ norm_nonneg _).trans hu'
  have hβ0 : 0 ≤ β := (integral_nonneg fun _ ↦ norm_nonneg _).trans hv'
  have ib := effAux_integrable_rc η v.2
  have hvb : ∫ x, ‖conj (crossOrient η v.2 (-x))‖ ≤ β := by
    rw [integral_norm_conj_comp_neg, integral_norm_crossOrient]
    exact hv'
  have hJ : ∀ a : (Fin d → ℝ) → ℂ, Integrable a → ∫ x, ‖a x‖ ≤ α → ∀ l : Fin 6,
      (∀ ξ, ‖sliceInt (Q η) l a (fun x ↦ conj (crossOrient η v.2 (-x))) ξ‖ ≤
        ‖Q η‖ * α * β) ∧
      LipschitzWith (Kη * α.toNNReal * β.toNNReal)
        (sliceInt (Q η) l a (fun x ↦ conj (crossOrient η v.2 (-x)))) :=
    fun a ha hau l ↦ ⟨fun ξ ↦ effAux_norm_sliceInt_le (Q η).norm_coe_le_norm l ha ib hau hvb ξ,
      effAux_lipschitzWith_sliceInt hK l ha ib (α := α.toNNReal) (β := β.toNNReal)
        (by rwa [Real.coe_toNNReal _ hα0]) (by rwa [Real.coe_toNNReal _ hβ0])⟩
  set M := (‖Q η‖ + d * Kη) * α * β * ‖w‖ with hM
  have hfin : (‖Q η‖ * α * β + d * ((Kη * α.toNNReal * β.toNNReal : ℝ≥0) : ℝ)) * ‖w‖ = M := by
    rw [hM, NNReal.coe_mul, NNReal.coe_mul, Real.coe_toNNReal _ hα0, Real.coe_toNNReal _ hβ0]
    ring
  have h01 : ∀ l ∈ ({0, 1} : Finset (Fin 6)), effAux_BB (fun ξ ↦ w.1 η ξ *
      (((sliceInt (Q η) l (fun x ↦ conj (crossOrient η u.2 (-x)))
        (fun x ↦ conj (crossOrient η v.2 (-x))) ξ).im : ℝ) : ℂ)) M := by
    intro l _
    obtain ⟨hb, hl⟩ := hJ _ (effAux_integrable_rc η u.2)
      (by rw [integral_norm_conj_comp_neg, integral_norm_crossOrient]; exact hu') l
    refine (effAux_BB.mul hw0 (w.1 η).memW1InfW11 ?_
      (fun ξ ↦ (effAux_norm_ofReal_im_le _).trans (hb ξ))
      (effAux_lipschitzWith_ofReal_im hl)).mono hfin.le
    rw [BSpace.bNorm_coe]
    exact ENNReal.ofReal_le_ofReal (effAux_norm_fst_le w η)
  have h2 : ∀ l ∈ ({2, 3, 4, 5} : Finset (Fin 6)), effAux_BB (fun ξ ↦
      (((conj (crossOrient η w.2 ξ) *
        sliceInt (Q η) l (u.1 η) (fun x ↦ conj (crossOrient η v.2 (-x))) ξ).im : ℝ) : ℂ)) M := by
    intro l _
    obtain ⟨hb, hl⟩ := hJ _ (effAux_integrable (u.1 η)) hu l
    obtain ⟨hcm, hcn⟩ := effAux_bNorm_conj_crossOrient η w.2
    refine ((effAux_BB.mul hw0 hcm ?_ hb hl).mono hfin.le).ofReal_im
    rw [hcn]
    exact ENNReal.ofReal_le_ofReal (norm_snd_le w)
  have h := ((effAux_BB.sum _ h01).add (effAux_BB.sum _ h2)).const_mul 2
  refine (h.congr fun ξ ↦ ?_).mono (le_of_eq ?_)
  · exact (effAux_effDiagTri_eq Q η (u := u.toFun) (v := v.toFun) (w := w.toFun)
      (effAux_integrable (u.1 η)) (effAux_integrable u.2) (effAux_integrable v.2) ξ).symm
  · have c1 : ({0, 1} : Finset (Fin 6)).card = 2 := rfl
    have c2 : ({2, 3, 4, 5} : Finset (Fin 6)).card = 4 := rfl
    rw [c1, c2]
    norm_num
    ring

/-- `‖𝓑^×(u,v,w)‖_B ≤ 6 (‖Q⁰‖ + ‖Q¹‖ + d (K₀ + K₁)) α β ‖w‖` for `∫ |u^⋆| ≤ α` and
`∫ |v^×| ≤ β`: the proof of `effAux_BB_effCrossTri` with `α`, `β` in place of `‖u‖`, `‖v‖`. -/
theorem effAux_BB_effCrossTri_L1 (Q : Fin 2 → Multiplier d) {K₀ K₁ : ℝ≥0}
    (hK₀ : LipschitzWith K₀ fun p ↦ Q 0 p) (hK₁ : LipschitzWith K₁ fun p ↦ Q 1 p)
    {α β : ℝ} (u v w : EffSpace d) (hu : ∀ η, ∫ x, ‖u.1 η x‖ ≤ α) (hu' : ∫ x, ‖u.2 x‖ ≤ α)
    (hv' : ∫ x, ‖v.2 x‖ ≤ β) :
    effAux_BB (effCrossTri Q u.toFun v.toFun w.toFun)
      (6 * ((‖Q 0‖ + ‖Q 1‖ + d * (K₀ + K₁)) * α * β * ‖w‖)) := by
  have hw0 := norm_nonneg w
  have hα0 : 0 ≤ α := (integral_nonneg fun _ ↦ norm_nonneg _).trans hu'
  have hβ0 : 0 ≤ β := (integral_nonneg fun _ ↦ norm_nonneg _).trans hv'
  have ib := effAux_integrable_rcx v.2
  have hvb : ∫ x, ‖conj (v.2 (-x))‖ ≤ β := by
    rw [integral_norm_conj_comp_neg]
    exact hv'
  have hvb' : ∫ x, ‖conj (v.2 (-x))‖ ≤ (β.toNNReal : ℝ) := by
    rwa [Real.coe_toNNReal _ hβ0]
  have hu1' : ∀ η, ∫ x, ‖u.1 η x‖ ≤ (α.toNNReal : ℝ) := fun η ↦ by
    rw [Real.coe_toNNReal _ hα0]
    exact hu η
  set M := (‖Q 0‖ + ‖Q 1‖ + d * (K₀ + K₁)) * α * β * ‖w‖ with hM
  have hw1 : ∀ η, bNorm ⇑(w.1 η) ≤ ENNReal.ofReal ‖w‖ := fun η ↦ by
    rw [BSpace.bNorm_coe]
    exact ENNReal.ofReal_le_ofReal (effAux_norm_fst_le w η)
  have h01 : ∀ l ∈ ({0, 1} : Finset (Fin 6)), effAux_BB (fun ξ ↦ w.2 ξ *
      sliceInt (fun x ↦ Q 0 x - conj (Q 1 x)) l (fun x ↦ conj (u.2 (-x)))
        (fun x ↦ conj (v.2 (-x))) ξ) M := by
    intro l _
    have ia := effAux_integrable_rcx u.2
    have hua : ∫ x, ‖conj (u.2 (-x))‖ ≤ α := by
      rw [integral_norm_conj_comp_neg]
      exact hu'
    have hua' : ∫ x, ‖conj (u.2 (-x))‖ ≤ (α.toNNReal : ℝ) := by
      rwa [Real.coe_toNNReal _ hα0]
    refine (effAux_BB.mul (A := (‖Q 0‖ + ‖Q 1‖) * α * β)
      (C := (K₀ + K₁) * α.toNNReal * β.toNNReal) hw0 w.2.memW1InfW11 ?_
      (fun ξ ↦ effAux_norm_sliceInt_le (norm_sub_conj_bcf_le (Q 0) (Q 1)) l ia ib hua hvb ξ)
      (effAux_lipschitzWith_sliceInt (lipschitzWith_sub_conj hK₀ hK₁) l ia ib hua' hvb')).mono
      (le_of_eq ?_)
    · rw [BSpace.bNorm_coe]
      exact ENNReal.ofReal_le_ofReal (norm_snd_le w)
    · rw [hM, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_add, Real.coe_toNNReal _ hα0,
        Real.coe_toNNReal _ hβ0]
      ring
  have h2 : ∀ l ∈ ({2, 3, 4, 5} : Finset (Fin 6)), effAux_BB (fun ξ ↦
      w.1 1 ξ * sliceInt (Q 0) l (u.1 0) (fun x ↦ conj (v.2 (-x))) ξ -
        w.1 0 ξ * sliceInt (fun x ↦ conj (Q 1 x)) l (u.1 1) (fun x ↦ conj (v.2 (-x))) ξ) M := by
    intro l _
    have e0 := effAux_BB.mul (A := ‖Q 0‖ * α * β) (C := K₀ * α.toNNReal * β.toNNReal) hw0
      (w.1 1).memW1InfW11 (hw1 1)
      (fun ξ ↦ effAux_norm_sliceInt_le (Q 0).norm_coe_le_norm l (effAux_integrable (u.1 0)) ib
        (hu 0) hvb ξ)
      (effAux_lipschitzWith_sliceInt hK₀ l (effAux_integrable (u.1 0)) ib (hu1' 0) hvb')
    have e1 := effAux_BB.mul (A := ‖Q 1‖ * α * β) (C := K₁ * α.toNNReal * β.toNNReal) hw0
      (w.1 0).memW1InfW11 (hw1 0)
      (fun ξ ↦ effAux_norm_sliceInt_le (norm_conj_bcf_le (Q 1)) l (effAux_integrable (u.1 1))
        ib (hu 1) hvb ξ)
      (effAux_lipschitzWith_sliceInt (lipschitzWith_conj_comp hK₁) l (effAux_integrable (u.1 1))
        ib (hu1' 1) hvb')
    refine (e0.sub e1).mono (le_of_eq ?_)
    rw [hM, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_mul,
      Real.coe_toNNReal _ hα0, Real.coe_toNNReal _ hβ0]
    ring
  have h := ((effAux_BB.sum _ h01).add (effAux_BB.sum _ h2)).const_mul (-Complex.I)
  refine (h.congr fun ξ ↦ ?_).mono (le_of_eq ?_)
  · exact (effAux_effCrossTri_eq Q (u := u.toFun) (v := v.toFun) (w := w.toFun)
      (effAux_integrable (u.1 0)) (effAux_integrable (u.1 1)) (effAux_integrable v.2) ξ).symm
  · have c1 : ({0, 1} : Finset (Fin 6)).card = 2 := rfl
    have c2 : ({2, 3, 4, 5} : Finset (Fin 6)).card = 4 := rfl
    rw [c1, c2]
    norm_num
    ring

/-- **Eq. (4.1)**, in the library's convention. Let `|Q^η(p)| ≤ A` and let `Q⁰`, `Q¹` be
`K`-Lipschitz. Then for every
`u, v, w ∈ B³` (in particular `X_eff`), with `Λ = 12 (A + d K)`,
`‖𝓑(u,v,w)‖_{X_eff} ≤ Λ ‖u‖_{(L¹)³} ‖v‖_{(L¹)³} ‖w‖_{X_eff}`
`≤ Λ ‖u‖_{X_eff} ‖v‖_{X_eff} ‖w‖_{X_eff}`, where `‖u‖_{(L¹)³} = effL1Norm u` is the maximum of
the `L¹` norms of the components. `Λ` depends only on `d`, `A` and `K`. The hypothesis `hQ` (each
`Q^η` Lipschitz) types `effTri` and follows from `hQK`. -/
theorem effective_cubic_norm_bound (Q : Fin 2 → Multiplier d)
    (hQ : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p) {A : ℝ} {K : ℝ≥0}
    (hQA : ∀ η p, ‖Q η p‖ ≤ A) (hQK : ∀ η, LipschitzWith K fun p ↦ Q η p)
    (u v w : EffSpace d) :
    ‖effTri Q hQ u v w‖ ≤ 12 * (A + d * K) * effL1Norm u * effL1Norm v * ‖w‖ ∧
      12 * (A + d * K) * effL1Norm u * effL1Norm v * ‖w‖ ≤
        12 * (A + d * K) * ‖u‖ * ‖v‖ * ‖w‖ := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hQA 0 0)
  have hQA' : ∀ η, ‖Q η‖ ≤ A := fun η ↦ (BoundedContinuousFunction.norm_le hA0).2 (hQA η)
  have hΛ : 0 ≤ 12 * (A + d * K) := by positivity
  have hα0 := effL1Norm_nonneg u
  have hβ0 := effL1Norm_nonneg v
  have hw0 := norm_nonneg w
  have hR : 0 ≤ effL1Norm u * effL1Norm v * ‖w‖ := by positivity
  have hu := integral_norm_fst_le_effL1Norm u
  have hu' := integral_norm_snd_le_effL1Norm u
  have hv' := integral_norm_snd_le_effL1Norm v
  refine ⟨?_, ?_⟩
  · rw [norm_prod_le_iff]
    refine ⟨(pi_norm_le_iff_of_nonneg (by positivity)).2 fun η ↦ ?_, ?_⟩
    · refine ((effAux_BB_effDiagTri_L1 Q η (hQK η) u v w (hu η) hu' hv').norm_mk_le _).trans ?_
      have h1 : ‖Q η‖ + d * K ≤ A + d * K := by linarith [hQA' η]
      have h2 := mul_le_mul_of_nonneg_right h1 hR
      linarith
    · refine ((effAux_BB_effCrossTri_L1 Q (hQK 0) (hQK 1) u v w hu hu' hv').norm_mk_le
        _).trans ?_
      have h1 : ‖Q 0‖ + ‖Q 1‖ + d * (K + K) ≤ 2 * (A + d * K) := by
        linarith [hQA' 0, hQA' 1]
      have h2 := mul_le_mul_of_nonneg_right h1 hR
      linarith
  · have h3 : 12 * (A + d * K) * effL1Norm u ≤ 12 * (A + d * K) * ‖u‖ :=
      mul_le_mul_of_nonneg_left (effL1Norm_le_norm u) hΛ
    have h4 : 12 * (A + d * K) * effL1Norm u * effL1Norm v ≤
        12 * (A + d * K) * ‖u‖ * ‖v‖ :=
      mul_le_mul h3 (effL1Norm_le_norm v) hβ0 (mul_nonneg hΛ (norm_nonneg u))
    exact mul_le_mul_of_nonneg_right h4 hw0

end WaveTurbulence
