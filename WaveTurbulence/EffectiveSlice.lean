/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.MainCharacterizations

/-!
# Slice integrals of the effective system

The library's trilinear map `ℬ` of the effective system (the counterpart of the map `𝓑` of
eq. (1.9)) is built from the slice integrals `I(ξ) = ∫∫ G(k_l(ξ₁, ξ₂, ξ)) a(ξ₁) b(ξ₂) dξ₁ dξ₂`
with `k_l = msSlice l`, the six argument tuples of the coefficients `ζ_l` of eq. (1.8) (indexed
here by `l = 0, …, 5`).

* `lipschitzWith_msSlice` (`ξ ↦ msSlice l ξ₁ ξ₂ ξ` is 1-Lipschitz for the sup norm) and
  `measurable_msSlice` (measurability in `(ξ₁, ξ₂)`).
* `sliceInt G l a b ξ` for `a, b ∈ L¹`:
  (a) `integrable_sliceInt_integrand` (`G` measurable and bounded);
  (b) `norm_sliceInt_le` (`G` bounded by `C`; no measurability needed);
  (c) `dist_sliceInt_le` (`G` `K`-Lipschitz; no boundedness needed).
* Variants used by `effDiagTri`/`effCrossTri`: `conj ∘ G`, `G₀ - conj ∘ G₁`, reflections and
  `crossOrient` of `a, b` (same `L¹` norm), the `Im`-integrals and the cross "difference form".
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal ComplexConjugate BoundedContinuousFunction
open MeasureTheory Filter Topology Set

set_option autoImplicit false

namespace WaveTurbulence

variable {d : ℕ}

/-! ## The slices -/

/-- Each resonant slice is 1-Lipschitz in the output frequency `ξ` (sup norm on
`Fin 5 → Fin d → ℝ`): every coordinate of `msSlice l ξ₁ ξ₂ ξ` is `ξ` or does not depend on `ξ`. -/
theorem lipschitzWith_msSlice (l : Fin 6) (ξ₁ ξ₂ : Fin d → ℝ) :
    LipschitzWith 1 (fun ξ ↦ msSlice l ξ₁ ξ₂ ξ) := by
  refine LipschitzWith.of_dist_le_mul fun ξ ξ' ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro i
  fin_cases l <;> fin_cases i <;> simp [msSlice]

/-- For fixed `ξ`, `(ξ₁, ξ₂) ↦ msSlice l ξ₁ ξ₂ ξ` is measurable (it is continuous:
`charAux_continuous_msSlice`). -/
theorem measurable_msSlice (l : Fin 6) (ξ : Fin d → ℝ) :
    Measurable fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ msSlice l p.1 p.2 ξ :=
  (charAux_continuous_msSlice l ξ).measurable

/-! ## Bounded kernels against `L¹ ⊗ L¹` -/

/-- `k(p) a(p₁) b(p₂)` is integrable on `ℝ^d × ℝ^d` for a bounded a.e.-strongly measurable
kernel `k` and `a, b ∈ L¹`. -/
theorem integrable_kernel_mul {k : (Fin d → ℝ) × (Fin d → ℝ) → ℂ}
    (hkm : AEStronglyMeasurable k volume) {C : ℝ} (hk : ∀ p, ‖k p‖ ≤ C)
    {a b : (Fin d → ℝ) → ℂ} (ha : Integrable a) (hb : Integrable b) :
    Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ k p * a p.1 * b p.2) volume := by
  have h : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ k p * (a p.1 * b p.2))
      (volume.prod volume) :=
    Integrable.bdd_mul (ha.mul_prod hb) hkm (Eventually.of_forall hk)
  exact h.congr (Eventually.of_forall fun p ↦ (mul_assoc _ _ _).symm)

/-- `‖∫∫ k(p) a(p₁) b(p₂)‖ ≤ C ‖a‖₁ ‖b‖₁` for a kernel bounded by `C` (no measurability of `k`
is needed: a non-integrable integrand has integral `0`). -/
theorem norm_integral_kernel_mul_le {k : (Fin d → ℝ) × (Fin d → ℝ) → ℂ} {C : ℝ}
    (hk : ∀ p, ‖k p‖ ≤ C) {a b : (Fin d → ℝ) → ℂ} (ha : Integrable a) (hb : Integrable b) :
    ‖∫ p : (Fin d → ℝ) × (Fin d → ℝ), k p * a p.1 * b p.2‖ ≤
      C * (∫ x, ‖a x‖) * ∫ x, ‖b x‖ := by
  have hi : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ C * (‖a p.1‖ * ‖b p.2‖))
      volume :=
    (ha.norm.mul_prod hb.norm).const_mul C
  calc ‖∫ p : (Fin d → ℝ) × (Fin d → ℝ), k p * a p.1 * b p.2‖
      ≤ ∫ p : (Fin d → ℝ) × (Fin d → ℝ), ‖k p * a p.1 * b p.2‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ p : (Fin d → ℝ) × (Fin d → ℝ), C * (‖a p.1‖ * ‖b p.2‖) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hi
          (ae_of_all _ fun p ↦ ?_)
        simp only
        rw [norm_mul, norm_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (hk p) (by positivity)
    _ = C * (∫ x, ‖a x‖) * ∫ x, ‖b x‖ := by
        rw [integral_const_mul, Measure.volume_eq_prod,
          integral_prod_mul (fun x ↦ ‖a x‖) (fun x ↦ ‖b x‖), mul_assoc]

/-! ## The slice integral -/

/-- The slice integral `∫∫ G(k_l(ξ₁, ξ₂, ξ)) a(ξ₁) b(ξ₂) dξ₁ dξ₂`, the Lebesgue integral on
`ℝ^d × ℝ^d`. -/
def sliceInt (G : (Fin 5 → Fin d → ℝ) → ℂ) (l : Fin 6) (a b : (Fin d → ℝ) → ℂ)
    (ξ : Fin d → ℝ) : ℂ :=
  ∫ p : (Fin d → ℝ) × (Fin d → ℝ), G (msSlice l p.1 p.2 ξ) * a p.1 * b p.2

/-- **(a)** The slice integrand is integrable for `G` measurable and bounded and
`a, b ∈ L¹`. -/
theorem integrable_sliceInt_integrand {G : (Fin 5 → Fin d → ℝ) → ℂ} (hG : Measurable G)
    {C : ℝ} (hGC : ∀ x, ‖G x‖ ≤ C) (l : Fin 6) {a b : (Fin d → ℝ) → ℂ}
    (ha : Integrable a) (hb : Integrable b) (ξ : Fin d → ℝ) :
    Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ G (msSlice l p.1 p.2 ξ) * a p.1 * b p.2)
      volume :=
  integrable_kernel_mul (hG.comp (measurable_msSlice l ξ)).aestronglyMeasurable
    (fun _ ↦ hGC _) ha hb

/-- **(b)** `‖I(ξ)‖ ≤ C ‖a‖₁ ‖b‖₁` for `‖G‖ ≤ C`. -/
theorem norm_sliceInt_le {G : (Fin 5 → Fin d → ℝ) → ℂ} {C : ℝ} (hGC : ∀ x, ‖G x‖ ≤ C)
    (l : Fin 6) {a b : (Fin d → ℝ) → ℂ} (ha : Integrable a) (hb : Integrable b)
    (ξ : Fin d → ℝ) :
    ‖sliceInt G l a b ξ‖ ≤ C * (∫ x, ‖a x‖) * ∫ x, ‖b x‖ :=
  norm_integral_kernel_mul_le (fun _ ↦ hGC _) ha hb

/-- **(c)** For `G` `K`-Lipschitz and `a, b ∈ L¹`,
`|I(ξ) - I(ξ')| ≤ K ‖a‖₁ ‖b‖₁ |ξ - ξ'|`. No boundedness of `G` is needed: the integrands at
`ξ` and `ξ'` differ by an integrable function, so they are integrable or not together, and in the
second case both integrals vanish. -/
theorem dist_sliceInt_le {G : (Fin 5 → Fin d → ℝ) → ℂ} {K : ℝ≥0} (hG : LipschitzWith K G)
    (l : Fin 6) {a b : (Fin d → ℝ) → ℂ} (ha : Integrable a) (hb : Integrable b)
    (ξ ξ' : Fin d → ℝ) :
    dist (sliceInt G l a b ξ) (sliceInt G l a b ξ') ≤
      K * (∫ x, ‖a x‖) * (∫ x, ‖b x‖) * dist ξ ξ' := by
  set f : (Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ) → ℂ :=
    fun ζ p ↦ G (msSlice l p.1 p.2 ζ) * a p.1 * b p.2 with hf
  set k : (Fin d → ℝ) × (Fin d → ℝ) → ℂ :=
    fun p ↦ G (msSlice l p.1 p.2 ξ) - G (msSlice l p.1 p.2 ξ') with hk
  have hkC : ∀ p, ‖k p‖ ≤ K * dist ξ ξ' := fun p ↦ by
    rw [hk, ← dist_eq_norm]
    have := (hG.comp (lipschitzWith_msSlice l p.1 p.2)).dist_le_mul ξ ξ'
    simpa using this
  have hkm : AEStronglyMeasurable k volume :=
    ((hG.continuous.comp (charAux_continuous_msSlice l ξ)).sub
      (hG.continuous.comp (charAux_continuous_msSlice l ξ'))).aestronglyMeasurable
  have hdiff : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ k p * a p.1 * b p.2) volume :=
    integrable_kernel_mul hkm hkC ha hb
  have hfd : ∀ p, f ξ p - f ξ' p = k p * a p.1 * b p.2 := fun p ↦ by
    simp only [hf, hk]
    ring
  have hR : 0 ≤ (K : ℝ) * (∫ x, ‖a x‖) * (∫ x, ‖b x‖) * dist ξ ξ' := by positivity
  by_cases hξ' : Integrable (f ξ') volume
  · have hξ : Integrable (f ξ) volume :=
      (hdiff.add hξ').congr (Eventually.of_forall fun p ↦ by
        simp only [Pi.add_apply]
        rw [← hfd]
        ring)
    have heq : sliceInt G l a b ξ - sliceInt G l a b ξ' =
        ∫ p : (Fin d → ℝ) × (Fin d → ℝ), k p * a p.1 * b p.2 := by
      have := integral_sub hξ hξ'
      simp only [hfd] at this
      rw [this]
      rfl
    rw [dist_eq_norm, heq]
    calc _ ≤ K * dist ξ ξ' * (∫ x, ‖a x‖) * ∫ x, ‖b x‖ := norm_integral_kernel_mul_le hkC ha hb
      _ = _ := by ring
  · have hξ : ¬ Integrable (f ξ) volume := fun h ↦ hξ'
      ((h.sub hdiff).congr (Eventually.of_forall fun p ↦ by
        simp only [Pi.sub_apply]
        rw [← hfd]
        ring))
    have e1 : sliceInt G l a b ξ = 0 := integral_undef hξ
    have e2 : sliceInt G l a b ξ' = 0 := integral_undef hξ'
    rw [e1, e2, dist_self]
    exact hR

/-! ## Bounded continuous multipliers -/

/-- (a) for a bounded continuous `G` (e.g. `G = Q η : Multiplier d`). -/
theorem integrable_sliceInt_integrand_bcf (G : (Fin 5 → Fin d → ℝ) →ᵇ ℂ) (l : Fin 6)
    {a b : (Fin d → ℝ) → ℂ} (ha : Integrable a) (hb : Integrable b) (ξ : Fin d → ℝ) :
    Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ G (msSlice l p.1 p.2 ξ) * a p.1 * b p.2)
      volume :=
  integrable_sliceInt_integrand G.continuous.measurable G.norm_coe_le_norm l ha hb ξ

/-! ## Variants of the multiplier: `conj ∘ G` and `G₀ - conj ∘ G₁` -/

theorem lipschitzWith_conj_comp {G : (Fin 5 → Fin d → ℝ) → ℂ} {K : ℝ≥0}
    (hG : LipschitzWith K G) : LipschitzWith K fun x ↦ conj (G x) := by
  have h := Complex.isometry_conj.lipschitzWith.comp hG
  rw [one_mul] at h
  exact h

theorem lipschitzWith_sub_conj {G₀ G₁ : (Fin 5 → Fin d → ℝ) → ℂ} {K₀ K₁ : ℝ≥0}
    (hG₀ : LipschitzWith K₀ G₀) (hG₁ : LipschitzWith K₁ G₁) :
    LipschitzWith (K₀ + K₁) fun x ↦ G₀ x - conj (G₁ x) :=
  hG₀.sub (lipschitzWith_conj_comp hG₁)

theorem norm_conj_bcf_le (G : (Fin 5 → Fin d → ℝ) →ᵇ ℂ) (x : Fin 5 → Fin d → ℝ) :
    ‖conj (G x)‖ ≤ ‖G‖ := by
  rw [RCLike.norm_conj]
  exact G.norm_coe_le_norm x

theorem norm_sub_conj_bcf_le (G₀ G₁ : (Fin 5 → Fin d → ℝ) →ᵇ ℂ) (x : Fin 5 → Fin d → ℝ) :
    ‖G₀ x - conj (G₁ x)‖ ≤ ‖G₀‖ + ‖G₁‖ :=
  (norm_sub_le _ _).trans (add_le_add (G₀.norm_coe_le_norm x) (norm_conj_bcf_le G₁ x))

theorem measurable_conj_bcf (G : (Fin 5 → Fin d → ℝ) →ᵇ ℂ) :
    Measurable fun x ↦ conj (G x) :=
  (Complex.continuous_conj.comp G.continuous).measurable

theorem measurable_sub_conj_bcf (G₀ G₁ : (Fin 5 → Fin d → ℝ) →ᵇ ℂ) :
    Measurable fun x ↦ G₀ x - conj (G₁ x) :=
  (G₀.continuous.sub (Complex.continuous_conj.comp G₁.continuous)).measurable

/-! ## Variants of the densities: `conj`, reflection, `crossOrient` (same `L¹` norm) -/

theorem integrable_conj_comp {a : (Fin d → ℝ) → ℂ} (ha : Integrable a) :
    Integrable fun x ↦ conj (a x) :=
  ha.mono (Complex.continuous_conj.comp_aestronglyMeasurable ha.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by simp)

theorem integral_norm_conj_comp (a : (Fin d → ℝ) → ℂ) :
    ∫ x, ‖conj (a x)‖ = ∫ x, ‖a x‖ := by
  simp only [RCLike.norm_conj]

/-- Reflection preserves the `L¹` norm: `∫ ‖a(-x)‖ = ∫ ‖a(x)‖`. -/
theorem integral_norm_comp_neg (a : (Fin d → ℝ) → ℂ) :
    ∫ x, ‖a (-x)‖ = ∫ x, ‖a x‖ :=
  integral_neg_eq_self (fun x ↦ ‖a x‖) volume

theorem integrable_conj_comp_neg {a : (Fin d → ℝ) → ℂ} (ha : Integrable a) :
    Integrable fun x ↦ conj (a (-x)) :=
  integrable_conj_comp ha.comp_neg

theorem integral_norm_conj_comp_neg (a : (Fin d → ℝ) → ℂ) :
    ∫ x, ‖conj (a (-x))‖ = ∫ x, ‖a x‖ := by
  rw [integral_norm_conj_comp (fun x ↦ a (-x)), integral_norm_comp_neg]

theorem integrable_crossOrient (η : Fin 2) {a : (Fin d → ℝ) → ℂ} (ha : Integrable a) :
    Integrable (crossOrient η a) := by
  by_cases h : η = 0
  · simpa [crossOrient, h] using ha
  · simpa [crossOrient, h] using integrable_conj_comp ha

theorem integral_norm_crossOrient (η : Fin 2) (a : (Fin d → ℝ) → ℂ) :
    ∫ x, ‖crossOrient η a x‖ = ∫ x, ‖a x‖ := by
  by_cases h : η = 0
  · simp [crossOrient, h]
  · simp only [crossOrient, h, ite_false]
    exact integral_norm_conj_comp a

/-! ## The `Im`-integrals and the cross difference form -/

/-- `∫∫ Im(c G(k_l) a b) = Im(c I(ξ))` (the `l ≥ 2` terms of `effDiagTri`, with
`c = conj (crossOrient η w.2 ξ)`). -/
theorem integral_im_const_mul_sliceInt {G : (Fin 5 → Fin d → ℝ) → ℂ} (hG : Measurable G)
    {C : ℝ} (hGC : ∀ x, ‖G x‖ ≤ C) (l : Fin 6) {a b : (Fin d → ℝ) → ℂ}
    (ha : Integrable a) (hb : Integrable b) (c : ℂ) (ξ : Fin d → ℝ) :
    ∫ p : (Fin d → ℝ) × (Fin d → ℝ), (c * G (msSlice l p.1 p.2 ξ) * a p.1 * b p.2).im =
      (c * sliceInt G l a b ξ).im := by
  have hi : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
      c * G (msSlice l p.1 p.2 ξ) * a p.1 * b p.2) volume :=
    ((integrable_sliceInt_integrand hG hGC l ha hb ξ).const_mul c).congr
      (Eventually.of_forall fun p ↦ by simp only; ring)
  have h := Complex.imCLM.integral_comp_comm hi
  simp only [Complex.imCLM_apply] at h
  rw [h, sliceInt, ← integral_const_mul]
  congr 2
  funext p
  ring

/-- `∫∫ Im(G(k_l) a b) = Im I(ξ)` (the `l ∈ {0,1}` terms of `effDiagTri`). -/
theorem integral_im_sliceInt {G : (Fin 5 → Fin d → ℝ) → ℂ} (hG : Measurable G)
    {C : ℝ} (hGC : ∀ x, ‖G x‖ ≤ C) (l : Fin 6) {a b : (Fin d → ℝ) → ℂ}
    (ha : Integrable a) (hb : Integrable b) (ξ : Fin d → ℝ) :
    ∫ p : (Fin d → ℝ) × (Fin d → ℝ), (G (msSlice l p.1 p.2 ξ) * a p.1 * b p.2).im =
      (sliceInt G l a b ξ).im := by
  simpa using integral_im_const_mul_sliceInt hG hGC l ha hb 1 ξ

/-- `z ↦ (Im z : ℂ)` is 1-Lipschitz. -/
theorem lipschitzWith_ofReal_im : LipschitzWith 1 fun z : ℂ ↦ ((z.im : ℝ) : ℂ) := by
  refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, ← Complex.sub_im]
  exact Complex.abs_im_le_norm _

/-- The `l ≥ 2` sum of `effCrossTri`:
`∫∫ (A G₀(k_l) a₀(ξ₁) - B G₁(k_l) a₁(ξ₁)) b(ξ₂) = A I₀(ξ) - B I₁(ξ)`. -/
theorem integral_sub_form_eq {G₀ G₁ : (Fin 5 → Fin d → ℝ) → ℂ} (hG₀ : Measurable G₀)
    (hG₁ : Measurable G₁) {C₀ C₁ : ℝ} (hG₀C : ∀ x, ‖G₀ x‖ ≤ C₀) (hG₁C : ∀ x, ‖G₁ x‖ ≤ C₁)
    (l : Fin 6) {a₀ a₁ b : (Fin d → ℝ) → ℂ} (ha₀ : Integrable a₀) (ha₁ : Integrable a₁)
    (hb : Integrable b) (A B : ℂ) (ξ : Fin d → ℝ) :
    ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
        (A * G₀ (msSlice l p.1 p.2 ξ) * a₀ p.1 - B * G₁ (msSlice l p.1 p.2 ξ) * a₁ p.1) *
          b p.2 =
      A * sliceInt G₀ l a₀ b ξ - B * sliceInt G₁ l a₁ b ξ := by
  have h0 := (integrable_sliceInt_integrand hG₀ hG₀C l ha₀ hb ξ).const_mul A
  have h1 := (integrable_sliceInt_integrand hG₁ hG₁C l ha₁ hb ξ).const_mul B
  rw [sliceInt, sliceInt, ← integral_const_mul, ← integral_const_mul, ← integral_sub h0 h1]
  congr 1
  funext p
  ring

/-- The `l ∈ {0,1}` integral of `effCrossTri` is a slice integral of `G₀ - conj ∘ G₁` against
the reflected conjugates (definitional). -/
theorem integral_sub_conj_eq_sliceInt (G₀ G₁ : (Fin 5 → Fin d → ℝ) → ℂ) (l : Fin 6)
    (u v : (Fin d → ℝ) → ℂ) (ξ : Fin d → ℝ) :
    ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
        (G₀ (msSlice l p.1 p.2 ξ) - conj (G₁ (msSlice l p.1 p.2 ξ))) *
          conj (u (-p.1)) * conj (v (-p.2)) =
      sliceInt (fun x ↦ G₀ x - conj (G₁ x)) l (fun x ↦ conj (u (-x))) (fun x ↦ conj (v (-x)))
        ξ :=
  rfl

/-! ## Examples: the integrands of `effDiagTri` and `effCrossTri` (one-line corollaries) -/
example (Q : Fin 2 → Multiplier d) (η : Fin 2) (l : Fin 6) (u v : (Fin d → ℝ) → ℂ)
    (hu : Integrable u) (hv : Integrable v) (ξ : Fin d → ℝ) :
    ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
      (Q η (msSlice l p.1 p.2 ξ) * conj (crossOrient η u (-p.1)) *
        conj (crossOrient η v (-p.2))).im =
    (sliceInt (Q η) l (fun x ↦ conj (crossOrient η u (-x)))
      (fun x ↦ conj (crossOrient η v (-x))) ξ).im :=
  integral_im_sliceInt (Q η).continuous.measurable (Q η).norm_coe_le_norm l
    (integrable_conj_comp_neg (integrable_crossOrient η hu))
    (integrable_conj_comp_neg (integrable_crossOrient η hv)) ξ

example (Q : Fin 2 → Multiplier d) (η : Fin 2) (l : Fin 6) (u v w : (Fin d → ℝ) → ℂ)
    (hu : Integrable u) (hv : Integrable v) (ξ : Fin d → ℝ) :
    ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
      (conj (crossOrient η w ξ) * Q η (msSlice l p.1 p.2 ξ) * u p.1 *
        conj (crossOrient η v (-p.2))).im =
    (conj (crossOrient η w ξ) *
      sliceInt (Q η) l u (fun x ↦ conj (crossOrient η v (-x))) ξ).im :=
  integral_im_const_mul_sliceInt (Q η).continuous.measurable (Q η).norm_coe_le_norm l hu
    (integrable_conj_comp_neg (integrable_crossOrient η hv)) _ ξ

example (Q : Fin 2 → Multiplier d) (l : Fin 6) (u0 u1 v : (Fin d → ℝ) → ℂ) (A B : ℂ)
    (hu0 : Integrable u0) (hu1 : Integrable u1) (hv : Integrable v) (ξ : Fin d → ℝ) :
    ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
      (A * Q 0 (msSlice l p.1 p.2 ξ) * u0 p.1 -
        B * conj (Q 1 (msSlice l p.1 p.2 ξ)) * u1 p.1) * conj (v (-p.2)) =
    A * sliceInt (Q 0) l u0 (fun x ↦ conj (v (-x))) ξ -
      B * sliceInt (fun x ↦ conj (Q 1 x)) l u1 (fun x ↦ conj (v (-x))) ξ :=
  integral_sub_form_eq (Q 0).continuous.measurable (measurable_conj_bcf (Q 1))
    (Q 0).norm_coe_le_norm (norm_conj_bcf_le (Q 1)) l hu0 hu1
    (integrable_conj_comp_neg hv) A B ξ

example (Q : Fin 2 → Multiplier d) (l : Fin 6) (u v : (Fin d → ℝ) → ℂ)
    (hu : Integrable u) (hv : Integrable v) (ξ : Fin d → ℝ) :
    ‖∫ p : (Fin d → ℝ) × (Fin d → ℝ),
        (Q 0 (msSlice l p.1 p.2 ξ) - conj (Q 1 (msSlice l p.1 p.2 ξ))) *
          conj (u (-p.1)) * conj (v (-p.2))‖ ≤
      (‖Q 0‖ + ‖Q 1‖) * (∫ x, ‖u x‖) * ∫ x, ‖v x‖ := by
  rw [integral_sub_conj_eq_sliceInt, ← integral_norm_conj_comp_neg u,
    ← integral_norm_conj_comp_neg v]
  exact norm_sliceInt_le (norm_sub_conj_bcf_le (Q 0) (Q 1)) l
    (integrable_conj_comp_neg hu) (integrable_conj_comp_neg hv) ξ

end WaveTurbulence
