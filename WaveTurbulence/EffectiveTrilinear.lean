/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.EffectiveBSpace
public import WaveTurbulence.EffectiveSlice

/-!
# The trilinear map `ℬ` of the effective system

The library's trilinear map `ℬ = effTri : (B³)³ → B³`. It is the map `𝓑` of eq. (1.9) without the
factor `(2π)^{-2d}` (the library integrates against Lebesgue measure), with the slots `(u, v, w)`
of the paper (`w` at the output frequency); the terms with `l = 3, …, 6` carry `u^η(ξ₁)` inside
the imaginary part, which agrees with eq. (1.9) when `u^η` is real-valued (on `X_eff`).

* Product rule: `memW1InfW11_mul_of_lipschitz`, `bNorm_mul_le_of_lipschitz`
  (`‖w J‖_B ≤ (A + d C) ‖w‖_B` for `‖J‖ ≤ A`, `J` `C`-Lipschitz), the variants `J w`, `c w`,
  and `Im` (`memW1InfW11_ofReal_im`). Rademacher gives the a.e. product rule; the slice integrals
  are only Lipschitz in `ξ` (`effAux_lipschitzWith_sliceInt`), never differentiated under the
  integral.
* `memW1InfW11_effDiagTri`, `memW1InfW11_effCrossTri`, `exists_norm_effTri_le` (the cubic bound,
  the second inequality of eq. (4.1)), via the quantitative `effAux_BB_effDiagTri`
  (`12 (‖Q^η‖ + d K_η) ‖u‖‖v‖‖w‖`) and `effAux_BB_effCrossTri`
  (`6 (‖Q⁰‖ + ‖Q¹‖ + d (K₀ + K₁)) ‖u‖‖v‖‖w‖`).
* Real-trilinearity: `effTri_sub_left`, `effTri_sub_mid`, `effTri_sub_right`, from the
  function-level identities `effAux_effDiagTri_sub_*`, `effAux_effCrossTri_sub_*`.

Helpers carry the prefix `effAux_`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal ComplexConjugate BoundedContinuousFunction
open MeasureTheory Filter Topology Set

set_option autoImplicit false

namespace WaveTurbulence

variable {d : ℕ}

/-! ## The product rule in `B` -/

/-- A.e. product rule for the classical partials: wherever both factors are differentiable. -/
theorem effAux_partials_mul_ae {w J : (Fin d → ℝ) → ℂ} {K C : ℝ≥0} (hw : LipschitzWith K w)
    (hJ : LipschitzWith C J) (j : Fin d) :
    partials (fun ξ ↦ w ξ * J ξ) j =ᵐ[volume]
      fun x ↦ w x * partials J j x + J x * partials w j x := by
  filter_upwards [hw.ae_differentiableAt, hJ.ae_differentiableAt] with x hx hx'
  simp only [partials]
  rw [show (fun ξ ↦ w ξ * J ξ) = w * J from rfl, fderiv_mul hx hx']
  rfl

/-- The classical partials of a `C`-Lipschitz function are bounded by `C` everywhere. -/
theorem effAux_norm_partials_le {J : (Fin d → ℝ) → ℂ} {C : ℝ≥0} (hJ : LipschitzWith C J)
    (j : Fin d) (x : Fin d → ℝ) : ‖partials J j x‖ ≤ C := by
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [Pi.norm_single, norm_one, mul_one]
  exact norm_fderiv_le_of_lipschitz ℝ hJ

/-- **Product rule, membership.** `w ∈ B` times a bounded Lipschitz `J` lies in `B`. -/
theorem memW1InfW11_mul_of_lipschitz {w J : (Fin d → ℝ) → ℂ} (hw : MemW1InfW11 w) {A : ℝ}
    {C : ℝ≥0} (hJA : ∀ ξ, ‖J ξ‖ ≤ A) (hJC : LipschitzWith C J) :
    MemW1InfW11 (fun ξ ↦ w ξ * J ξ) := by
  obtain ⟨⟨B, hB⟩, ⟨K, hK⟩, hw1, hdw⟩ := (memW1InfW11_iff w).1 hw
  have hA : 0 ≤ A := (norm_nonneg _).trans (hJA 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine w11Aux_mpr ⟨⟨B * A, fun x ↦ ?_⟩, ⟨K * A.toNNReal + B.toNNReal * C, ?_⟩, ?_, ?_⟩
  · rw [norm_mul]
    exact mul_le_mul (hB x) (hJA x) (norm_nonneg _) hB0
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm]
    have e : w x * J x - w y * J y = (w x - w y) * J x + w y * (J x - J y) := by ring
    rw [e]
    calc ‖(w x - w y) * J x + w y * (J x - J y)‖
        ≤ ‖w x - w y‖ * ‖J x‖ + ‖w y‖ * ‖J x - J y‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ (K * dist x y) * A + B * (C * dist x y) := by
          rw [← dist_eq_norm, ← dist_eq_norm]
          gcongr
          · exact hK.dist_le_mul x y
          · exact hJA x
          · exact hB y
          · exact hJC.dist_le_mul x y
      _ = _ := by
          push_cast [Real.coe_toNNReal _ hA, Real.coe_toNNReal _ hB0]
          ring
  · exact hw1.mul_bdd hJC.continuous.aestronglyMeasurable (Eventually.of_forall hJA)
  · refine Integrable.mono' ((hw1.norm.const_mul C).add (hdw.norm.const_mul A))
      (measurable_fderiv ℝ _).aestronglyMeasurable ?_
    filter_upwards [hK.ae_differentiableAt, hJC.ae_differentiableAt] with x hx hx'
    rw [show (fun ξ ↦ w ξ * J ξ) = w * J from rfl, fderiv_mul hx hx', Pi.add_apply]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hJC) (norm_nonneg _)
    · exact (ContinuousLinearMap.opNorm_smul_le _ _).trans
        (mul_le_mul_of_nonneg_right (hJA x) (norm_nonneg _))

/-- **Product rule, bound.** `‖w J‖_B ≤ (A + d C) ‖w‖_B` for `‖J‖ ≤ A` and `J` `C`-Lipschitz
(sup norm on `ℝ^d`): `∂_j (w J) = w ∂_j J + J ∂_j w` a.e. and `|∂_j J| ≤ C`. -/
theorem bNorm_mul_le_of_lipschitz {w J : (Fin d → ℝ) → ℂ} (hw : MemW1InfW11 w) {A : ℝ}
    {C : ℝ≥0} (hJA : ∀ ξ, ‖J ξ‖ ≤ A) (hJC : LipschitzWith C J) :
    bNorm (fun ξ ↦ w ξ * J ξ) ≤ ENNReal.ofReal (A + d * C) * bNorm w := by
  obtain ⟨-, ⟨K, hK⟩, -, -⟩ := (memW1InfW11_iff w).1 hw
  have hc := hK.continuous
  have hA : 0 ≤ A := (norm_nonneg _).trans (hJA 0)
  set a := ENNReal.ofReal A with ha_def
  set c : ℝ≥0∞ := (C : ℝ≥0∞) with hc_def
  have h0 : ∀ p, eLpNorm (fun ξ ↦ w ξ * J ξ) p volume ≤ a * eLpNorm w p volume := fun p ↦
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hc.mul hJC.continuous).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        change ‖w x * J x‖ ≤ _
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hJA x) (norm_nonneg _)) p
  have hj : ∀ j p, 1 ≤ p → eLpNorm (partials (fun ξ ↦ w ξ * J ξ) j) p volume ≤
      c * eLpNorm w p volume + a * eLpNorm (partials w j) p volume := fun j p hp ↦ by
    rw [eLpNorm_congr_ae (effAux_partials_mul_ae hK hJC j)]
    refine (eLpNorm_add_le (f := fun x ↦ w x * partials J j x)
      (g := fun x ↦ J x * partials w j x) hp).trans (add_le_add ?_ ?_)
    · have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (f := fun x ↦ w x * partials J j x) (g := w)
        (c := C) (μ := volume) (hc.aestronglyMeasurable.mul
          (measurable_fderiv_apply_const ℝ J _).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          change ‖w x * partials J j x‖ ≤ _
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (effAux_norm_partials_le hJC j x) (norm_nonneg _)) p
      rwa [ENNReal.ofReal_coe_nnreal] at h
    · exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hJC.continuous.aestronglyMeasurable.mul
        (measurable_fderiv_apply_const ℝ w _).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          change ‖J x * partials w j x‖ ≤ _
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hJA x) (norm_nonneg _)) p
  have hY : eLpNorm w ⊤ volume + eLpNorm w 1 volume ≤ bNorm w := by
    unfold bNorm w1InfW11Norm
    exact le_self_add
  calc bNorm (fun ξ ↦ w ξ * J ξ)
      ≤ a * eLpNorm w ⊤ volume + a * eLpNorm w 1 volume +
          ∑ j, (c * (eLpNorm w ⊤ volume + eLpNorm w 1 volume) +
            a * (eLpNorm (partials w j) ⊤ volume + eLpNorm (partials w j) 1 volume)) := by
        unfold bNorm w1InfW11Norm
        refine add_le_add (add_le_add (h0 ⊤) (h0 1)) (Finset.sum_le_sum fun j _ ↦ ?_)
        calc _ ≤ (c * eLpNorm w ⊤ volume + a * eLpNorm (partials w j) ⊤ volume) +
              (c * eLpNorm w 1 volume + a * eLpNorm (partials w j) 1 volume) :=
              add_le_add (hj j ⊤ le_top) (hj j 1 le_rfl)
          _ = _ := by ring
    _ = a * bNorm w + (d * c) * (eLpNorm w ⊤ volume + eLpNorm w 1 volume) := by
        unfold bNorm w1InfW11Norm
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]
        ring
    _ ≤ a * bNorm w + (d * c) * bNorm w := by gcongr
    _ = ENNReal.ofReal (A + d * C) * bNorm w := by
        rw [ENNReal.ofReal_add hA (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal]
        ring

/-- The product rule with the factor on the left: `J w`. -/
theorem memW1InfW11_lipschitz_mul {w J : (Fin d → ℝ) → ℂ} (hw : MemW1InfW11 w) {A : ℝ}
    {C : ℝ≥0} (hJA : ∀ ξ, ‖J ξ‖ ≤ A) (hJC : LipschitzWith C J) :
    MemW1InfW11 (fun ξ ↦ J ξ * w ξ) := by
  have h := memW1InfW11_mul_of_lipschitz hw hJA hJC
  rwa [show (fun ξ ↦ w ξ * J ξ) = fun ξ ↦ J ξ * w ξ from funext fun ξ ↦ mul_comm _ _] at h

theorem bNorm_lipschitz_mul_le {w J : (Fin d → ℝ) → ℂ} (hw : MemW1InfW11 w) {A : ℝ}
    {C : ℝ≥0} (hJA : ∀ ξ, ‖J ξ‖ ≤ A) (hJC : LipschitzWith C J) :
    bNorm (fun ξ ↦ J ξ * w ξ) ≤ ENNReal.ofReal (A + d * C) * bNorm w := by
  have h := bNorm_mul_le_of_lipschitz hw hJA hJC
  rwa [show (fun ξ ↦ w ξ * J ξ) = fun ξ ↦ J ξ * w ξ from funext fun ξ ↦ mul_comm _ _] at h

/-- The product rule with a constant factor: `c w ∈ B`, `‖c w‖_B ≤ |c| ‖w‖_B`. -/
theorem memW1InfW11_const_mul (c : ℂ) {w : (Fin d → ℝ) → ℂ} (hw : MemW1InfW11 w) :
    MemW1InfW11 (fun ξ ↦ c * w ξ) :=
  memW1InfW11_lipschitz_mul (J := fun _ ↦ c) hw (fun _ ↦ le_rfl) (LipschitzWith.const c)

theorem bNorm_const_mul_le (c : ℂ) {w : (Fin d → ℝ) → ℂ} (hw : MemW1InfW11 w) :
    bNorm (fun ξ ↦ c * w ξ) ≤ ENNReal.ofReal ‖c‖ * bNorm w := by
  have h := bNorm_lipschitz_mul_le (J := fun _ ↦ c) hw (fun _ ↦ le_rfl) (LipschitzWith.const c)
  simpa using h

/-- Post-composition with a real-linear `L : ℂ → ℂ` with `‖L z‖ ≤ ‖z‖` preserves `B` and does not
increase the sum norm. -/
theorem effAux_clm_comp {L : ℂ →L[ℝ] ℂ} (hL : ∀ z, ‖L z‖ ≤ ‖z‖) {u : (Fin d → ℝ) → ℂ}
    (hu : MemW1InfW11 u) :
    MemW1InfW11 (fun ξ ↦ L (u ξ)) ∧ bNorm (fun ξ ↦ L (u ξ)) ≤ bNorm u := by
  obtain ⟨⟨B, hB⟩, ⟨K, hK⟩, hu1, hdu⟩ := (memW1InfW11_iff u).1 hu
  have hfd : ∀ᵐ x ∂volume, fderiv ℝ (fun ξ ↦ L (u ξ)) x = L.comp (fderiv ℝ u x) := by
    filter_upwards [hK.ae_differentiableAt] with x hx
    exact (L.hasFDerivAt.comp x hx.hasFDerivAt).fderiv
  constructor
  · refine w11Aux_mpr ⟨⟨B, fun x ↦ (hL _).trans (hB x)⟩, ⟨‖L‖₊ * K, L.lipschitzWith.comp hK⟩,
      L.integrable_comp hu1, ?_⟩
    exact (((ContinuousLinearMap.compL ℝ (Fin d → ℝ) ℂ ℂ) L).integrable_comp hdu).congr
      (hfd.mono fun x hx ↦ hx.symm)
  · have hm : ∀ p, eLpNorm (fun ξ ↦ L (u ξ)) p volume ≤ eLpNorm u p volume := fun p ↦
      eLpNorm_mono (L.continuous.comp hK.continuous).aestronglyMeasurable fun x ↦ hL _
    have hpj : ∀ j p, eLpNorm (partials (fun ξ ↦ L (u ξ)) j) p volume ≤
        eLpNorm (partials u j) p volume := fun j p ↦ by
      rw [eLpNorm_congr_ae (g := fun x ↦ L (partials u j x)) (hfd.mono fun x hx ↦ by
        simp only [partials, hx, ContinuousLinearMap.comp_apply])]
      exact eLpNorm_mono (L.continuous.comp_aestronglyMeasurable
        (measurable_fderiv_apply_const ℝ u _).aestronglyMeasurable) fun x ↦ hL _
    unfold bNorm w1InfW11Norm
    exact add_le_add (add_le_add (hm ⊤) (hm 1))
      (Finset.sum_le_sum fun j _ ↦ add_le_add (hpj j ⊤) (hpj j 1))

/-- `ξ ↦ (Im u(ξ) : ℂ)` lies in `B` with `‖·‖_B ≤ ‖u‖_B`. -/
theorem memW1InfW11_ofReal_im {u : (Fin d → ℝ) → ℂ} (hu : MemW1InfW11 u) :
    MemW1InfW11 (fun ξ ↦ (((u ξ).im : ℝ) : ℂ)) ∧
      bNorm (fun ξ ↦ (((u ξ).im : ℝ) : ℂ)) ≤ bNorm u := by
  have h := effAux_clm_comp (L := Complex.ofRealCLM.comp Complex.imCLM) (fun z ↦ by
    simpa using Complex.abs_im_le_norm z) hu
  simpa using h

/-! ### Bound calculus: `f ∈ B` with `‖f‖_B ≤ M` -/

/-- `f ∈ B` with `‖f‖_B ≤ M`, `0 ≤ M`. -/
def effAux_BB (f : (Fin d → ℝ) → ℂ) (M : ℝ) : Prop :=
  0 ≤ M ∧ MemW1InfW11 f ∧ bNorm f ≤ ENNReal.ofReal M

theorem effAux_BB.mono {f : (Fin d → ℝ) → ℂ} {M M' : ℝ} (h : effAux_BB f M) (hM : M ≤ M') :
    effAux_BB f M' :=
  ⟨h.1.trans hM, h.2.1, h.2.2.trans (ENNReal.ofReal_le_ofReal hM)⟩

theorem effAux_BB.congr {f g : (Fin d → ℝ) → ℂ} {M : ℝ} (h : effAux_BB f M)
    (hfg : ∀ ξ, f ξ = g ξ) : effAux_BB g M := by
  rwa [← funext hfg]

theorem effAux_BB.add {f g : (Fin d → ℝ) → ℂ} {M N : ℝ} (hf : effAux_BB f M)
    (hg : effAux_BB g N) : effAux_BB (fun ξ ↦ f ξ + g ξ) (M + N) := by
  refine ⟨add_nonneg hf.1 hg.1, MemW1InfW11.add hf.2.1 hg.2.1, ?_⟩
  rw [ENNReal.ofReal_add hf.1 hg.1]
  exact (bAux_bNorm_add_le hf.2.1 hg.2.1).trans (add_le_add hf.2.2 hg.2.2)

theorem effAux_BB.sub {f g : (Fin d → ℝ) → ℂ} {M N : ℝ} (hf : effAux_BB f M)
    (hg : effAux_BB g N) : effAux_BB (fun ξ ↦ f ξ - g ξ) (M + N) := by
  have hg' : effAux_BB ((-1 : ℝ) • g) N := by
    refine ⟨hg.1, hg.2.1.const_smul (-1), ?_⟩
    rw [bAux_bNorm_smul (-1) hg.2.1]
    simpa using hg.2.2
  refine (hf.add hg').congr fun ξ ↦ ?_
  simp [sub_eq_add_neg]

theorem effAux_BB.zero : effAux_BB (fun _ : Fin d → ℝ ↦ (0 : ℂ)) 0 :=
  ⟨le_rfl, memW1InfW11_zero, by rw [ENNReal.ofReal_zero]; exact le_of_eq bAux_bNorm_zero⟩

theorem effAux_BB.sum {ι : Type*} (s : Finset ι) {F : ι → (Fin d → ℝ) → ℂ} {M : ℝ}
    (h : ∀ i ∈ s, effAux_BB (F i) M) :
    effAux_BB (fun ξ ↦ ∑ i ∈ s, F i ξ) (s.card * M) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (effAux_BB.zero (d := d))
  | insert a s ha ih =>
    have h1 := (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
    refine (h1.congr fun ξ ↦ (Finset.sum_insert (f := fun i ↦ F i ξ) ha).symm).mono (le_of_eq ?_)
    rw [Finset.card_insert_of_notMem ha]
    push_cast
    ring

theorem effAux_BB.const_mul (c : ℂ) {f : (Fin d → ℝ) → ℂ} {M : ℝ} (h : effAux_BB f M) :
    effAux_BB (fun ξ ↦ c * f ξ) (‖c‖ * M) := by
  refine ⟨mul_nonneg (norm_nonneg c) h.1, memW1InfW11_const_mul c h.2.1, ?_⟩
  rw [ENNReal.ofReal_mul (norm_nonneg c)]
  exact (bNorm_const_mul_le c h.2.1).trans (mul_le_mul_right h.2.2 _)

theorem effAux_BB.ofReal_im {f : (Fin d → ℝ) → ℂ} {M : ℝ} (h : effAux_BB f M) :
    effAux_BB (fun ξ ↦ (((f ξ).im : ℝ) : ℂ)) M :=
  ⟨h.1, (memW1InfW11_ofReal_im h.2.1).1, (memW1InfW11_ofReal_im h.2.1).2.trans h.2.2⟩

theorem effAux_BB.mul {w J : (Fin d → ℝ) → ℂ} {W : ℝ} (hW0 : 0 ≤ W) (hw : MemW1InfW11 w)
    (hW : bNorm w ≤ ENNReal.ofReal W) {A : ℝ} {C : ℝ≥0} (hJA : ∀ ξ, ‖J ξ‖ ≤ A)
    (hJC : LipschitzWith C J) : effAux_BB (fun ξ ↦ w ξ * J ξ) ((A + d * C) * W) := by
  have hA : 0 ≤ A := (norm_nonneg _).trans (hJA 0)
  have hAC : 0 ≤ A + d * C := by positivity
  refine ⟨mul_nonneg hAC hW0, memW1InfW11_mul_of_lipschitz hw hJA hJC, ?_⟩
  rw [ENNReal.ofReal_mul hAC]
  exact (bNorm_mul_le_of_lipschitz hw hJA hJC).trans (mul_le_mul_right hW _)

theorem effAux_BB.norm_mk_le {f : (Fin d → ℝ) → ℂ} {M : ℝ} (h : effAux_BB f M)
    (hf : MemW1InfW11 f) : ‖BSpace.mk f hf‖ ≤ M := by
  rw [BSpace.norm_def, BSpace.coe_mk]
  exact ENNReal.toReal_le_of_le_ofReal h.1 h.2.2

/-! ### Elements of `B` and their `L¹` norms -/

theorem effAux_integrable (u : BSpace d) : Integrable ⇑u :=
  ((memW1InfW11_iff _).1 u.memW1InfW11).2.2.1

theorem effAux_integral_norm_le (u : BSpace d) : ∫ x, ‖u x‖ ≤ ‖u‖ := by
  have hm := (effAux_integrable u).aestronglyMeasurable
  rw [integral_norm_eq_lintegral_enorm hm, ← eLpNorm_one_eq_lintegral_enorm hm]
  exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg u) (BSpace.eLpNorm_one_le u)

theorem effAux_bNorm_conj_crossOrient (η : Fin 2) (u : BSpace d) :
    MemW1InfW11 (fun ξ ↦ conj (crossOrient η u ξ)) ∧
      bNorm (fun ξ ↦ conj (crossOrient η u ξ)) = ENNReal.ofReal ‖u‖ :=
  ⟨memW1InfW11_conj (memW1InfW11_crossOrient η u.memW1InfW11), by
    rw [bNorm_conj, bNorm_crossOrient, BSpace.bNorm_coe]⟩

/-! ### Bounds for the slice integrals -/

theorem effAux_norm_sliceInt_le {G : (Fin 5 → Fin d → ℝ) → ℂ} {Cg : ℝ}
    (hGC : ∀ x, ‖G x‖ ≤ Cg) (l : Fin 6) {a b : (Fin d → ℝ) → ℂ} (ha : Integrable a)
    (hb : Integrable b) {α β : ℝ} (hα : ∫ x, ‖a x‖ ≤ α) (hβ : ∫ x, ‖b x‖ ≤ β)
    (ξ : Fin d → ℝ) : ‖sliceInt G l a b ξ‖ ≤ Cg * α * β := by
  have hC : 0 ≤ Cg := (norm_nonneg _).trans (hGC 0)
  have ha0 : 0 ≤ ∫ x, ‖a x‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have hb0 : 0 ≤ ∫ x, ‖b x‖ := integral_nonneg fun _ ↦ norm_nonneg _
  exact (norm_sliceInt_le hGC l ha hb ξ).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hα hC) hβ hb0 (mul_nonneg hC (ha0.trans hα)))

theorem effAux_lipschitzWith_sliceInt {G : (Fin 5 → Fin d → ℝ) → ℂ} {KG : ℝ≥0}
    (hG : LipschitzWith KG G) (l : Fin 6) {a b : (Fin d → ℝ) → ℂ} (ha : Integrable a)
    (hb : Integrable b) {α β : ℝ≥0} (hα : ∫ x, ‖a x‖ ≤ α) (hβ : ∫ x, ‖b x‖ ≤ β) :
    LipschitzWith (KG * α * β) (sliceInt G l a b) := by
  have ha0 : 0 ≤ ∫ x, ‖a x‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have hb0 : 0 ≤ ∫ x, ‖b x‖ := integral_nonneg fun _ ↦ norm_nonneg _
  refine LipschitzWith.of_dist_le_mul fun ξ ξ' ↦ (dist_sliceInt_le hG l ha hb ξ ξ').trans ?_
  push_cast
  gcongr

theorem effAux_norm_ofReal_im_le (z : ℂ) : ‖(((z.im : ℝ) : ℂ))‖ ≤ ‖z‖ := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact Complex.abs_im_le_norm z

theorem effAux_lipschitzWith_ofReal_im {S : (Fin d → ℝ) → ℂ} {K : ℝ≥0}
    (hS : LipschitzWith K S) : LipschitzWith K fun ξ ↦ (((S ξ).im : ℝ) : ℂ) := by
  have h := lipschitzWith_ofReal_im.comp hS
  rwa [one_mul] at h

/-! ## The trilinear map `ℬ` -/

/-- `B³` with the maximum norm, as `((u⁰, u¹), u^×)`: the space `X_eff` of Section 1.2.2 without
the constraint that `u⁰` and `u¹` be real-valued. -/
abbrev EffSpace (d : ℕ) := (Fin 2 → BSpace d) × BSpace d

/-- Function-level triples `((u⁰, u¹), u^×)`. -/
abbrev EffFun (d : ℕ) := (Fin 2 → (Fin d → ℝ) → ℂ) × ((Fin d → ℝ) → ℂ)

/-- The underlying functions. -/
def EffSpace.toFun (u : EffSpace d) : EffFun d := (fun η ↦ ⇑(u.1 η), ⇑u.2)

/-- `ℬ^η(u,v,w)(ξ)`, the diagonal component of eq. (1.9) without the factor `(2π)^{-2d}`, with the
slots `(u,v,w)` of the paper (`w` at the output frequency). The index `l ∈ Fin 6` stands for the
paper's `l+1`. The terms with the paper's `l ≥ 3` carry `u^η(ξ₁)` inside `Im`, as `msDiagField`
does; this agrees with the paper's term when `u^η` is real (on `X_eff`). -/
def effDiagTri (Q : Fin 2 → Multiplier d) (η : Fin 2) (u v w : EffFun d)
    (ξ : Fin d → ℝ) : ℂ :=
  2 * (∑ l ∈ ({0, 1} : Finset (Fin 6)),
        w.1 η ξ * ((∫ p : (Fin d → ℝ) × (Fin d → ℝ),
          (Q η (msSlice l p.1 p.2 ξ) * conj (crossOrient η u.2 (-p.1)) *
            conj (crossOrient η v.2 (-p.2))).im : ℝ) : ℂ) +
      ∑ l ∈ ({2, 3, 4, 5} : Finset (Fin 6)),
        ((∫ p : (Fin d → ℝ) × (Fin d → ℝ),
          (conj (crossOrient η w.2 ξ) * Q η (msSlice l p.1 p.2 ξ) * u.1 η p.1 *
            conj (crossOrient η v.2 (-p.2))).im : ℝ) : ℂ))

/-- `ℬ^×(u,v,w)(ξ)`, the cross component of eq. (1.9) without the factor `(2π)^{-2d}`. -/
def effCrossTri (Q : Fin 2 → Multiplier d) (u v w : EffFun d) (ξ : Fin d → ℝ) : ℂ :=
  -Complex.I * ((∑ l ∈ ({0, 1} : Finset (Fin 6)),
        w.2 ξ * ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
          (Q 0 (msSlice l p.1 p.2 ξ) - conj (Q 1 (msSlice l p.1 p.2 ξ))) *
            conj (u.2 (-p.1)) * conj (v.2 (-p.2))) +
      ∑ l ∈ ({2, 3, 4, 5} : Finset (Fin 6)),
        ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
          (w.1 1 ξ * Q 0 (msSlice l p.1 p.2 ξ) * u.1 0 p.1 -
            w.1 0 ξ * conj (Q 1 (msSlice l p.1 p.2 ξ)) * u.1 1 p.1) * conj (v.2 (-p.2)))

/-- On the diagonal `ℬ` is the (MS) field (`rfl`). -/
theorem effDiagTri_self (Q : Fin 2 → Multiplier d) (η : Fin 2) (ρ : EffFun d)
    (ξ : Fin d → ℝ) :
    effDiagTri Q η ρ ρ ρ ξ = msDiagField Q η (ρ.1 η) (crossOrient η ρ.2) ξ := rfl

theorem effCrossTri_self (Q : Fin 2 → Multiplier d) (ρ : EffFun d) (ξ : Fin d → ℝ) :
    effCrossTri Q ρ ρ ρ ξ = msCrossField Q (ρ.1 0) (ρ.1 1) ρ.2 ξ := rfl

/-! ### `ℬ` through the slice integrals -/

/-- `ℬ^η` written with the slice integrals `sliceInt` (the `Im` moved outside the integrals). -/
theorem effAux_effDiagTri_eq (Q : Fin 2 → Multiplier d) (η : Fin 2) {u v w : EffFun d}
    (hu1 : Integrable (u.1 η)) (hu2 : Integrable u.2) (hv2 : Integrable v.2)
    (ξ : Fin d → ℝ) :
    effDiagTri Q η u v w ξ =
      2 * (∑ l ∈ ({0, 1} : Finset (Fin 6)), w.1 η ξ *
          (((sliceInt (Q η) l (fun x ↦ conj (crossOrient η u.2 (-x)))
            (fun x ↦ conj (crossOrient η v.2 (-x))) ξ).im : ℝ) : ℂ) +
        ∑ l ∈ ({2, 3, 4, 5} : Finset (Fin 6)),
          (((conj (crossOrient η w.2 ξ) *
            sliceInt (Q η) l (u.1 η) (fun x ↦ conj (crossOrient η v.2 (-x))) ξ).im : ℝ) :
              ℂ)) := by
  have ha := integrable_conj_comp_neg (integrable_crossOrient η hu2)
  have hb := integrable_conj_comp_neg (integrable_crossOrient η hv2)
  unfold effDiagTri
  congr 2
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_im_sliceInt (Q η).continuous.measurable (Q η).norm_coe_le_norm l ha hb ξ]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_im_const_mul_sliceInt (Q η).continuous.measurable (Q η).norm_coe_le_norm l
      hu1 hb _ ξ]

/-- `ℬ^×` written with the slice integrals `sliceInt`. -/
theorem effAux_effCrossTri_eq (Q : Fin 2 → Multiplier d) {u v w : EffFun d}
    (hu0 : Integrable (u.1 0)) (hu1 : Integrable (u.1 1)) (hv2 : Integrable v.2)
    (ξ : Fin d → ℝ) :
    effCrossTri Q u v w ξ =
      -Complex.I * ((∑ l ∈ ({0, 1} : Finset (Fin 6)), w.2 ξ *
          sliceInt (fun x ↦ Q 0 x - conj (Q 1 x)) l (fun x ↦ conj (u.2 (-x)))
            (fun x ↦ conj (v.2 (-x))) ξ) +
        ∑ l ∈ ({2, 3, 4, 5} : Finset (Fin 6)),
          (w.1 1 ξ * sliceInt (Q 0) l (u.1 0) (fun x ↦ conj (v.2 (-x))) ξ -
            w.1 0 ξ * sliceInt (fun x ↦ conj (Q 1 x)) l (u.1 1) (fun x ↦ conj (v.2 (-x)))
              ξ)) := by
  have hb := integrable_conj_comp_neg hv2
  unfold effCrossTri
  congr 2
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  exact integral_sub_form_eq (Q 0).continuous.measurable (measurable_conj_bcf (Q 1))
    (Q 0).norm_coe_le_norm (norm_conj_bcf_le (Q 1)) l hu0 hu1 hb _ _ ξ

/-- Norm bookkeeping for `B³`. -/
theorem effAux_norm_fst_le (u : EffSpace d) (η : Fin 2) : ‖u.1 η‖ ≤ ‖u‖ :=
  (norm_le_pi_norm u.1 η).trans (norm_fst_le u)

theorem effAux_integral_norm_rc_le (η : Fin 2) (u : BSpace d) :
    ∫ x, ‖conj (crossOrient η u (-x))‖ ≤ ‖u‖ := by
  rw [integral_norm_conj_comp_neg, integral_norm_crossOrient]
  exact effAux_integral_norm_le u

theorem effAux_integral_norm_rcx_le (u : BSpace d) : ∫ x, ‖conj (u (-x))‖ ≤ ‖u‖ := by
  rw [integral_norm_conj_comp_neg]
  exact effAux_integral_norm_le u

theorem effAux_integrable_rc (η : Fin 2) (u : BSpace d) :
    Integrable fun x ↦ conj (crossOrient η u (-x)) :=
  integrable_conj_comp_neg (integrable_crossOrient η (effAux_integrable u))

theorem effAux_integrable_rcx (u : BSpace d) : Integrable fun x ↦ conj (u (-x)) :=
  integrable_conj_comp_neg (effAux_integrable u)

/-- **Quantitative bound for `ℬ^η`**: `‖ℬ^η(u,v,w)‖_B ≤ 12 (‖Q^η‖ + d K_η) ‖u‖ ‖v‖ ‖w‖`. -/
theorem effAux_BB_effDiagTri (Q : Fin 2 → Multiplier d) (η : Fin 2) {Kη : ℝ≥0}
    (hK : LipschitzWith Kη fun p ↦ Q η p) (u v w : EffSpace d) :
    effAux_BB (effDiagTri Q η u.toFun v.toFun w.toFun)
      (12 * ((‖Q η‖ + d * Kη) * ‖u‖ * ‖v‖ * ‖w‖)) := by
  have hw0 := norm_nonneg w
  have ib := effAux_integrable_rc η v.2
  have hvb : ∫ x, ‖conj (crossOrient η v.2 (-x))‖ ≤ ‖v‖ :=
    (effAux_integral_norm_rc_le η v.2).trans (norm_snd_le v)
  have hJ : ∀ a : (Fin d → ℝ) → ℂ, Integrable a → ∫ x, ‖a x‖ ≤ ‖u‖ → ∀ l : Fin 6,
      (∀ ξ, ‖sliceInt (Q η) l a (fun x ↦ conj (crossOrient η v.2 (-x))) ξ‖ ≤
        ‖Q η‖ * ‖u‖ * ‖v‖) ∧
      LipschitzWith (Kη * ‖u‖₊ * ‖v‖₊)
        (sliceInt (Q η) l a (fun x ↦ conj (crossOrient η v.2 (-x)))) :=
    fun a ha hau l ↦ ⟨fun ξ ↦ effAux_norm_sliceInt_le (Q η).norm_coe_le_norm l ha ib hau hvb ξ,
      effAux_lipschitzWith_sliceInt hK l ha ib hau hvb⟩
  set M := (‖Q η‖ + d * Kη) * ‖u‖ * ‖v‖ * ‖w‖ with hM
  have hfin : (‖Q η‖ * ‖u‖ * ‖v‖ + d * ((Kη * ‖u‖₊ * ‖v‖₊ : ℝ≥0) : ℝ)) * ‖w‖ = M := by
    rw [hM]
    push_cast
    ring
  have h01 : ∀ l ∈ ({0, 1} : Finset (Fin 6)), effAux_BB (fun ξ ↦ w.1 η ξ *
      (((sliceInt (Q η) l (fun x ↦ conj (crossOrient η u.2 (-x)))
        (fun x ↦ conj (crossOrient η v.2 (-x))) ξ).im : ℝ) : ℂ)) M := by
    intro l _
    obtain ⟨hb, hl⟩ := hJ _ (effAux_integrable_rc η u.2)
      ((effAux_integral_norm_rc_le η u.2).trans (norm_snd_le u)) l
    refine (effAux_BB.mul hw0 (w.1 η).memW1InfW11 ?_
      (fun ξ ↦ (effAux_norm_ofReal_im_le _).trans (hb ξ))
      (effAux_lipschitzWith_ofReal_im hl)).mono hfin.le
    rw [BSpace.bNorm_coe]
    exact ENNReal.ofReal_le_ofReal (effAux_norm_fst_le w η)
  have h2 : ∀ l ∈ ({2, 3, 4, 5} : Finset (Fin 6)), effAux_BB (fun ξ ↦
      (((conj (crossOrient η w.2 ξ) *
        sliceInt (Q η) l (u.1 η) (fun x ↦ conj (crossOrient η v.2 (-x))) ξ).im : ℝ) : ℂ)) M := by
    intro l _
    obtain ⟨hb, hl⟩ := hJ _ (effAux_integrable (u.1 η))
      ((effAux_integral_norm_le _).trans (effAux_norm_fst_le u η)) l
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

/-- **Quantitative bound for `ℬ^×`**:
`‖ℬ^×(u,v,w)‖_B ≤ 6 (‖Q⁰‖ + ‖Q¹‖ + d (K₀ + K₁)) ‖u‖ ‖v‖ ‖w‖`. -/
theorem effAux_BB_effCrossTri (Q : Fin 2 → Multiplier d) {K₀ K₁ : ℝ≥0}
    (hK₀ : LipschitzWith K₀ fun p ↦ Q 0 p) (hK₁ : LipschitzWith K₁ fun p ↦ Q 1 p)
    (u v w : EffSpace d) :
    effAux_BB (effCrossTri Q u.toFun v.toFun w.toFun)
      (6 * ((‖Q 0‖ + ‖Q 1‖ + d * (K₀ + K₁)) * ‖u‖ * ‖v‖ * ‖w‖)) := by
  have hw0 := norm_nonneg w
  have ib := effAux_integrable_rcx v.2
  have hvb : ∫ x, ‖conj (v.2 (-x))‖ ≤ ‖v‖ :=
    (effAux_integral_norm_rcx_le v.2).trans (norm_snd_le v)
  set M := (‖Q 0‖ + ‖Q 1‖ + d * (K₀ + K₁)) * ‖u‖ * ‖v‖ * ‖w‖ with hM
  have hw1 : ∀ η, bNorm ⇑(w.1 η) ≤ ENNReal.ofReal ‖w‖ := fun η ↦ by
    rw [BSpace.bNorm_coe]
    exact ENNReal.ofReal_le_ofReal (effAux_norm_fst_le w η)
  have hu1 : ∀ η, ∫ x, ‖u.1 η x‖ ≤ ‖u‖ := fun η ↦
    (effAux_integral_norm_le _).trans (effAux_norm_fst_le u η)
  have h01 : ∀ l ∈ ({0, 1} : Finset (Fin 6)), effAux_BB (fun ξ ↦ w.2 ξ *
      sliceInt (fun x ↦ Q 0 x - conj (Q 1 x)) l (fun x ↦ conj (u.2 (-x)))
        (fun x ↦ conj (v.2 (-x))) ξ) M := by
    intro l _
    have ia := effAux_integrable_rcx u.2
    have hua : ∫ x, ‖conj (u.2 (-x))‖ ≤ ‖u‖ :=
      (effAux_integral_norm_rcx_le u.2).trans (norm_snd_le u)
    refine (effAux_BB.mul (A := (‖Q 0‖ + ‖Q 1‖) * ‖u‖ * ‖v‖)
      (C := (K₀ + K₁) * ‖u‖₊ * ‖v‖₊) hw0 w.2.memW1InfW11 ?_
      (fun ξ ↦ effAux_norm_sliceInt_le (norm_sub_conj_bcf_le (Q 0) (Q 1)) l ia ib hua hvb ξ)
      (effAux_lipschitzWith_sliceInt (lipschitzWith_sub_conj hK₀ hK₁) l ia ib hua hvb)).mono
      (le_of_eq ?_)
    · rw [BSpace.bNorm_coe]
      exact ENNReal.ofReal_le_ofReal (norm_snd_le w)
    · rw [hM]
      push_cast
      ring
  have h2 : ∀ l ∈ ({2, 3, 4, 5} : Finset (Fin 6)), effAux_BB (fun ξ ↦
      w.1 1 ξ * sliceInt (Q 0) l (u.1 0) (fun x ↦ conj (v.2 (-x))) ξ -
        w.1 0 ξ * sliceInt (fun x ↦ conj (Q 1 x)) l (u.1 1) (fun x ↦ conj (v.2 (-x))) ξ) M := by
    intro l _
    have e0 := effAux_BB.mul (A := ‖Q 0‖ * ‖u‖ * ‖v‖) (C := K₀ * ‖u‖₊ * ‖v‖₊) hw0
      (w.1 1).memW1InfW11 (hw1 1)
      (fun ξ ↦ effAux_norm_sliceInt_le (Q 0).norm_coe_le_norm l (effAux_integrable (u.1 0)) ib
        (hu1 0) hvb ξ)
      (effAux_lipschitzWith_sliceInt hK₀ l (effAux_integrable (u.1 0)) ib (hu1 0) hvb)
    have e1 := effAux_BB.mul (A := ‖Q 1‖ * ‖u‖ * ‖v‖) (C := K₁ * ‖u‖₊ * ‖v‖₊) hw0
      (w.1 0).memW1InfW11 (hw1 0)
      (fun ξ ↦ effAux_norm_sliceInt_le (norm_conj_bcf_le (Q 1)) l (effAux_integrable (u.1 1))
        ib (hu1 1) hvb ξ)
      (effAux_lipschitzWith_sliceInt (lipschitzWith_conj_comp hK₁) l (effAux_integrable (u.1 1))
        ib (hu1 1) hvb)
    refine (e0.sub e1).mono (le_of_eq ?_)
    rw [hM]
    push_cast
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

/-- `ℬ` maps `B³` to `B³` (this needs `Q` Lipschitz, as provided by `Q^η ∈ W^{1,∞}`,
Section 1.2.1). -/
theorem memW1InfW11_effDiagTri (Q : Fin 2 → Multiplier d)
    (hQ : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p) (η : Fin 2) (u v w : EffSpace d) :
    MemW1InfW11 (effDiagTri Q η u.toFun v.toFun w.toFun) := by
  obtain ⟨K, hK⟩ := hQ η
  exact (effAux_BB_effDiagTri Q η hK u v w).2.1

theorem memW1InfW11_effCrossTri (Q : Fin 2 → Multiplier d)
    (hQ : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p) (u v w : EffSpace d) :
    MemW1InfW11 (effCrossTri Q u.toFun v.toFun w.toFun) := by
  obtain ⟨K₀, hK₀⟩ := hQ 0
  obtain ⟨K₁, hK₁⟩ := hQ 1
  exact (effAux_BB_effCrossTri Q hK₀ hK₁ u v w).2.1

/-- **`ℬ : (B³)³ → B³`**, the library's form of the map `𝓑` of eq. (1.9). -/
def effTri (Q : Fin 2 → Multiplier d) (hQ : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p)
    (u v w : EffSpace d) : EffSpace d :=
  (fun η ↦ BSpace.mk _ (memW1InfW11_effDiagTri Q hQ η u v w),
    BSpace.mk _ (memW1InfW11_effCrossTri Q hQ u v w))

/-- **The cubic bound** `‖ℬ(u,v,w)‖ ≤ K ‖u‖ ‖v‖ ‖w‖` (the second inequality of eq. (4.1)), with
`K ≥ 1` depending only on `Q` (and `d`). -/
theorem exists_norm_effTri_le (Q : Fin 2 → Multiplier d)
    (hQ : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ u v w : EffSpace d,
      ‖effTri Q hQ u v w‖ ≤ K * ‖u‖ * ‖v‖ * ‖w‖ := by
  have hQ' := hQ
  choose L hL using hQ'
  set S : ℝ := ‖Q 0‖ + ‖Q 1‖ + d * ((L 0 : ℝ) + L 1) with hS_def
  have n0 := norm_nonneg (Q 0)
  have n1 := norm_nonneg (Q 1)
  have h0 : 0 ≤ (d : ℝ) * L 0 := by positivity
  have h1 : 0 ≤ (d : ℝ) * L 1 := by positivity
  have hS : 0 ≤ S := by positivity
  have hη : ∀ η : Fin 2, ‖Q η‖ + d * (L η : ℝ) ≤ S :=
    Fin.forall_fin_two.2 ⟨by rw [hS_def]; nlinarith, by rw [hS_def]; nlinarith⟩
  refine ⟨1 + 12 * S, by linarith, fun u v w ↦ ?_⟩
  have hR : 0 ≤ ‖u‖ * ‖v‖ * ‖w‖ := by positivity
  have hfin : ∀ T : ℝ, T ≤ S →
      12 * (T * ‖u‖ * ‖v‖ * ‖w‖) ≤ (1 + 12 * S) * ‖u‖ * ‖v‖ * ‖w‖ := by
    intro T hT
    have := mul_le_mul_of_nonneg_right hT hR
    nlinarith
  rw [norm_prod_le_iff]
  refine ⟨(pi_norm_le_iff_of_nonneg (by positivity)).2 fun η ↦ ?_, ?_⟩
  · exact ((effAux_BB_effDiagTri Q η (hL η) u v w).norm_mk_le _).trans (hfin _ (hη η))
  · refine ((effAux_BB_effCrossTri Q (hL 0) (hL 1) u v w).norm_mk_le _).trans ?_
    have h12 := hfin S le_rfl
    have h6 : 0 ≤ S * ‖u‖ * ‖v‖ * ‖w‖ := by positivity
    linarith

/-! ### Real-linearity at function level -/

theorem effAux_sliceInt_sub_left {G : (Fin 5 → Fin d → ℝ) → ℂ} (hG : Measurable G) {C : ℝ}
    (hGC : ∀ x, ‖G x‖ ≤ C) {a a' b : (Fin d → ℝ) → ℂ} (ha : Integrable a)
    (ha' : Integrable a') (hb : Integrable b) (l : Fin 6) (ξ : Fin d → ℝ) :
    sliceInt G l (a - a') b ξ = sliceInt G l a b ξ - sliceInt G l a' b ξ := by
  unfold sliceInt
  rw [← integral_sub (integrable_sliceInt_integrand hG hGC l ha hb ξ)
    (integrable_sliceInt_integrand hG hGC l ha' hb ξ)]
  congr 1
  funext p
  simp only [Pi.sub_apply]
  ring

theorem effAux_sliceInt_sub_right {G : (Fin 5 → Fin d → ℝ) → ℂ} (hG : Measurable G) {C : ℝ}
    (hGC : ∀ x, ‖G x‖ ≤ C) {a b b' : (Fin d → ℝ) → ℂ} (ha : Integrable a)
    (hb : Integrable b) (hb' : Integrable b') (l : Fin 6) (ξ : Fin d → ℝ) :
    sliceInt G l a (b - b') ξ = sliceInt G l a b ξ - sliceInt G l a b' ξ := by
  unfold sliceInt
  rw [← integral_sub (integrable_sliceInt_integrand hG hGC l ha hb ξ)
    (integrable_sliceInt_integrand hG hGC l ha hb' ξ)]
  congr 1
  funext p
  simp only [Pi.sub_apply]
  ring

theorem effAux_crossOrient_sub (η : Fin 2) (f g : (Fin d → ℝ) → ℂ) :
    crossOrient η (f - g) = crossOrient η f - crossOrient η g := by
  unfold crossOrient
  split_ifs
  · rfl
  · funext x
    simp

theorem effAux_rc_sub (η : Fin 2) (f g : (Fin d → ℝ) → ℂ) :
    (fun x ↦ conj (crossOrient η (f - g) (-x))) =
      (fun x ↦ conj (crossOrient η f (-x))) - fun x ↦ conj (crossOrient η g (-x)) := by
  funext x
  simp [effAux_crossOrient_sub]

theorem effAux_rcx_sub (f g : (Fin d → ℝ) → ℂ) :
    (fun x ↦ conj ((f - g) (-x))) = (fun x ↦ conj (f (-x))) - fun x ↦ conj (g (-x)) := by
  funext x
  simp

/-- `ℬ^η` is additive (hence real-linear) in the first slot. -/
theorem effAux_effDiagTri_sub_left (Q : Fin 2 → Multiplier d) (η : Fin 2)
    (u u' v w : EffSpace d) (ξ : Fin d → ℝ) :
    effDiagTri Q η (u - u').toFun v.toFun w.toFun ξ =
      effDiagTri Q η u.toFun v.toFun w.toFun ξ - effDiagTri Q η u'.toFun v.toFun w.toFun ξ := by
  have hGm := (Q η).continuous.measurable
  have hGC := (Q η).norm_coe_le_norm
  rw [effAux_effDiagTri_eq Q η (u := (u - u').toFun) (effAux_integrable ((u - u').1 η))
      (effAux_integrable (u - u').2) (effAux_integrable v.2),
    effAux_effDiagTri_eq Q η (u := u.toFun) (effAux_integrable (u.1 η))
      (effAux_integrable u.2) (effAux_integrable v.2),
    effAux_effDiagTri_eq Q η (u := u'.toFun) (effAux_integrable (u'.1 η))
      (effAux_integrable u'.2) (effAux_integrable v.2)]
  simp only [EffSpace.toFun, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, BSpace.coe_sub]
  rw [effAux_rc_sub]
  simp only [effAux_sliceInt_sub_left hGm hGC (effAux_integrable_rc η u.2)
      (effAux_integrable_rc η u'.2) (effAux_integrable_rc η v.2),
    effAux_sliceInt_sub_left hGm hGC (effAux_integrable (u.1 η)) (effAux_integrable (u'.1 η))
      (effAux_integrable_rc η v.2),
    Complex.sub_im, Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib]
  ring

/-- `ℬ^η` is additive in the second slot. -/
theorem effAux_effDiagTri_sub_mid (Q : Fin 2 → Multiplier d) (η : Fin 2)
    (u v v' w : EffSpace d) (ξ : Fin d → ℝ) :
    effDiagTri Q η u.toFun (v - v').toFun w.toFun ξ =
      effDiagTri Q η u.toFun v.toFun w.toFun ξ - effDiagTri Q η u.toFun v'.toFun w.toFun ξ := by
  have hGm := (Q η).continuous.measurable
  have hGC := (Q η).norm_coe_le_norm
  rw [effAux_effDiagTri_eq Q η (u := u.toFun) (v := (v - v').toFun) (effAux_integrable (u.1 η))
      (effAux_integrable u.2) (effAux_integrable (v - v').2),
    effAux_effDiagTri_eq Q η (u := u.toFun) (v := v.toFun) (effAux_integrable (u.1 η))
      (effAux_integrable u.2) (effAux_integrable v.2),
    effAux_effDiagTri_eq Q η (u := u.toFun) (v := v'.toFun) (effAux_integrable (u.1 η))
      (effAux_integrable u.2) (effAux_integrable v'.2)]
  simp only [EffSpace.toFun, Prod.snd_sub, BSpace.coe_sub]
  rw [effAux_rc_sub]
  simp only [effAux_sliceInt_sub_right hGm hGC (effAux_integrable_rc η u.2)
      (effAux_integrable_rc η v.2) (effAux_integrable_rc η v'.2),
    effAux_sliceInt_sub_right hGm hGC (effAux_integrable (u.1 η)) (effAux_integrable_rc η v.2)
      (effAux_integrable_rc η v'.2),
    Complex.sub_im, Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib]
  ring

/-- `ℬ^η` is additive in the third slot. -/
theorem effAux_effDiagTri_sub_right (Q : Fin 2 → Multiplier d) (η : Fin 2)
    (u v w w' : EffSpace d) (ξ : Fin d → ℝ) :
    effDiagTri Q η u.toFun v.toFun (w - w').toFun ξ =
      effDiagTri Q η u.toFun v.toFun w.toFun ξ - effDiagTri Q η u.toFun v.toFun w'.toFun ξ := by
  rw [effAux_effDiagTri_eq Q η (u := u.toFun) (v := v.toFun) (w := (w - w').toFun)
      (effAux_integrable (u.1 η)) (effAux_integrable u.2) (effAux_integrable v.2),
    effAux_effDiagTri_eq Q η (u := u.toFun) (v := v.toFun) (w := w.toFun)
      (effAux_integrable (u.1 η)) (effAux_integrable u.2) (effAux_integrable v.2),
    effAux_effDiagTri_eq Q η (u := u.toFun) (v := v.toFun) (w := w'.toFun)
      (effAux_integrable (u.1 η)) (effAux_integrable u.2) (effAux_integrable v.2)]
  simp only [EffSpace.toFun, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, BSpace.coe_sub,
    effAux_crossOrient_sub, map_sub, sub_mul, Complex.sub_im, Complex.ofReal_sub,
    Finset.sum_sub_distrib]
  ring

/-- `ℬ^×` is additive in the first slot. -/
theorem effAux_effCrossTri_sub_left (Q : Fin 2 → Multiplier d) (u u' v w : EffSpace d)
    (ξ : Fin d → ℝ) :
    effCrossTri Q (u - u').toFun v.toFun w.toFun ξ =
      effCrossTri Q u.toFun v.toFun w.toFun ξ - effCrossTri Q u'.toFun v.toFun w.toFun ξ := by
  rw [effAux_effCrossTri_eq Q (u := (u - u').toFun) (effAux_integrable ((u - u').1 0))
      (effAux_integrable ((u - u').1 1)) (effAux_integrable v.2),
    effAux_effCrossTri_eq Q (u := u.toFun) (effAux_integrable (u.1 0))
      (effAux_integrable (u.1 1)) (effAux_integrable v.2),
    effAux_effCrossTri_eq Q (u := u'.toFun) (effAux_integrable (u'.1 0))
      (effAux_integrable (u'.1 1)) (effAux_integrable v.2)]
  simp only [EffSpace.toFun, Prod.fst_sub, Prod.snd_sub, BSpace.coe_sub]
  rw [effAux_rcx_sub]
  simp only [Pi.sub_apply, BSpace.coe_sub,
    effAux_sliceInt_sub_left (measurable_sub_conj_bcf (Q 0) (Q 1))
      (norm_sub_conj_bcf_le (Q 0) (Q 1)) (effAux_integrable_rcx u.2)
      (effAux_integrable_rcx u'.2) (effAux_integrable_rcx v.2),
    effAux_sliceInt_sub_left (Q 0).continuous.measurable (Q 0).norm_coe_le_norm
      (effAux_integrable (u.1 0)) (effAux_integrable (u'.1 0)) (effAux_integrable_rcx v.2),
    effAux_sliceInt_sub_left (measurable_conj_bcf (Q 1)) (norm_conj_bcf_le (Q 1))
      (effAux_integrable (u.1 1)) (effAux_integrable (u'.1 1)) (effAux_integrable_rcx v.2),
    mul_sub, Finset.sum_sub_distrib]
  ring

/-- `ℬ^×` is additive in the second slot. -/
theorem effAux_effCrossTri_sub_mid (Q : Fin 2 → Multiplier d) (u v v' w : EffSpace d)
    (ξ : Fin d → ℝ) :
    effCrossTri Q u.toFun (v - v').toFun w.toFun ξ =
      effCrossTri Q u.toFun v.toFun w.toFun ξ - effCrossTri Q u.toFun v'.toFun w.toFun ξ := by
  rw [effAux_effCrossTri_eq Q (u := u.toFun) (v := (v - v').toFun) (effAux_integrable (u.1 0))
      (effAux_integrable (u.1 1)) (effAux_integrable (v - v').2),
    effAux_effCrossTri_eq Q (u := u.toFun) (v := v.toFun) (effAux_integrable (u.1 0))
      (effAux_integrable (u.1 1)) (effAux_integrable v.2),
    effAux_effCrossTri_eq Q (u := u.toFun) (v := v'.toFun) (effAux_integrable (u.1 0))
      (effAux_integrable (u.1 1)) (effAux_integrable v'.2)]
  simp only [EffSpace.toFun, Prod.snd_sub, BSpace.coe_sub]
  rw [effAux_rcx_sub]
  simp only [
    effAux_sliceInt_sub_right (measurable_sub_conj_bcf (Q 0) (Q 1))
      (norm_sub_conj_bcf_le (Q 0) (Q 1)) (effAux_integrable_rcx u.2)
      (effAux_integrable_rcx v.2) (effAux_integrable_rcx v'.2),
    effAux_sliceInt_sub_right (Q 0).continuous.measurable (Q 0).norm_coe_le_norm
      (effAux_integrable (u.1 0)) (effAux_integrable_rcx v.2) (effAux_integrable_rcx v'.2),
    effAux_sliceInt_sub_right (measurable_conj_bcf (Q 1)) (norm_conj_bcf_le (Q 1))
      (effAux_integrable (u.1 1)) (effAux_integrable_rcx v.2) (effAux_integrable_rcx v'.2),
    mul_sub, Finset.sum_sub_distrib]
  ring

/-- `ℬ^×` is additive in the third slot. -/
theorem effAux_effCrossTri_sub_right (Q : Fin 2 → Multiplier d) (u v w w' : EffSpace d)
    (ξ : Fin d → ℝ) :
    effCrossTri Q u.toFun v.toFun (w - w').toFun ξ =
      effCrossTri Q u.toFun v.toFun w.toFun ξ - effCrossTri Q u.toFun v.toFun w'.toFun ξ := by
  rw [effAux_effCrossTri_eq Q (u := u.toFun) (v := v.toFun) (w := (w - w').toFun)
      (effAux_integrable (u.1 0)) (effAux_integrable (u.1 1)) (effAux_integrable v.2),
    effAux_effCrossTri_eq Q (u := u.toFun) (v := v.toFun) (w := w.toFun)
      (effAux_integrable (u.1 0)) (effAux_integrable (u.1 1)) (effAux_integrable v.2),
    effAux_effCrossTri_eq Q (u := u.toFun) (v := v.toFun) (w := w'.toFun)
      (effAux_integrable (u.1 0)) (effAux_integrable (u.1 1)) (effAux_integrable v.2)]
  simp only [EffSpace.toFun, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, BSpace.coe_sub, sub_mul,
    Finset.sum_sub_distrib]
  ring

/-- Real-trilinearity of `ℬ` (Section 1.2.2): the three slot identities used below. -/
theorem effTri_sub_left (Q : Fin 2 → Multiplier d)
    (hQ : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p) (u u' v w : EffSpace d) :
    effTri Q hQ (u - u') v w = effTri Q hQ u v w - effTri Q hQ u' v w := by
  refine Prod.ext (funext fun η ↦ BSpace.ext fun ξ ↦ ?_) (BSpace.ext fun ξ ↦ ?_)
  · exact effAux_effDiagTri_sub_left Q η u u' v w ξ
  · exact effAux_effCrossTri_sub_left Q u u' v w ξ

theorem effTri_sub_mid (Q : Fin 2 → Multiplier d)
    (hQ : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p) (u v v' w : EffSpace d) :
    effTri Q hQ u (v - v') w = effTri Q hQ u v w - effTri Q hQ u v' w := by
  refine Prod.ext (funext fun η ↦ BSpace.ext fun ξ ↦ ?_) (BSpace.ext fun ξ ↦ ?_)
  · exact effAux_effDiagTri_sub_mid Q η u v v' w ξ
  · exact effAux_effCrossTri_sub_mid Q u v v' w ξ

theorem effTri_sub_right (Q : Fin 2 → Multiplier d)
    (hQ : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p) (u v w w' : EffSpace d) :
    effTri Q hQ u v (w - w') = effTri Q hQ u v w - effTri Q hQ u v w' := by
  refine Prod.ext (funext fun η ↦ BSpace.ext fun ξ ↦ ?_) (BSpace.ext fun ξ ↦ ?_)
  · exact effAux_effDiagTri_sub_right Q η u v w w' ξ
  · exact effAux_effCrossTri_sub_right Q u v w w' ξ

/-- `V(u) = ℬ(u,u,u)` is locally Lipschitz: `3KR²` on the `R`-ball. Proved
from the three slot identities (telescoping) and the bound. -/
theorem norm_effTri_self_sub_le (Q : Fin 2 → Multiplier d)
    (hQ : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ u v w : EffSpace d, ‖effTri Q hQ u v w‖ ≤ K * ‖u‖ * ‖v‖ * ‖w‖)
    {R : ℝ} {x y : EffSpace d} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖effTri Q hQ x x x - effTri Q hQ y y y‖ ≤ 3 * K * R ^ 2 * ‖x - y‖ := by
  have hsplit : effTri Q hQ x x x - effTri Q hQ y y y =
      effTri Q hQ (x - y) x x + effTri Q hQ y (x - y) x + effTri Q hQ y y (x - y) := by
    rw [effTri_sub_left, effTri_sub_mid, effTri_sub_right]; abel
  have hxy := norm_nonneg (x - y)
  have hx0 := norm_nonneg x
  have hy0 := norm_nonneg y
  have hR : 0 ≤ R := hx0.trans hx
  have e1 : K * ‖x - y‖ * ‖x‖ * ‖x‖ ≤ K * ‖x - y‖ * R * R := by gcongr
  have e2 : K * ‖y‖ * ‖x - y‖ * ‖x‖ ≤ K * R * ‖x - y‖ * R := by gcongr
  have e3 : K * ‖y‖ * ‖y‖ * ‖x - y‖ ≤ K * R * R * ‖x - y‖ := by gcongr
  rw [hsplit]
  calc _ ≤ ‖effTri Q hQ (x - y) x x‖ + ‖effTri Q hQ y (x - y) x‖ +
        ‖effTri Q hQ y y (x - y)‖ := norm_add₃_le
    _ ≤ K * ‖x - y‖ * ‖x‖ * ‖x‖ + K * ‖y‖ * ‖x - y‖ * ‖x‖ + K * ‖y‖ * ‖y‖ * ‖x - y‖ := by
        gcongr <;> exact hK _ _ _
    _ ≤ 3 * K * R ^ 2 * ‖x - y‖ := by linarith

end WaveTurbulence

