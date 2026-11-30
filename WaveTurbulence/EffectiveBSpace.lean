/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.MainCharacterizations
public import WaveTurbulence.SobolevW11Char

/-!
# The Banach space `B = W^{1,∞} ∩ W^{1,1}(ℝ^d; ℂ)`

The effective system (MS) of the paper is posed in `X_eff = (W^{1,∞} ∩ W^{1,1})(ℝ^d; ℝ² × ℂ)`
(Section 1.2.2). The library works with triples of complex-valued functions in
`B = W^{1,∞} ∩ W^{1,1}(ℝ^d; ℂ)`, with the sum norm `‖u‖_∞ + ‖u‖_1 + ∑_j (‖∂_j u‖_∞ + ‖∂_j u‖_1)`.
This file makes `B` a real normed space.

* `partials u` is the classical a.e. gradient. `bNorm u := w1InfW11Norm u (partials u)` is the
  sum norm, and `bNorm_eq_w1InfW11Norm` gives agreement with every weak gradient.
* `BSpace d` is the real normed space of `MemW1InfW11` functions with the norm `(bNorm u).toReal`.
  It comes with sup, Lipschitz and `L¹` controls, and evaluation as a CLM of norm `≤ 1`.
* `B` is closed under complex conjugation and `crossOrient`, with the same norm.

Completeness of `B`, and the comparison of norm-continuous paths with `C([0,δ], B)` paths, are in
`EffectiveBSpaceComplete`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal ComplexConjugate
open MeasureTheory Filter Topology Set

set_option autoImplicit false

namespace WaveTurbulence

variable {d : ℕ}

/-! ### Quantitative forms of `w11Aux_lipschitz` and `w11Aux_bounded` -/

/-- Quantitative form of `w11Aux_lipschitz`: `u` is `∑ j, ‖g_j‖_∞`-Lipschitz (sup norm on
`ℝ^d`). Same proof as `w11Aux_lipschitz`, with the constant exposed. -/
theorem w11Aux_lipschitzWith_sum {u : (Fin d → ℝ) → ℂ} {g : Fin d → (Fin d → ℝ) → ℂ}
    (h : IsW1InfW11Grad u g) : LipschitzWith (∑ j, (eLpNorm (g j) ⊤ volume).toNNReal) u := by
  have hB : ∀ j, ∀ᵐ y ∂volume, ‖g j y‖ ≤ ((eLpNorm (g j) ⊤ volume).toNNReal : ℝ) := fun j ↦ by
    simpa only [ENNReal.coe_toNNReal_eq_toReal] using w11Aux_ae_norm_le (h.grad_memLp_top j)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  let φn : ℕ → ContDiffBump (0 : Fin d → ℝ) := fun n ↦
    ⟨1 / ((n : ℝ) + 2), 1 / ((n : ℝ) + 1), by positivity,
      one_div_lt_one_div_of_lt (by positivity) (by linarith)⟩
  have hr : Tendsto (fun n ↦ (φn n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hx := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) hr h.continuous x
  have hy := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) hr h.continuous y
  exact le_of_tendsto' (hx.dist hy) fun n ↦
    (w11Aux_lipschitz_mollify h.continuous h.isWeakPartialDeriv
      (B := fun j ↦ (eLpNorm (g j) ⊤ volume).toNNReal) hB (φn n)).dist_le_mul x y

/-- Quantitative form of `w11Aux_bounded`: a continuous `L^∞` function is bounded everywhere by
its essential supremum. -/
theorem w11Aux_norm_le_eLpNorm_top {u : (Fin d → ℝ) → ℂ} (hc : Continuous u)
    (h : MemLp u ⊤ volume) (x : Fin d → ℝ) : ‖u x‖ ≤ (eLpNorm u ⊤ volume).toReal := by
  by_contra hx
  have hS : IsOpen {y | (eLpNorm u ⊤ volume).toReal < ‖u y‖} := isOpen_lt continuous_const hc.norm
  have h0 : volume {y | (eLpNorm u ⊤ volume).toReal < ‖u y‖} = 0 := by
    have := w11Aux_ae_norm_le h
    rw [ae_iff] at this
    simpa using this
  rw [hS.measure_eq_zero_iff volume] at h0
  have hxS : x ∈ {y | (eLpNorm u ⊤ volume).toReal < ‖u y‖} := not_le.1 hx
  rw [h0] at hxS
  exact hxS

/-! ## The Banach space `B` -/

/-- The classical partial derivatives `x ↦ fderiv u x e_j` (`0` where `u` is not
differentiable). For `u ∈ B` they form a weak gradient (`isW1InfW11Grad_partials`). -/
def partials (u : (Fin d → ℝ) → ℂ) : Fin d → (Fin d → ℝ) → ℂ :=
  fun j x ↦ fderiv ℝ u x (Pi.single j 1)

/-- The sum norm of `B`, computed with the classical partials. By
`bNorm_eq_w1InfW11Norm` it equals `w1InfW11Norm u g` for every weak gradient `g`. -/
def bNorm (u : (Fin d → ℝ) → ℂ) : ℝ≥0∞ := w1InfW11Norm u (partials u)

/-- For `u ∈ B` the classical partials form a weak gradient (Rademacher's theorem,
`w11Aux_isWeakPartialDeriv_of_lipschitz` and `memW1InfW11_iff`). -/
theorem isW1InfW11Grad_partials {u : (Fin d → ℝ) → ℂ} (hu : MemW1InfW11 u) :
    IsW1InfW11Grad u (partials u) := by
  obtain ⟨-, ⟨K, hK⟩, -, hdu⟩ := (memW1InfW11_iff u).1 hu
  obtain ⟨g, hg⟩ := hu
  exact
    { continuous := hg.continuous
      memLp_top := hg.memLp_top
      memLp_one := hg.memLp_one
      grad_memLp_top := fun j ↦ w11Aux_memLp_top_fderiv_apply hK _
      grad_memLp_one := fun j ↦ memLp_one_iff_integrable.2 (hdu.apply_continuousLinearMap _)
      isWeakPartialDeriv := fun j ↦ w11Aux_isWeakPartialDeriv_of_lipschitz hK j }

theorem bNorm_eq_w1InfW11Norm {u : (Fin d → ℝ) → ℂ} {g : Fin d → (Fin d → ℝ) → ℂ}
    (h : IsW1InfW11Grad u g) : bNorm u = w1InfW11Norm u g :=
  w1InfW11Norm_congr (isW1InfW11Grad_partials ⟨g, h⟩) h

/-- `B` is closed under the vector operations. -/
theorem memW1InfW11_zero : MemW1InfW11 (0 : (Fin d → ℝ) → ℂ) := by
  refine w11Aux_mpr ⟨⟨0, fun x ↦ by simp⟩, ⟨0, LipschitzWith.const 0⟩,
    integrable_zero (Fin d → ℝ) ℂ volume, ?_⟩
  simp only [fderiv_zero, Pi.zero_apply]
  exact integrable_zero (Fin d → ℝ) ((Fin d → ℝ) →L[ℝ] ℂ) volume

theorem MemW1InfW11.add {u v : (Fin d → ℝ) → ℂ} (hu : MemW1InfW11 u) (hv : MemW1InfW11 v) :
    MemW1InfW11 (u + v) := by
  obtain ⟨⟨C, hC⟩, ⟨K, hK⟩, hu1, hdu⟩ := (memW1InfW11_iff u).1 hu
  obtain ⟨⟨C', hC'⟩, ⟨K', hK'⟩, hv1, hdv⟩ := (memW1InfW11_iff v).1 hv
  refine w11Aux_mpr ⟨⟨C + C', fun x ↦ (norm_add_le (u x) (v x)).trans (add_le_add (hC x) (hC' x))⟩,
    ⟨K + K', hK.add hK'⟩, hu1.add hv1, (hdu.add hdv).congr ?_⟩
  filter_upwards [hK.ae_differentiableAt, hK'.ae_differentiableAt] with x hx hx'
  exact (fderiv_add hx hx').symm

theorem MemW1InfW11.const_smul (c : ℝ) {u : (Fin d → ℝ) → ℂ} (hu : MemW1InfW11 u) :
    MemW1InfW11 (c • u) := by
  obtain ⟨⟨C, hC⟩, ⟨K, hK⟩, hu1, hdu⟩ := (memW1InfW11_iff u).1 hu
  refine w11Aux_mpr ⟨⟨‖c‖ * C, fun x ↦ ?_⟩, ⟨‖c‖₊ * K, (lipschitzWith_smul c).comp hK⟩,
    hu1.smul c, (hdu.smul c).congr ?_⟩
  · rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg c)
  · filter_upwards [hK.ae_differentiableAt] with x hx
    exact (fderiv_const_smul hx c).symm

/-! ### The sum norm on `B` -/

theorem bAux_ae_differentiableAt {u : (Fin d → ℝ) → ℂ} (hu : MemW1InfW11 u) :
    ∀ᵐ x ∂volume, DifferentiableAt ℝ u x := by
  obtain ⟨-, ⟨K, hK⟩, -, -⟩ := (memW1InfW11_iff u).1 hu
  exact hK.ae_differentiableAt

theorem bAux_partials_add_ae {u v : (Fin d → ℝ) → ℂ} (hu : MemW1InfW11 u) (hv : MemW1InfW11 v)
    (j : Fin d) : partials (u + v) j =ᵐ[volume] partials u j + partials v j := by
  filter_upwards [bAux_ae_differentiableAt hu, bAux_ae_differentiableAt hv] with x hx hx'
  simp only [partials, Pi.add_apply, fderiv_add hx hx', add_apply]

theorem bAux_partials_smul_ae (c : ℝ) {u : (Fin d → ℝ) → ℂ} (hu : MemW1InfW11 u) (j : Fin d) :
    partials (c • u) j =ᵐ[volume] c • partials u j := by
  filter_upwards [bAux_ae_differentiableAt hu] with x hx
  simp only [partials, Pi.smul_apply, fderiv_const_smul hx c, smul_apply]

theorem bAux_bNorm_ne_top {u : (Fin d → ℝ) → ℂ} (hu : MemW1InfW11 u) : bNorm u ≠ ⊤ := by
  have h := isW1InfW11Grad_partials hu
  unfold bNorm w1InfW11Norm
  refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨h.memLp_top.eLpNorm_ne_top,
    h.memLp_one.eLpNorm_ne_top⟩, ENNReal.sum_ne_top.2 fun j _ ↦ ENNReal.add_ne_top.2
      ⟨(h.grad_memLp_top j).eLpNorm_ne_top, (h.grad_memLp_one j).eLpNorm_ne_top⟩⟩

theorem bAux_bNorm_add_le {u v : (Fin d → ℝ) → ℂ} (hu : MemW1InfW11 u) (hv : MemW1InfW11 v) :
    bNorm (u + v) ≤ bNorm u + bNorm v := by
  have hj : ∀ j p, 1 ≤ p → eLpNorm (partials (u + v) j) p volume ≤
      eLpNorm (partials u j) p volume + eLpNorm (partials v j) p volume := fun j p hp ↦ by
    rw [eLpNorm_congr_ae (bAux_partials_add_ae hu hv j)]
    exact eLpNorm_add_le hp
  unfold bNorm w1InfW11Norm
  calc eLpNorm (u + v) ⊤ volume + eLpNorm (u + v) 1 volume +
        ∑ j, (eLpNorm (partials (u + v) j) ⊤ volume + eLpNorm (partials (u + v) j) 1 volume)
      ≤ (eLpNorm u ⊤ volume + eLpNorm v ⊤ volume) + (eLpNorm u 1 volume + eLpNorm v 1 volume) +
        ∑ j, ((eLpNorm (partials u j) ⊤ volume + eLpNorm (partials v j) ⊤ volume) +
          (eLpNorm (partials u j) 1 volume + eLpNorm (partials v j) 1 volume)) := by
        gcongr with j
        · exact eLpNorm_add_le le_top
        · exact eLpNorm_add_le le_rfl
        · exact hj j ⊤ le_top
        · exact hj j 1 le_rfl
    _ = _ := by
        simp only [Finset.sum_add_distrib]
        ring

theorem bAux_bNorm_smul (c : ℝ) {u : (Fin d → ℝ) → ℂ} (hu : MemW1InfW11 u) :
    bNorm (c • u) = ‖c‖ₑ * bNorm u := by
  have hj : ∀ j p, eLpNorm (partials (c • u) j) p volume =
      ‖c‖ₑ * eLpNorm (partials u j) p volume := fun j p ↦ by
    rw [eLpNorm_congr_ae (bAux_partials_smul_ae c hu j), eLpNorm_const_smul]
  unfold bNorm w1InfW11Norm
  simp only [hj, eLpNorm_const_smul, ← mul_add, ← Finset.mul_sum]

theorem bAux_eq_zero_of_bNorm_eq_zero {u : (Fin d → ℝ) → ℂ} (hu : MemW1InfW11 u)
    (h : bNorm u = 0) : u = 0 := by
  have hc := (isW1InfW11Grad_partials hu).continuous
  unfold bNorm w1InfW11Norm at h
  have h0 : eLpNorm u ⊤ volume = 0 := (add_eq_zero.1 (add_eq_zero.1 h).1).1
  rw [eLpNorm_eq_zero_iff ENNReal.top_ne_zero] at h0
  exact (Continuous.ae_eq_iff_eq volume hc continuous_zero).1 h0

theorem bAux_bNorm_zero : bNorm (0 : (Fin d → ℝ) → ℂ) = 0 := by
  have hp : partials (0 : (Fin d → ℝ) → ℂ) = 0 := by
    funext j x
    simp [partials, fderiv_zero]
  unfold bNorm w1InfW11Norm
  simp [hp]

theorem bAux_eLpNorm_top_le_bNorm (u : (Fin d → ℝ) → ℂ) : eLpNorm u ⊤ volume ≤ bNorm u := by
  unfold bNorm w1InfW11Norm
  exact le_add_right le_self_add

theorem bAux_eLpNorm_one_le_bNorm (u : (Fin d → ℝ) → ℂ) : eLpNorm u 1 volume ≤ bNorm u := by
  unfold bNorm w1InfW11Norm
  exact le_add_right le_add_self

/-- Function-level sup bound. -/
theorem bAux_norm_le_bNorm {u : (Fin d → ℝ) → ℂ} (hu : MemW1InfW11 u) (ξ : Fin d → ℝ) :
    ‖u ξ‖ ≤ (bNorm u).toReal := by
  have h := isW1InfW11Grad_partials hu
  exact (w11Aux_norm_le_eLpNorm_top h.continuous h.memLp_top ξ).trans
    (ENNReal.toReal_mono (bAux_bNorm_ne_top hu) (bAux_eLpNorm_top_le_bNorm u))

/-- Function-level Lipschitz bound (sup norm on `ℝ^d`). -/
theorem bAux_lipschitzWith_bNorm {u : (Fin d → ℝ) → ℂ} (hu : MemW1InfW11 u) :
    LipschitzWith (bNorm u).toNNReal u := by
  have h := isW1InfW11Grad_partials hu
  refine (w11Aux_lipschitzWith_sum h).weaken ?_
  have hle : ((∑ j, (eLpNorm (partials u j) ⊤ volume).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ bNorm u := by
    rw [ENNReal.ofNNReal_finsetSum]
    simp_rw [ENNReal.coe_toNNReal (h.grad_memLp_top _).eLpNorm_ne_top]
    unfold bNorm w1InfW11Norm
    exact le_add_left (Finset.sum_le_sum fun j _ ↦ le_self_add)
  calc (∑ j, (eLpNorm (partials u j) ⊤ volume).toNNReal : ℝ≥0)
      = ((∑ j, (eLpNorm (partials u j) ⊤ volume).toNNReal : ℝ≥0) : ℝ≥0∞).toNNReal :=
        (ENNReal.toNNReal_coe _).symm
    _ ≤ (bNorm u).toNNReal := ENNReal.toNNReal_mono (bAux_bNorm_ne_top hu) hle

/-- `B` as a real subspace of `ℝ^d → ℂ`. -/
def bSubmodule (d : ℕ) : Submodule ℝ ((Fin d → ℝ) → ℂ) where
  carrier := {u | MemW1InfW11 u}
  add_mem' hu hv := MemW1InfW11.add hu hv
  zero_mem' := memW1InfW11_zero
  smul_mem' c _ hu := MemW1InfW11.const_smul c hu

/-- **The space `B = W^{1,∞} ∩ W^{1,1}(ℝ^d;ℂ)` with its sum norm**, as a real normed space. A type
synonym of `bSubmodule d`, so that the pointwise topology of `ℝ^d → ℂ` does not leak in; the only
topology is the norm topology. -/
def BSpace (d : ℕ) : Type := bSubmodule d

namespace BSpace

instance : AddCommGroup (BSpace d) := inferInstanceAs (AddCommGroup (bSubmodule d))
instance : Module ℝ (BSpace d) := inferInstanceAs (Module ℝ (bSubmodule d))

instance : CoeFun (BSpace d) (fun _ ↦ (Fin d → ℝ) → ℂ) :=
  ⟨fun u ↦ Subtype.val (show bSubmodule d from u)⟩

/-- The element of `B` with continuous representative `u`. -/
def mk (u : (Fin d → ℝ) → ℂ) (hu : MemW1InfW11 u) : BSpace d :=
  (⟨u, hu⟩ : bSubmodule d)

@[simp] theorem coe_mk (u : (Fin d → ℝ) → ℂ) (hu : MemW1InfW11 u) : ⇑(mk u hu) = u := rfl

theorem memW1InfW11 (u : BSpace d) : MemW1InfW11 ⇑u := (show bSubmodule d from u).2

@[ext] theorem ext {u v : BSpace d} (h : ∀ ξ, u ξ = v ξ) : u = v :=
  Subtype.ext (funext h)

@[simp] theorem coe_add (u v : BSpace d) : ⇑(u + v) = ⇑u + ⇑v := rfl
@[simp] theorem coe_sub (u v : BSpace d) : ⇑(u - v) = ⇑u - ⇑v := rfl
@[simp] theorem coe_smul (c : ℝ) (u : BSpace d) : ⇑(c • u) = c • ⇑u := rfl

instance : Norm (BSpace d) := ⟨fun u ↦ (bNorm ⇑u).toReal⟩

theorem norm_def (u : BSpace d) : ‖u‖ = (bNorm ⇑u).toReal := rfl

/-- The norm axioms (finiteness, triangle via a.e. additivity of `fderiv`,
homogeneity, definiteness via continuity). -/
theorem normedSpaceCore : NormedSpace.Core ℝ (BSpace d) := by
  refine
    { norm_nonneg := fun u ↦ ENNReal.toReal_nonneg
      norm_smul := fun c u ↦ ?_
      norm_triangle := fun u v ↦ ?_
      norm_eq_zero_iff := fun u ↦ ?_ }
  · rw [norm_def, norm_def, coe_smul, bAux_bNorm_smul c u.memW1InfW11, ENNReal.toReal_mul,
      toReal_enorm]
  · rw [norm_def, norm_def, norm_def, coe_add,
      ← ENNReal.toReal_add (bAux_bNorm_ne_top u.memW1InfW11) (bAux_bNorm_ne_top v.memW1InfW11)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨bAux_bNorm_ne_top u.memW1InfW11,
      bAux_bNorm_ne_top v.memW1InfW11⟩) (bAux_bNorm_add_le u.memW1InfW11 v.memW1InfW11)
  · have h0 : ⇑(0 : BSpace d) = (0 : (Fin d → ℝ) → ℂ) := rfl
    rw [norm_def, ENNReal.toReal_eq_zero_iff]
    constructor
    · rintro (h | h)
      · ext ξ
        rw [bAux_eq_zero_of_bNorm_eq_zero u.memW1InfW11 h, h0]
      · exact absurd h (bAux_bNorm_ne_top u.memW1InfW11)
    · rintro rfl
      left
      rw [h0, bAux_bNorm_zero]

instance : NormedAddCommGroup (BSpace d) := NormedAddCommGroup.ofCore normedSpaceCore
instance : NormedSpace ℝ (BSpace d) := NormedSpace.ofCore normedSpaceCore

/-- Norm controls: sup, Lipschitz (the quantitative form of `w11Aux_lipschitz`) and `L¹`. -/
theorem norm_apply_le (u : BSpace d) (ξ : Fin d → ℝ) : ‖u ξ‖ ≤ ‖u‖ := by
  rw [norm_def]
  exact bAux_norm_le_bNorm u.memW1InfW11 ξ

theorem lipschitzWith (u : BSpace d) : LipschitzWith ‖u‖₊ ⇑u := by
  have h : ‖u‖₊ = (bNorm ⇑u).toNNReal := NNReal.eq (by rw [coe_nnnorm, norm_def]; rfl)
  rw [h]
  exact bAux_lipschitzWith_bNorm u.memW1InfW11

theorem eLpNorm_one_le (u : BSpace d) : eLpNorm (⇑u) 1 volume ≤ ENNReal.ofReal ‖u‖ := by
  rw [norm_def, ENNReal.ofReal_toReal (bAux_bNorm_ne_top u.memW1InfW11)]
  exact bAux_eLpNorm_one_le_bNorm _

theorem bNorm_coe (u : BSpace d) : bNorm ⇑u = ENNReal.ofReal ‖u‖ := by
  rw [norm_def, ENNReal.ofReal_toReal (bAux_bNorm_ne_top u.memW1InfW11)]

/-- Evaluation at `ξ` as a continuous `ℝ`-linear functional of norm `≤ 1`. -/
def evalCLM (ξ : Fin d → ℝ) : BSpace d →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u ξ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl } 1
    fun u ↦ by rw [one_mul]; exact norm_apply_le u ξ

@[simp] theorem evalCLM_apply (ξ : Fin d → ℝ) (u : BSpace d) : evalCLM ξ u = u ξ := rfl

end BSpace

/-- A `B`-norm bound gives a sup bound and a Lipschitz bound. -/
theorem norm_le_and_lipschitzWith_of_bNorm_le {u : (Fin d → ℝ) → ℂ} (hu : MemW1InfW11 u)
    {C : ℝ≥0} (h : bNorm u ≤ C) : (∀ ξ, ‖u ξ‖ ≤ C) ∧ LipschitzWith C u := by
  refine ⟨fun ξ ↦ (bAux_norm_le_bNorm hu ξ).trans (ENNReal.toReal_le_coe_of_le_coe h),
    (bAux_lipschitzWith_bNorm hu).weaken ?_⟩
  exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top h).trans_eq (ENNReal.toNNReal_coe C)

/-! ## Conjugation and `crossOrient` preserve `B` and the sum norm -/

/-- Complex conjugation preserves `B`. -/
theorem memW1InfW11_conj {u : (Fin d → ℝ) → ℂ} (hu : MemW1InfW11 u) :
    MemW1InfW11 (fun ξ ↦ conj (u ξ)) := by
  obtain ⟨⟨C, hC⟩, ⟨K, hK⟩, hu1, hdu⟩ := (memW1InfW11_iff u).1 hu
  have hfd : ∀ x, fderiv ℝ (fun ξ ↦ conj (u ξ)) x =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ u x) := fun x ↦ by
    rw [show (fun ξ ↦ conj (u ξ)) = Complex.conjCLE ∘ u from
      funext fun ξ ↦ (Complex.conjCLE_apply _).symm]
    exact Complex.conjCLE.comp_fderiv
  refine w11Aux_mpr ⟨⟨C, fun x ↦ by simpa using hC x⟩,
    ⟨K, LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [Complex.dist_conj_conj] using hK.dist_le_mul x y⟩,
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hu1, ?_⟩
  simp_rw [hfd]
  exact ((ContinuousLinearMap.compL ℝ (Fin d → ℝ) ℂ ℂ)
    (Complex.conjCLE : ℂ →L[ℝ] ℂ)).integrable_comp hdu

/-- Complex conjugation preserves the sum norm (no membership hypothesis needed:
`partials (conj ∘ u) = conj ∘ partials u` everywhere). -/
theorem bNorm_conj (u : (Fin d → ℝ) → ℂ) :
    bNorm (fun ξ ↦ conj (u ξ)) = bNorm u := by
  have hp : ∀ j, partials (fun ξ ↦ conj (u ξ)) j = conj (partials u j) := fun j ↦ by
    funext x
    have : (fun ξ ↦ conj (u ξ)) = Complex.conjCLE ∘ u :=
      funext fun ξ ↦ (Complex.conjCLE_apply _).symm
    simp only [partials, this, Complex.conjCLE.comp_fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Pi.conj_apply]
  have hu' : (fun ξ ↦ conj (u ξ)) = conj u := funext fun ξ ↦ (Pi.conj_apply u ξ).symm
  unfold bNorm w1InfW11Norm
  simp only [hp]
  rw [hu', eLpNorm_conj, eLpNorm_conj]
  simp only [eLpNorm_conj]

/-- `crossOrient η` preserves `B`. -/
theorem memW1InfW11_crossOrient (η : Fin 2) {u : (Fin d → ℝ) → ℂ} (hu : MemW1InfW11 u) :
    MemW1InfW11 (crossOrient η u) := by
  unfold crossOrient
  split_ifs
  · exact hu
  · exact memW1InfW11_conj hu

/-- `crossOrient η` preserves the sum norm. -/
theorem bNorm_crossOrient (η : Fin 2) (u : (Fin d → ℝ) → ℂ) :
    bNorm (crossOrient η u) = bNorm u := by
  unfold crossOrient
  split_ifs
  · rfl
  · exact bNorm_conj u

end WaveTurbulence
