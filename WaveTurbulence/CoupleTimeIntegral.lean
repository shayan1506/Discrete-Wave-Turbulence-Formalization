/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.CoupleObjects
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Time integrals over `I_T(t)` and `I_C(t)`

Two steps in the proof of Proposition 2.12:
* `LabelledTree.setIntegral_timeDomain_mul`: the substitution `t_𝔫 = c t'_𝔫` gives
  `∫_{I_T(ct)} F = c^{|𝒩(T)|} ∫_{I_T(t)} F(c ·)` for `c > 0`. It is used with `c = ε⁻¹`: the
  substitution `t_𝔫 ↦ ε⁻¹t_𝔫` of the `n(C)` node times cancels the prefactor `ε^{n(C)}`;
* `Couple.setIntegral_timeDomain_prod`: for product integrands,
  `∫_{I_C(t)} ∏_{𝔫 ∈ 𝒩(C)} g_𝔫(t_𝔫) = ∫_{I_T(t)} ∏ g_𝔫 · ∫_{I_{T'}(t)} ∏ g_𝔫`, because
  `I_C(t) = I_T(t) × I_{T'}(t)` (Fubini).
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree MeasureTheory Set
open scoped Pointwise

namespace LabelledTree

theorem smul_timeDomain (T : LabelledTree) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    c • T.timeDomain t = T.timeDomain (c * t) := by
  ext τ
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨τ', ⟨h1, h2⟩, rfl⟩
    refine ⟨fun v ↦ ?_, fun v w hvw ↦ ?_⟩
    · obtain ⟨a, b⟩ := h1 v
      simp only [Pi.smul_apply, smul_eq_mul]
      exact ⟨mul_nonneg hc.le a, mul_le_mul_of_nonneg_left b hc.le⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (h2 v w hvw) hc.le
  · rintro ⟨h1, h2⟩
    refine ⟨c⁻¹ • τ, ⟨fun v ↦ ?_, fun v w hvw ↦ ?_⟩, by simp [smul_smul, hc.ne']⟩
    · obtain ⟨a, b⟩ := h1 v
      simp only [Pi.smul_apply, smul_eq_mul]
      refine ⟨mul_nonneg (inv_nonneg.mpr hc.le) a, ?_⟩
      rw [inv_mul_le_iff₀ hc]
      exact b
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (h2 v w hvw) (inv_nonneg.mpr hc.le)

/-- **Rescaling the node times**: `∫_{I_T(ct)} F = c^{|𝒩(T)|} ∫_{I_T(t)} F(c ·)` for `c > 0`. -/
theorem setIntegral_timeDomain_mul (T : LabelledTree) {c : ℝ} (hc : 0 < c) (t : ℝ)
    (F : (↥T.nodeSet → ℝ) → ℂ) :
    ∫ τ in T.timeDomain (c * t), F τ =
      ((c ^ T.nodeSet.card : ℝ) : ℂ) * ∫ τ in T.timeDomain t, F (c • τ) := by
  rw [Measure.setIntegral_comp_smul_of_pos volume F _ hc, smul_timeDomain T hc,
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul, mul_inv_cancel₀ (pow_ne_zero _ hc.ne'), Complex.ofReal_one, one_mul]

end LabelledTree

namespace Couple

variable (C : Couple)

theorem timeDomain_eq_preimage (t : ℝ) :
    C.timeDomain t = (MeasurableEquiv.sumPiEquivProdPi fun _ : C.Node ↦ ℝ) ⁻¹'
      (C.T.timeDomain t ×ˢ C.T'.timeDomain t) := rfl

/-- **Fubini on `I_C(t) = I_T(t) × I_{T'}(t)`** for product integrands. -/
theorem setIntegral_timeDomain_prod (t : ℝ) (g : C.Node → ℝ → ℂ) :
    ∫ τ in C.timeDomain t, ∏ v, g v (τ v) =
      (∫ τ in C.T.timeDomain t, ∏ v, g (Sum.inl v) (τ v)) *
        ∫ τ in C.T'.timeDomain t, ∏ v, g (Sum.inr v) (τ v) := by
  have hmp := volume_measurePreserving_sumPiEquivProdPi (fun _ : C.Node ↦ ℝ)
  have h := hmp.setIntegral_preimage_emb
    (MeasurableEquiv.sumPiEquivProdPi fun _ : C.Node ↦ ℝ).measurableEmbedding
    (fun y : (↥C.T.nodeSet → ℝ) × (↥C.T'.nodeSet → ℝ) ↦
      (∏ v, g (Sum.inl v) (y.1 v)) * ∏ v, g (Sum.inr v) (y.2 v))
    (C.T.timeDomain t ×ˢ C.T'.timeDomain t)
  rw [timeDomain_eq_preimage]
  have hfun : ∀ τ : C.Node → ℝ, ∏ v, g v (τ v) =
      (∏ v, g (Sum.inl v) (((MeasurableEquiv.sumPiEquivProdPi fun _ : C.Node ↦ ℝ) τ).1 v)) *
        ∏ v, g (Sum.inr v) (((MeasurableEquiv.sumPiEquivProdPi fun _ : C.Node ↦ ℝ) τ).2 v) :=
    fun τ ↦ Fintype.prod_sum_type _
  simp_rw [hfun]
  rw [h]
  exact setIntegral_prod_mul (μ := volume) (ν := volume)
    (fun x : ↥C.T.nodeSet → ℝ ↦ ∏ v, g (Sum.inl v) (x v))
    (fun y : ↥C.T'.nodeSet → ℝ ↦ ∏ v, g (Sum.inr v) (y v)) _ _

end Couple

end WaveTurbulence
