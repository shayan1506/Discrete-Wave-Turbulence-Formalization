/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.FlowerX
public import WaveTurbulence.QNLSSystem

/-!
# Bridges for the solutions of (qNLS), and a measurability fact

* `isQNLSSolution_iff_isIPSolutionX`: `f = e^{itΔ} G` solves (qNLS) iff `G ∈ 𝒳²` solves the
  interaction-picture equation (1.4);
* `exists_pathPair_of_isQNLSSolution`: every solution of (qNLS) is of this form on `[0,T]`;
* `measurable_iSup_flowerKernelSum`: the integrand of `FlowerKernelNormBound` is measurable in the
  pinned time.

Helpers carry the prefix `qnlsAux_`:
* the group law of `e^{itΔ}` (`qnlsAux_expILaplacian_add`, `qnlsAux_expILaplacian_zero`,
  `qnlsAux_expILaplacian_neg_cancel`, `qnlsAux_expILaplacian_cancel_neg`);
* `e^{itΔ}` is a linear isometry (`qnlsAux_expILaplacianₗᵢ`, `qnlsAux_norm_expILaplacian`);
* strong continuity (`qnlsAux_continuous_expILaplacian_left`) and joint continuity
  (`qnlsAux_continuous_expILaplacian`) on `ℝ × H^s`;
* strong measurability of `s ↦ 𝒢_T(t,s,k,k_𝔣)` (`qnlsAux_stronglyMeasurable_kernel`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal ComplexConjugate
open MeasureTheory Set Filter Topology

set_option autoImplicit false

namespace WaveTurbulence

open Torus Sobolev

/-! ## Helpers: the free Schrödinger group on `H^s` -/

section QnlsAuxGroup

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {s : ℝ} {hs : (d : ℝ) / 2 < s}

omit [Fact (0 < L)] in
/-- The symbol `e^{-it|k|²}` has modulus one. -/
theorem qnlsAux_norm_symbol (t : ℝ) (n : Fin d → ℤ) :
    ‖Complex.exp (((-(t * sqNorm (freq L n)) : ℝ) : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- **Group law** `e^{itΔ} e^{it'Δ} = e^{i(t+t')Δ}`. -/
theorem qnlsAux_expILaplacian_add (t t' : ℝ) (u : Sobolev d L s hs) :
    expILaplacian t (expILaplacian t' u) = expILaplacian (t + t') u := by
  refine ext_fourierHat (funext fun n ↦ ?_)
  rw [fourierHat_expILaplacian, fourierHat_expILaplacian, fourierHat_expILaplacian, ← mul_assoc,
    ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- `e^{i0Δ} = id`. -/
theorem qnlsAux_expILaplacian_zero (u : Sobolev d L s hs) : expILaplacian 0 u = u := by
  refine ext_fourierHat (funext fun n ↦ ?_)
  rw [fourierHat_expILaplacian]
  simp

theorem qnlsAux_expILaplacian_neg_cancel (t : ℝ) (u : Sobolev d L s hs) :
    expILaplacian (-t) (expILaplacian t u) = u := by
  rw [qnlsAux_expILaplacian_add, neg_add_cancel, qnlsAux_expILaplacian_zero]

theorem qnlsAux_expILaplacian_cancel_neg (t : ℝ) (u : Sobolev d L s hs) :
    expILaplacian t (expILaplacian (-t) u) = u := by
  rw [qnlsAux_expILaplacian_add, add_neg_cancel, qnlsAux_expILaplacian_zero]

theorem qnlsAux_expILaplacian_add_apply (t : ℝ) (u v : Sobolev d L s hs) :
    expILaplacian t (u + v) = expILaplacian t u + expILaplacian t v := by
  refine ext_fourierHat (funext fun n ↦ ?_)
  rw [fourierHat_add, Pi.add_apply, fourierHat_expILaplacian, fourierHat_expILaplacian,
    fourierHat_expILaplacian, fourierHat_add, Pi.add_apply, mul_add]

theorem qnlsAux_expILaplacian_smul_apply (t : ℝ) (c : ℂ) (u : Sobolev d L s hs) :
    expILaplacian t (c • u) = c • expILaplacian t u := by
  refine ext_fourierHat (funext fun n ↦ ?_)
  rw [fourierHat_smul, Pi.smul_apply, fourierHat_expILaplacian, fourierHat_expILaplacian,
    fourierHat_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- **Isometry** `‖e^{itΔ}u‖_{H^s} = ‖u‖_{H^s}`. -/
theorem qnlsAux_norm_expILaplacian (t : ℝ) (u : Sobolev d L s hs) :
    ‖expILaplacian t u‖ = ‖u‖ := by
  have h : ‖expILaplacian t u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [fourierHat_expILaplacian, norm_mul, qnlsAux_norm_symbol, one_mul]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- `e^{itΔ}` as a linear isometry of `H^s`. -/
def qnlsAux_expILaplacianₗᵢ (t : ℝ) : Sobolev d L s hs →ₗᵢ[ℂ] Sobolev d L s hs where
  toFun := expILaplacian t
  map_add' := qnlsAux_expILaplacian_add_apply t
  map_smul' := qnlsAux_expILaplacian_smul_apply t
  norm_map' := qnlsAux_norm_expILaplacian t

theorem qnlsAux_expILaplacianₗᵢ_apply (t : ℝ) (u : Sobolev d L s hs) :
    qnlsAux_expILaplacianₗᵢ t u = expILaplacian t u := rfl

theorem qnlsAux_norm_expILaplacian_sub (t : ℝ) (u v : Sobolev d L s hs) :
    ‖expILaplacian t u - expILaplacian t v‖ = ‖u - v‖ := by
  rw [← qnlsAux_expILaplacianₗᵢ_apply, ← qnlsAux_expILaplacianₗᵢ_apply, ← map_sub,
    LinearIsometry.norm_map]

/-- **Strong continuity**: `t ↦ e^{itΔ}u` is continuous for fixed `u` (dominated convergence on
the weighted Fourier coefficients). -/
theorem qnlsAux_continuous_expILaplacian_left (u : Sobolev d L s hs) :
    Continuous fun t : ℝ ↦ expILaplacian t u := by
  refine continuous_of_dominated (fun n ↦ ?_) u.summable_weighted_sq fun t n ↦ ?_
  · simp only [fourierHat_expILaplacian]
    fun_prop
  · rw [fourierHat_expILaplacian, norm_mul, qnlsAux_norm_symbol, one_mul]
    exact le_rfl

/-- **Joint continuity** of `(t, u) ↦ e^{itΔ}u` on `ℝ × H^s`:
`‖e^{itΔ}u - e^{it₀Δ}u₀‖ ≤ ‖u - u₀‖ + ‖e^{itΔ}u₀ - e^{it₀Δ}u₀‖`. -/
theorem qnlsAux_continuous_expILaplacian :
    Continuous fun p : ℝ × Sobolev d L s hs ↦ expILaplacian p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, u₀⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ p : ℝ × Sobolev d L s hs, ‖expILaplacian p.1 p.2 - expILaplacian t₀ u₀‖ ≤
      ‖p.2 - u₀‖ + ‖expILaplacian p.1 u₀ - expILaplacian t₀ u₀‖ := fun p ↦ by
    calc ‖expILaplacian p.1 p.2 - expILaplacian t₀ u₀‖
        = ‖(expILaplacian p.1 p.2 - expILaplacian p.1 u₀) +
            (expILaplacian p.1 u₀ - expILaplacian t₀ u₀)‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ ‖expILaplacian p.1 p.2 - expILaplacian p.1 u₀‖ +
            ‖expILaplacian p.1 u₀ - expILaplacian t₀ u₀‖ := norm_add_le _ _
      _ = ‖p.2 - u₀‖ + ‖expILaplacian p.1 u₀ - expILaplacian t₀ u₀‖ := by
          rw [qnlsAux_norm_expILaplacian_sub]
  have h1 : Tendsto (fun p : ℝ × Sobolev d L s hs ↦ ‖p.2 - u₀‖) (𝓝 (t₀, u₀)) (𝓝 0) := by
    have hc : Continuous fun p : ℝ × Sobolev d L s hs ↦ ‖p.2 - u₀‖ :=
      (continuous_snd.sub continuous_const).norm
    simpa using hc.tendsto (t₀, u₀)
  have h2 : Tendsto (fun p : ℝ × Sobolev d L s hs ↦
      ‖expILaplacian p.1 u₀ - expILaplacian t₀ u₀‖) (𝓝 (t₀, u₀)) (𝓝 0) := by
    have hc : Continuous fun p : ℝ × Sobolev d L s hs ↦
        ‖expILaplacian p.1 u₀ - expILaplacian t₀ u₀‖ :=
      (((qnlsAux_continuous_expILaplacian_left u₀).comp continuous_fst).sub
        continuous_const).norm
    simpa using hc.tendsto (t₀, u₀)
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hb (by simpa using h1.add h2)

end QnlsAuxGroup

/-! ## Helper: strong measurability of the flower kernel in the pinned time -/

section QnlsAuxKernel

open LabelledTree Finset Torus WienerAlgebra

variable {d : ℕ} {L : ℝ} [Fact (0 < L)]
variable (ε : ℝ) (Q : Fin 2 → Multiplier d) (fIni : Fin 2 → WienerAlgebra d L)

/-- `s ↦ 𝒢_T(t, s, k, k_𝔣)` is strongly measurable (the argument of
`FlowerTree.intervalIntegrable_kernel`: measurable pinned integrals, dominated decoration
series). -/
theorem qnlsAux_stronglyMeasurable_kernel {N n : ℕ} {ι : ℤˣ} {η : Fin 2}
    (F : FlowerTree N n ι η) (hn : 1 ≤ n) (t : ℝ) (k k𝔣 : Fin d → ℤ) :
    StronglyMeasurable fun s ↦ F.kernel ε Q fIni hn t s k k𝔣 := by
  set C₀ : ℂ := (-(Complex.I * ε)) ^ F.toTree.numNodes /
      (L : ℂ) ^ (d * (2 * F.toTree.numNodes - 1)) *
      ∏ w ∈ F.toTree.nodeSet, ((F.toTree.signAt w : ℤ) : ℂ) with hC₀
  set f : F.Decorations d k k𝔣 → ℝ → ℂ := fun κ s ↦
      nodePhase L F.toTree κ.1.1 (F.flowerParent hn).1 s *
        (∏ w ∈ F.toTree.nodeSet, nodeWeight L Q F.toTree w κ.1.1) *
        (∫ τ in F.toTree.pinnedTimeDomain (F.flowerParent hn) t s,
          ∏ w : {w : ↥F.toTree.nodeSet // w ≠ F.flowerParent hn},
            nodePhase L F.toTree κ.1.1 w.1.1 (τ w)) *
        ∏ l : {l : ↥F.toTree.leafSet // l ≠ F.flowerLeaf},
          initialMode fIni (F.toTree.colourAt l.1.1) (F.toTree.signAt l.1.1) (κ.1.1 l.1) with hf
  set V : ℝ := volume.real (Set.pi Set.univ
    fun _ : {w : ↥F.toTree.nodeSet // w ≠ F.flowerParent hn} ↦ Set.Icc (0 : ℝ) t) with hV
  set W : ℝ := ∏ w ∈ F.toTree.nodeSet, ‖Q (F.toTree.colourAt w)‖ with hW
  set B : F.Decorations d k k𝔣 → ℝ := fun κ ↦ W * V *
    ‖∏ l : {l : ↥F.toTree.leafSet // l ≠ F.flowerLeaf},
      initialMode fIni (F.toTree.colourAt l.1.1) (F.toTree.signAt l.1.1) (κ.1.1 l.1)‖ with hB
  have hK : ∀ s, F.kernel ε Q fIni hn t s k k𝔣 = C₀ * ∑' κ, f κ s := fun s ↦ rfl
  have hfm : ∀ κ, StronglyMeasurable (f κ) := fun κ ↦
    (((continuous_nodePhase _ _ _).stronglyMeasurable.mul stronglyMeasurable_const).mul
      (F.toTree.stronglyMeasurable_pinnedIntegral _ t (continuous_finsetProd _ fun w _ ↦
        (continuous_nodePhase _ _ _).comp (continuous_apply w)))).mul stronglyMeasurable_const
  have hfb : ∀ κ s, ‖f κ s‖ ≤ B κ := by
    intro κ s
    simp only [hf, hB, norm_mul, norm_nodePhase, one_mul]
    gcongr
    · rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun w _ ↦ norm_nodeWeight_le Q _ _ _
    · refine F.toTree.norm_pinnedIntegral_le _ t s fun τ ↦ ?_
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun w _ ↦ (norm_nodePhase _ _ _ _).le
  have hBs : Summable B := (F.summable_norm_prod_initialMode fIni k k𝔣).mul_left _
  simp only [hK]
  exact stronglyMeasurable_const.mul (stronglyMeasurable_tsum_of_norm_le hfm hBs hfb)

end QnlsAuxKernel

/-! ## The bridges -/

section Obligations

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {s : ℝ} {hs : (d : ℝ) / 2 < s}
variable (ε : ℝ) (Q : Fin 2 → Multiplier d) (fIni : Fin 2 → WienerAlgebra d L)

open Sobolev

/-- **Solutions of (qNLS) and of the interaction-picture equation**: `IsQNLSSolution` holds for
`f = e^{itΔ} G` iff `G ∈ 𝒳²` solves the interaction-picture equation. -/
theorem isQNLSSolution_iff_isIPSolutionX {T : ℝ} (G : PathPair d L s hs T)
    (f : Fin 2 → ℝ → Sobolev d L s hs)
    (hf : ∀ (η : Fin 2) (t : Icc (0 : ℝ) T), f η t = expILaplacian t (G η t)) :
    IsQNLSSolution ε Q T fIni f ↔ IsIPSolutionX ε Q fIni G := by
  -- the interaction-picture field of `f` is `G` on `[0,T]`
  have hback : ∀ (η : Fin 2) (t : Icc (0 : ℝ) T),
      expILaplacian (-(t : ℝ)) (f η t) = G η t := fun η t ↦ by
    rw [hf, qnlsAux_expILaplacian_neg_cancel]
  -- the two Duhamel integrals agree
  have hint : ∀ (η : Fin 2) (t : Icc (0 : ℝ) T),
      (∫ τ in (0 : ℝ)..t, signedOperatorHs ε Q η 1 τ
        (quinticArgs (fun η' τ' ↦ expILaplacian (-τ') (f η' τ')) η τ)) =
      duhamelX T (tildeCX ε Q T fun _ ↦ G) η t := fun η t ↦ by
    rw [duhamelX_apply]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le t.2.1] at hτ
    have hτT : τ ∈ Icc (0 : ℝ) T := ⟨hτ.1, hτ.2.trans t.2.2⟩
    have h0 : expILaplacian (-τ) (f η τ) = G η ⟨τ, hτT⟩ := hback η ⟨τ, hτT⟩
    have h1 : expILaplacian (-τ) (f (1 - η) τ) = G (1 - η) ⟨τ, hτT⟩ := hback (1 - η) ⟨τ, hτT⟩
    simp only [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ hτT, tildeCX_apply,
      quinticArgs, h0, h1]
  constructor
  · rintro ⟨-, h⟩ η t
    rw [← hint, ← h η t t.2, hback]
  · intro h
    refine ⟨fun η ↦ ?_, fun η t ht ↦ ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have e : (Icc (0 : ℝ) T).domRestrict (f η) =
          fun t : Icc (0 : ℝ) T ↦ expILaplacian t (G η t) :=
        funext (hf η)
      rw [e]
      exact qnlsAux_continuous_expILaplacian.comp
        (continuous_subtype_val.prodMk (G η).continuous)
    · have h' := h η ⟨t, ht⟩
      rw [← hback η ⟨t, ht⟩, ← hint η ⟨t, ht⟩] at h'
      exact h'

/-- **Every solution of (qNLS) comes from `𝒳²`**: every `IsQNLSSolution` is `e^{itΔ} G` on `[0,T]`
for some `G ∈ 𝒳²`. -/
theorem exists_pathPair_of_isQNLSSolution {T : ℝ} {f : Fin 2 → ℝ → Sobolev d L s hs}
    (hf : IsQNLSSolution ε Q T fIni f) :
    ∃ G : PathPair d L s hs T, ∀ (η : Fin 2) (t : Icc (0 : ℝ) T),
      f η t = expILaplacian t (G η t) := by
  refine ⟨fun η ↦ ⟨fun t ↦ expILaplacian (-(t : ℝ)) (f η t), ?_⟩, fun η t ↦ ?_⟩
  · have hc : Continuous ((Icc (0 : ℝ) T).domRestrict (f η)) :=
      continuousOn_iff_continuous_domRestrict.1 (hf.1 η)
    exact qnlsAux_continuous_expILaplacian.comp (continuous_subtype_val.neg.prodMk hc)
  · change f η t = expILaplacian t (expILaplacian (-(t : ℝ)) (f η t))
    rw [qnlsAux_expILaplacian_cancel_neg]

/-- **Measurability**: the integrand of `FlowerKernelNormBound` is measurable in `t_𝔣`, so `∫⁻`
there is the Lebesgue integral (not only the lower integral). -/
theorem measurable_iSup_flowerKernelSum (N m n : ℕ) (hm : 1 ≤ m) (η : Fin 2) (ι : ℤˣ)
    (η𝔣 : Fin 2) (ι𝔣 : ℤˣ) (t : ℝ) :
    Measurable fun s : ℝ ↦ ⨆ (k : Fin d → ℤ) (k𝔣 : Fin d → ℤ),
      ‖flowerKernelSum ε Q fIni N m n hm η ι η𝔣 ι𝔣 t s k k𝔣‖ₑ := by
  refine Measurable.iSup fun k ↦ Measurable.iSup fun k𝔣 ↦ ?_
  refine Measurable.enorm ?_
  simp only [flowerKernelSum]
  exact Finset.measurable_sum _ fun F _ ↦
    (qnlsAux_stronglyMeasurable_kernel ε Q fIni F hm t k k𝔣).measurable

end Obligations

end WaveTurbulence
