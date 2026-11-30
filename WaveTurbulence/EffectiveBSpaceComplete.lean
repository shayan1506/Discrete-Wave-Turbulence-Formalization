/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.EffectiveBSpace

/-!
# Completeness of `B` and continuous paths in `B`

The space `B = W^{1,∞} ∩ W^{1,1}(ℝ^d; ℂ)` with its sum norm (`EffectiveBSpace`) is a Banach space,
and its norm-continuous paths are exactly the `C([0,δ], B)` paths `IsContinuousW1InfW11Path` used
in the effective system `IsMSSolutionLib`.

* `completeSpace_aux`: a Cauchy sequence in `B` is uniformly Cauchy (sup ≤ norm), so it has a
  continuous uniform limit `F`; its classical partials are a.e. Cauchy (`L^∞` part of the norm),
  with a.e. limits `G j`. Fatou (`eLpNorm_le_of_ae_tendsto`) gives convergence in each of the
  `2 + 2d` seminorms; dominated convergence passes the weak-derivative identity to the limit, so
  `G` is a weak gradient of `F` and `bNorm_eq_w1InfW11Norm` turns the componentwise convergence
  into norm convergence.
* `isContinuousW1InfW11Path_of_continuousOn`, `exists_continuousOn_of_isContinuousW1InfW11Path`:
  linearity of weak gradients (`IsW1InfW11Grad.sub`) and `bNorm_eq_w1InfW11Norm`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal ComplexConjugate
open MeasureTheory Filter Topology Set

set_option autoImplicit false

namespace WaveTurbulence

variable {d : ℕ}

/-! ### Helpers -/

/-- Weak gradients are compatible with differences. -/
theorem IsW1InfW11Grad.sub {u v : (Fin d → ℝ) → ℂ} {g h : Fin d → (Fin d → ℝ) → ℂ}
    (hu : IsW1InfW11Grad u g) (hv : IsW1InfW11Grad v h) : IsW1InfW11Grad (u - v) (g - h) where
  continuous := hu.continuous.sub hv.continuous
  memLp_top := hu.memLp_top.sub hv.memLp_top
  memLp_one := hu.memLp_one.sub hv.memLp_one
  grad_memLp_top j := (hu.grad_memLp_top j).sub (hv.grad_memLp_top j)
  grad_memLp_one j := (hu.grad_memLp_one j).sub (hv.grad_memLp_one j)
  isWeakPartialDeriv j φ hφ hφc := by
    have hd : Integrable (fun x ↦ fderiv ℝ φ x (Pi.single j 1)) volume :=
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
        (hφc.fderiv_apply (𝕜 := ℝ) _)
    have hφi : Integrable φ volume := hφ.continuous.integrable_of_hasCompactSupport hφc
    have i1 : Integrable (fun x ↦ fderiv ℝ φ x (Pi.single j 1) • u x) volume :=
      hd.smul_of_top_left hu.memLp_top
    have i2 : Integrable (fun x ↦ fderiv ℝ φ x (Pi.single j 1) • v x) volume :=
      hd.smul_of_top_left hv.memLp_top
    have i3 : Integrable (fun x ↦ φ x • g j x) volume := hφi.smul_of_top_left (hu.grad_memLp_top j)
    have i4 : Integrable (fun x ↦ φ x • h j x) volume := hφi.smul_of_top_left (hv.grad_memLp_top j)
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub i1 i2, integral_sub i3 i4, hu.isWeakPartialDeriv j φ hφ hφc,
      hv.isWeakPartialDeriv j φ hφ hφc]
    abel

theorem bAux_partials_sub_ae {u v : (Fin d → ℝ) → ℂ} (hu : MemW1InfW11 u) (hv : MemW1InfW11 v)
    (j : Fin d) : partials (u - v) j =ᵐ[volume] partials u j - partials v j := by
  filter_upwards [bAux_ae_differentiableAt hu, bAux_ae_differentiableAt hv] with x hx hx'
  simp only [partials, Pi.sub_apply, fderiv_sub hx hx', sub_apply]

theorem bAux_eLpNorm_partials_le (w : (Fin d → ℝ) → ℂ) (j : Fin d) :
    eLpNorm (partials w j) ⊤ volume + eLpNorm (partials w j) 1 volume ≤ bNorm w := by
  unfold bNorm w1InfW11Norm
  exact le_add_left (Finset.single_le_sum
    (f := fun j ↦ eLpNorm (partials w j) ⊤ volume + eLpNorm (partials w j) 1 volume)
    (fun _ _ ↦ zero_le) (Finset.mem_univ j))

/-- The gradient part of the norm of a difference, with the partials subtracted. -/
theorem bAux_eLpNorm_partials_sub_le {u v : (Fin d → ℝ) → ℂ} (hu : MemW1InfW11 u)
    (hv : MemW1InfW11 v) (j : Fin d) {p : ℝ≥0∞} (hp : p = ⊤ ∨ p = 1) :
    eLpNorm (partials u j - partials v j) p volume ≤ bNorm (u - v) := by
  rw [← eLpNorm_congr_ae (bAux_partials_sub_ae hu hv j)]
  rcases hp with rfl | rfl
  · exact le_self_add.trans (bAux_eLpNorm_partials_le _ j)
  · exact le_add_self.trans (bAux_eLpNorm_partials_le _ j)

/-- The distance of `B` in sum-norm form. -/
theorem BSpace.edist_eq_bNorm (u v : BSpace d) : edist u v = bNorm (⇑u - ⇑v) := by
  rw [edist_dist, dist_eq_norm, ← BSpace.coe_sub, BSpace.bNorm_coe]

/-- Fatou for a sequence that is Cauchy in `eLpNorm · p` and converges a.e. -/
theorem bAux_tendsto_eLpNorm_sub_lim {f : ℕ → (Fin d → ℝ) → ℂ} {F : (Fin d → ℝ) → ℂ}
    {p : ℝ≥0∞} (hf : ∀ n, AEStronglyMeasurable (f n) volume)
    (hF : AEStronglyMeasurable F volume)
    (hlim : ∀ᵐ x ∂volume, Tendsto (fun n ↦ f n x) atTop (𝓝 (F x)))
    (hcau : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, eLpNorm (f n - f m) p volume ≤ ε) :
    Tendsto (fun n ↦ eLpNorm (f n - F) p volume) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨N, hN⟩ := hcau ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (f := fun m ↦ f n - f m)
    (eventually_atTop.2 ⟨N, fun m hm ↦ hN m hm n hn⟩) (fun m ↦ (hf n).sub (hf m))
    ((hf n).sub hF) ?_
  filter_upwards [hlim] with x hx
  exact tendsto_const_nhds.sub hx

/-- An `L^p` limit (in the sense of `eLpNorm (f n - F) p → 0`) of `L^p` functions is `L^p`. -/
theorem bAux_memLp_of_tendsto {f : ℕ → (Fin d → ℝ) → ℂ} {F : (Fin d → ℝ) → ℂ} {p : ℝ≥0∞}
    (hf : ∀ n, MemLp (f n) p volume)
    (h : Tendsto (fun n ↦ eLpNorm (f n - F) p volume) atTop (𝓝 0)) : MemLp F p volume := by
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
  have hd : MemLp (f n - F) p volume := hn
  simpa using (hf n).sub hd

/-- Weak partial derivatives pass to the limit under uniformly bounded pointwise (resp. a.e.)
convergence. -/
theorem bAux_isWeakPartialDeriv_lim {f D : ℕ → (Fin d → ℝ) → ℂ} {F G : (Fin d → ℝ) → ℂ}
    {j : Fin d} {M : ℝ} (hw : ∀ n, IsWeakPartialDeriv (f n) (D n) j)
    (hfc : ∀ n, Continuous (f n)) (hDm : ∀ n, AEStronglyMeasurable (D n) volume)
    (hfM : ∀ n x, ‖f n x‖ ≤ M) (hDM : ∀ n, ∀ᵐ x ∂volume, ‖D n x‖ ≤ M)
    (hF : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (F x)))
    (hG : ∀ᵐ x ∂volume, Tendsto (fun n ↦ D n x) atTop (𝓝 (G x))) :
    IsWeakPartialDeriv F G j := by
  intro φ hφ hφc
  have hdc : Continuous fun x ↦ fderiv ℝ φ x (Pi.single j 1) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have h1 : Tendsto (fun n ↦ ∫ x, fderiv ℝ φ x (Pi.single j 1) • f n x) atTop
      (𝓝 (∫ x, fderiv ℝ φ x (Pi.single j 1) • F x)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ ‖fderiv ℝ φ x (Pi.single j 1)‖ * M) (fun n ↦ ?_) ?_ (fun n ↦ ?_) ?_
    · exact (hdc.smul (hfc n)).aestronglyMeasurable
    · exact (hdc.integrable_of_hasCompactSupport (hφc.fderiv_apply (𝕜 := ℝ) _)).norm.mul_const M
    · refine .of_forall fun x ↦ ?_
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hfM n x) (norm_nonneg _)
    · exact .of_forall fun x ↦ (hF x).const_smul _
  have h2 : Tendsto (fun n ↦ ∫ x, φ x • D n x) atTop (𝓝 (∫ x, φ x • G x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖φ x‖ * M) (fun n ↦ ?_) ?_
      (fun n ↦ ?_) ?_
    · exact hφ.continuous.aestronglyMeasurable.smul (hDm n)
    · exact (hφ.continuous.integrable_of_hasCompactSupport hφc).norm.mul_const M
    · filter_upwards [hDM n] with x hx
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
    · filter_upwards [hG] with x hx
      exact hx.const_smul _
  have h3 : (fun n ↦ ∫ x, fderiv ℝ φ x (Pi.single j 1) • f n x) =
      fun n ↦ -∫ x, φ x • D n x := funext fun n ↦ hw n φ hφ hφc
  rw [h3] at h1
  exact tendsto_nhds_unique h1 h2.neg

namespace BSpace

/-- **`B` is complete.** Cauchy ⇒ uniform limit (sup ≤ norm), Lipschitz bounds pass to
the limit (`lipschitzWith`), `L¹` and gradient bounds by Fatou (`eLpNorm_le_of_ae_tendsto`),
a.e. convergence of `fderiv` from the Lipschitz bound on differences. -/
theorem completeSpace_aux : CompleteSpace (BSpace d) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hmem : ∀ n, MemW1InfW11 ⇑(u n) := fun n ↦ (u n).memW1InfW11
  have hgrad : ∀ n, IsW1InfW11Grad ⇑(u n) (partials ⇑(u n)) := fun n ↦
    isW1InfW11Grad_partials (hmem n)
  -- a uniform bound
  obtain ⟨R, -, hR⟩ := cauchySeq_bdd hu
  have hM : ∀ n, ‖u n‖ ≤ ‖u 0‖ + R := fun n ↦ by
    have h := hR n 0
    rw [dist_eq_norm] at h
    calc ‖u n‖ = ‖u 0 + (u n - u 0)‖ := by rw [add_sub_cancel]
      _ ≤ ‖u 0‖ + ‖u n - u 0‖ := norm_add_le _ _
      _ ≤ ‖u 0‖ + R := by linarith
  -- the values: uniform limit
  have hUC : UniformCauchySeqOn (fun n ↦ ⇑(u n)) atTop univ := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
    refine ⟨N, fun m hm n hn x _ ↦ ?_⟩
    rw [dist_eq_norm]
    calc ‖u m x - u n x‖ = ‖(u m - u n) x‖ := rfl
      _ ≤ ‖u m - u n‖ := norm_apply_le _ x
      _ = dist (u m) (u n) := (dist_eq_norm _ _).symm
      _ < ε := hN m hm n hn
  choose F hF using fun x ↦ cauchySeq_tendsto_of_complete (hUC.cauchySeq (mem_univ x))
  have hFc : Continuous F :=
    (tendstoUniformlyOn_univ.1 (hUC.tendstoUniformlyOn_of_tendsto fun x _ ↦ hF x)).continuous
      (Frequently.of_forall fun n ↦ (hgrad n).continuous)
  -- the partials: a.e. limits
  have hDm : ∀ n j, AEStronglyMeasurable (partials ⇑(u n) j) volume := fun n j ↦
    ((hgrad n).grad_memLp_top j).aestronglyMeasurable
  have hDcau : ∀ j, ∀ᵐ x ∂volume, CauchySeq (fun n ↦ partials ⇑(u n) j x) := by
    intro j
    have hae : ∀ᵐ x ∂volume, ∀ n m,
        edist (partials ⇑(u n) j x) (partials ⇑(u m) j x) ≤ edist (u n) (u m) := by
      rw [ae_all_iff]
      intro n
      rw [ae_all_iff]
      intro m
      filter_upwards [ae_le_eLpNormEssSup (μ := volume)
        (f := partials ⇑(u n) j - partials ⇑(u m) j)] with x hx
      rw [← eLpNorm_exponent_top ((hDm n j).sub (hDm m j))] at hx
      rw [edist_eq_enorm_sub, edist_eq_bNorm]
      exact hx.trans (bAux_eLpNorm_partials_sub_le (hmem n) (hmem m) j (.inl rfl))
    filter_upwards [hae] with x hx
    exact EMetric.cauchySeq_iff.2 fun ε hε ↦ (EMetric.cauchySeq_iff.1 hu ε hε).imp
      fun N hN m hm n hn ↦ (hx m n).trans_lt (hN m hm n hn)
  set G : Fin d → (Fin d → ℝ) → ℂ := fun j x ↦ limUnder atTop (fun n ↦ partials ⇑(u n) j x)
    with hG_def
  have hG : ∀ j, ∀ᵐ x ∂volume, Tendsto (fun n ↦ partials ⇑(u n) j x) atTop (𝓝 (G j x)) :=
    fun j ↦ (hDcau j).mono fun x hx ↦ tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hx)
  have hGm : ∀ j, AEStronglyMeasurable (G j) volume := fun j ↦
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ hDm n j) (hG j)
  -- Cauchy in the sum norm
  have hcau : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, bNorm (⇑(u n) - ⇑(u m)) ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.1 hu ε hε
    exact ⟨N, fun m hm n hn ↦ by rw [← edist_eq_bNorm]; exact (hN n hn m hm).le⟩
  -- componentwise convergence
  have tF : ∀ p : ℝ≥0∞, (p = ⊤ ∨ p = 1) →
      Tendsto (fun n ↦ eLpNorm (⇑(u n) - F) p volume) atTop (𝓝 0) := by
    intro p hp
    refine bAux_tendsto_eLpNorm_sub_lim (fun n ↦ (hgrad n).continuous.aestronglyMeasurable)
      hFc.aestronglyMeasurable (.of_forall hF) fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := hcau ε hε
    refine ⟨N, fun m hm n hn ↦ le_trans ?_ (hN m hm n hn)⟩
    rcases hp with rfl | rfl
    · exact bAux_eLpNorm_top_le_bNorm _
    · exact bAux_eLpNorm_one_le_bNorm _
  have tG : ∀ j, ∀ p : ℝ≥0∞, (p = ⊤ ∨ p = 1) →
      Tendsto (fun n ↦ eLpNorm (partials ⇑(u n) j - G j) p volume) atTop (𝓝 0) := by
    intro j p hp
    refine bAux_tendsto_eLpNorm_sub_lim (fun n ↦ hDm n j) (hGm j) (hG j) fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := hcau ε hε
    exact ⟨N, fun m hm n hn ↦
      (bAux_eLpNorm_partials_sub_le (hmem n) (hmem m) j hp).trans (hN m hm n hn)⟩
  -- the limit lies in `B`
  have hfM : ∀ n x, ‖u n x‖ ≤ ‖u 0‖ + R := fun n x ↦ (norm_apply_le (u n) x).trans (hM n)
  have hDM : ∀ n j, ∀ᵐ x ∂volume, ‖partials ⇑(u n) j x‖ ≤ ‖u 0‖ + R := fun n j ↦ by
    filter_upwards [w11Aux_ae_norm_le ((hgrad n).grad_memLp_top j)] with x hx
    refine hx.trans (le_trans ?_ (hM n))
    rw [norm_def]
    exact ENNReal.toReal_mono (bAux_bNorm_ne_top (hmem n))
      (le_self_add.trans (bAux_eLpNorm_partials_le _ j))
  have hFG : IsW1InfW11Grad F G :=
    { continuous := hFc
      memLp_top := bAux_memLp_of_tendsto (fun n ↦ (hgrad n).memLp_top) (tF ⊤ (.inl rfl))
      memLp_one := bAux_memLp_of_tendsto (fun n ↦ (hgrad n).memLp_one) (tF 1 (.inr rfl))
      grad_memLp_top := fun j ↦ bAux_memLp_of_tendsto (fun n ↦ (hgrad n).grad_memLp_top j)
        (tG j ⊤ (.inl rfl))
      grad_memLp_one := fun j ↦ bAux_memLp_of_tendsto (fun n ↦ (hgrad n).grad_memLp_one j)
        (tG j 1 (.inr rfl))
      isWeakPartialDeriv := fun j ↦ bAux_isWeakPartialDeriv_lim
        (fun n ↦ (hgrad n).isWeakPartialDeriv j) (fun n ↦ (hgrad n).continuous)
        (fun n ↦ hDm n j) hfM (fun n ↦ hDM n j) hF (hG j) }
  -- norm convergence
  refine ⟨mk F ⟨G, hFG⟩, tendsto_iff_edist_tendsto_0.2 ?_⟩
  have hfun : (fun n ↦ edist (u n) (mk F ⟨G, hFG⟩)) =
      fun n ↦ w1InfW11Norm (⇑(u n) - F) (partials ⇑(u n) - G) := by
    funext n
    rw [edist_eq_bNorm]
    exact bNorm_eq_w1InfW11Norm ((hgrad n).sub hFG)
  rw [hfun]
  unfold w1InfW11Norm
  have hsum := ((tF ⊤ (.inl rfl)).add (tF 1 (.inr rfl))).add
    (tendsto_finsetSum (Finset.univ : Finset (Fin d))
      fun j _ ↦ (tG j ⊤ (.inl rfl)).add (tG j 1 (.inr rfl)))
  simpa only [Pi.sub_apply, add_zero, Finset.sum_const_zero] using hsum

instance : CompleteSpace (BSpace d) := completeSpace_aux

/-- Norm-continuous paths in `B` are `C([0,δ],B)` paths in the sense of
`IsContinuousW1InfW11Path`, and conversely. -/
theorem isContinuousW1InfW11Path_of_continuousOn {δ : ℝ} {u : ℝ → BSpace d}
    (hu : ContinuousOn u (Icc 0 δ)) : IsContinuousW1InfW11Path δ (fun t ↦ ⇑(u t)) := by
  refine ⟨fun t ↦ partials ⇑(u t), fun t _ ↦ isW1InfW11Grad_partials (u t).memW1InfW11,
    fun t₀ ht₀ ↦ ?_⟩
  refine (tendsto_iff_edist_tendsto_0.1 (hu t₀ ht₀)).congr fun t ↦ ?_
  rw [edist_eq_bNorm]
  exact bNorm_eq_w1InfW11Norm ((isW1InfW11Grad_partials (u t).memW1InfW11).sub
    (isW1InfW11Grad_partials (u t₀).memW1InfW11))

theorem exists_continuousOn_of_isContinuousW1InfW11Path {δ : ℝ}
    {ρ : ℝ → (Fin d → ℝ) → ℂ} (h : IsContinuousW1InfW11Path δ ρ) :
    ∃ u : ℝ → BSpace d, ContinuousOn u (Icc 0 δ) ∧ ∀ t ∈ Icc 0 δ, ⇑(u t) = ρ t := by
  classical
  obtain ⟨g, hg, hcont⟩ := h
  let u : ℝ → BSpace d := fun t ↦ if ht : t ∈ Icc 0 δ then mk (ρ t) ⟨g t, hg t ht⟩ else 0
  have hu : ∀ t (ht : t ∈ Icc 0 δ), u t = mk (ρ t) ⟨g t, hg t ht⟩ := fun t ht ↦ dite_eq_left ht
  refine ⟨u, fun t₀ ht₀ ↦ ?_, fun t ht ↦ by rw [hu t ht]; rfl⟩
  rw [ContinuousWithinAt, tendsto_iff_edist_tendsto_0]
  refine (hcont t₀ ht₀).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [edist_eq_bNorm, hu t ht, hu t₀ ht₀]
  exact (bNorm_eq_w1InfW11Norm ((hg t ht).sub (hg t₀ ht₀))).symm

end BSpace

end WaveTurbulence
