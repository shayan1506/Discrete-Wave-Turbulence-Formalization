/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.FlowerCoupleDecomposition
public import WaveTurbulence.FlowerDerivative
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Couple representation of the time derivatives of the flower kernel sums

* `integrable_flowerKernelSum_mul`: the product of the two flower kernel sums in
  Proposition 3.23 is integrable;
* `flower_couple_derivative_decomposition`: the analogue of Proposition 3.23 for the time
  derivatives `d/dt 𝒴`, with (ii) the continuity of the right-hand side;
* `integrable_deriv_flowerKernelSum_mul`: the product of the two time derivatives is integrable.

The paper does not need the time derivatives. They enter the library's proof of
Proposition 3.25, which bounds the flower kernel sums uniformly in time through the second moments
of `d/dt 𝒴` (`FlowerMoments.lean`).

Both derivative results are first proved as `…_of`, taking the tree-level derivative
`hasDerivAt_flowerKernelSum_macro` (`FlowerDerivative.lean`) as the hypothesis
`hderiv` (whose type is that of `@hasDerivAt_flowerKernelSum_macro d L _`), and then instantiated
with it. Part (ii) (continuity) does not use it.

The proof replays the proof of Proposition 3.23 (`FlowerCoupleDecomposition.lean`): a.s. each
tree derivative kernel is a finite combination of marked leaf products
(`coupleAux_derivKernel_eq_sum`), the Wick expansion with the flower pair removed and the decoration
correspondence (`FlowerCouple.sum_decoFinsetF_markedWickWeight`) give the per-couple identity
`coupleAux_derivKernel_eq_sum_decoFinsetF` (Fubini on `I'_C = I'_{T₀} × I'_{T₁}`, two root phases at
`t`, prefactor `ε²(-i)^{n(C)} L^{-2d(n(C)-1)}`). Continuity: the decoration series is supported in a
fixed finite set, and `(t, t_𝔣) ↦ ∫_{I'_C(t,t_𝔣)} g` is continuous by dominated convergence (the
moving faces lie in coordinate hyperplanes, a null set).
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree Finset MeasureTheory Torus WienerAlgebra

/-! ### Generic expansion of `E[(∑ K₀)(∑ K₁)]` -/

section Expansion

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ} {L : ℝ}
  {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ} {μ : (Fin d → ℤ) → Fin 2 → Ω → ℂ}
  {N m₁ m₂ : ℕ} {ι ι' : ℤˣ} {η η' : Fin 2}

/-- The finite Wick form of `(∑_{F₀} K₀)(∑_{F₁} K₁)` when each `K_i(F)` is a.s. a finite
combination of marked leaf products. -/
def coupleAux_expansion (S₀ : Finset (FlowerTree N m₁ ι η)) (S₁ : Finset (FlowerTree N m₂ ι' η'))
    (c₀ : FlowerTree N m₁ ι η → ℂ) (c₁ : FlowerTree N m₂ ι' η' → ℂ)
    (A₀ : ∀ F : FlowerTree N m₁ ι η, Finset (Decoration d F.toTree))
    (A₁ : ∀ F : FlowerTree N m₂ ι' η', Finset (Decoration d F.toTree))
    (D₀ : ∀ F : FlowerTree N m₁ ι η, Decoration d F.toTree → ℂ)
    (D₁ : ∀ F : FlowerTree N m₂ ι' η', Decoration d F.toTree → ℂ)
    (μ : (Fin d → ℤ) → Fin 2 → Ω → ℂ) (ω : Ω) : ℂ :=
  ∑ F₀ ∈ S₀, ∑ F₁ ∈ S₁, c₀ F₀ * c₁ F₁ *
    ∑ κ₀ ∈ A₀ F₀, ∑ κ₁ ∈ A₁ F₁, D₀ F₀ κ₀ * D₁ F₁ κ₁ *
      (markedLeafProd μ F₀.toTree F₀.flowerLeaf κ₀ ω *
        markedLeafProd μ F₁.toTree F₁.flowerLeaf κ₁ ω)

theorem coupleAux_ae_sum_mul_sum_eq
    (S₀ : Finset (FlowerTree N m₁ ι η)) (S₁ : Finset (FlowerTree N m₂ ι' η'))
    (K₀ : FlowerTree N m₁ ι η → Ω → ℂ) (K₁ : FlowerTree N m₂ ι' η' → Ω → ℂ)
    (c₀ : FlowerTree N m₁ ι η → ℂ) (c₁ : FlowerTree N m₂ ι' η' → ℂ)
    (A₀ : ∀ F : FlowerTree N m₁ ι η, Finset (Decoration d F.toTree))
    (A₁ : ∀ F : FlowerTree N m₂ ι' η', Finset (Decoration d F.toTree))
    (D₀ : ∀ F : FlowerTree N m₁ ι η, Decoration d F.toTree → ℂ)
    (D₁ : ∀ F : FlowerTree N m₂ ι' η', Decoration d F.toTree → ℂ)
    (h₀ : ∀ᵐ ω ∂P, ∀ F, K₀ F ω =
      c₀ F * ∑ κ ∈ A₀ F, D₀ F κ * markedLeafProd μ F.toTree F.flowerLeaf κ ω)
    (h₁ : ∀ᵐ ω ∂P, ∀ F, K₁ F ω =
      c₁ F * ∑ κ ∈ A₁ F, D₁ F κ * markedLeafProd μ F.toTree F.flowerLeaf κ ω) :
    (fun ω ↦ (∑ F₀ ∈ S₀, K₀ F₀ ω) * ∑ F₁ ∈ S₁, K₁ F₁ ω) =ᵐ[P]
      coupleAux_expansion S₀ S₁ c₀ c₁ A₀ A₁ D₀ D₁ μ := by
  filter_upwards [h₀, h₁] with ω hω₀ hω₁
  unfold coupleAux_expansion
  rw [sum_mul_sum]
  refine sum_congr rfl fun F₀ _ ↦ sum_congr rfl fun F₁ _ ↦ ?_
  rw [hω₀ F₀, hω₁ F₁, mul_mul_mul_comm, sum_mul_sum]
  refine congrArg (c₀ F₀ * c₁ F₁ * ·) ?_
  refine sum_congr rfl fun κ₀ _ ↦ sum_congr rfl fun κ₁ _ ↦ ?_
  ring

theorem coupleAux_integrable_expansion (hdata : IsGaussianInitialData P L μ M)
    (S₀ : Finset (FlowerTree N m₁ ι η)) (S₁ : Finset (FlowerTree N m₂ ι' η'))
    (c₀ : FlowerTree N m₁ ι η → ℂ) (c₁ : FlowerTree N m₂ ι' η' → ℂ)
    (A₀ : ∀ F : FlowerTree N m₁ ι η, Finset (Decoration d F.toTree))
    (A₁ : ∀ F : FlowerTree N m₂ ι' η', Finset (Decoration d F.toTree))
    (D₀ : ∀ F : FlowerTree N m₁ ι η, Decoration d F.toTree → ℂ)
    (D₁ : ∀ F : FlowerTree N m₂ ι' η', Decoration d F.toTree → ℂ) :
    Integrable (coupleAux_expansion S₀ S₁ c₀ c₁ A₀ A₁ D₀ D₁ μ) P := by
  unfold coupleAux_expansion
  exact integrable_finsetSum _ fun F₀ _ ↦ integrable_finsetSum _ fun F₁ _ ↦
    (integrable_finsetSum _ fun κ₀ _ ↦ integrable_finsetSum _ fun κ₁ _ ↦
      (hdata.integrable_markedLeafProd_mul F₀.toTree F₁.toTree _ _ κ₀ κ₁).const_mul _).const_mul _

theorem coupleAux_integral_expansion (hdata : IsGaussianInitialData P L μ M)
    (S₀ : Finset (FlowerTree N m₁ ι η)) (S₁ : Finset (FlowerTree N m₂ ι' η'))
    (c₀ : FlowerTree N m₁ ι η → ℂ) (c₁ : FlowerTree N m₂ ι' η' → ℂ)
    (A₀ : ∀ F : FlowerTree N m₁ ι η, Finset (Decoration d F.toTree))
    (A₁ : ∀ F : FlowerTree N m₂ ι' η', Finset (Decoration d F.toTree))
    (D₀ : ∀ F : FlowerTree N m₁ ι η, Decoration d F.toTree → ℂ)
    (D₁ : ∀ F : FlowerTree N m₂ ι' η', Decoration d F.toTree → ℂ) :
    ∫ ω, coupleAux_expansion S₀ S₁ c₀ c₁ A₀ A₁ D₀ D₁ μ ω ∂P =
      ∑ F₀ ∈ S₀, ∑ F₁ ∈ S₁, c₀ F₀ * c₁ F₁ *
        ∑ κ₀ ∈ A₀ F₀, ∑ κ₁ ∈ A₁ F₁, D₀ F₀ κ₀ * D₁ F₁ κ₁ *
          ∫ ω, markedLeafProd μ F₀.toTree F₀.flowerLeaf κ₀ ω *
            markedLeafProd μ F₁.toTree F₁.flowerLeaf κ₁ ω ∂P := by
  unfold coupleAux_expansion
  have hinner : ∀ (F₀ : FlowerTree N m₁ ι η) (F₁ : FlowerTree N m₂ ι' η'), Integrable (fun ω ↦
      ∑ κ₀ ∈ A₀ F₀, ∑ κ₁ ∈ A₁ F₁, D₀ F₀ κ₀ * D₁ F₁ κ₁ *
        (markedLeafProd μ F₀.toTree F₀.flowerLeaf κ₀ ω *
          markedLeafProd μ F₁.toTree F₁.flowerLeaf κ₁ ω)) P := fun F₀ F₁ ↦
    integrable_finsetSum _ fun κ₀ _ ↦ integrable_finsetSum _ fun κ₁ _ ↦
      (hdata.integrable_markedLeafProd_mul F₀.toTree F₁.toTree _ _ κ₀ κ₁).const_mul _
  rw [integral_sum_sum_const_mul _ _ _ _ hinner]
  refine sum_congr rfl fun F₀ _ ↦ sum_congr rfl fun F₁ _ ↦ ?_
  rw [integral_sum_sum_const_mul _ _ _ _ fun κ₀ κ₁ ↦
    hdata.integrable_markedLeafProd_mul F₀.toTree F₁.toTree _ _ κ₀ κ₁]

end Expansion

/-! ### The tree derivative kernel as a finite sum -/

section TreeDeriv

variable {d : ℕ} {L : ℝ}

/-- The constant of `FlowerTree.derivKernel`, including its vanishing case `P(𝔣) = r_T`. -/
def coupleAux_derivConst (ε L : ℝ) (d : ℕ) {N n : ℕ} {ι : ℤˣ} {η : Fin 2}
    (F : FlowerTree N n ι η) (hn : 1 ≤ n) : ℂ :=
  if F.flowerParent hn = F.rootNode hn then 0 else
    (ε : ℂ) * (-Complex.I) ^ F.toTree.numNodes / (L : ℂ) ^ (d * (2 * F.toTree.numNodes - 1)) *
      (∏ w ∈ F.toTree.nodeSet, ((F.toTree.signAt w : ℤ) : ℂ))

/-- The deterministic factor of the summand of `FlowerTree.derivKernel`. -/
def coupleAux_derivDet (ε L : ℝ) (Q : Fin 2 → Multiplier d) {N n : ℕ} {ι : ℤˣ} {η : Fin 2}
    (F : FlowerTree N n ι η) (hn : 1 ≤ n) (t s : ℝ) (κ : Decoration d F.toTree) : ℂ :=
  (∏ w ∈ F.toTree.nodeSet, nodeWeight L Q F.toTree w κ) *
    nodePhase L F.toTree κ (F.flowerParent hn).1 (ε⁻¹ * s) *
    nodePhase L F.toTree κ [] (ε⁻¹ * t) *
    (∫ τ in F.toTree.rootPinnedTimeDomain (F.flowerParent hn) t s,
      ∏ w : {w : ↥F.toTree.nodeSet // w ≠ F.flowerParent hn ∧ w.1 ≠ []},
        nodePhase L F.toTree κ w.1.1 (ε⁻¹ * τ w))

variable [Fact (0 < L)]

/-- On the event that the modes vanish outside `B_R`, `d/dt 𝒢_T` is a finite sum. -/
theorem coupleAux_derivKernel_eq_sum (ε : ℝ) (Q : Fin 2 → Multiplier d)
    (fIni : Fin 2 → WienerAlgebra d L)
    {R : ℝ} (hzero : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode fIni η ι k = 0)
    {N n : ℕ} {ι : ℤˣ} {η : Fin 2} (F : FlowerTree N n ι η) (hn : 1 ≤ n) (t s : ℝ)
    (k k𝔣 : Fin d → ℤ) :
    F.derivKernel ε Q fIni hn t s k k𝔣 =
      coupleAux_derivConst ε L d F hn * ∑ κ ∈ F.decoFinsetF L R k k𝔣,
        coupleAux_derivDet ε L Q F hn t s κ *
          ∏ l : {l : ↥F.toTree.leafSet // l ≠ F.flowerLeaf},
            initialMode fIni (F.toTree.colourAt l.1.1) (F.toTree.signAt l.1.1) (κ l.1) := by
  classical
  by_cases hroot : F.flowerParent hn = F.rootNode hn
  · rw [FlowerTree.derivKernel, coupleAux_derivConst, ite_eq_left hroot, ite_eq_left hroot,
      zero_mul]
  have hinj : Function.Injective (fun κ : F.Decorations d k k𝔣 ↦ κ.1.1) :=
    Subtype.val_injective.comp Subtype.val_injective
  obtain ⟨g, hg⟩ : ∃ g : Decoration d F.toTree → ℂ, g = fun κ ↦
      coupleAux_derivDet ε L Q F hn t s κ *
        ∏ l : {l : ↥F.toTree.leafSet // l ≠ F.flowerLeaf},
          initialMode fIni (F.toTree.colourAt l.1.1) (F.toTree.signAt l.1.1) (κ l.1) :=
    ⟨_, rfl⟩
  have hker : F.derivKernel ε Q fIni hn t s k k𝔣 =
      coupleAux_derivConst ε L d F hn * ∑' κ : F.Decorations d k k𝔣, g κ.1.1 := by
    rw [hg, FlowerTree.derivKernel, coupleAux_derivConst, ite_eq_right hroot, ite_eq_right hroot]
    rfl
  have hzero' : ∀ κ ∉ (F.decoFinsetF L R k k𝔣).preimage _ hinj.injOn, g κ.1.1 = 0 := by
    intro κ hκ
    rw [mem_preimage, FlowerTree.mem_decoFinsetF] at hκ
    have : ∃ l, l ≠ F.flowerLeaf ∧ κ.1.1 l ∉ ballFinset L R d := by
      by_contra h
      simp only [not_exists, not_and, not_not] at h
      exact hκ ⟨κ.2, h, κ.1.2⟩
    obtain ⟨l, hl, hb⟩ := this
    rw [hg]
    exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ ⟨l, hl⟩) (hzero _ _ _ hb))
  have hrange : ∀ x ∈ F.decoFinsetF L R k k𝔣,
      x ∉ Set.range (fun κ : F.Decorations d k k𝔣 ↦ κ.1.1) → g x = 0 := by
    intro x hx hxr
    obtain ⟨hf, -, hk⟩ := FlowerTree.mem_decoFinsetF.mp hx
    exact absurd ⟨⟨⟨x, hk⟩, hf⟩, rfl⟩ hxr
  rw [hker, tsum_eq_sum hzero', sum_preimage (fun κ : F.Decorations d k k𝔣 ↦ κ.1.1) _ _ g hrange,
    hg]

end TreeDeriv

/-! ### Integrability in Proposition 3.23 -/

/-- **Integrability in Proposition 3.23**: the product of the two flower kernel sums is
integrable. -/
theorem integrable_flowerKernelSum_mul
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ} {L : ℝ}
    [Fact (0 < L)] {ε : ℝ} (_hε : 0 < ε) (Q : Fin 2 → Multiplier d)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {R : ℝ} (hR : 0 < R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M)
    (N : ℕ) {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (b₁ b₂ : ℕ)
    (η η' η𝔣 η𝔣' : Fin 2) (ι ι𝔣 : ℤˣ) {t s : ℝ} (_hs : 0 ≤ s) (_hst : s ≤ t)
    (k k𝔣 : Fin d → ℤ) :
    Integrable (fun ω ↦
      flowerKernelSum ε Q (fIni ω) N m₁ (4 * b₁) hm₁ η ι η𝔣 ι𝔣 (ε⁻¹ * t) (ε⁻¹ * s) k k𝔣 *
        flowerKernelSum ε Q (fIni ω) N m₂ (4 * b₂) hm₂ η' (-ι) η𝔣' (-ι𝔣)
          (ε⁻¹ * t) (ε⁻¹ * s) (-k) (-k𝔣)) P := by
  have hG := hdata.ae_signedMode_eq_zero (Fact.out : (0 : ℝ) < L) hR.le hM
  have hae : ∀ {n : ℕ} {ι₀ : ℤˣ} {η₀ : Fin 2} (hn : 1 ≤ n) (k₀ k𝔣₀ : Fin d → ℤ),
      ∀ᵐ ω ∂P, ∀ F : FlowerTree N n ι₀ η₀,
        F.kernel ε Q (fIni ω) hn (ε⁻¹ * t) (ε⁻¹ * s) k₀ k𝔣₀ =
          F.kernelConst ε L d * ∑ κ ∈ F.decoFinsetF L R k₀ k𝔣₀,
            F.kernelDet L Q hn (ε⁻¹ * t) (ε⁻¹ * s) κ *
              markedLeafProd (fun k η ω ↦ fourierHat (fIni ω η) k) F.toTree F.flowerLeaf κ ω := by
    intro n ι₀ η₀ hn k₀ k𝔣₀
    filter_upwards [hG] with ω hω
    intro F
    exact FlowerTree.kernel_eq_sum ε Q (fIni ω) (fun η ι k hk ↦ hω η ι k hk) F hn _ _ _ _
  exact (coupleAux_integrable_expansion hdata _ _ _ _ _ _ _ _).congr
    (coupleAux_ae_sum_mul_sum_eq _ _ _ _ _ _ _ _ _ _ (hae hm₁ k k𝔣) (hae hm₂ (-k) (-k𝔣))).symm

/-! ### Couple level: the root-pinned domain, root phases and prefactor -/

section CoupleDeriv

variable {N m₁ m₂ : ℕ} {η η' : Fin 2} {ι : ℤˣ} {d : ℕ} {L : ℝ}

theorem coupleAux_rootPinnedTimeDomain_eq_preimage (C : FlowerCouple N m₁ m₂ η η' ι)
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (t s : ℝ) :
    C.rootPinnedTimeDomain hm₁ hm₂ t s =
      (MeasurableEquiv.sumPiEquivProdPi fun _ : C.RootPinnedNode hm₁ hm₂ ↦ ℝ) ⁻¹'
        (C.T₀.toTree.rootPinnedTimeDomain (C.T₀.flowerParent hm₁) t s ×ˢ
          C.T₁.toTree.rootPinnedTimeDomain (C.T₁.flowerParent hm₂) t s) := rfl

/-- Fubini on `I'_C(t, t_𝔣) = I'_{T₀}(t, t_𝔣) × I'_{T₁}(t, t_𝔣)` for product integrands. -/
theorem coupleAux_setIntegral_rootPinnedTimeDomain_prod (C : FlowerCouple N m₁ m₂ η η' ι)
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (t s : ℝ) (g : C.RootPinnedNode hm₁ hm₂ → ℝ → ℂ) :
    ∫ τ in C.rootPinnedTimeDomain hm₁ hm₂ t s, ∏ v, g v (τ v) =
      (∫ τ in C.T₀.toTree.rootPinnedTimeDomain (C.T₀.flowerParent hm₁) t s,
          ∏ v, g (Sum.inl v) (τ v)) *
        ∫ τ in C.T₁.toTree.rootPinnedTimeDomain (C.T₁.flowerParent hm₂) t s,
          ∏ v, g (Sum.inr v) (τ v) := by
  have hmp := volume_measurePreserving_sumPiEquivProdPi (fun _ : C.RootPinnedNode hm₁ hm₂ ↦ ℝ)
  have h := hmp.setIntegral_preimage_emb
    (MeasurableEquiv.sumPiEquivProdPi fun _ : C.RootPinnedNode hm₁ hm₂ ↦ ℝ).measurableEmbedding
    (fun y ↦ (∏ v, g (Sum.inl v) (y.1 v)) * ∏ v, g (Sum.inr v) (y.2 v))
    (C.T₀.toTree.rootPinnedTimeDomain (C.T₀.flowerParent hm₁) t s ×ˢ
      C.T₁.toTree.rootPinnedTimeDomain (C.T₁.flowerParent hm₂) t s)
  rw [coupleAux_rootPinnedTimeDomain_eq_preimage]
  have hfun : ∀ τ : C.RootPinnedNode hm₁ hm₂ → ℝ, ∏ v, g v (τ v) =
      (∏ v, g (Sum.inl v)
        (((MeasurableEquiv.sumPiEquivProdPi fun _ : C.RootPinnedNode hm₁ hm₂ ↦ ℝ) τ).1 v)) *
        ∏ v, g (Sum.inr v)
          (((MeasurableEquiv.sumPiEquivProdPi fun _ : C.RootPinnedNode hm₁ hm₂ ↦ ℝ) τ).2 v) :=
    fun τ ↦ Fintype.prod_sum_type _
  simp_rw [hfun]
  rw [h]
  exact setIntegral_prod_mul (μ := volume) (ν := volume)
    (fun x : {v : ↥C.T₀.toTree.nodeSet // v ≠ C.T₀.flowerParent hm₁ ∧ v.1 ≠ []} → ℝ ↦
      ∏ v, g (Sum.inl v) (x v))
    (fun y : {v : ↥C.T₁.toTree.nodeSet // v ≠ C.T₁.flowerParent hm₂ ∧ v.1 ≠ []} → ℝ ↦
      ∏ v, g (Sum.inr v) (y v)) _ _

/-- The time integral of `𝒢'_C` is the product of the time integrals of `d/dt 𝒢_{T_i}`. -/
theorem coupleAux_setIntegral_rootPinnedPhase_eq (C : FlowerCouple N m₁ m₂ η η' ι)
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (ε t s : ℝ) (κ : C.toCouple.Decoration d) :
    ∫ τ in C.rootPinnedTimeDomain hm₁ hm₂ t s, ∏ v : C.RootPinnedNode hm₁ hm₂,
      Complex.exp (Complex.I * ((C.toCouple.nodeSign (C.rootPinnedNodeVal v) : ℤ) : ℂ) *
        (ε⁻¹ : ℂ) * (C.toCouple.nodeResonance L κ (C.rootPinnedNodeVal v) : ℂ) * τ v) =
      (∫ τ in C.T₀.toTree.rootPinnedTimeDomain (C.T₀.flowerParent hm₁) t s,
        ∏ w : {w : ↥C.T₀.toTree.nodeSet // w ≠ C.T₀.flowerParent hm₁ ∧ w.1 ≠ []},
          nodePhase L C.T₀.toTree (C.toCouple.decoLeft κ) w.1.1 (ε⁻¹ * τ w)) *
      ∫ τ in C.T₁.toTree.rootPinnedTimeDomain (C.T₁.flowerParent hm₂) t s,
        ∏ w : {w : ↥C.T₁.toTree.nodeSet // w ≠ C.T₁.flowerParent hm₂ ∧ w.1 ≠ []},
          nodePhase L C.T₁.toTree (C.toCouple.decoRight κ) w.1.1 (ε⁻¹ * τ w) := by
  rw [coupleAux_setIntegral_rootPinnedTimeDomain_prod C hm₁ hm₂ t s (fun v x ↦ Complex.exp
    (Complex.I * ((C.toCouple.nodeSign (C.rootPinnedNodeVal v) : ℤ) : ℂ) * (ε⁻¹ : ℂ) *
      (C.toCouple.nodeResonance L κ (C.rootPinnedNodeVal v) : ℂ) * x))]
  have h0 : ∀ τ : {w : ↥C.T₀.toTree.nodeSet // w ≠ C.T₀.flowerParent hm₁ ∧ w.1 ≠ []} → ℝ,
      ∏ w, Complex.exp (Complex.I *
        ((C.toCouple.nodeSign (C.rootPinnedNodeVal (hm₁ := hm₁) (hm₂ := hm₂) (Sum.inl w)) :
          ℤ) : ℂ) * (ε⁻¹ : ℂ) *
          (C.toCouple.nodeResonance L κ
            (C.rootPinnedNodeVal (hm₁ := hm₁) (hm₂ := hm₂) (Sum.inl w)) : ℂ) * τ w) =
      ∏ w, nodePhase L C.T₀.toTree (C.toCouple.decoLeft κ) w.1.1 (ε⁻¹ * τ w) := by
    intro τ
    refine prod_congr rfl fun w _ ↦ ?_
    have e1 : C.toCouple.nodeSign
        (C.rootPinnedNodeVal (hm₁ := hm₁) (hm₂ := hm₂) (Sum.inl w)) =
        C.T₀.toTree.signAt w.1.1 := rfl
    have e2 : C.toCouple.nodeResonance L κ
        (C.rootPinnedNodeVal (hm₁ := hm₁) (hm₂ := hm₂) (Sum.inl w)) =
        nodeResonance L C.T₀.toTree w.1.1 (C.toCouple.decoLeft κ) := rfl
    unfold nodePhase
    rw [e1, e2]
    congr 1
    push_cast
    ring
  have h1 : ∀ τ : {w : ↥C.T₁.toTree.nodeSet // w ≠ C.T₁.flowerParent hm₂ ∧ w.1 ≠ []} → ℝ,
      ∏ w, Complex.exp (Complex.I *
        ((C.toCouple.nodeSign (C.rootPinnedNodeVal (hm₁ := hm₁) (hm₂ := hm₂) (Sum.inr w)) :
          ℤ) : ℂ) * (ε⁻¹ : ℂ) *
          (C.toCouple.nodeResonance L κ
            (C.rootPinnedNodeVal (hm₁ := hm₁) (hm₂ := hm₂) (Sum.inr w)) : ℂ) * τ w) =
      ∏ w, nodePhase L C.T₁.toTree (C.toCouple.decoRight κ) w.1.1 (ε⁻¹ * τ w) := by
    intro τ
    refine prod_congr rfl fun w _ ↦ ?_
    have e1 : C.toCouple.nodeSign
        (C.rootPinnedNodeVal (hm₁ := hm₁) (hm₂ := hm₂) (Sum.inr w)) =
        C.T₁.toTree.signAt w.1.1 := rfl
    have e2 : C.toCouple.nodeResonance L κ
        (C.rootPinnedNodeVal (hm₁ := hm₁) (hm₂ := hm₂) (Sum.inr w)) =
        nodeResonance L C.T₁.toTree w.1.1 (C.toCouple.decoRight κ) := rfl
    unfold nodePhase
    rw [e1, e2]
    congr 1
    push_cast
    ring
  simp_rw [h0, h1]

/-- The root phase of `𝒢'_C` is the product of the root phases of `d/dt 𝒢_{T_i}`. -/
theorem coupleAux_exp_rootPhase_eq (C : FlowerCouple N m₁ m₂ η η' ι) (hm₁ : 1 ≤ m₁)
    (hm₂ : 1 ≤ m₂) (ε t : ℝ) (κ : C.toCouple.Decoration d) :
    Complex.exp (Complex.I * (ε⁻¹ : ℂ) * t *
      (((C.toCouple.nodeSign (Sum.inl (C.T₀.rootNode hm₁)) : ℤ) : ℂ) *
          (C.toCouple.nodeResonance L κ (Sum.inl (C.T₀.rootNode hm₁)) : ℂ) +
        ((C.toCouple.nodeSign (Sum.inr (C.T₁.rootNode hm₂)) : ℤ) : ℂ) *
          (C.toCouple.nodeResonance L κ (Sum.inr (C.T₁.rootNode hm₂)) : ℂ))) =
      nodePhase L C.T₀.toTree (C.toCouple.decoLeft κ) [] (ε⁻¹ * t) *
        nodePhase L C.T₁.toTree (C.toCouple.decoRight κ) [] (ε⁻¹ * t) := by
  have e1 : C.toCouple.nodeSign (Sum.inl (C.T₀.rootNode hm₁)) = C.T₀.toTree.signAt [] := rfl
  have e2 : C.toCouple.nodeSign (Sum.inr (C.T₁.rootNode hm₂)) = C.T₁.toTree.signAt [] := rfl
  have e3 : C.toCouple.nodeResonance L κ (Sum.inl (C.T₀.rootNode hm₁)) =
      nodeResonance L C.T₀.toTree [] (C.toCouple.decoLeft κ) := rfl
  have e4 : C.toCouple.nodeResonance L κ (Sum.inr (C.T₁.rootNode hm₂)) =
      nodeResonance L C.T₁.toTree [] (C.toCouple.decoRight κ) := rfl
  unfold nodePhase
  rw [← Complex.exp_add, e1, e2, e3, e4]
  congr 1
  push_cast
  ring

/-- The product of the two tree prefactors `ε (-i)^{b_i} / L^{d(2b_i-1)}`. -/
theorem coupleAux_prefactor {ε : ℝ} (hL : L ≠ 0) (b₁ b₂ : ℕ) (h₁ : 1 ≤ b₁) (h₂ : 1 ≤ b₂) :
    (ε : ℂ) * (-Complex.I) ^ b₁ / (L : ℂ) ^ (d * (2 * b₁ - 1)) *
      ((ε : ℂ) * (-Complex.I) ^ b₂ / (L : ℂ) ^ (d * (2 * b₂ - 1))) =
    (ε : ℂ) ^ 2 * (-Complex.I) ^ (b₁ + b₂) / (L : ℂ) ^ (2 * d * (b₁ + b₂ - 1)) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' h₁
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' h₂
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL
  have e1 : d * (2 * (a + 1) - 1) = d * (2 * a + 1) := by congr 1
  have e2 : d * (2 * (c + 1) - 1) = d * (2 * c + 1) := by congr 1
  have e3 : 2 * d * (a + 1 + (c + 1) - 1) = d * (2 * a + 1) + d * (2 * c + 1) := by
    rw [show a + 1 + (c + 1) - 1 = a + c + 1 by omega]; ring
  rw [e1, e2, e3, pow_add (L : ℂ), pow_add (-Complex.I)]
  field_simp
  ring

/-- **The per-couple identity for `𝒢'_C`.** -/
theorem coupleAux_derivKernel_eq_sum_decoFinsetF [Fact (0 < L)]
    {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ} {b₁ b₂ : ℕ} {η𝔣 η𝔣' : Fin 2} {ι𝔣 : ℤˣ}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) {C : FlowerCouple N m₁ m₂ η η' ι}
    (hC : C ∈ flowerCoupleFinset N m₁ b₁ m₂ b₂ hm₁ hm₂ η η' ι ι𝔣 η𝔣 η𝔣')
    (ε : ℝ) (Q : Fin 2 → Multiplier d) {R : ℝ} (hR : 0 < R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) (t s : ℝ) (k k𝔣 : Fin d → ℤ) :
    coupleAux_derivConst ε L d C.T₀ hm₁ * coupleAux_derivConst ε L d C.T₁ hm₂ *
        ∑ κ₀ ∈ C.T₀.decoFinsetF L R k k𝔣, ∑ κ₁ ∈ C.T₁.decoFinsetF L R (-k) (-k𝔣),
          coupleAux_derivDet ε L Q C.T₀ hm₁ t s κ₀ * coupleAux_derivDet ε L Q C.T₁ hm₂ t s κ₁ *
            markedWickWeight L M C.T₀.flowerLeaf C.T₁.flowerLeaf C.σ κ₀ κ₁ =
      C.derivKernel ε L Q M hm₁ hm₂ (FlowerCouple.σ_flowerLeaf_of_mem hC) t s k k𝔣 := by
  have hσ := FlowerCouple.σ_flowerLeaf_of_mem hC
  by_cases hroot : C.T₀.flowerParent hm₁ = C.T₀.rootNode hm₁ ∨
      C.T₁.flowerParent hm₂ = C.T₁.rootNode hm₂
  · rw [FlowerCouple.derivKernel, ite_eq_left hroot]
    rcases hroot with h | h
    · have h0 : coupleAux_derivConst ε L d C.T₀ hm₁ = 0 := by
        rw [coupleAux_derivConst, ite_eq_left h]
      rw [h0, zero_mul, zero_mul]
    · have h0 : coupleAux_derivConst ε L d C.T₁ hm₂ = 0 := by
        rw [coupleAux_derivConst, ite_eq_left h]
      rw [h0, mul_zero, zero_mul]
  have hmem := (Set.Finite.mem_toFinset _).mp hC
  obtain ⟨hn₀, hn₁⟩ := FlowerCouple.numNodes_eq hmem
  have hcard := FlowerCouple.card_node_eq_of_mem hC
  have hb₁ : 1 ≤ b₁ := hn₀ ▸ hm₁.trans C.T₀.le_numNodes
  have hb₂ : 1 ≤ b₂ := hn₁ ▸ hm₂.trans C.T₁.le_numNodes
  rw [C.sum_decoFinsetF_markedWickWeight hσ hR hM
    (fun κ₀ κ₁ ↦ coupleAux_derivDet ε L Q C.T₀ hm₁ t s κ₀ *
      coupleAux_derivDet ε L Q C.T₁ hm₂ t s κ₁) k k𝔣]
  rw [FlowerCouple.derivKernel, ite_eq_right hroot]
  rw [not_or] at hroot
  unfold coupleAux_derivConst
  rw [ite_eq_right hroot.1, ite_eq_right hroot.2]
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun κ ↦ ?_
  rcases κ with ⟨⟨κ, -⟩, -⟩
  dsimp only
  unfold coupleAux_derivDet
  rw [hn₀, hn₁, hcard, C.prod_nodeSign_eq, C.prod_nodeWeight_eq Q κ,
    C.exp_pinnedPhase_eq hm₁ hm₂ ε s κ, coupleAux_exp_rootPhase_eq C hm₁ hm₂ ε t κ,
    coupleAux_setIntegral_rootPinnedPhase_eq C hm₁ hm₂ ε t s κ,
    ← coupleAux_prefactor (ne_of_gt Fact.out) b₁ b₂ hb₁ hb₂]
  ring

end CoupleDeriv

/-! ### Part (i): the covariance of the tree derivative sums -/

section PartOne

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ} {L : ℝ} [Fact (0 < L)]

/-- Almost surely, every `d/dt 𝒢_T` is a finite combination of marked leaf products. -/
theorem coupleAux_ae_derivKernel_eq {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ} (ε : ℝ)
    (Q : Fin 2 → Multiplier d) {R : ℝ} (hR : 0 < R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M)
    {N n : ℕ} {ι : ℤˣ} {η : Fin 2} (hn : 1 ≤ n) (t s : ℝ) (k k𝔣 : Fin d → ℤ) :
    ∀ᵐ ω ∂P, ∀ F : FlowerTree N n ι η,
      F.derivKernel ε Q (fIni ω) hn t s k k𝔣 =
        coupleAux_derivConst ε L d F hn * ∑ κ ∈ F.decoFinsetF L R k k𝔣,
          coupleAux_derivDet ε L Q F hn t s κ *
            markedLeafProd (fun k η ω ↦ fourierHat (fIni ω η) k) F.toTree F.flowerLeaf κ ω := by
  filter_upwards [hdata.ae_signedMode_eq_zero (Fact.out : (0 : ℝ) < L) hR.le hM] with ω hω
  intro F
  exact coupleAux_derivKernel_eq_sum ε Q (fIni ω) (fun η ι k hk ↦ hω η ι k hk) F hn t s k k𝔣

/-- `E[(∑_{T₀} d/dt 𝒢_{T₀})(∑_{T₁} d/dt 𝒢_{T₁})] = ∑_C 𝒢'_C`. -/
theorem coupleAux_integral_derivSum_mul_eq {ε : ℝ} (Q : Fin 2 → Multiplier d)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {R : ℝ} (hR : 0 < R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M)
    (N : ℕ) {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (b₁ b₂ : ℕ)
    (η η' η𝔣 η𝔣' : Fin 2) (ι ι𝔣 : ℤˣ) (t s : ℝ) (k k𝔣 : Fin d → ℤ) :
    ∫ ω, (∑ F ∈ flowerTreesLeavesSC N m₁ (4 * b₁) ι η ι𝔣 η𝔣,
          F.derivKernel ε Q (fIni ω) hm₁ t s k k𝔣) *
        (∑ F ∈ flowerTreesLeavesSC N m₂ (4 * b₂) (-ι) η' (-ι𝔣) η𝔣',
          F.derivKernel ε Q (fIni ω) hm₂ t s (-k) (-k𝔣)) ∂P =
      ∑ C ∈ (flowerCoupleFinset N m₁ b₁ m₂ b₂ hm₁ hm₂ η η' ι ι𝔣 η𝔣 η𝔣').attach,
        C.1.derivKernel ε L Q M hm₁ hm₂ (FlowerCouple.σ_flowerLeaf_of_mem C.2) t s k k𝔣 := by
  classical
  set g : FlowerCouple N m₁ m₂ η η' ι → ℂ := fun C ↦
    if hC : C ∈ flowerCoupleFinset N m₁ b₁ m₂ b₂ hm₁ hm₂ η η' ι ι𝔣 η𝔣 η𝔣' then
      C.derivKernel ε L Q M hm₁ hm₂ (FlowerCouple.σ_flowerLeaf_of_mem hC) t s k k𝔣 else 0
    with hg
  have hrhs : ∑ C ∈ (flowerCoupleFinset N m₁ b₁ m₂ b₂ hm₁ hm₂ η η' ι ι𝔣 η𝔣 η𝔣').attach,
      C.1.derivKernel ε L Q M hm₁ hm₂ (FlowerCouple.σ_flowerLeaf_of_mem C.2) t s k k𝔣 =
      ∑ C ∈ flowerCoupleFinset N m₁ b₁ m₂ b₂ hm₁ hm₂ η η' ι ι𝔣 η𝔣 η𝔣', g C := by
    rw [← sum_attach _ g]
    refine sum_congr rfl fun C _ ↦ ?_
    rw [hg]
    dsimp only
    rw [dite_eq_left C.2]
  rw [hrhs, integral_congr_ae (coupleAux_ae_sum_mul_sum_eq
      (flowerTreesLeavesSC N m₁ (4 * b₁) ι η ι𝔣 η𝔣)
      (flowerTreesLeavesSC N m₂ (4 * b₂) (-ι) η' (-ι𝔣) η𝔣') _ _ _ _ _ _ _ _
      (coupleAux_ae_derivKernel_eq ε Q hR hM fIni hdata hm₁ t s k k𝔣)
      (coupleAux_ae_derivKernel_eq ε Q hR hM fIni hdata hm₂ t s (-k) (-k𝔣))),
    coupleAux_integral_expansion hdata, ← sum_flowerTrees_sum_couplings_eq]
  refine sum_congr rfl fun F₀ hF₀ ↦ sum_congr rfl fun F₁ hF₁ ↦ ?_
  have hsgn : F₁.toTree.signAt F₁.flowerLeaf.1 = -F₀.toTree.signAt F₀.flowerLeaf.1 := by
    simp only [flowerTreesLeavesSC, mem_filter] at hF₀ hF₁
    have h0 : F₀.flowerSign = ι𝔣 := hF₀.2.1
    have h1 : F₁.flowerSign = -ι𝔣 := hF₁.2.1
    rw [FlowerTree.flowerSign] at h0 h1
    change F₁.toTree.signAt F₁.flowerPos = -F₀.toTree.signAt F₀.flowerPos
    rw [h0, h1]
  simp_rw [hdata.integral_markedLeafProd_mul _ _ _ _ hsgn, mul_sum]
  rw [sum_sum_sum_comm, ← sum_attach]
  refine sum_congr rfl fun σ _ ↦ ?_
  set C : FlowerCouple N m₁ m₂ η η' ι :=
    ⟨F₀, F₁, σ.1, isCouplingMap_iff.mpr (mem_signedCouplings.mp (mem_filter.mp σ.2).1)⟩ with hCdef
  have hC : C ∈ flowerCoupleFinset N m₁ b₁ m₂ b₂ hm₁ hm₂ η η' ι ι𝔣 η𝔣 η𝔣' :=
    FlowerCouple.mem_flowerCoupleFinset_iff.mpr ⟨hF₀, hF₁, (mem_filter.mp σ.2).2⟩
  rw [hg]
  dsimp only
  rw [dite_eq_left hC, ← coupleAux_derivKernel_eq_sum_decoFinsetF hm₁ hm₂ hC ε Q hR hM t s k k𝔣,
    mul_sum]
  refine sum_congr rfl fun κ₁ _ ↦ ?_
  rw [mul_sum]

end PartOne

/-! ### Part (ii): continuity of the right-hand side -/

section PartTwo

/-- A moving-domain integral of a continuous integrand is continuous when the domains stay in a
box `[0, t]^X` and locally do not move off the null set of coordinate hyperplanes. -/
theorem coupleAux_continuous_setIntegral {X : Type*} [Fintype X] (S : ℝ → ℝ → Set (X → ℝ))
    (hmeas : ∀ t s, MeasurableSet (S t s))
    (hbox : ∀ t s, S t s ⊆ Set.univ.pi fun _ ↦ Set.Icc 0 t)
    (hloc : ∀ (t₀ s₀ : ℝ) (τ : X → ℝ), (∀ v, τ v ≠ t₀ ∧ τ v ≠ s₀) →
      ∀ᶠ p : ℝ × ℝ in nhds (t₀, s₀), (τ ∈ S p.1 p.2 ↔ τ ∈ S t₀ s₀))
    {g : (X → ℝ) → ℂ} (hg : Continuous g) :
    Continuous fun p : ℝ × ℝ ↦ ∫ τ in S p.1 p.2, g τ := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, s₀⟩
  have he : (fun p : ℝ × ℝ ↦ ∫ τ in S p.1 p.2, g τ) =
      fun p ↦ ∫ τ, (S p.1 p.2).indicator g τ := by
    funext p
    rw [integral_indicator (hmeas p.1 p.2)]
  rw [he]
  set K : Set (X → ℝ) := Set.univ.pi fun _ ↦ Set.Icc 0 (t₀ + 1) with hK
  have hKc : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hgK : IntegrableOn g K := hg.continuousOn.integrableOn_compact hKc
  refine continuousAt_of_dominated (bound := K.indicator fun τ ↦ ‖g τ‖) ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun p ↦ hg.aestronglyMeasurable.indicator (hmeas p.1 p.2)
  · have ht : ∀ᶠ p : ℝ × ℝ in nhds (t₀, s₀), p.1 < t₀ + 1 :=
      (continuous_fst.tendsto (t₀, s₀)).eventually (gt_mem_nhds (lt_add_one t₀))
    filter_upwards [ht] with p hp
    refine Filter.Eventually.of_forall fun τ ↦ ?_
    by_cases hτ : τ ∈ S p.1 p.2
    · have hτK : τ ∈ K := fun v _ ↦
        ⟨(hbox _ _ hτ v trivial).1, (hbox _ _ hτ v trivial).2.trans hp.le⟩
      rw [Set.indicator_of_mem hτ, Set.indicator_of_mem hτK]
    · rw [Set.indicator_of_notMem hτ, norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _
  · exact (integrable_indicator_iff hKc.isClosed.measurableSet).mpr hgK.norm
  · have h1 : ∀ (v : X) (c : ℝ), ∀ᵐ τ : X → ℝ, τ v ≠ c := by
      intro v c
      rw [ae_iff]
      simp only [ne_eq, not_not]
      exact Measure.pi_hyperplane (fun _ : X ↦ (volume : Measure ℝ)) v c
    have hnull : ∀ᵐ τ : X → ℝ, ∀ v, τ v ≠ t₀ ∧ τ v ≠ s₀ := by
      rw [ae_all_iff]
      intro v
      filter_upwards [h1 v t₀, h1 v s₀] with τ ha hb using ⟨ha, hb⟩
    filter_upwards [hnull] with τ hτ
    refine ContinuousAt.congr (f := fun _ ↦ (S t₀ s₀).indicator g τ) continuousAt_const ?_
    filter_upwards [hloc t₀ s₀ τ hτ] with p hp
    by_cases h : τ ∈ S t₀ s₀
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hp.mpr h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' ↦ h (hp.mp h'))]

theorem coupleAux_isClosed_rootPinnedTimeDomain (T : LabelledTree) (ñ : ↥T.nodeSet) (t s : ℝ) :
    IsClosed (T.rootPinnedTimeDomain ñ t s) := by
  have e : T.rootPinnedTimeDomain ñ t s =
      (⋂ v, {τ : {v : ↥T.nodeSet // v ≠ ñ ∧ v.1 ≠ []} → ℝ | 0 ≤ τ v} ∩ {τ | τ v ≤ t}) ∩
        ((⋂ v, ⋂ w, ⋂ (_ : w.1.1 <+: v.1.1), {τ | τ v ≤ τ w}) ∩
        ((⋂ v, ⋂ (_ : v.1.1 <+: ñ.1), {τ | s ≤ τ v}) ∩
        (⋂ v, ⋂ (_ : ñ.1 <+: v.1.1), {τ | τ v ≤ s}))) := by
    ext τ
    simp [LabelledTree.rootPinnedTimeDomain, forall_and]
  rw [e]
  have hc : ∀ v : {v : ↥T.nodeSet // v ≠ ñ ∧ v.1 ≠ []},
      Continuous fun τ : {v : ↥T.nodeSet // v ≠ ñ ∧ v.1 ≠ []} → ℝ ↦ τ v :=
    fun v ↦ continuous_apply v
  exact (isClosed_iInter fun v ↦ (isClosed_le continuous_const (hc v)).inter
    (isClosed_le (hc v) continuous_const)).inter ((isClosed_iInter fun v ↦ isClosed_iInter fun w ↦
    isClosed_iInter fun _ ↦ isClosed_le (hc v) (hc w)).inter ((isClosed_iInter fun v ↦
    isClosed_iInter fun _ ↦ isClosed_le continuous_const (hc v)).inter (isClosed_iInter fun v ↦
    isClosed_iInter fun _ ↦ isClosed_le (hc v) continuous_const)))

theorem coupleAux_eventually_mem_rootPinnedTimeDomain_iff (T : LabelledTree) (ñ : ↥T.nodeSet)
    (t₀ s₀ : ℝ) (τ : {v : ↥T.nodeSet // v ≠ ñ ∧ v.1 ≠ []} → ℝ)
    (hτ : ∀ v, τ v ≠ t₀ ∧ τ v ≠ s₀) :
    ∀ᶠ p : ℝ × ℝ in nhds (t₀, s₀),
      (τ ∈ T.rootPinnedTimeDomain ñ p.1 p.2 ↔ τ ∈ T.rootPinnedTimeDomain ñ t₀ s₀) := by
  have hfst := continuous_fst.tendsto ((t₀, s₀) : ℝ × ℝ)
  have hsnd := continuous_snd.tendsto ((t₀, s₀) : ℝ × ℝ)
  have key : ∀ v, ∀ᶠ p : ℝ × ℝ in nhds (t₀, s₀), (τ v ≤ p.1 ↔ τ v ≤ t₀) ∧
      (p.2 ≤ τ v ↔ s₀ ≤ τ v) ∧ (τ v ≤ p.2 ↔ τ v ≤ s₀) := by
    intro v
    have ht : ∀ᶠ p : ℝ × ℝ in nhds (t₀, s₀), (τ v ≤ p.1 ↔ τ v ≤ t₀) := by
      rcases lt_or_gt_of_ne (hτ v).1 with h | h
      · filter_upwards [hfst.eventually (lt_mem_nhds h)] with p hp
        exact iff_of_true hp.le h.le
      · filter_upwards [hfst.eventually (gt_mem_nhds h)] with p hp
        exact iff_of_false (not_le.mpr hp) (not_le.mpr h)
    have hs : ∀ᶠ p : ℝ × ℝ in nhds (t₀, s₀),
        (p.2 ≤ τ v ↔ s₀ ≤ τ v) ∧ (τ v ≤ p.2 ↔ τ v ≤ s₀) := by
      rcases lt_or_gt_of_ne (hτ v).2 with h | h
      · filter_upwards [hsnd.eventually (lt_mem_nhds h)] with p hp
        exact ⟨iff_of_false (not_le.mpr hp) (not_le.mpr h), iff_of_true hp.le h.le⟩
      · filter_upwards [hsnd.eventually (gt_mem_nhds h)] with p hp
        exact ⟨iff_of_true hp.le h.le, iff_of_false (not_le.mpr hp) (not_le.mpr h)⟩
    filter_upwards [ht, hs] with p h1 h2 using ⟨h1, h2⟩
  filter_upwards [Filter.eventually_all.mpr key] with p hp
  have h1 : ∀ v, (τ v ≤ p.1 ↔ τ v ≤ t₀) := fun v ↦ (hp v).1
  have h2 : ∀ v, (p.2 ≤ τ v ↔ s₀ ≤ τ v) := fun v ↦ (hp v).2.1
  have h3 : ∀ v, (τ v ≤ p.2 ↔ τ v ≤ s₀) := fun v ↦ (hp v).2.2
  simp only [LabelledTree.rootPinnedTimeDomain, Set.mem_ofPred_eq, Set.mem_Icc, h1, h2, h3]

variable {N m₁ m₂ : ℕ} {η η' : Fin 2} {ι : ℤˣ} {d : ℕ} {L : ℝ}

/-- `(t, t_𝔣) ↦ ∫_{I'_C(t,t_𝔣)} g` is continuous for continuous `g`. -/
theorem coupleAux_continuous_rootPinnedIntegral (C : FlowerCouple N m₁ m₂ η η' ι)
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) {g : (C.RootPinnedNode hm₁ hm₂ → ℝ) → ℂ}
    (hg : Continuous g) :
    Continuous fun p : ℝ × ℝ ↦ ∫ τ in C.rootPinnedTimeDomain hm₁ hm₂ p.1 p.2, g τ := by
  refine coupleAux_continuous_setIntegral (fun t s ↦ C.rootPinnedTimeDomain hm₁ hm₂ t s)
    (fun t s ↦ ?_) (fun t s ↦ ?_) (fun t₀ s₀ τ hτ ↦ ?_) hg
  · rw [coupleAux_rootPinnedTimeDomain_eq_preimage]
    exact ((coupleAux_isClosed_rootPinnedTimeDomain _ _ t s).measurableSet.prod
      (coupleAux_isClosed_rootPinnedTimeDomain _ _ t s).measurableSet).preimage
        (MeasurableEquiv.sumPiEquivProdPi _).measurable
  · rintro τ hτ (v | v) -
    · exact hτ.1.1 v
    · exact hτ.2.1 v
  · filter_upwards [coupleAux_eventually_mem_rootPinnedTimeDomain_iff C.T₀.toTree
        (C.T₀.flowerParent hm₁) t₀ s₀ (fun v ↦ τ (Sum.inl v)) (fun v ↦ hτ _),
      coupleAux_eventually_mem_rootPinnedTimeDomain_iff C.T₁.toTree
        (C.T₁.flowerParent hm₂) t₀ s₀ (fun v ↦ τ (Sum.inr v)) (fun v ↦ hτ _)] with p h0 h1
    exact and_congr h0 h1

/-- A series of continuous functions supported in a fixed finite set is continuous. -/
theorem coupleAux_continuous_tsum_of_support {X : Type*} {f : X → ℝ × ℝ → ℂ} (A : Finset X)
    (hA : ∀ κ ∉ A, ∀ p, f κ p = 0) (hf : ∀ κ, Continuous (f κ)) :
    Continuous fun p ↦ ∑' κ, f κ p := by
  have e : (fun p ↦ ∑' κ, f κ p) = fun p ↦ ∑ κ ∈ A, f κ p :=
    funext fun p ↦ tsum_eq_sum fun κ hκ ↦ hA κ hκ p
  rw [e]
  exact continuous_finsetSum _ fun κ _ ↦ hf κ

/-- `(t, t_𝔣) ↦ 𝒢'_C(ε^{-1}t, ε^{-1}t_𝔣, k, k_𝔣)` is continuous. -/
theorem coupleAux_continuous_derivKernel [Fact (0 < L)] {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ}
    {R : ℝ} (hR : 0 < R) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) (ε : ℝ)
    (Q : Fin 2 → Multiplier d) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (C : FlowerCouple N m₁ m₂ η η' ι)
    (hσ : C.σ (Sum.inl C.T₀.flowerLeaf) = Sum.inr C.T₁.flowerLeaf) (k k𝔣 : Fin d → ℤ) :
    Continuous fun p : ℝ × ℝ ↦ C.derivKernel ε L Q M hm₁ hm₂ hσ p.1 p.2 k k𝔣 := by
  classical
  by_cases hroot : C.T₀.flowerParent hm₁ = C.T₀.rootNode hm₁ ∨
      C.T₁.flowerParent hm₂ = C.T₁.rootNode hm₂
  · simp only [FlowerCouple.derivKernel, ite_eq_left hroot]
    exact continuous_const
  simp only [FlowerCouple.derivKernel, ite_eq_right hroot]
  have hfin := C.finite_support_mul_prod_M (L := L) hR.le hM hσ k k𝔣 (fun _ ↦ 1)
  refine continuous_const.mul (coupleAux_continuous_tsum_of_support hfin.toFinset ?_ ?_)
  · intro κ hκ p
    rw [Set.Finite.mem_toFinset, Function.mem_support, not_not, one_mul] at hκ
    exact mul_eq_zero_of_right _ hκ
  · intro κ
    refine Continuous.mul (Continuous.mul (Continuous.mul continuous_const ?_)
      (Continuous.mul ?_ (coupleAux_continuous_rootPinnedIntegral C hm₁ hm₂ ?_))) continuous_const
    all_goals fun_prop

end PartTwo

/-! ### The derivative decomposition and its integrability, conditional on the tree derivative -/

/-- **Couple representation of the time derivatives**, conditional on the tree-level derivative
`hasDerivAt_flowerKernelSum_macro`, whose exact statement is the hypothesis `hderiv` (its type is
that of
`@hasDerivAt_flowerKernelSum_macro d L _`); `flower_couple_derivative_decomposition` below
instantiates it. -/
theorem flower_couple_derivative_decomposition_of
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ} {L : ℝ}
    [Fact (0 < L)] {ε : ℝ} (hε : 0 < ε) (Q : Fin 2 → Multiplier d)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {R : ℝ} (hR : 0 < R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M)
    (N : ℕ) {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (b₁ b₂ : ℕ)
    (η η' η𝔣 η𝔣' : Fin 2) (ι ι𝔣 : ℤˣ) (k k𝔣 : Fin d → ℤ)
    (hderiv : ∀ (ε : ℝ) (Q : Fin 2 → Multiplier d) (fIni : Fin 2 → WienerAlgebra d L),
      0 < ε → ∀ (N : ℕ) {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (η : Fin 2) (ι : ℤˣ) (η𝔣 : Fin 2)
        (ι𝔣 : ℤˣ) {t s : ℝ}, 0 ≤ s → s < t → ∀ (k k𝔣 : Fin d → ℤ),
        HasDerivAt
          (fun t' ↦ flowerKernelSum ε Q fIni N m n hm η ι η𝔣 ι𝔣 (ε⁻¹ * t') (ε⁻¹ * s) k k𝔣)
          (∑ F ∈ flowerTreesLeavesSC N m n ι η ι𝔣 η𝔣, F.derivKernel ε Q fIni hm t s k k𝔣) t) :
    (∀ ⦃t s : ℝ⦄, 0 ≤ s → s < t →
      ∫ ω, deriv (fun t' ↦ flowerKernelSum ε Q (fIni ω) N m₁ (4 * b₁) hm₁ η ι η𝔣 ι𝔣
            (ε⁻¹ * t') (ε⁻¹ * s) k k𝔣) t *
          deriv (fun t' ↦ flowerKernelSum ε Q (fIni ω) N m₂ (4 * b₂) hm₂ η' (-ι) η𝔣' (-ι𝔣)
            (ε⁻¹ * t') (ε⁻¹ * s) (-k) (-k𝔣)) t ∂P =
        ∑ C ∈ (flowerCoupleFinset N m₁ b₁ m₂ b₂ hm₁ hm₂ η η' ι ι𝔣 η𝔣 η𝔣').attach,
          C.1.derivKernel ε L Q M hm₁ hm₂ (FlowerCouple.σ_flowerLeaf_of_mem C.2) t s k k𝔣) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦
        ∑ C ∈ (flowerCoupleFinset N m₁ b₁ m₂ b₂ hm₁ hm₂ η η' ι ι𝔣 η𝔣 η𝔣').attach,
          C.1.derivKernel ε L Q M hm₁ hm₂ (FlowerCouple.σ_flowerLeaf_of_mem C.2) p.1 p.2 k k𝔣)
      {p | 0 ≤ p.2 ∧ p.2 ≤ p.1} := by
  refine ⟨fun t s hs hst ↦ ?_, (continuous_finsetSum _ fun C _ ↦
    coupleAux_continuous_derivKernel hR hM ε Q hm₁ hm₂ C.1 _ k k𝔣).continuousOn⟩
  have hd₀ : ∀ ω, deriv (fun t' ↦ flowerKernelSum ε Q (fIni ω) N m₁ (4 * b₁) hm₁ η ι η𝔣 ι𝔣
      (ε⁻¹ * t') (ε⁻¹ * s) k k𝔣) t = ∑ F ∈ flowerTreesLeavesSC N m₁ (4 * b₁) ι η ι𝔣 η𝔣,
        F.derivKernel ε Q (fIni ω) hm₁ t s k k𝔣 :=
    fun ω ↦ (hderiv ε Q (fIni ω) hε N hm₁ (4 * b₁) η ι η𝔣 ι𝔣 hs hst k k𝔣).deriv
  have hd₁ : ∀ ω, deriv (fun t' ↦ flowerKernelSum ε Q (fIni ω) N m₂ (4 * b₂) hm₂ η' (-ι) η𝔣'
      (-ι𝔣) (ε⁻¹ * t') (ε⁻¹ * s) (-k) (-k𝔣)) t =
      ∑ F ∈ flowerTreesLeavesSC N m₂ (4 * b₂) (-ι) η' (-ι𝔣) η𝔣',
        F.derivKernel ε Q (fIni ω) hm₂ t s (-k) (-k𝔣) :=
    fun ω ↦ (hderiv ε Q (fIni ω) hε N hm₂ (4 * b₂) η' (-ι) η𝔣' (-ι𝔣) hs hst (-k) (-k𝔣)).deriv
  simp only [hd₀, hd₁]
  exact coupleAux_integral_derivSum_mul_eq Q M hR hM fIni hdata N hm₁ hm₂ b₁ b₂ η η' η𝔣 η𝔣' ι ι𝔣
    t s k k𝔣

/-- **Integrability of the product of the time derivatives**, conditional on the tree-level
derivative `hasDerivAt_flowerKernelSum_macro` (hypothesis `hderiv`, as in
`flower_couple_derivative_decomposition_of`). -/
theorem integrable_deriv_flowerKernelSum_mul_of
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ} {L : ℝ}
    [Fact (0 < L)] {ε : ℝ} (hε : 0 < ε) (Q : Fin 2 → Multiplier d)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {R : ℝ} (hR : 0 < R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M)
    (N : ℕ) {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (b₁ b₂ : ℕ)
    (η η' η𝔣 η𝔣' : Fin 2) (ι ι𝔣 : ℤˣ) {t s : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (k k𝔣 : Fin d → ℤ)
    (hderiv : ∀ (ε : ℝ) (Q : Fin 2 → Multiplier d) (fIni : Fin 2 → WienerAlgebra d L),
      0 < ε → ∀ (N : ℕ) {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (η : Fin 2) (ι : ℤˣ) (η𝔣 : Fin 2)
        (ι𝔣 : ℤˣ) {t s : ℝ}, 0 ≤ s → s < t → ∀ (k k𝔣 : Fin d → ℤ),
        HasDerivAt
          (fun t' ↦ flowerKernelSum ε Q fIni N m n hm η ι η𝔣 ι𝔣 (ε⁻¹ * t') (ε⁻¹ * s) k k𝔣)
          (∑ F ∈ flowerTreesLeavesSC N m n ι η ι𝔣 η𝔣, F.derivKernel ε Q fIni hm t s k k𝔣) t) :
    Integrable (fun ω ↦
      deriv (fun t' ↦ flowerKernelSum ε Q (fIni ω) N m₁ (4 * b₁) hm₁ η ι η𝔣 ι𝔣
          (ε⁻¹ * t') (ε⁻¹ * s) k k𝔣) t *
        deriv (fun t' ↦ flowerKernelSum ε Q (fIni ω) N m₂ (4 * b₂) hm₂ η' (-ι) η𝔣' (-ι𝔣)
          (ε⁻¹ * t') (ε⁻¹ * s) (-k) (-k𝔣)) t) P := by
  have hd₀ : ∀ ω, deriv (fun t' ↦ flowerKernelSum ε Q (fIni ω) N m₁ (4 * b₁) hm₁ η ι η𝔣 ι𝔣
      (ε⁻¹ * t') (ε⁻¹ * s) k k𝔣) t = ∑ F ∈ flowerTreesLeavesSC N m₁ (4 * b₁) ι η ι𝔣 η𝔣,
        F.derivKernel ε Q (fIni ω) hm₁ t s k k𝔣 :=
    fun ω ↦ (hderiv ε Q (fIni ω) hε N hm₁ (4 * b₁) η ι η𝔣 ι𝔣 hs hst k k𝔣).deriv
  have hd₁ : ∀ ω, deriv (fun t' ↦ flowerKernelSum ε Q (fIni ω) N m₂ (4 * b₂) hm₂ η' (-ι) η𝔣'
      (-ι𝔣) (ε⁻¹ * t') (ε⁻¹ * s) (-k) (-k𝔣)) t =
      ∑ F ∈ flowerTreesLeavesSC N m₂ (4 * b₂) (-ι) η' (-ι𝔣) η𝔣',
        F.derivKernel ε Q (fIni ω) hm₂ t s (-k) (-k𝔣) :=
    fun ω ↦ (hderiv ε Q (fIni ω) hε N hm₂ (4 * b₂) η' (-ι) η𝔣' (-ι𝔣) hs hst (-k) (-k𝔣)).deriv
  simp only [hd₀, hd₁]
  exact (coupleAux_integrable_expansion hdata _ _ _ _ _ _ _ _).congr
    (coupleAux_ae_sum_mul_sum_eq _ _ _ _ _ _ _ _ _ _
      (coupleAux_ae_derivKernel_eq ε Q hR hM fIni hdata hm₁ t s k k𝔣)
      (coupleAux_ae_derivKernel_eq ε Q hR hM fIni hdata hm₂ t s (-k) (-k𝔣))).symm

/-- **Couple representation of the time derivatives of the flower kernel sums.** Same standing
assumptions and indices as in Proposition 3.23. (i) For `0 ≤ t_𝔣 < t`,
`E[d/dt 𝒴_{m₁,n₁}^{η,ι,η_𝔣,ι_𝔣}(ε^{-1}t, ε^{-1}t_𝔣, k, k_𝔣)
   · d/dt 𝒴_{m₂,n₂}^{η',-ι,η_𝔣',-ι_𝔣}(ε^{-1}t, ε^{-1}t_𝔣, -k, -k_𝔣)] = ∑_{C} 𝒢'_C(…)`;
(ii) the right-hand side is continuous on `0 ≤ t_𝔣 ≤ t`, so both sides extend continuously there.
-/
theorem flower_couple_derivative_decomposition
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ} {L : ℝ}
    [Fact (0 < L)] {ε : ℝ} (hε : 0 < ε) (Q : Fin 2 → Multiplier d)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {R : ℝ} (hR : 0 < R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M)
    (N : ℕ) {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (b₁ b₂ : ℕ)
    (η η' η𝔣 η𝔣' : Fin 2) (ι ι𝔣 : ℤˣ) (k k𝔣 : Fin d → ℤ) :
    (∀ ⦃t s : ℝ⦄, 0 ≤ s → s < t →
      ∫ ω, deriv (fun t' ↦ flowerKernelSum ε Q (fIni ω) N m₁ (4 * b₁) hm₁ η ι η𝔣 ι𝔣
            (ε⁻¹ * t') (ε⁻¹ * s) k k𝔣) t *
          deriv (fun t' ↦ flowerKernelSum ε Q (fIni ω) N m₂ (4 * b₂) hm₂ η' (-ι) η𝔣' (-ι𝔣)
            (ε⁻¹ * t') (ε⁻¹ * s) (-k) (-k𝔣)) t ∂P =
        ∑ C ∈ (flowerCoupleFinset N m₁ b₁ m₂ b₂ hm₁ hm₂ η η' ι ι𝔣 η𝔣 η𝔣').attach,
          C.1.derivKernel ε L Q M hm₁ hm₂ (FlowerCouple.σ_flowerLeaf_of_mem C.2) t s k k𝔣) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦
        ∑ C ∈ (flowerCoupleFinset N m₁ b₁ m₂ b₂ hm₁ hm₂ η η' ι ι𝔣 η𝔣 η𝔣').attach,
          C.1.derivKernel ε L Q M hm₁ hm₂ (FlowerCouple.σ_flowerLeaf_of_mem C.2) p.1 p.2 k k𝔣)
      {p | 0 ≤ p.2 ∧ p.2 ≤ p.1} :=
  flower_couple_derivative_decomposition_of hε Q M hR hM fIni hdata N hm₁ hm₂ b₁ b₂ η η' η𝔣 η𝔣'
    ι ι𝔣 k k𝔣 (hasDerivAt_flowerKernelSum_macro (d := d) (L := L))

/-- **Integrability of the product of the time derivatives.** For the data of
Proposition 3.23 and `0 ≤ t_𝔣 < t`, `d/dt 𝒴_{m₁,n₁}^{η,ι,η_𝔣,ι_𝔣}(ε^{-1}t, ε^{-1}t_𝔣, k, k_𝔣)
  · d/dt 𝒴_{m₂,n₂}^{η',-ι,η_𝔣',-ι_𝔣}(ε^{-1}t, ε^{-1}t_𝔣, -k, -k_𝔣)` is integrable. -/
theorem integrable_deriv_flowerKernelSum_mul
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ} {L : ℝ}
    [Fact (0 < L)] {ε : ℝ} (hε : 0 < ε) (Q : Fin 2 → Multiplier d)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {R : ℝ} (hR : 0 < R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M)
    (N : ℕ) {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (b₁ b₂ : ℕ)
    (η η' η𝔣 η𝔣' : Fin 2) (ι ι𝔣 : ℤˣ) {t s : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (k k𝔣 : Fin d → ℤ) :
    Integrable (fun ω ↦
      deriv (fun t' ↦ flowerKernelSum ε Q (fIni ω) N m₁ (4 * b₁) hm₁ η ι η𝔣 ι𝔣
          (ε⁻¹ * t') (ε⁻¹ * s) k k𝔣) t *
        deriv (fun t' ↦ flowerKernelSum ε Q (fIni ω) N m₂ (4 * b₂) hm₂ η' (-ι) η𝔣' (-ι𝔣)
          (ε⁻¹ * t') (ε⁻¹ * s) (-k) (-k𝔣)) t) P :=
  integrable_deriv_flowerKernelSum_mul_of hε Q M hR hM fIni hdata N hm₁ hm₂ b₁ b₂ η η' η𝔣 η𝔣'
    ι ι𝔣 hs hst k k𝔣 (hasDerivAt_flowerKernelSum_macro (d := d) (L := L))

end WaveTurbulence
