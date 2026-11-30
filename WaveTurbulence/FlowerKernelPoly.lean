/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.FlowerCoupleDerivative
public import WaveTurbulence.DysonModeMeasurable

/-!
# `𝒴` and `∂_t𝒴` as Gaussian polynomials with jointly continuous coefficients

In the proof of Proposition 3.24, the flower kernel sum `𝒴_{m,n}` is a polynomial of degree at
most `n` in the Gaussian initial data, so that Gaussian hypercontractivity (Lemma A.2) applies.
The same holds for its time derivative `∂_t𝒴`, which the library's proof of Proposition 3.25 uses,
together with the joint measurability in `(ω, τ)` proved here.

On the event that the modes vanish outside `B_R` (almost sure under `IsGaussianInitialData`),
every `𝒢_T(t,s,k,k_𝔣)` is the finite sum `FlowerTree.kernel_eq_sum`. Replacing each initial mode by
`signedLin` of the real mode coordinates (`modeVec`, as in `DysonModeMeasurable`) gives:

* `flowerKernelPoly`, `flowerDerivPoly`: the polynomials in `x : Fin (nModes L R d) → ℝ`;
* `flowerKernelSum_eq_flowerKernelPoly`, `sum_derivKernel_eq_flowerDerivPoly`: the representation
  for all times on the event, and `ae_flowerKernelSum_eq_poly` (almost surely, for all indices and
  times simultaneously);
* `flowerKernelPoly_mem`, `flowerDerivPoly_mem`: degree `n` (the `n` non-flower leaves);
* `continuous_flowerKernelPoly`, `continuous_flowerDerivPoly`: joint continuity in
  `((t, s), x)` (moving pinned time domains, `coupleAux_continuous_setIntegral`);
* `aemeasurable_iSup_flowerKernelSum`, `aemeasurable_iSup_sum_derivKernel`: joint
  a.e.-measurability in `(ω, ·)` of `sup_{k,k_𝔣} |𝒴|` and `sup_{k,k_𝔣} |∂_t𝒴|` along any
  measurable time parametrization; `measurable_setLIntegral_Icc_left` (the inner integral `∫_τ^δ`)
  and `aemeasurable_flowerTriangularMajorant` (the majorant of the triangular FTC in `ω`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal ComplexConjugate
open MeasureTheory Set Finset

set_option autoImplicit false

namespace WaveTurbulence

open Torus LabelledTree Hyper

/-! ### Joint continuity of the pinned time integral in `(t, s)` -/

namespace LabelledTree

theorem eventually_mem_pinnedTimeDomain_iff (T : LabelledTree) (ñ : ↥T.nodeSet)
    (t₀ s₀ : ℝ) (τ : {v : ↥T.nodeSet // v ≠ ñ} → ℝ) (hτ : ∀ v, τ v ≠ t₀ ∧ τ v ≠ s₀) :
    ∀ᶠ p : ℝ × ℝ in nhds (t₀, s₀),
      (τ ∈ T.pinnedTimeDomain ñ p.1 p.2 ↔ τ ∈ T.pinnedTimeDomain ñ t₀ s₀) := by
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
  simp only [LabelledTree.pinnedTimeDomain, Set.mem_ofPred_eq, Set.mem_Icc, h1, h2, h3]

/-- `(t, s) ↦ ∫_{I_T(t,s)} g` is continuous for continuous `g`. -/
theorem continuous_pinnedIntegral₂ (T : LabelledTree) (ñ : ↥T.nodeSet)
    {g : ({v : ↥T.nodeSet // v ≠ ñ} → ℝ) → ℂ} (hg : Continuous g) :
    Continuous fun p : ℝ × ℝ ↦ ∫ τ in T.pinnedTimeDomain ñ p.1 p.2, g τ :=
  coupleAux_continuous_setIntegral (fun t s ↦ T.pinnedTimeDomain ñ t s)
    (fun t s ↦ T.measurableSet_pinnedTimeDomain ñ t s) (fun t s ↦ T.pinnedTimeDomain_subset ñ t s)
    (fun t₀ s₀ τ hτ ↦ T.eventually_mem_pinnedTimeDomain_iff ñ t₀ s₀ τ hτ) hg

/-- `(t, s) ↦ ∫_{I'_T(t,s)} g` is continuous for continuous `g`. -/
theorem continuous_rootPinnedIntegral₂ (T : LabelledTree) (ñ : ↥T.nodeSet)
    {g : ({v : ↥T.nodeSet // v ≠ ñ ∧ v.1 ≠ []} → ℝ) → ℂ} (hg : Continuous g) :
    Continuous fun p : ℝ × ℝ ↦ ∫ τ in T.rootPinnedTimeDomain ñ p.1 p.2, g τ :=
  coupleAux_continuous_setIntegral (fun t s ↦ T.rootPinnedTimeDomain ñ t s)
    (fun t s ↦ (coupleAux_isClosed_rootPinnedTimeDomain T ñ t s).measurableSet)
    (fun _ _ _ hτ v _ ↦ hτ.1 v)
    (fun t₀ s₀ τ hτ ↦ coupleAux_eventually_mem_rootPinnedTimeDomain_iff T ñ t₀ s₀ τ hτ) hg

end LabelledTree

/-! ### The real mode coordinates of deterministic data -/

section Modes

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]

/-- The real coordinates of the modes of `f` in `B_R` (`modeVec` for one datum). -/
def ballModeVec (R : ℝ) (f : Fin 2 → WienerAlgebra d L) : Fin (nModes L R d) → ℝ :=
  fun i ↦ modeFamily L R (fun k η (_ : Unit) ↦ fourierHat (f η) k) i ()

theorem modeVec_eq_ballModeVec {Ω : Type*} (R : ℝ) (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (ω : Ω) : modeVec R fIni ω = ballModeVec R (fIni ω) :=
  rfl

theorem signedLin_ballModeVec {R : ℝ} (hR : 0 ≤ R) (f : Fin 2 → WienerAlgebra d L)
    {k : Fin d → ℤ} (hk : k ∈ ballFinset L R d) (η : Fin 2) (ι : ℤˣ) :
    signedLin L R η ι k (ballModeVec R f) = initialMode f η ι k :=
  signedLin_family hL.out hR hk η ι ()

end Modes

/-! ### The polynomials -/

section Poly

variable {d : ℕ}

/-- The polynomial in the real mode coordinates `x` representing `𝒢_T(t,s,k,k_𝔣)` (microscopic
times) on the event that the modes vanish outside `B_R`. -/
def FlowerTree.kernelPoly {N n : ℕ} {ι : ℤˣ} {η : Fin 2} (ε L R : ℝ) (Q : Fin 2 → Multiplier d)
    (F : FlowerTree N n ι η) (hn : 1 ≤ n) (t s : ℝ) (k k𝔣 : Fin d → ℤ)
    (x : Fin (nModes L R d) → ℝ) : ℂ :=
  F.kernelConst ε L d * ∑ κ ∈ F.decoFinsetF L R k k𝔣, F.kernelDet L Q hn t s κ *
    ∏ l : {l : ↥F.toTree.leafSet // l ≠ F.flowerLeaf},
      signedLin L R (F.toTree.colourAt l.1.1) (F.toTree.signAt l.1.1) (κ l.1) x

/-- The polynomial representing `d/dt 𝒢_T(ε^{-1}t, ε^{-1}s, k, k_𝔣)` (macroscopic times). -/
def FlowerTree.derivPoly {N n : ℕ} {ι : ℤˣ} {η : Fin 2} (ε L R : ℝ) (Q : Fin 2 → Multiplier d)
    (F : FlowerTree N n ι η) (hn : 1 ≤ n) (t s : ℝ) (k k𝔣 : Fin d → ℤ)
    (x : Fin (nModes L R d) → ℝ) : ℂ :=
  coupleAux_derivConst ε L d F hn * ∑ κ ∈ F.decoFinsetF L R k k𝔣,
    coupleAux_derivDet ε L Q F hn t s κ *
    ∏ l : {l : ↥F.toTree.leafSet // l ≠ F.flowerLeaf},
      signedLin L R (F.toTree.colourAt l.1.1) (F.toTree.signAt l.1.1) (κ l.1) x

/-- **`𝒴_{m,n}^{η,ι,η_𝔣,ι_𝔣}(t,s,k,k_𝔣)` as a polynomial** in the real mode coordinates
(microscopic times). -/
def flowerKernelPoly (ε L R : ℝ) (Q : Fin 2 → Multiplier d) (N m n : ℕ) (hm : 1 ≤ m) (η : Fin 2)
    (ι : ℤˣ) (η𝔣 : Fin 2) (ι𝔣 : ℤˣ) (t s : ℝ) (k k𝔣 : Fin d → ℤ)
    (x : Fin (nModes L R d) → ℝ) : ℂ :=
  ∑ F ∈ flowerTreesLeavesSC N m n ι η ι𝔣 η𝔣, F.kernelPoly ε L R Q hm t s k k𝔣 x

/-- **`∂_t𝒴(ε^{-1}t, ε^{-1}s, k, k_𝔣) = ∑_T d/dt 𝒢_T` as a polynomial** (macroscopic times). -/
def flowerDerivPoly (ε L R : ℝ) (Q : Fin 2 → Multiplier d) (N m n : ℕ) (hm : 1 ≤ m) (η : Fin 2)
    (ι : ℤˣ) (η𝔣 : Fin 2) (ι𝔣 : ℤˣ) (t s : ℝ) (k k𝔣 : Fin d → ℤ)
    (x : Fin (nModes L R d) → ℝ) : ℂ :=
  ∑ F ∈ flowerTreesLeavesSC N m n ι η ι𝔣 η𝔣, F.derivPoly ε L R Q hm t s k k𝔣 x

end Poly

/-! ### The representation on the event `hzero` -/

section Repr

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]
variable (ε : ℝ) (Q : Fin 2 → Multiplier d)

theorem prod_initialMode_eq_signedLin {N n : ℕ} {ι : ℤˣ} {η : Fin 2} {R : ℝ} (hR : 0 ≤ R)
    (f : Fin 2 → WienerAlgebra d L) (F : FlowerTree N n ι η) {k k𝔣 : Fin d → ℤ}
    {κ : Decoration d F.toTree} (hκ : κ ∈ F.decoFinsetF L R k k𝔣) :
    ∏ l : {l : ↥F.toTree.leafSet // l ≠ F.flowerLeaf},
        initialMode f (F.toTree.colourAt l.1.1) (F.toTree.signAt l.1.1) (κ l.1) =
      ∏ l : {l : ↥F.toTree.leafSet // l ≠ F.flowerLeaf},
        signedLin L R (F.toTree.colourAt l.1.1) (F.toTree.signAt l.1.1) (κ l.1)
          (ballModeVec R f) :=
  Finset.prod_congr rfl fun l _ ↦
    (signedLin_ballModeVec hR f ((FlowerTree.mem_decoFinsetF.mp hκ).2.1 l.1 l.2) _ _).symm

/-- On the event that the modes vanish outside `B_R`, `𝒴 = flowerKernelPoly` for all times. -/
theorem flowerKernelSum_eq_flowerKernelPoly {R : ℝ} (hR : 0 ≤ R) (f : Fin 2 → WienerAlgebra d L)
    (hzero : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode f η ι k = 0)
    (N m n : ℕ) (hm : 1 ≤ m) (η : Fin 2) (ι : ℤˣ) (η𝔣 : Fin 2) (ι𝔣 : ℤˣ) (t s : ℝ)
    (k k𝔣 : Fin d → ℤ) :
    flowerKernelSum ε Q f N m n hm η ι η𝔣 ι𝔣 t s k k𝔣 =
      flowerKernelPoly ε L R Q N m n hm η ι η𝔣 ι𝔣 t s k k𝔣 (ballModeVec R f) := by
  unfold flowerKernelSum flowerKernelPoly
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [FlowerTree.kernel_eq_sum ε Q f hzero F hm t s k k𝔣, FlowerTree.kernelPoly]
  congr 1
  exact Finset.sum_congr rfl fun κ hκ ↦ by rw [prod_initialMode_eq_signedLin hR f F hκ]

/-- On the event that the modes vanish outside `B_R`, `∑_T d/dt 𝒢_T = flowerDerivPoly` for all
times. -/
theorem sum_derivKernel_eq_flowerDerivPoly {R : ℝ} (hR : 0 ≤ R) (f : Fin 2 → WienerAlgebra d L)
    (hzero : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode f η ι k = 0)
    (N m n : ℕ) (hm : 1 ≤ m) (η : Fin 2) (ι : ℤˣ) (η𝔣 : Fin 2) (ι𝔣 : ℤˣ) (t s : ℝ)
    (k k𝔣 : Fin d → ℤ) :
    ∑ F ∈ flowerTreesLeavesSC N m n ι η ι𝔣 η𝔣, F.derivKernel ε Q f hm t s k k𝔣 =
      flowerDerivPoly ε L R Q N m n hm η ι η𝔣 ι𝔣 t s k k𝔣 (ballModeVec R f) := by
  unfold flowerDerivPoly
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [coupleAux_derivKernel_eq_sum ε Q f hzero F hm t s k k𝔣, FlowerTree.derivPoly]
  congr 1
  exact Finset.sum_congr rfl fun κ hκ ↦ by rw [prod_initialMode_eq_signedLin hR f F hκ]

end Repr

/-! ### Degree -/

section Degree

variable {d : ℕ}

theorem card_univ_ne_flowerLeaf {N m n : ℕ} {ι : ℤˣ} {η : Fin 2} {ι𝔣 : ℤˣ} {η𝔣 : Fin 2}
    {F : FlowerTree N m ι η} (hF : F ∈ flowerTreesLeavesSC N m n ι η ι𝔣 η𝔣) :
    (univ : Finset {l : ↥F.toTree.leafSet // l ≠ F.flowerLeaf}).card = n := by
  classical
  have h : F.toTree.leafSet.card = n + 1 := by
    simp only [flowerTreesLeavesSC, flowerTreesLeaves, mem_filter] at hF
    exact hF.1.2
  rw [card_univ, Fintype.card_subtype, filter_ne' univ F.flowerLeaf,
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_coe, h, Nat.add_sub_cancel]

theorem prod_signedLin_mem {N m n : ℕ} {ι : ℤˣ} {η : Fin 2} {ι𝔣 : ℤˣ} {η𝔣 : Fin 2} (L R : ℝ)
    {F : FlowerTree N m ι η} (hF : F ∈ flowerTreesLeavesSC N m n ι η ι𝔣 η𝔣)
    (κ : Decoration d F.toTree) :
    (fun x ↦ ∏ l : {l : ↥F.toTree.leafSet // l ≠ F.flowerLeaf},
      signedLin L R (F.toTree.colourAt l.1.1) (F.toTree.signAt l.1.1) (κ l.1) x) ∈
      polyFns (Fin (nModes L R d) → ℝ) n := by
  rw [← card_univ_ne_flowerLeaf hF]
  exact prod_mem_polyFns _ _ fun l _ ↦ signedLin_mem L R _ _ _

/-- `𝒴_{m,n}` is a polynomial of degree `≤ n` in the real mode coordinates (as in the proof of
Proposition 3.24). -/
theorem flowerKernelPoly_mem (ε L R : ℝ) (Q : Fin 2 → Multiplier d) (N m n : ℕ) (hm : 1 ≤ m)
    (η : Fin 2) (ι : ℤˣ) (η𝔣 : Fin 2) (ι𝔣 : ℤˣ) (t s : ℝ) (k k𝔣 : Fin d → ℤ) :
    (fun x ↦ flowerKernelPoly ε L R Q N m n hm η ι η𝔣 ι𝔣 t s k k𝔣 x) ∈
      polyFns (Fin (nModes L R d) → ℝ) n := by
  have e : (fun x ↦ flowerKernelPoly ε L R Q N m n hm η ι η𝔣 ι𝔣 t s k k𝔣 x) =
      ∑ F ∈ flowerTreesLeavesSC N m n ι η ι𝔣 η𝔣, ∑ κ ∈ F.decoFinsetF L R k k𝔣,
        (F.kernelConst ε L d * F.kernelDet L Q hm t s κ) •
          fun x ↦ ∏ l : {l : ↥F.toTree.leafSet // l ≠ F.flowerLeaf},
            signedLin L R (F.toTree.colourAt l.1.1) (F.toTree.signAt l.1.1) (κ l.1) x := by
    funext x
    simp only [flowerKernelPoly, FlowerTree.kernelPoly, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, mul_sum]
    exact sum_congr rfl fun F _ ↦ sum_congr rfl fun κ _ ↦ by ring
  rw [e]
  exact Submodule.sum_mem _ fun F hF ↦ Submodule.sum_mem _ fun κ _ ↦
    Submodule.smul_mem _ _ (prod_signedLin_mem L R hF κ)

/-- `∂_t𝒴_{m,n}` is a polynomial of degree `≤ n` in the real mode coordinates. -/
theorem flowerDerivPoly_mem (ε L R : ℝ) (Q : Fin 2 → Multiplier d) (N m n : ℕ) (hm : 1 ≤ m)
    (η : Fin 2) (ι : ℤˣ) (η𝔣 : Fin 2) (ι𝔣 : ℤˣ) (t s : ℝ) (k k𝔣 : Fin d → ℤ) :
    (fun x ↦ flowerDerivPoly ε L R Q N m n hm η ι η𝔣 ι𝔣 t s k k𝔣 x) ∈
      polyFns (Fin (nModes L R d) → ℝ) n := by
  have e : (fun x ↦ flowerDerivPoly ε L R Q N m n hm η ι η𝔣 ι𝔣 t s k k𝔣 x) =
      ∑ F ∈ flowerTreesLeavesSC N m n ι η ι𝔣 η𝔣, ∑ κ ∈ F.decoFinsetF L R k k𝔣,
        (coupleAux_derivConst ε L d F hm * coupleAux_derivDet ε L Q F hm t s κ) •
          fun x ↦ ∏ l : {l : ↥F.toTree.leafSet // l ≠ F.flowerLeaf},
            signedLin L R (F.toTree.colourAt l.1.1) (F.toTree.signAt l.1.1) (κ l.1) x := by
    funext x
    simp only [flowerDerivPoly, FlowerTree.derivPoly, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, mul_sum]
    exact sum_congr rfl fun F _ ↦ sum_congr rfl fun κ _ ↦ by ring
  rw [e]
  exact Submodule.sum_mem _ fun F hF ↦ Submodule.sum_mem _ fun κ _ ↦
    Submodule.smul_mem _ _ (prod_signedLin_mem L R hF κ)

end Degree

/-! ### Joint continuity of the coefficients in the times -/

section Cont

variable {d : ℕ}

theorem FlowerTree.continuous_kernelDet {N n : ℕ} {ι : ℤˣ} {η : Fin 2} (L : ℝ)
    (Q : Fin 2 → Multiplier d) (F : FlowerTree N n ι η) (hn : 1 ≤ n) (κ : Decoration d F.toTree) :
    Continuous fun p : ℝ × ℝ ↦ F.kernelDet L Q hn p.1 p.2 κ := by
  unfold FlowerTree.kernelDet
  refine Continuous.mul (Continuous.mul ((continuous_nodePhase _ _ _).comp continuous_snd)
    continuous_const) (LabelledTree.continuous_pinnedIntegral₂ _ _ ?_)
  exact continuous_finsetProd _ fun w _ ↦ (continuous_nodePhase _ _ _).comp (continuous_apply w)

theorem continuous_coupleAux_derivDet {N n : ℕ} {ι : ℤˣ} {η : Fin 2} (ε L : ℝ)
    (Q : Fin 2 → Multiplier d) (F : FlowerTree N n ι η) (hn : 1 ≤ n) (κ : Decoration d F.toTree) :
    Continuous fun p : ℝ × ℝ ↦ coupleAux_derivDet ε L Q F hn p.1 p.2 κ := by
  unfold coupleAux_derivDet
  refine Continuous.mul (Continuous.mul (Continuous.mul continuous_const
    ((continuous_nodePhase _ _ _).comp (continuous_const.mul continuous_snd)))
    ((continuous_nodePhase _ _ _).comp (continuous_const.mul continuous_fst)))
    (LabelledTree.continuous_rootPinnedIntegral₂ _ _ ?_)
  exact continuous_finsetProd _ fun w _ ↦ (continuous_nodePhase _ _ _).comp
    (continuous_const.mul (continuous_apply w))

/-- **Joint continuity of `flowerKernelPoly` in `((t, s), x)`.** -/
theorem continuous_flowerKernelPoly (ε L R : ℝ) (Q : Fin 2 → Multiplier d) (N m n : ℕ)
    (hm : 1 ≤ m) (η : Fin 2) (ι : ℤˣ) (η𝔣 : Fin 2) (ι𝔣 : ℤˣ) (k k𝔣 : Fin d → ℤ) :
    Continuous fun p : (ℝ × ℝ) × (Fin (nModes L R d) → ℝ) ↦
      flowerKernelPoly ε L R Q N m n hm η ι η𝔣 ι𝔣 p.1.1 p.1.2 k k𝔣 p.2 := by
  unfold flowerKernelPoly FlowerTree.kernelPoly
  refine continuous_finsetSum _ fun F _ ↦ continuous_const.mul ?_
  refine continuous_finsetSum _ fun κ _ ↦ ?_
  exact ((F.continuous_kernelDet L Q hm κ).comp continuous_fst).mul
    (continuous_finsetProd _ fun l _ ↦ (continuous_signedLin R _ _ _).comp continuous_snd)

/-- **Joint continuity of `flowerDerivPoly` in `((t, s), x)`.** -/
theorem continuous_flowerDerivPoly (ε L R : ℝ) (Q : Fin 2 → Multiplier d) (N m n : ℕ)
    (hm : 1 ≤ m) (η : Fin 2) (ι : ℤˣ) (η𝔣 : Fin 2) (ι𝔣 : ℤˣ) (k k𝔣 : Fin d → ℤ) :
    Continuous fun p : (ℝ × ℝ) × (Fin (nModes L R d) → ℝ) ↦
      flowerDerivPoly ε L R Q N m n hm η ι η𝔣 ι𝔣 p.1.1 p.1.2 k k𝔣 p.2 := by
  unfold flowerDerivPoly FlowerTree.derivPoly
  refine continuous_finsetSum _ fun F _ ↦ continuous_const.mul ?_
  refine continuous_finsetSum _ fun κ _ ↦ ?_
  exact ((continuous_coupleAux_derivDet ε L Q F hm κ).comp continuous_fst).mul
    (continuous_finsetProd _ fun l _ ↦ (continuous_signedLin R _ _ _).comp continuous_snd)

end Cont

/-! ### Almost sure representation and joint measurability -/

section Meas

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ}

/-- **Almost surely, simultaneously for all indices and times**, `𝒴 = flowerKernelPoly` and
`∑_T d/dt 𝒢_T = flowerDerivPoly` at the Gaussian mode vector `modeVec R fIni ω`. -/
theorem ae_flowerKernelSum_eq_poly (ε : ℝ) (Q : Fin 2 → Multiplier d) {R : ℝ} (hR : 0 ≤ R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M) :
    ∀ᵐ ω ∂P, ∀ (N m n : ℕ) (hm : 1 ≤ m) (η : Fin 2) (ι : ℤˣ) (η𝔣 : Fin 2) (ι𝔣 : ℤˣ)
      (t s : ℝ) (k k𝔣 : Fin d → ℤ),
      flowerKernelSum ε Q (fIni ω) N m n hm η ι η𝔣 ι𝔣 t s k k𝔣 =
          flowerKernelPoly ε L R Q N m n hm η ι η𝔣 ι𝔣 t s k k𝔣 (modeVec R fIni ω) ∧
        ∑ F ∈ flowerTreesLeavesSC N m n ι η ι𝔣 η𝔣, F.derivKernel ε Q (fIni ω) hm t s k k𝔣 =
          flowerDerivPoly ε L R Q N m n hm η ι η𝔣 ι𝔣 t s k k𝔣 (modeVec R fIni ω) := by
  -- the event `hzero` (also `IsGaussianInitialData.ae_initialMode_eq_zero` in `HsSpacePaths`)
  filter_upwards [hdata.ae_signedMode_eq_zero hL.out hR hM] with ω hω
  have hz : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode (fIni ω) η ι k = 0 := fun η ι k hk ↦ hω η ι k hk
  intro N m n hm η ι η𝔣 ι𝔣 t s k k𝔣
  exact ⟨flowerKernelSum_eq_flowerKernelPoly ε Q hR (fIni ω) hz N m n hm η ι η𝔣 ι𝔣 t s k k𝔣,
    sum_derivKernel_eq_flowerDerivPoly ε Q hR (fIni ω) hz N m n hm η ι η𝔣 ι𝔣 t s k k𝔣⟩

/-- A measurable function of `(time, mode vector)` composed with `(ω, y) ↦ (g y, modeVec ω)` is
a.e.-measurable for `P ⊗ ν`. -/
theorem aemeasurable_comp_modeVec {R : ℝ} (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M)
    {X : Type*} [MeasurableSpace X] (ν : Measure X) [SFinite ν] {g : X → ℝ × ℝ}
    (hg : Measurable g) {G : (ℝ × ℝ) × (Fin (nModes L R d) → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    AEMeasurable (fun p : Ω × X ↦ G (g p.2, modeVec R fIni p.1)) (P.prod ν) := by
  have hXm : AEMeasurable (modeVec R fIni) P := (hdata.hasGaussianLaw_modeFamily R).aemeasurable
  have hpair : AEMeasurable (fun p : Ω × X ↦ (g p.2, modeVec R fIni p.1)) (P.prod ν) :=
    (hg.comp measurable_snd).aemeasurable.prodMk
      (hXm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
  exact hG.comp_aemeasurable hpair

/-- **Joint measurability of `sup_{k,k_𝔣} |𝒴|`** along a measurable time parametrization
`g : X → ℝ × ℝ` (microscopic times `(t, s) = g y`), for `P ⊗ ν`. -/
theorem aemeasurable_iSup_flowerKernelSum (ε : ℝ) (Q : Fin 2 → Multiplier d) {R : ℝ}
    (hR : 0 ≤ R) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M)
    (N m n : ℕ) (hm : 1 ≤ m) (η : Fin 2) (ι : ℤˣ) (η𝔣 : Fin 2) (ι𝔣 : ℤˣ)
    {X : Type*} [MeasurableSpace X] (ν : Measure X) [SFinite ν] {g : X → ℝ × ℝ}
    (hg : Measurable g) :
    AEMeasurable (fun p : Ω × X ↦ ⨆ (k : Fin d → ℤ) (k𝔣 : Fin d → ℤ),
      ‖flowerKernelSum ε Q (fIni p.1) N m n hm η ι η𝔣 ι𝔣 (g p.2).1 (g p.2).2 k k𝔣‖ₑ)
      (P.prod ν) := by
  have hG : Measurable fun q : (ℝ × ℝ) × (Fin (nModes L R d) → ℝ) ↦
      ⨆ (k : Fin d → ℤ) (k𝔣 : Fin d → ℤ),
        ‖flowerKernelPoly ε L R Q N m n hm η ι η𝔣 ι𝔣 q.1.1 q.1.2 k k𝔣 q.2‖ₑ :=
    Measurable.iSup fun k ↦ Measurable.iSup fun k𝔣 ↦
      (continuous_flowerKernelPoly ε L R Q N m n hm η ι η𝔣 ι𝔣 k k𝔣).measurable.enorm
  refine (aemeasurable_comp_modeVec fIni hdata ν hg hG).congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst (μ := P) (ν := ν) |>.ae
    (ae_flowerKernelSum_eq_poly ε Q hR hM fIni hdata)] with p hp
  simp only [(hp N m n hm η ι η𝔣 ι𝔣 _ _ _ _).1]

/-- **Joint measurability of `sup_{k,k_𝔣} |∂_t𝒴|`** along a measurable time parametrization
`g : X → ℝ × ℝ` (macroscopic times `(t, s) = g y`), for `P ⊗ ν`. -/
theorem aemeasurable_iSup_sum_derivKernel (ε : ℝ) (Q : Fin 2 → Multiplier d) {R : ℝ}
    (hR : 0 ≤ R) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M)
    (N m n : ℕ) (hm : 1 ≤ m) (η : Fin 2) (ι : ℤˣ) (η𝔣 : Fin 2) (ι𝔣 : ℤˣ)
    {X : Type*} [MeasurableSpace X] (ν : Measure X) [SFinite ν] {g : X → ℝ × ℝ}
    (hg : Measurable g) :
    AEMeasurable (fun p : Ω × X ↦ ⨆ (k : Fin d → ℤ) (k𝔣 : Fin d → ℤ),
      ‖∑ F ∈ flowerTreesLeavesSC N m n ι η ι𝔣 η𝔣,
        F.derivKernel ε Q (fIni p.1) hm (g p.2).1 (g p.2).2 k k𝔣‖ₑ) (P.prod ν) := by
  have hG : Measurable fun q : (ℝ × ℝ) × (Fin (nModes L R d) → ℝ) ↦
      ⨆ (k : Fin d → ℤ) (k𝔣 : Fin d → ℤ),
        ‖flowerDerivPoly ε L R Q N m n hm η ι η𝔣 ι𝔣 q.1.1 q.1.2 k k𝔣 q.2‖ₑ :=
    Measurable.iSup fun k ↦ Measurable.iSup fun k𝔣 ↦
      (continuous_flowerDerivPoly ε L R Q N m n hm η ι η𝔣 ι𝔣 k k𝔣).measurable.enorm
  refine (aemeasurable_comp_modeVec fIni hdata ν hg hG).congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst (μ := P) (ν := ν) |>.ae
    (ae_flowerKernelSum_eq_poly ε Q hR hM fIni hdata)] with p hp
  simp only [(hp N m n hm η ι η𝔣 ι𝔣 _ _ _ _).2]

/-- `(x, τ) ↦ ∫_τ^δ h(x, τ, s) ds` is measurable for measurable `h`. -/
theorem measurable_setLIntegral_Icc_left {X : Type*} [MeasurableSpace X] (δ : ℝ)
    {h : X × ℝ → ℝ → ℝ≥0∞} (hh : Measurable fun q : (X × ℝ) × ℝ ↦ h q.1 q.2) :
    Measurable fun q : X × ℝ ↦ ∫⁻ s in Icc q.2 δ, h q s := by
  have hS : MeasurableSet {q : (X × ℝ) × ℝ | q.1.2 ≤ q.2 ∧ q.2 ≤ δ} :=
    (measurableSet_le (measurable_snd.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have e : (fun q : X × ℝ ↦ ∫⁻ s in Icc q.2 δ, h q s) =
      fun q ↦ ∫⁻ s, {q : (X × ℝ) × ℝ | q.1.2 ≤ q.2 ∧ q.2 ≤ δ}.indicator
        (fun q ↦ h q.1 q.2) (q, s) := by
    funext q
    rw [← lintegral_indicator measurableSet_Icc]
    rfl
  rw [e]
  exact (hh.indicator hS).lintegral_prod_right'

/-- **The majorant of the triangular FTC is a.e.-measurable** (needed by `momAux_markov`):
`ω ↦ ∫_0^δ sup_{k,z}|Y(τ,τ,k,z)| dτ + ∫_0^δ ∫_τ^δ sup_{k,z}|∂_sY(s,τ,k,z)| ds dτ`. -/
theorem aemeasurable_flowerTriangularMajorant (ε : ℝ) (Q : Fin 2 → Multiplier d) {R : ℝ}
    (hR : 0 ≤ R) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M)
    (N m n : ℕ) (hm : 1 ≤ m) (η : Fin 2) (ι : ℤˣ) (η𝔣 : Fin 2) (ι𝔣 : ℤˣ) (δ : ℝ) :
    AEMeasurable (fun ω ↦ (∫⁻ τ in Icc (0 : ℝ) δ, ⨆ (k : Fin d → ℤ) (z : Fin d → ℤ),
          ‖flowerKernelSum ε Q (fIni ω) N m n hm η ι η𝔣 ι𝔣 (ε⁻¹ * τ) (ε⁻¹ * τ) k z‖ₑ) +
        ∫⁻ τ in Icc (0 : ℝ) δ, ∫⁻ s in Icc τ δ, ⨆ (k : Fin d → ℤ) (z : Fin d → ℤ),
          ‖∑ F ∈ flowerTreesLeavesSC N m n ι η ι𝔣 η𝔣, F.derivKernel ε Q (fIni ω) hm s τ k z‖ₑ)
      P := by
  set E := Fin (nModes L R d) → ℝ
  have h1 : Measurable fun q : E × ℝ ↦ ⨆ (k : Fin d → ℤ) (z : Fin d → ℤ),
      ‖flowerKernelPoly ε L R Q N m n hm η ι η𝔣 ι𝔣 (ε⁻¹ * q.2) (ε⁻¹ * q.2) k z q.1‖ₑ := by
    refine Measurable.iSup fun k ↦ Measurable.iSup fun z ↦ Measurable.enorm ?_
    have hc : Continuous fun q : E × ℝ ↦ ((ε⁻¹ * q.2, ε⁻¹ * q.2), q.1) := by fun_prop
    exact ((continuous_flowerKernelPoly ε L R Q N m n hm η ι η𝔣 ι𝔣 k z).comp hc).measurable
  have h2 : Measurable fun q : (E × ℝ) × ℝ ↦ ⨆ (k : Fin d → ℤ) (z : Fin d → ℤ),
      ‖flowerDerivPoly ε L R Q N m n hm η ι η𝔣 ι𝔣 q.2 q.1.2 k z q.1.1‖ₑ := by
    refine Measurable.iSup fun k ↦ Measurable.iSup fun z ↦ Measurable.enorm ?_
    have hc : Continuous fun q : (E × ℝ) × ℝ ↦ ((q.2, q.1.2), q.1.1) := by fun_prop
    exact ((continuous_flowerDerivPoly ε L R Q N m n hm η ι η𝔣 ι𝔣 k z).comp hc).measurable
  have hΦ : Measurable fun x : E ↦ (∫⁻ τ in Icc (0 : ℝ) δ, ⨆ (k : Fin d → ℤ) (z : Fin d → ℤ),
        ‖flowerKernelPoly ε L R Q N m n hm η ι η𝔣 ι𝔣 (ε⁻¹ * τ) (ε⁻¹ * τ) k z x‖ₑ) +
      ∫⁻ τ in Icc (0 : ℝ) δ, ∫⁻ s in Icc τ δ, ⨆ (k : Fin d → ℤ) (z : Fin d → ℤ),
        ‖flowerDerivPoly ε L R Q N m n hm η ι η𝔣 ι𝔣 s τ k z x‖ₑ :=
    h1.lintegral_prod_right'.add (measurable_setLIntegral_Icc_left δ
      (h := fun q s ↦ ⨆ (k : Fin d → ℤ) (z : Fin d → ℤ),
        ‖flowerDerivPoly ε L R Q N m n hm η ι η𝔣 ι𝔣 s q.2 k z q.1‖ₑ) h2).lintegral_prod_right'
  have hXm : AEMeasurable (modeVec R fIni) P := (hdata.hasGaussianLaw_modeFamily R).aemeasurable
  refine (hΦ.comp_aemeasurable hXm).congr ?_
  filter_upwards [ae_flowerKernelSum_eq_poly ε Q hR hM fIni hdata] with ω hp
  simp only [Function.comp_apply, (hp N m n hm η ι η𝔣 ι𝔣 _ _ _ _).1,
    (hp N m n hm η ι η𝔣 ι𝔣 _ _ _ _).2]

end Meas

end WaveTurbulence
