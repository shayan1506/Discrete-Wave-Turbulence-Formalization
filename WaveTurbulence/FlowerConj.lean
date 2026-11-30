/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.FlowerFourier
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Conjugation identity of the flower kernels

Reflecting all momenta and reversing all vertex signs conjugates the Gaussian coefficients, the
vertex coefficients and the phases, and preserves the time domain. Hence the flower kernel sums
`𝒴` of eq. (3.56) satisfy
`\overline{𝒴^{η,ι,η_𝔣,ι_𝔣}_{m,n}(t,τ,k,z)} = 𝒴^{η,-ι,η_𝔣,-ι_𝔣}_{m,n}(t,τ,-k,-z)`.
In the proof of Proposition 3.24 (flower-kernel estimate), this identity turns the second moment
`E|𝒴|²` into the correlation computed in Proposition 3.23.

* `LabelledTree.*_mulSign`: signs, colours, node and leaf positions under `mulSign`;
* `FlowerTree.flip`: the flower tree with all signs reversed (`conjAux_toTree_flip`,
  `conjAux_flowerPos_flip`);
* `conjAux_kerF_mulSign`: the kernel formula of `T.mulSign (-1)` at `(-k, -z)` is the conjugate of
  that of `T` at `(k, z)`;
* `conj_flowerKernelSum`: the identity for `𝒴`.

Helpers carry the prefix `conjAux_`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Finset

set_option autoImplicit false

namespace WaveTurbulence

open LabelledTree Torus

/-! ## `mulSign` on positions -/

namespace LabelledTree

theorem conjAux_child_mulSign (ι' : ℤˣ) (T : LabelledTree) (i : Fin 5) :
    (T.mulSign ι').child i = (T.child i).mulSign ι' := by
  cases T with
  | leaf ι η => rfl
  | node ι η T₀ T₁ T₂ T₃ T₄ => fin_cases i <;> rfl

theorem conjAux_subtreeAt_mulSign (ι' : ℤˣ) (T : LabelledTree) (p : List (Fin 5)) :
    (T.mulSign ι').subtreeAt p = (T.subtreeAt p).mulSign ι' := by
  induction p generalizing T with
  | nil => rfl
  | cons i p ih => rw [subtreeAt_cons, subtreeAt_cons, conjAux_child_mulSign, ih]

theorem conjAux_sign_mulSign (ι' : ℤˣ) (T : LabelledTree) : (T.mulSign ι').sign = ι' * T.sign := by
  cases T <;> rfl

theorem conjAux_colour_mulSign (ι' : ℤˣ) (T : LabelledTree) : (T.mulSign ι').colour = T.colour := by
  cases T <;> rfl

theorem conjAux_signAt_mulSign (ι' : ℤˣ) (T : LabelledTree) (p : List (Fin 5)) :
    (T.mulSign ι').signAt p = ι' * T.signAt p := by
  rw [signAt, signAt, conjAux_subtreeAt_mulSign, conjAux_sign_mulSign]

theorem conjAux_colourAt_mulSign (ι' : ℤˣ) (T : LabelledTree) (p : List (Fin 5)) :
    (T.mulSign ι').colourAt p = T.colourAt p := by
  rw [colourAt, colourAt, conjAux_subtreeAt_mulSign, conjAux_colour_mulSign]

theorem conjAux_nodeSet_mulSign (ι' : ℤˣ) (T : LabelledTree) :
    (T.mulSign ι').nodeSet = T.nodeSet := by
  induction T with
  | leaf ι η => rfl
  | node ι η T₀ T₁ T₂ T₃ T₄ h₀ h₁ h₂ h₃ h₄ =>
    rw [show (node ι η T₀ T₁ T₂ T₃ T₄).mulSign ι' = node (ι' * ι) η (T₀.mulSign ι')
      (T₁.mulSign ι') (T₂.mulSign ι') (T₃.mulSign ι') (T₄.mulSign ι') from rfl, nodeSet_node,
      nodeSet_node]
    congr 3
    funext i
    fin_cases i
    exacts [h₀, h₁, h₂, h₃, h₄]

theorem conjAux_leafSet_mulSign (ι' : ℤˣ) (T : LabelledTree) :
    (T.mulSign ι').leafSet = T.leafSet := by
  induction T with
  | leaf ι η => rfl
  | node ι η T₀ T₁ T₂ T₃ T₄ h₀ h₁ h₂ h₃ h₄ =>
    rw [show (node ι η T₀ T₁ T₂ T₃ T₄).mulSign ι' = node (ι' * ι) η (T₀.mulSign ι')
      (T₁.mulSign ι') (T₂.mulSign ι') (T₃.mulSign ι') (T₄.mulSign ι') from rfl, leafSet_node,
      leafSet_node]
    congr 2
    funext i
    fin_cases i
    exacts [h₀, h₁, h₂, h₃, h₄]

theorem conjAux_mulSign_nodeOf (ι' ι : ℤˣ) (η : Fin 2) (c : Fin 5 → LabelledTree) :
    (nodeOf ι η c).mulSign ι' = nodeOf (ι' * ι) η fun j ↦ (c j).mulSign ι' := rfl

end LabelledTree

/-! ## Flower trees with reversed signs -/

namespace FlowerTree

variable {N : ℕ}

theorem conjAux_childSign_neg (ι : ℤˣ) (j : Fin 5) : childSign (-ι) j = -childSign ι j := by
  fin_cases j <;> simp [childSign]

theorem conjAux_mem_treesLE_mulSign {ι ι' : ℤˣ} {η : Fin 2} {T : LabelledTree}
    (hT : T ∈ treesLE N ι η) (h : ι' = -ι) : T.mulSign (-1) ∈ treesLE N ι' η := by
  obtain ⟨m, hm, hT⟩ := hT
  refine ⟨m, hm, ?_⟩
  have := mulSign_mem_trees (-1) hT
  rwa [neg_one_mul, ← h] at this

/-- **The flower tree with all signs reversed** (target sign `ι' = -ι`). -/
def flip : {n : ℕ} → {ι : ℤˣ} → {η : Fin 2} → FlowerTree N n ι η → (ι' : ℤˣ) → ι' = -ι →
    FlowerTree N n ι' η
  | _, _, η, flower _ _, ι', _ => flower ι' η
  | _, ι, η, node i F T, ι', h =>
    node i (F.flip (childSign ι' i) (by rw [h, conjAux_childSign_neg]))
      fun j ↦ ⟨(T j).1.mulSign (-1), conjAux_mem_treesLE_mulSign (T j).2
        (by rw [h, conjAux_childSign_neg])⟩

theorem conjAux_toTree_flip : {n : ℕ} → {ι : ℤˣ} → {η : Fin 2} → (F : FlowerTree N n ι η) →
    (ι' : ℤˣ) → (h : ι' = -ι) → (F.flip ι' h).toTree = F.toTree.mulSign (-1)
  | _, _, _, flower ι η, ι', h => by
    simp only [flip, toTree, mulSign, h, neg_one_mul]
  | _, ι, η, node i F T, ι', h => by
    simp only [flip, toTree]
    rw [conjAux_mulSign_nodeOf]
    congr 1
    · rw [h, neg_one_mul]
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [↓reduceDIte]
      exact conjAux_toTree_flip F _ _
    · simp only [hj, ↓reduceDIte]

theorem conjAux_flowerPos_flip : {n : ℕ} → {ι : ℤˣ} → {η : Fin 2} → (F : FlowerTree N n ι η) →
    (ι' : ℤˣ) → (h : ι' = -ι) → (F.flip ι' h).flowerPos = F.flowerPos
  | _, _, _, flower ι η, ι', h => rfl
  | _, ι, η, node i F T, ι', h => by
    simp only [flip, flowerPos, conjAux_flowerPos_flip F]

theorem conjAux_flip_flip : {n : ℕ} → {ι : ℤˣ} → {η : Fin 2} → (F : FlowerTree N n ι η) →
    (ι' : ℤˣ) → (h : ι' = -ι) → (h' : ι = -ι') → (F.flip ι' h).flip ι h' = F
  | _, _, _, flower ι η, ι', h, h' => rfl
  | _, ι, η, node i F T, ι', h, h' => by
    simp only [flip]
    congr 1
    · exact conjAux_flip_flip F _ _ _
    · funext j
      apply Subtype.ext
      simp only [mulSign_mulSign, neg_mul, one_mul, neg_neg, mulSign_one]

theorem conjAux_flowerSign_flip {n : ℕ} {ι : ℤˣ} {η : Fin 2} (F : FlowerTree N n ι η) (ι' : ℤˣ)
    (h : ι' = -ι) : (F.flip ι' h).flowerSign = -F.flowerSign := by
  rw [flowerSign, flowerSign, conjAux_toTree_flip, conjAux_flowerPos_flip,
    conjAux_signAt_mulSign, neg_one_mul]

theorem conjAux_flowerColour_flip {n : ℕ} {ι : ℤˣ} {η : Fin 2} (F : FlowerTree N n ι η)
    (ι' : ℤˣ) (h : ι' = -ι) : (F.flip ι' h).flowerColour = F.flowerColour := by
  rw [flowerColour, flowerColour, conjAux_toTree_flip, conjAux_flowerPos_flip,
    conjAux_colourAt_mulSign]

theorem conjAux_card_leafSet_flip {n : ℕ} {ι : ℤˣ} {η : Fin 2} (F : FlowerTree N n ι η)
    (ι' : ℤˣ) (h : ι' = -ι) : (F.flip ι' h).toTree.leafSet.card = F.toTree.leafSet.card := by
  rw [conjAux_toTree_flip, conjAux_leafSet_mulSign]

end FlowerTree

/-! ## The kernel formula of a tree with marked leaf and pinned node -/

section Kernel

variable {d : ℕ} {L : ℝ} [Fact (0 < L)]
variable (ε : ℝ) (Q : Fin 2 → Multiplier d) (fIni : Fin 2 → WienerAlgebra d L)

/-- The formula of `FlowerTree.kernel` for a tree `T`, a pinned node `P` and a marked leaf `f`. -/
def conjAux_kerF (T : LabelledTree) (P : ↥T.nodeSet) (f : ↥T.leafSet) (t s : ℝ)
    (k z : Fin d → ℤ) : ℂ :=
  (-(Complex.I * ε)) ^ T.numNodes / (L : ℂ) ^ (d * (2 * T.numNodes - 1)) *
    (∏ w ∈ T.nodeSet, ((T.signAt w : ℤ) : ℂ)) *
    ∑' κ : {κ : WaveTurbulence.Decorations d T k // κ.1 f = z},
      nodePhase L T κ.1.1 P.1 s *
        (∏ w ∈ T.nodeSet, nodeWeight L Q T w κ.1.1) *
        (∫ τ in T.pinnedTimeDomain P t s,
          ∏ w : {w : ↥T.nodeSet // w ≠ P}, nodePhase L T κ.1.1 w.1.1 (τ w)) *
        ∏ l : {l : ↥T.leafSet // l ≠ f},
          initialMode fIni (T.colourAt l.1.1) (T.signAt l.1.1) (κ.1.1 l.1)

theorem conjAux_kernel_eq_kerF {N n : ℕ} {ι : ℤˣ} {η : Fin 2} (F : FlowerTree N n ι η)
    (hn : 1 ≤ n) (t s : ℝ) (k z : Fin d → ℤ) :
    F.kernel ε Q fIni hn t s k z =
      conjAux_kerF ε Q fIni F.toTree (F.flowerParent hn) F.flowerLeaf t s k z := rfl

theorem conjAux_kerF_congr {T₁ T₂ : LabelledTree} (hT : T₁ = T₂) (P₁ : ↥T₁.nodeSet)
    (P₂ : ↥T₂.nodeSet) (hP : P₁.1 = P₂.1) (f₁ : ↥T₁.leafSet) (f₂ : ↥T₂.leafSet)
    (hf : f₁.1 = f₂.1) (t s : ℝ) (k z : Fin d → ℤ) :
    conjAux_kerF ε Q fIni T₁ P₁ f₁ t s k z = conjAux_kerF ε Q fIni T₂ P₂ f₂ t s k z := by
  subst hT
  rw [Subtype.ext hP, Subtype.ext hf]

/-! ### Pointwise identities under `T ↦ T.mulSign (-1)`, `κ ↦ -κ` -/

theorem conjAux_signedMultiplier_neg (Q : Multiplier d) (ι : ℤˣ) (p : Fin 5 → Fin d → ℝ) :
    signedMultiplier Q (-ι) (-p) = conj (signedMultiplier Q ι p) := by
  rcases Int.units_eq_one_or ι with rfl | rfl
  · simp [signedMultiplier]
  · simp [signedMultiplier]

theorem conjAux_initialMode_neg (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ) :
    initialMode fIni η (-ι) (-k) = conj (initialMode fIni η ι k) := by
  rcases Int.units_eq_one_or ι with rfl | rfl
  · simp [initialMode]
  · simp [initialMode]

theorem conjAux_val_neg_one_mul (σ : ℤˣ) : (((-1 * σ : ℤˣ) : ℤ) : ℝ) = -((σ : ℤ) : ℝ) := by
  simp

theorem conjAux_val_neg_one_mul_C (σ : ℤˣ) : (((-1 * σ : ℤˣ) : ℤ) : ℂ) = -((σ : ℤ) : ℂ) := by
  simp

variable (T : LabelledTree)

/-- The leaves of `T.mulSign (-1)` are those of `T`. -/
def conjAux_leafEquiv : ↥(T.mulSign (-1)).leafSet ≃ ↥T.leafSet :=
  Equiv.subtypeEquivRight fun l ↦ by rw [conjAux_leafSet_mulSign]

/-- The nodes of `T.mulSign (-1)` are those of `T`. -/
def conjAux_nodeEquiv : ↥(T.mulSign (-1)).nodeSet ≃ ↥T.nodeSet :=
  Equiv.subtypeEquivRight fun l ↦ by rw [conjAux_nodeSet_mulSign]

@[simp] theorem conjAux_leafEquiv_val (l : ↥(T.mulSign (-1)).leafSet) :
    (conjAux_leafEquiv T l).1 = l.1 := rfl

@[simp] theorem conjAux_nodeEquiv_val (w : ↥(T.mulSign (-1)).nodeSet) :
    (conjAux_nodeEquiv T w).1 = w.1 := rfl

/-- The reflected decoration `-κ` of `T.mulSign (-1)`. -/
def conjAux_negDeco (κ : Decoration d T) : Decoration d (T.mulSign (-1)) :=
  fun l ↦ -κ (conjAux_leafEquiv T l)

theorem conjAux_waveNumber_negDeco (κ : Decoration d T) (v : List (Fin 5)) :
    waveNumber (T.mulSign (-1)) v (conjAux_negDeco T κ) = -waveNumber T v κ := by
  unfold waveNumber
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv (conjAux_leafEquiv T) _ _ fun l ↦ ?_
  by_cases h : v <+: l.1 <;> simp [conjAux_negDeco, h]

set_option linter.unusedSectionVars false in
theorem conjAux_nodeResonance_negDeco (κ : Decoration d T) (v : List (Fin 5)) :
    nodeResonance L (T.mulSign (-1)) v (conjAux_negDeco T κ) = nodeResonance L T v κ := by
  unfold nodeResonance
  simp only [conjAux_waveNumber_negDeco, freq_neg, sqNorm_neg, conjAux_signAt_mulSign,
    conjAux_val_neg_one_mul]
  have : ∀ x y : ℝ, -x * y = -(x * y) := fun x y ↦ neg_mul x y
  simp only [this, Finset.sum_neg_distrib]
  ring

theorem conjAux_nodePhase_negDeco (κ : Decoration d T) (v : List (Fin 5)) (s : ℝ) :
    nodePhase L (T.mulSign (-1)) (conjAux_negDeco T κ) v s = conj (nodePhase L T κ v s) := by
  unfold nodePhase
  rw [← Complex.exp_conj, conjAux_nodeResonance_negDeco, conjAux_signAt_mulSign,
    conjAux_val_neg_one_mul_C]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast]
  ring

set_option linter.unusedSectionVars false in
theorem conjAux_nodeWeight_negDeco (κ : Decoration d T) (v : List (Fin 5)) :
    nodeWeight L Q (T.mulSign (-1)) v (conjAux_negDeco T κ) = conj (nodeWeight L Q T v κ) := by
  unfold nodeWeight
  rw [conjAux_colourAt_mulSign, conjAux_signAt_mulSign, neg_one_mul, ← conjAux_signedMultiplier_neg]
  congr 1
  funext i
  rw [conjAux_waveNumber_negDeco, freq_neg, Pi.neg_apply]

theorem conjAux_prod_initialMode_negDeco (κ : Decoration d T) (f : ↥T.leafSet)
    (f' : ↥(T.mulSign (-1)).leafSet) (hf : f'.1 = f.1) :
    ∏ l : {l : ↥(T.mulSign (-1)).leafSet // l ≠ f'},
        initialMode fIni ((T.mulSign (-1)).colourAt l.1.1) ((T.mulSign (-1)).signAt l.1.1)
          (conjAux_negDeco T κ l.1) =
      conj (∏ l : {l : ↥T.leafSet // l ≠ f},
        initialMode fIni (T.colourAt l.1.1) (T.signAt l.1.1) (κ l.1)) := by
  set eL : {l : ↥(T.mulSign (-1)).leafSet // l ≠ f'} ≃ {l : ↥T.leafSet // l ≠ f} :=
    (conjAux_leafEquiv T).subtypeEquiv fun l ↦ by
      rw [Ne, Ne, Subtype.ext_iff, Subtype.ext_iff, conjAux_leafEquiv_val, hf]
  rw [map_prod, ← eL.prod_comp]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [← conjAux_initialMode_neg, conjAux_colourAt_mulSign, conjAux_signAt_mulSign, neg_one_mul]
  rfl

theorem conjAux_integral_negDeco (κ : Decoration d T) (P : ↥T.nodeSet)
    (P' : ↥(T.mulSign (-1)).nodeSet) (hP : P'.1 = P.1) (t s : ℝ) :
    ∫ τ in (T.mulSign (-1)).pinnedTimeDomain P' t s,
        ∏ w : {w : ↥(T.mulSign (-1)).nodeSet // w ≠ P'},
          nodePhase L (T.mulSign (-1)) (conjAux_negDeco T κ) w.1.1 (τ w) =
      conj (∫ τ in T.pinnedTimeDomain P t s,
        ∏ w : {w : ↥T.nodeSet // w ≠ P}, nodePhase L T κ w.1.1 (τ w)) := by
  set eN : {w : ↥(T.mulSign (-1)).nodeSet // w ≠ P'} ≃ {w : ↥T.nodeSet // w ≠ P} :=
    (conjAux_nodeEquiv T).subtypeEquiv fun w ↦ by
      rw [Ne, Ne, Subtype.ext_iff, Subtype.ext_iff, conjAux_nodeEquiv_val, hP]
  set Φ := MeasurableEquiv.piCongrLeft (fun _ : {w : ↥T.nodeSet // w ≠ P} ↦ ℝ) eN
  have hΦ := volume_measurePreserving_piCongrLeft (fun _ : {w : ↥T.nodeSet // w ≠ P} ↦ ℝ) eN
  have happ : ∀ (x : {w : ↥(T.mulSign (-1)).nodeSet // w ≠ P'} → ℝ) i, Φ x (eN i) = x i :=
    fun x i ↦ MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ ℝ) eN x i
  have hset : Φ ⁻¹' T.pinnedTimeDomain P t s = (T.mulSign (-1)).pinnedTimeDomain P' t s := by
    ext x
    simp only [Set.mem_preimage, pinnedTimeDomain, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨fun v ↦ ?_, fun v w hvw ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
      · simpa only [happ] using h1 (eN v)
      · simpa only [happ] using h2 (eN v) (eN w) hvw
      · simpa only [happ] using h3 (eN v) (by rw [← hP]; exact hv)
      · simpa only [happ] using h4 (eN v) (by rw [← hP]; exact hv)
    · rintro ⟨h1, h2, h3, h4⟩
      have hx : ∀ v, Φ x v = x (eN.symm v) := fun v ↦ by
        rw [← happ x (eN.symm v), Equiv.apply_symm_apply]
      have hv1 : ∀ v : {w : ↥T.nodeSet // w ≠ P}, (eN.symm v).1.1 = v.1.1 := fun v ↦ by
        conv_rhs => rw [← eN.apply_symm_apply v]
        rfl
      refine ⟨fun v ↦ ?_, fun v w hvw ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
      · rw [hx]; exact h1 _
      · rw [hx, hx]; exact h2 _ _ (by rw [hv1, hv1]; exact hvw)
      · rw [hx]; exact h3 _ (by rw [hv1, hP]; exact hv)
      · rw [hx]; exact h4 _ (by rw [hv1, hP]; exact hv)
  rw [← integral_conj, ← hΦ.setIntegral_preimage_emb Φ.measurableEmbedding, hset]
  congr 1
  funext x
  rw [map_prod, ← eN.prod_comp]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [happ, ← conjAux_nodePhase_negDeco]
  rfl

theorem conjAux_prod_neg {α : Type*} (S : Finset α) (g : α → ℂ) :
    ∏ w ∈ S, -g w = (-1) ^ S.card * ∏ w ∈ S, g w := by
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun w _ ↦ by ring

/-- The decorations of `𝒟_{k,z}(T)` and `𝒟_{-k,-z}(T.mulSign (-1))` correspond by `κ ↦ -κ`. -/
def conjAux_decoEquiv (f : ↥T.leafSet) (f' : ↥(T.mulSign (-1)).leafSet) (hf : f'.1 = f.1)
    (k z : Fin d → ℤ) :
    {κ : WaveTurbulence.Decorations d T k // κ.1 f = z} ≃
      {κ : WaveTurbulence.Decorations d (T.mulSign (-1)) (-k) // κ.1 f' = -z} where
  toFun κ := ⟨⟨conjAux_negDeco T κ.1.1, by rw [conjAux_waveNumber_negDeco, κ.1.2]⟩, by
    change -κ.1.1 (conjAux_leafEquiv T f') = -z
    rw [show conjAux_leafEquiv T f' = f from Subtype.ext hf, κ.2]⟩
  invFun κ' := ⟨⟨fun l ↦ -κ'.1.1 ((conjAux_leafEquiv T).symm l), by
      have hneg : conjAux_negDeco T (fun l ↦ -κ'.1.1 ((conjAux_leafEquiv T).symm l)) = κ'.1.1 :=
        funext fun l ↦ by simp [conjAux_negDeco]
      have := conjAux_waveNumber_negDeco T (fun l ↦ -κ'.1.1 ((conjAux_leafEquiv T).symm l)) []
      rw [hneg, κ'.1.2] at this
      exact neg_injective this.symm⟩, by
    change -κ'.1.1 ((conjAux_leafEquiv T).symm f) = z
    rw [show (conjAux_leafEquiv T).symm f = f' from
      (Equiv.symm_apply_eq _).2 (Subtype.ext hf.symm), κ'.2, neg_neg]⟩
  left_inv κ := by
    apply Subtype.ext; apply Subtype.ext; funext l
    simp [conjAux_negDeco]
  right_inv κ' := by
    apply Subtype.ext; apply Subtype.ext; funext l
    simp [conjAux_negDeco]

/-- **The conjugation identity for the kernel formula**: reversing all signs and reflecting
`(k, z) ↦ (-k, -z)` conjugates the kernel. -/
theorem conjAux_kerF_mulSign (P : ↥T.nodeSet) (P' : ↥(T.mulSign (-1)).nodeSet) (hP : P'.1 = P.1)
    (f : ↥T.leafSet) (f' : ↥(T.mulSign (-1)).leafSet) (hf : f'.1 = f.1) (t s : ℝ)
    (k z : Fin d → ℤ) :
    conjAux_kerF ε Q fIni (T.mulSign (-1)) P' f' t s (-k) (-z) =
      conj (conjAux_kerF ε Q fIni T P f t s k z) := by
  unfold conjAux_kerF
  have hc : (-(Complex.I * ε)) ^ (T.mulSign (-1)).numNodes /
        (L : ℂ) ^ (d * (2 * (T.mulSign (-1)).numNodes - 1)) *
        ∏ w ∈ (T.mulSign (-1)).nodeSet, (((T.mulSign (-1)).signAt w : ℤ) : ℂ) =
      conj ((-(Complex.I * ε)) ^ T.numNodes / (L : ℂ) ^ (d * (2 * T.numNodes - 1)) *
        ∏ w ∈ T.nodeSet, ((T.signAt w : ℤ) : ℂ)) := by
    rw [numNodes_mulSign, conjAux_nodeSet_mulSign]
    simp only [conjAux_signAt_mulSign, conjAux_val_neg_one_mul_C, conjAux_prod_neg, card_nodeSet,
      map_mul, map_div₀, map_pow, map_neg, Complex.conj_I, Complex.conj_ofReal, map_prod,
      map_intCast]
    have hev : ((-1 : ℂ)) ^ (T.numNodes * 2) = 1 := Even.neg_one_pow ⟨T.numNodes, by ring⟩
    ring_nf
    rw [hev, mul_one]
  have hsum : ∑' κ : {κ : WaveTurbulence.Decorations d (T.mulSign (-1)) (-k) // κ.1 f' = -z},
        nodePhase L (T.mulSign (-1)) κ.1.1 P'.1 s *
          (∏ w ∈ (T.mulSign (-1)).nodeSet, nodeWeight L Q (T.mulSign (-1)) w κ.1.1) *
          (∫ τ in (T.mulSign (-1)).pinnedTimeDomain P' t s,
            ∏ w : {w : ↥(T.mulSign (-1)).nodeSet // w ≠ P'},
              nodePhase L (T.mulSign (-1)) κ.1.1 w.1.1 (τ w)) *
          ∏ l : {l : ↥(T.mulSign (-1)).leafSet // l ≠ f'},
            initialMode fIni ((T.mulSign (-1)).colourAt l.1.1) ((T.mulSign (-1)).signAt l.1.1)
              (κ.1.1 l.1) =
      conj (∑' κ : {κ : WaveTurbulence.Decorations d T k // κ.1 f = z},
        nodePhase L T κ.1.1 P.1 s * (∏ w ∈ T.nodeSet, nodeWeight L Q T w κ.1.1) *
          (∫ τ in T.pinnedTimeDomain P t s,
            ∏ w : {w : ↥T.nodeSet // w ≠ P}, nodePhase L T κ.1.1 w.1.1 (τ w)) *
          ∏ l : {l : ↥T.leafSet // l ≠ f},
            initialMode fIni (T.colourAt l.1.1) (T.signAt l.1.1) (κ.1.1 l.1)) := by
    rw [Complex.conj_tsum, ← (conjAux_decoEquiv T f f' hf k z).tsum_eq]
    refine tsum_congr fun κ ↦ ?_
    have h1 : nodePhase L (T.mulSign (-1)) (conjAux_negDeco T κ.1.1) P'.1 s =
        conj (nodePhase L T κ.1.1 P.1 s) := by
      rw [hP]; exact conjAux_nodePhase_negDeco T κ.1.1 P.1 s
    have h2 : ∏ w ∈ (T.mulSign (-1)).nodeSet,
        nodeWeight L Q (T.mulSign (-1)) w (conjAux_negDeco T κ.1.1) =
        conj (∏ w ∈ T.nodeSet, nodeWeight L Q T w κ.1.1) := by
      rw [conjAux_nodeSet_mulSign, map_prod]
      exact Finset.prod_congr rfl fun w _ ↦ conjAux_nodeWeight_negDeco Q T κ.1.1 w
    have h3 := conjAux_integral_negDeco (L := L) T κ.1.1 P P' hP t s
    have h4 := conjAux_prod_initialMode_negDeco fIni T κ.1.1 f f' hf
    simp only [map_mul]
    rw [← h1, ← h2, ← h3, ← h4]
    rfl
  rw [map_mul, ← hc, ← hsum]

end Kernel

/-! ## The flower kernels and `𝒴` -/

section Flower

variable {d : ℕ} {L : ℝ} [Fact (0 < L)]
variable (ε : ℝ) (Q : Fin 2 → Multiplier d) (fIni : Fin 2 → WienerAlgebra d L)

/-- **The conjugation identity for one flower tree.** -/
theorem conjAux_kernel_flip {N n : ℕ} {ι : ℤˣ} {η : Fin 2} (F : FlowerTree N n ι η) (hn : 1 ≤ n)
    (ι' : ℤˣ) (h : ι' = -ι) (t s : ℝ) (k z : Fin d → ℤ) :
    (F.flip ι' h).kernel ε Q fIni hn t s (-k) (-z) = conj (F.kernel ε Q fIni hn t s k z) := by
  rw [conjAux_kernel_eq_kerF, conjAux_kernel_eq_kerF]
  have hP : (F.flowerParent hn).1 ∈ (F.toTree.mulSign (-1)).nodeSet := by
    rw [conjAux_nodeSet_mulSign]; exact (F.flowerParent hn).2
  have hf : F.flowerLeaf.1 ∈ (F.toTree.mulSign (-1)).leafSet := by
    rw [conjAux_leafSet_mulSign]; exact F.flowerLeaf.2
  rw [conjAux_kerF_congr ε Q fIni (FlowerTree.conjAux_toTree_flip F ι' h) _ ⟨_, hP⟩
    (by simp [FlowerTree.flowerParent, FlowerTree.conjAux_flowerPos_flip]) _ ⟨_, hf⟩
    (by simp [FlowerTree.flowerLeaf, FlowerTree.conjAux_flowerPos_flip])]
  exact conjAux_kerF_mulSign ε Q fIni F.toTree _ _ rfl _ _ rfl t s k z

/-- **Conjugation identity for the flower kernel sums** `𝒴` of eq. (3.56):
`\overline{𝒴^{η,ι,η_𝔣,ι_𝔣}_{m,n}(t,τ,k,z)} = 𝒴^{η,-ι,η_𝔣,-ι_𝔣}_{m,n}(t,τ,-k,-z)`. -/
theorem conj_flowerKernelSum (N m n : ℕ) (hm : 1 ≤ m) (η : Fin 2) (ι : ℤˣ)
    (η𝔣 : Fin 2) (ι𝔣 : ℤˣ) (t τ : ℝ) (k z : Fin d → ℤ) :
    conj (flowerKernelSum ε Q fIni N m n hm η ι η𝔣 ι𝔣 t τ k z) =
      flowerKernelSum ε Q fIni N m n hm η (-ι) η𝔣 (-ι𝔣) t τ (-k) (-z) := by
  unfold flowerKernelSum
  rw [map_sum]
  refine Finset.sum_nbij' (fun F ↦ F.flip (-ι) rfl) (fun F ↦ F.flip ι (neg_neg ι).symm)
    (fun F hF ↦ ?_) (fun F hF ↦ ?_) (fun F _ ↦ FlowerTree.conjAux_flip_flip F _ _ _)
    (fun F _ ↦ FlowerTree.conjAux_flip_flip F _ _ _)
    (fun F _ ↦ (conjAux_kernel_flip ε Q fIni F hm (-ι) rfl t τ k z).symm)
  · simp only [flowerTreesLeavesSC, flowerTreesLeaves, Finset.mem_filter, Finset.mem_univ,
      true_and] at hF ⊢
    rw [FlowerTree.conjAux_card_leafSet_flip, FlowerTree.conjAux_flowerSign_flip,
      FlowerTree.conjAux_flowerColour_flip, hF.2.1, hF.2.2]
    exact ⟨hF.1, rfl, rfl⟩
  · simp only [flowerTreesLeavesSC, flowerTreesLeaves, Finset.mem_filter, Finset.mem_univ,
      true_and] at hF ⊢
    rw [FlowerTree.conjAux_card_leafSet_flip, FlowerTree.conjAux_flowerSign_flip,
      FlowerTree.conjAux_flowerColour_flip, hF.2.1, hF.2.2, neg_neg]
    exact ⟨hF.1, rfl, rfl⟩

end Flower

end WaveTurbulence

