/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.TreeDecorations
public import WaveTurbulence.TreeTimeDomain
public import WaveTurbulence.DysonSeries
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The Fourier transform of `J_T` (Proposition 2.7)

Proposition 2.7, eq. (2.8): for `T ∈ 𝒯_n^{ι,η}`, `t ≥ 0` and `k ∈ ℤ_L^d`,
`\widehat{J_T}(t,k) = (-iε/L^{2d})^n ∏_{𝔫 ∈ 𝒩(T)} ι_𝔫 ∑_{κ ∈ 𝒟_k(T)} ∏_{𝔫 ∈ 𝒩(T)} Q_𝔫^T(κ)
  · ∫_{I_T(t)} ∏_{𝔫 ∈ 𝒩(T)} e^{i ι_𝔫 Ω_𝔫^T(κ) t_𝔫} dt_𝔫 ∏_{𝔩 ∈ ℒ(T)} μ_{κ(𝔩)}^{η_𝔩,ι_𝔩}`.

This file first proves the auxiliary summation facts (products of absolutely convergent series
over dependent tuples) and then the proposition (`fourierHat_treeTerm`).
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Finset

namespace WaveTurbulence

open LabelledTree Torus WienerAlgebra

/-! ### Products of absolutely convergent series over dependent tuples -/

theorem summable_prod_pi_dep : ∀ {m : ℕ} {X : Fin m → Type*} (a : ∀ i, X i → ℝ),
    (∀ i x, 0 ≤ a i x) → (∀ i, Summable (a i)) →
      Summable (fun x : ∀ i, X i ↦ ∏ i, a i (x i))
  | 0, _, _, _, _ => .of_finite
  | m + 1, X, a, h0, hs => by
    have hIH : Summable fun q : ∀ i : Fin m, X i.succ ↦ ∏ i, a i.succ (q i) :=
      summable_prod_pi_dep (X := fun i : Fin m ↦ X i.succ) (fun i ↦ a i.succ)
        (fun i x ↦ h0 i.succ x) (fun i ↦ hs i.succ)
    have hf0 : 0 ≤ a 0 := fun x ↦ h0 0 x
    have hg0 : 0 ≤ fun q : ∀ i : Fin m, X i.succ ↦ ∏ i, a i.succ (q i) :=
      fun q ↦ Finset.prod_nonneg fun i _ ↦ h0 _ _
    have h := Summable.mul_of_nonneg (hs 0) hIH hf0 hg0
    have hfun : (fun x : X 0 × (∀ i : Fin m, X i.succ) ↦ a 0 x.1 * ∏ i : Fin m, a i.succ (x.2 i))
        = (fun x : ∀ i, X i ↦ ∏ i, a i (x i)) ∘ (Fin.consEquiv X) := by
      ext ⟨x, q⟩
      simp [Fin.prod_univ_succ, Fin.consEquiv]
    rw [hfun] at h
    exact (Fin.consEquiv X).summable_iff.mp h

universe u in
theorem hasSum_pi_prod (m : ℕ) : ∀ {X : Fin m → Type u} (f : ∀ i, X i → ℂ),
    (∀ i, Summable fun y ↦ ‖f i y‖) →
      HasSum (fun x : ∀ i, X i ↦ ∏ i, f i (x i)) (∏ i, ∑' y, f i y) := by
  induction m with
  | zero =>
    intro X f _
    simp
  | succ m ih =>
    intro X f hf
    have hIH := ih (X := fun i : Fin m ↦ X i.succ) (fun i : Fin m ↦ f i.succ) (fun i ↦ hf i.succ)
    have hnorm : Summable fun q : (∀ i : Fin m, X i.succ) ↦ ‖∏ i : Fin m, f i.succ (q i)‖ := by
      simp_rw [norm_prod]
      exact summable_prod_pi_dep (X := fun i : Fin m ↦ X i.succ) (fun i y ↦ ‖f i.succ y‖)
        (fun _ _ ↦ norm_nonneg _) (fun i ↦ hf i.succ)
    set g : (∀ i : Fin m, X i.succ) → ℂ := fun q ↦ ∏ i, f i.succ (q i) with hg
    have hnorm' : Summable fun q ↦ ‖g q‖ := hnorm
    have hsum : Summable fun x : X 0 × (∀ i : Fin m, X i.succ) ↦ f 0 x.1 * g x.2 :=
      summable_mul_of_summable_norm (hf 0) hnorm'
    have hIH' : HasSum g (∏ i : Fin m, ∑' y, f i.succ y) := hIH
    have hmul := HasSum.mul (hf 0).of_norm.hasSum hIH' hsum
    have hfun : (fun x : X 0 × (∀ i : Fin m, X i.succ) ↦ f 0 x.1 * g x.2)
        = (fun x : ∀ i, X i ↦ ∏ i, f i (x i)) ∘ (Fin.consEquiv X) := by
      ext ⟨x, q⟩
      simp [hg, Fin.prod_univ_succ, Fin.consEquiv]
    rw [hfun] at hmul
    rw [Fin.prod_univ_succ]
    exact (Fin.consEquiv X).hasSum_iff.mp hmul

/-- Summability of `κ ↦ ∏_{x ∈ ι} a_x(κ x)` over `ι → Y` for a finite type `ι`. -/
theorem summable_prod_fintype {ι Y : Type*} [Fintype ι] (a : ι → Y → ℝ) (h0 : ∀ i y, 0 ≤ a i y)
    (hs : ∀ i, Summable (a i)) : Summable fun κ : ι → Y ↦ ∏ i, a i (κ i) := by
  let e := Fintype.equivFin ι
  have h := summable_prod_pi_dep (X := fun _ : Fin (Fintype.card ι) ↦ Y)
    (fun j y ↦ a (e.symm j) y) (fun _ _ ↦ h0 _ _) (fun j ↦ hs _)
  have h2 := (Equiv.arrowCongr e (Equiv.refl Y)).summable_iff.mpr h
  refine h2.congr fun κ ↦ ?_
  exact e.symm.prod_comp fun i ↦ a i (κ i)

universe u in
/-- **Reindexing a quintic convolution of fibre sums.** For families `h_i` on types `Y_i` with
"wave numbers" `K_i : Y_i → V`, the sum over `p₁ + ⋯ + p₅ = k` of `Φ(p) ∏_i ∑_{K_i y = p_i} h_i(y)`
is the sum over all `(y_i)` with `∑ K_i y_i = k` of `Φ(K(y)) ∏ h_i(y_i)`. -/
theorem tsum_fiber_prod {V : Type*} [AddCommMonoid V] {Y : Fin 5 → Type u} (K : ∀ i, Y i → V)
    (h : ∀ i, Y i → ℂ) (hh : ∀ i, Summable fun y ↦ ‖h i y‖) (Φ : (Fin 5 → V) → ℂ) {B : ℝ}
    (hΦ : ∀ p, ‖Φ p‖ ≤ B) (k : V) :
    ∑' p : {p : Fin 5 → V // ∑ i, p i = k},
        Φ p.1 * ∏ i, ∑' y : {y : Y i // K i y = p.1 i}, h i y.1 =
      ∑' x : {x : ∀ i, Y i // ∑ i, K i (x i) = k}, Φ (fun i ↦ K i (x.1 i)) * ∏ i, h i (x.1 i) := by
  set F : {x : ∀ i, Y i // ∑ i, K i (x i) = k} → ℂ :=
    fun x ↦ Φ (fun i ↦ K i (x.1 i)) * ∏ i, h i (x.1 i) with hF
  have hprod := summable_prod_pi_dep (X := Y) (fun i y ↦ ‖h i y‖) (fun _ _ ↦ norm_nonneg _) hh
  have hFs : Summable F := by
    refine Summable.of_norm_bounded ((hprod.mul_left B).subtype _) fun x ↦ ?_
    rw [hF, norm_mul, norm_prod]
    exact mul_le_mul_of_nonneg_right (hΦ _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  set g : {x : ∀ i, Y i // ∑ i, K i (x i) = k} → {p : Fin 5 → V // ∑ i, p i = k} :=
    fun x ↦ ⟨fun i ↦ K i (x.1 i), x.2⟩ with hg
  have hfib := hFs.hasSum.tsum_fiberwise g
  rw [← hfib.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  -- the fibre over `p` is a product of fibres
  let e : ↥(g ⁻¹' {p}) ≃ ∀ i, {y : Y i // K i y = p.1 i} :=
    { toFun := fun x i ↦ ⟨x.1.1 i, congrFun (congrArg Subtype.val (x.2 : g x.1 = p)) i⟩
      invFun := fun z ↦ ⟨⟨fun i ↦ (z i).1,
          (Finset.sum_congr rfl fun i _ ↦ (z i).2).trans p.2⟩,
        Subtype.ext (funext fun i ↦ (z i).2)⟩
      left_inv := fun x ↦ rfl
      right_inv := fun z ↦ rfl }
  rw [← e.symm.tsum_eq]
  have hval : ∀ z : ∀ i, {y : Y i // K i y = p.1 i},
      F (e.symm z).1 = Φ p.1 * ∏ i, h i (z i).1 := by
    intro z
    simp only [hF]
    congr 2
    funext i
    exact (z i).2
  simp_rw [hval]
  rw [tsum_mul_left]
  congr 1
  exact ((hasSum_pi_prod 5 (X := fun i ↦ {y : Y i // K i y = p.1 i}) (fun i y ↦ h i y.1)
    fun i ↦ (hh i).subtype _).tsum_eq).symm

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]

/-! ### The ingredients of (2.8) -/

/-- The phase `e^{i ι_𝔫 Ω_𝔫^T(κ) s}` at the node at position `v`. -/
def nodePhase (L : ℝ) (T : LabelledTree) (κ : Decoration d T) (v : List (Fin 5)) (s : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((T.signAt v : ℤ) : ℂ) * (nodeResonance L T v κ : ℂ) * s)

omit hL in
theorem continuous_nodePhase (T : LabelledTree) (κ : Decoration d T) (v : List (Fin 5)) :
    Continuous (nodePhase L T κ v) := by
  unfold nodePhase
  fun_prop

omit hL in
theorem norm_nodePhase (T : LabelledTree) (κ : Decoration d T) (v : List (Fin 5)) (s : ℝ) :
    ‖nodePhase L T κ v s‖ = 1 := by
  unfold nodePhase
  have : Complex.I * ((T.signAt v : ℤ) : ℂ) * (nodeResonance L T v κ : ℂ) * s =
      ((((T.signAt v : ℤ) : ℝ) * nodeResonance L T v κ * s : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

omit hL in
theorem norm_nodeWeight_le (Q : Fin 2 → Multiplier d) (T : LabelledTree) (v : List (Fin 5))
    (κ : Decoration d T) : ‖nodeWeight L Q T v κ‖ ≤ ‖Q (T.colourAt v)‖ :=
  norm_signedMultiplier_le _ _ _

theorem summable_initialMode (fIni : Fin 2 → WienerAlgebra d L) (η : Fin 2) (ι : ℤˣ) :
    Summable fun k ↦ ‖initialMode fIni η ι k‖ := by
  unfold initialMode
  split_ifs
  · exact (summable_fourierHat (fIni η)).norm
  · simp only [Complex.norm_conj]
    exact (Equiv.neg (Fin d → ℤ)).summable_iff.mpr (summable_fourierHat (fIni η)).norm

variable (ε : ℝ) (Q : Fin 2 → Multiplier d) (fIni : Fin 2 → WienerAlgebra d L)

/-- The constant `(-iε/L^{2d})^n ∏_{𝔫 ∈ 𝒩(T)} ι_𝔫`. -/
def treeConst (n : ℕ) (T : LabelledTree) : ℂ :=
  (-(Complex.I * ε) / (L : ℂ) ^ (2 * d)) ^ n * ∏ v ∈ T.nodeSet, ((T.signAt v : ℤ) : ℂ)

/-- The summand of (2.8):
`∏_𝔫 Q_𝔫^T(κ) · ∫_{I_T(s)} ∏_𝔫 e^{i ι_𝔫 Ω_𝔫^T(κ) t_𝔫} dt · ∏_𝔩 μ_{κ(𝔩)}^{η_𝔩,ι_𝔩}`. -/
def decoratedTerm (T : LabelledTree) (s : ℝ) (κ : Decoration d T) : ℂ :=
  (∏ v ∈ T.nodeSet, nodeWeight L Q T v κ) *
    (∫ τ in T.timeDomain s, ∏ v : ↥T.nodeSet, nodePhase L T κ v (τ v)) *
    ∏ l : ↥T.leafSet, initialMode fIni (T.colourAt l) (T.signAt l) (κ l)

/-- The right-hand side of (2.8). -/
def treeFourierRHS (n : ℕ) (T : LabelledTree) (t : ℝ) (k : Fin d → ℤ) : ℂ :=
  (-(Complex.I * ε) / (L : ℂ) ^ (2 * d)) ^ n * (∏ v ∈ T.nodeSet, ((T.signAt v : ℤ) : ℂ)) *
    ∑' κ : Decorations d T k,
      (∏ v ∈ T.nodeSet, nodeWeight L Q T v κ.1) *
        (∫ τ in T.timeDomain t, ∏ v : ↥T.nodeSet, nodePhase L T κ.1 v (τ v)) *
        ∏ l : ↥T.leafSet, initialMode fIni (T.colourAt l) (T.signAt l) (κ.1 l)

theorem treeFourierRHS_eq (n : ℕ) (T : LabelledTree) (t : ℝ) (k : Fin d → ℤ) :
    treeFourierRHS ε Q fIni n T t k =
      treeConst (d := d) (L := L) ε n T * ∑' κ : Decorations d T k, decoratedTerm Q fIni T t κ.1 :=
  rfl

theorem decoratedTerm_eq (T : LabelledTree) (s : ℝ) (κ : Decoration d T) :
    decoratedTerm Q fIni T s κ = (∏ v ∈ T.nodeSet, nodeWeight L Q T v κ) *
      T.timeIntegral (nodePhase L T κ) s *
      ∏ l : ↥T.leafSet, initialMode fIni (T.colourAt l) (T.signAt l) (κ l) := rfl

/-- The `κ`-independent bound `∏_𝔫 ‖Q^{η_𝔫}‖ · |I_T(s)|` for the decorated terms. -/
def decoratedBound (T : LabelledTree) (s : ℝ) : ℝ :=
  (∏ v ∈ T.nodeSet, ‖Q (T.colourAt v)‖) * volume.real (T.timeDomain s)

theorem norm_decoratedTerm_le (T : LabelledTree) (s : ℝ) (κ : Decoration d T) :
    ‖decoratedTerm Q fIni T s κ‖ ≤ decoratedBound Q T s *
      ∏ l : ↥T.leafSet, ‖initialMode fIni (T.colourAt l) (T.signAt l) (κ l)‖ := by
  rw [decoratedTerm_eq, norm_mul, norm_mul, norm_prod, norm_prod, decoratedBound]
  have h1 : ∏ v ∈ T.nodeSet, ‖nodeWeight L Q T v κ‖ ≤ ∏ v ∈ T.nodeSet, ‖Q (T.colourAt v)‖ :=
    Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun v _ ↦ norm_nodeWeight_le Q T v κ
  have h2 := norm_timeIntegral_le T (fun v s ↦ (norm_nodePhase (L := L) T κ v s).le) s
  exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (norm_nonneg _)
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

theorem summable_norm_decoratedTerm (T : LabelledTree) (s : ℝ) :
    Summable fun κ : Decoration d T ↦ ‖decoratedTerm Q fIni T s κ‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_decoratedTerm_le Q fIni T s) ?_
  exact (summable_prod_fintype (ι := ↥T.leafSet)
    (fun l k ↦ ‖initialMode fIni (T.colourAt l.1) (T.signAt l.1) k‖)
    (fun _ _ ↦ norm_nonneg _) fun l ↦ summable_initialMode fIni _ _).mul_left _

end WaveTurbulence

namespace WaveTurbulence

open LabelledTree Torus WienerAlgebra MeasureTheory

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]
variable (ε : ℝ) (Q : Fin 2 → Multiplier d) (fIni : Fin 2 → WienerAlgebra d L)

/-! ### The leaf case -/

theorem fourierHat_signedInitialDatum (ι : ℤˣ) (η : Fin 2) (k : Fin d → ℤ) :
    fourierHat (signedInitialDatum fIni ι η) k = initialMode fIni η ι k := by
  rcases Int.units_eq_one_or ι with rfl | rfl
  · simp [signedInitialDatum, initialMode]
  · simp only [signedInitialDatum, initialMode, signConjugate_neg_one]
    simp only [show ¬((-1 : ℤˣ) = 1) by decide, ite_false]
    exact WienerAlgebra.fourierHat_conj (fIni η) k

theorem fourierHat_treeTermAux_leaf (ι : ℤˣ) (η : Fin 2) (t : ℝ) (k : Fin d → ℤ) :
    fourierHat (treeTermAux ε Q fIni (leaf ι η) t) k =
      treeConst (d := d) (L := L) ε 0 (leaf ι η) *
        ∑' κ : Decorations d (leaf ι η) k, decoratedTerm Q fIni (leaf ι η) t κ.1 := by
  have hl : ([] : List (Fin 5)) ∈ (leaf ι η).leafSet := Finset.mem_singleton_self _
  let l₀ : ↥(leaf ι η).leafSet := ⟨[], hl⟩
  have hsub : ∀ l : ↥(leaf ι η).leafSet, l = l₀ := fun l ↦
    Subtype.ext (Finset.mem_singleton.mp l.2)
  have hwave : ∀ κ : Decoration d (leaf ι η), waveNumber (leaf ι η) [] κ = κ l₀ := by
    intro κ
    unfold waveNumber
    exact Finset.sum_eq_single l₀ (fun l _ hl ↦ absurd (hsub l) hl)
      (fun h ↦ absurd (by simp : l₀ ∈ Finset.univ.filter fun l : ↥(leaf ι η).leafSet ↦
        ([] : List (Fin 5)) <+: l.1) h)
  let κ₀ : Decorations d (leaf ι η) k := ⟨fun _ ↦ k, by rw [hwave]⟩
  have huniq : ∀ κ : Decorations d (leaf ι η) k, κ = κ₀ := by
    intro κ
    refine Subtype.ext (funext fun l ↦ ?_)
    rw [hsub l]
    exact (hwave κ.1).symm.trans κ.2
  rw [tsum_eq_single κ₀ fun κ hκ ↦ absurd (huniq κ) hκ]
  have hN : (leaf ι η).nodeSet = ∅ := rfl
  simp only [treeConst, hN, Finset.prod_empty, pow_zero, mul_one, one_mul, decoratedTerm_eq,
    timeIntegral_leaf]
  rw [Fintype.prod_eq_single l₀ fun l hl' ↦ absurd (hsub l) hl']
  simp only [treeTermAux]
  rw [fourierHat_signedInitialDatum]
  rfl

/-! ### The node case -/

section Node

variable {ι : ℤˣ} {η : Fin 2} {T₀ T₁ T₂ T₃ T₄ : LabelledTree}

local notation "𝐓" => node ι η T₀ T₁ T₂ T₃ T₄

theorem prod_nodeSet_node' {M : Type*} [CommMonoid M] (f : List (Fin 5) → M) :
    ∏ v ∈ 𝐓.nodeSet, f v = f [] * ∏ i : Fin 5, ∏ q ∈ (𝐓.child i).nodeSet, f (i :: q) := by
  rw [nodeSet_node, Finset.prod_insert (nil_not_mem_map_consEmb _), Finset.prod_map,
    Finset.prod_sigma]
  rfl

theorem prod_leafSet_node {M : Type*} [CommMonoid M] (f : ↥𝐓.leafSet → M) :
    ∏ l, f l = ∏ i : Fin 5, ∏ l : ↥(𝐓.child i).leafSet, f (leafIncl i l) := by
  rw [← leafEquiv.symm.prod_comp, Fintype.prod_sigma]
  rfl

omit hL in
theorem nodePhase_comp_cons (κ : Decoration d 𝐓) (i : Fin 5) :
    (fun v ↦ nodePhase L 𝐓 κ (i :: v)) = nodePhase L (𝐓.child i) (restrictChild κ i) := by
  funext v s
  simp only [nodePhase, signAt_cons, nodeResonance_cons]

/-- **Root step for the decorated terms**: for `t ≥ 0`, the summand of (2.8) for `𝐓` is the
time integral of the root weight and phase times the summands of the children. -/
theorem decoratedTerm_node {t : ℝ} (ht : 0 ≤ t) (κ : Decoration d 𝐓) :
    decoratedTerm Q fIni 𝐓 t κ = ∫ s in (0 : ℝ)..t, nodeWeight L Q 𝐓 [] κ *
      nodePhase L 𝐓 κ [] s *
        ∏ i : Fin 5, decoratedTerm Q fIni (𝐓.child i) s (restrictChild κ i) := by
  rw [decoratedTerm_eq, timeIntegral_node ht (fun v ↦ continuous_nodePhase 𝐓 κ v)
    (fun v s ↦ (norm_nodePhase 𝐓 κ v s).le)]
  simp only [nodePhase_comp_cons, decoratedTerm_eq]
  rw [prod_nodeSet_node', prod_leafSet_node]
  simp only [nodeWeight_cons]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
  congr 1
  funext s
  simp only [Finset.prod_mul_distrib]
  have hμ : ∀ i (l : ↥(𝐓.child i).leafSet),
      initialMode fIni (𝐓.colourAt (leafIncl i l).1) (𝐓.signAt (leafIncl i l).1)
        (κ (leafIncl i l)) =
      initialMode fIni ((𝐓.child i).colourAt l.1) ((𝐓.child i).signAt l.1)
        (restrictChild κ i l) := fun _ _ ↦ rfl
  simp only [hμ]
  ring

theorem continuous_decoratedTerm (T : LabelledTree) (κ : Decoration d T) :
    Continuous fun s ↦ decoratedTerm Q fIni T s κ := by
  simp only [decoratedTerm_eq]
  exact (continuous_const.mul (continuous_timeIntegral T (fun v ↦ continuous_nodePhase T κ v)
    (fun v s ↦ (norm_nodePhase T κ v s).le))).mul continuous_const

theorem vecFive_treeTermAux_apply (s : ℝ) (i : Fin 5) :
    (![treeTermAux ε Q fIni T₀ s, treeTermAux ε Q fIni T₁ s, treeTermAux ε Q fIni T₂ s,
      treeTermAux ε Q fIni T₃ s, treeTermAux ε Q fIni T₄ s] : Fin 5 → WienerAlgebra d L) i =
      treeTermAux ε Q fIni (𝐓.child i) s := by
  fin_cases i <;> rfl

/-- The node case of Proposition 2.7, given the proposition for the five children (the induction
step of its proof, through eq. (2.9)). -/
theorem fourierHat_treeTermAux_node {n₁ n₂ n₃ n₄ n₅ : ℕ}
    (hT : IsTree (n₁ + n₂ + n₃ + n₄ + n₅ + 1) ι η 𝐓)
    (IH : ∀ i : Fin 5, ∀ s : ℝ, 0 ≤ s → ∀ p : Fin d → ℤ,
      fourierHat (treeTermAux ε Q fIni (𝐓.child i) s) p =
        treeConst (d := d) (L := L) ε (![n₁, n₂, n₃, n₄, n₅] i) (𝐓.child i) *
          ∑' κ : Decorations d (𝐓.child i) p, decoratedTerm Q fIni (𝐓.child i) s κ.1)
    {t : ℝ} (ht : 0 ≤ t) (k : Fin d → ℤ) :
    fourierHat (treeTermAux ε Q fIni 𝐓 t) k =
      treeConst (d := d) (L := L) ε (n₁ + n₂ + n₃ + n₄ + n₅ + 1) 𝐓 *
        ∑' κ : Decorations d 𝐓 k, decoratedTerm Q fIni 𝐓 t κ.1 := by
  set C : Fin 5 → ℂ := fun i ↦
    treeConst (d := d) (L := L) ε (![n₁, n₂, n₃, n₄, n₅] i) (𝐓.child i) with hC
  set G : ℝ → Decoration d 𝐓 → ℂ := fun s κ ↦ nodeWeight L Q 𝐓 [] κ * nodePhase L 𝐓 κ [] s *
    ∏ i, decoratedTerm Q fIni (𝐓.child i) s (restrictChild κ i) with hG
  -- the bounded root factor
  set Φ : ℝ → (Fin 5 → Fin d → ℤ) → ℂ := fun s p ↦
    Complex.exp (Complex.I * ((ι : ℤ) : ℂ) * s *
      resonanceFactor (freq L k) (fun i ↦ freq L (p i))) *
    signedMultiplier (Q η) ι (fun i ↦ freq L (p i)) with hΦ
  have hΦb : ∀ s p, ‖Φ s p‖ ≤ ‖Q η‖ := by
    intro s p
    rw [hΦ, norm_mul, norm_exp_phase, one_mul]
    exact norm_signedMultiplier_le _ _ _
  -- reindexing decorations of `𝐓` with fixed root wave number
  let e : Decorations d 𝐓 k ≃
      {x : ∀ i, Decoration d (𝐓.child i) // ∑ i, waveNumber (𝐓.child i) [] (x i) = k} :=
    decorationEquiv.subtypeEquiv fun κ ↦ by rw [waveNumber_nil]; rfl
  -- Step 1: the identity at a fixed time `s ≥ 0`
  have hfix : ∀ s, 0 ≤ s →
      fourierHat (treeIntegrand ε Q fIni ι η T₀ T₁ T₂ T₃ T₄ s) k =
        signedOperatorPrefactor ε ι d L * ((∏ i, C i) * ∑' κ : Decorations d 𝐓 k, G s κ.1) := by
    intro s hs
    rw [treeIntegrand, fourierHat_signedOperator, signedOperatorCoeff]
    congr 1
    have hsum : ∀ p : {p : Fin 5 → Fin d → ℤ // ∑ i, p i = k},
        signedOperatorSummand Q η ι s
          ![treeTermAux ε Q fIni T₀ s, treeTermAux ε Q fIni T₁ s, treeTermAux ε Q fIni T₂ s,
            treeTermAux ε Q fIni T₃ s, treeTermAux ε Q fIni T₄ s] k p.1 =
        (∏ i, C i) * (Φ s p.1 * ∏ i, ∑' κ : Decorations d (𝐓.child i) (p.1 i),
          decoratedTerm Q fIni (𝐓.child i) s κ.1) := by
      intro p
      have hprod : ∏ i, fourierHat ((![treeTermAux ε Q fIni T₀ s, treeTermAux ε Q fIni T₁ s,
          treeTermAux ε Q fIni T₂ s, treeTermAux ε Q fIni T₃ s, treeTermAux ε Q fIni T₄ s] :
            Fin 5 → WienerAlgebra d L) i) (p.1 i) =
          ∏ i, (C i * ∑' κ : Decorations d (𝐓.child i) (p.1 i),
            decoratedTerm Q fIni (𝐓.child i) s κ.1) :=
        Finset.prod_congr rfl fun i _ ↦ by rw [vecFive_treeTermAux_apply, IH i s hs]
      rw [signedOperatorSummand, hprod, Finset.prod_mul_distrib]
      simp only [hΦ]
      ring
    rw [tsum_congr hsum, tsum_mul_left]
    congr 1
    rw [tsum_fiber_prod (fun i ↦ waveNumber (𝐓.child i) [])
      (fun i ↦ decoratedTerm Q fIni (𝐓.child i) s)
      (fun i ↦ summable_norm_decoratedTerm Q fIni (𝐓.child i) s) (Φ s) (hΦb s) k]
    rw [← e.tsum_eq]
    refine tsum_congr fun κ ↦ ?_
    have hk : waveNumber 𝐓 [] κ.1 = k := κ.2
    have hroot : Φ s (fun i ↦ waveNumber (𝐓.child i) [] (restrictChild κ.1 i)) =
        nodeWeight L Q 𝐓 [] κ.1 * nodePhase L 𝐓 κ.1 [] s := by
      simp only [hΦ]
      rw [nodeWeight_nil, nodePhase, signAt_nil, nodeResonance_nil hT, hk, mul_comm]
      congr 2
      ring
    change Φ s (fun i ↦ waveNumber (𝐓.child i) [] (restrictChild κ.1 i)) *
      ∏ i, decoratedTerm Q fIni (𝐓.child i) s (restrictChild κ.1 i) = G s κ.1
    rw [hroot]
  -- Step 2: integrate in time and exchange with the sum over decorations
  rw [treeTermAux_node, fourierHat_intervalIntegral
    (intervalIntegrable_treeIntegrand ε Q fIni ι η T₀ T₁ T₂ T₃ T₄ 0 t)]
  rw [intervalIntegral.integral_congr (g := fun s ↦ signedOperatorPrefactor ε ι d L *
      ((∏ i, C i) * ∑' κ : Decorations d 𝐓 k, G s κ.1)) fun s hs ↦ hfix s (by
        rw [Set.uIcc_of_le ht] at hs; exact hs.1)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  -- the exchange
  set bound : Decorations d 𝐓 k → ℝ := fun κ ↦ ‖Q η‖ * ∏ i : Fin 5,
    (decoratedBound Q (𝐓.child i) t * ∏ l : ↥(𝐓.child i).leafSet,
      ‖initialMode fIni ((𝐓.child i).colourAt l.1) ((𝐓.child i).signAt l.1)
        (restrictChild κ.1 i l)‖) with hbound
  have hbound_nonneg : ∀ κ, 0 ≤ bound κ := fun κ ↦ mul_nonneg (norm_nonneg _)
    (Finset.prod_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦
      norm_nonneg _) measureReal_nonneg) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
  have hGle : ∀ κ : Decorations d 𝐓 k, ∀ s ∈ Set.Icc 0 t, ‖G s κ.1‖ ≤ bound κ := by
    intro κ s hs
    simp only [hG, hbound, norm_mul, norm_prod, norm_nodePhase, mul_one]
    refine mul_le_mul (norm_nodeWeight_le Q 𝐓 [] κ.1) (Finset.prod_le_prod₀
      (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      (norm_nonneg _)
    refine (norm_decoratedTerm_le Q fIni (𝐓.child i) s _).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    exact mul_le_mul_of_nonneg_left (volume_real_timeDomain_mono _ hs.2)
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  have hbound_sum : Summable bound := by
    have hall := summable_prod_fintype (ι := ↥𝐓.leafSet)
      (fun l q ↦ ‖initialMode fIni (𝐓.colourAt l.1) (𝐓.signAt l.1) q‖)
      (fun _ _ ↦ norm_nonneg _) fun l ↦ summable_initialMode fIni _ _
    refine ((hall.mul_left (‖Q η‖ * ∏ i : Fin 5, decoratedBound Q (𝐓.child i) t)).subtype
      {κ | waveNumber 𝐓 [] κ = k}).congr fun κ ↦ ?_
    have hμ' : ∀ i (l : ↥(𝐓.child i).leafSet),
        ‖initialMode fIni (𝐓.colourAt (leafIncl i l).1) (𝐓.signAt (leafIncl i l).1)
          (κ.1 (leafIncl i l))‖ =
        ‖initialMode fIni ((𝐓.child i).colourAt l.1) ((𝐓.child i).signAt l.1)
          (restrictChild κ.1 i l)‖ := fun _ _ ↦ rfl
    simp only [Function.comp_apply, hbound, Finset.prod_mul_distrib]
    rw [prod_leafSet_node]
    simp only [hμ']
    ring
  let f : Decorations d 𝐓 k → C(ℝ, ℂ) := fun κ ↦
    ⟨fun s ↦ G s κ.1, by
      simp only [hG]
      exact ((continuous_const.mul (continuous_nodePhase 𝐓 κ.1 [])).mul
        (continuous_finsetProd _ fun i _ ↦ continuous_decoratedTerm Q fIni _ _))⟩
  have hf_sum : Summable fun κ ↦
      ‖(f κ).restrict (⟨Set.uIcc 0 t, isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun κ ↦ ?_) hbound_sum
    refine (ContinuousMap.norm_le _ (hbound_nonneg κ)).mpr fun x ↦ ?_
    have hx : x.1 ∈ Set.Icc 0 t := by
      have h : x.1 ∈ Set.uIcc 0 t := x.2
      exact (Set.uIcc_of_le ht).subset h
    exact hGle κ x.1 hx
  have hexch := intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hf_sum
  simp only [f, ContinuousMap.coe_mk] at hexch
  rw [← hexch]
  have hnode : ∀ κ : Decorations d 𝐓 k, ∫ s in (0 : ℝ)..t, G s κ.1 =
      decoratedTerm Q fIni 𝐓 t κ.1 := fun κ ↦ (decoratedTerm_node Q fIni ht κ.1).symm
  simp only [hnode]
  -- Step 3: the constants
  rw [← mul_assoc]
  congr 1
  have e₀ : (![n₁, n₂, n₃, n₄, n₅] : Fin 5 → ℕ) 0 = n₁ := rfl
  have e₁ : (![n₁, n₂, n₃, n₄, n₅] : Fin 5 → ℕ) 1 = n₂ := rfl
  have e₂ : (![n₁, n₂, n₃, n₄, n₅] : Fin 5 → ℕ) 2 = n₃ := rfl
  have e₃ : (![n₁, n₂, n₃, n₄, n₅] : Fin 5 → ℕ) 3 = n₄ := rfl
  have e₄ : (![n₁, n₂, n₃, n₄, n₅] : Fin 5 → ℕ) 4 = n₅ := rfl
  simp only [treeConst, hC, prod_nodeSet_node', signAt_nil, signAt_cons, Fin.prod_univ_five,
    e₀, e₁, e₂, e₃, e₄, signedOperatorPrefactor]
  ring

end Node

/-- Proposition 2.7 on arbitrary trees of `𝒯_n^{ι,η}`, in the form
`treeConst · ∑ decoratedTerm`. -/
theorem fourierHat_treeTermAux_eq {n : ℕ} {ι : ℤˣ} {η : Fin 2} {T : LabelledTree}
    (hT : IsTree n ι η T) {t : ℝ} (ht : 0 ≤ t) (k : Fin d → ℤ) :
    fourierHat (treeTermAux ε Q fIni T t) k =
      treeConst (d := d) (L := L) ε n T *
        ∑' κ : Decorations d T k, decoratedTerm Q fIni T t κ.1 := by
  induction hT generalizing t k with
  | leaf ι η => exact fourierHat_treeTermAux_leaf ε Q fIni ι η t k
  | node h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ ih₃ ih₄ ih₅ =>
    refine fourierHat_treeTermAux_node ε Q fIni (IsTree.node h₁ h₂ h₃ h₄ h₅) ?_ ht k
    intro i s hs p
    match i with
    | 0 => exact ih₁ hs p
    | 1 => exact ih₂ hs p
    | 2 => exact ih₃ hs p
    | 3 => exact ih₄ hs p
    | 4 => exact ih₅ hs p

/-- **Proposition 2.7** (Fourier representation of tree functionals), eq. (2.8). For all
`ι ∈ {±}`, `η ∈ {0,1}`,
`T ∈ 𝒯_n^{ι,η}`, `t ≥ 0` and `k ∈ ℤ_L^d`,
`\widehat{J_T}(t,k) = (-iε/L^{2d})^n ∏_{𝔫 ∈ 𝒩(T)} ι_𝔫 ∑_{κ ∈ 𝒟_k(T)} ∏_{𝔫 ∈ 𝒩(T)} Q_𝔫^T(κ)
  ∫_{I_T(t)} ∏_{𝔫 ∈ 𝒩(T)} e^{i ι_𝔫 Ω_𝔫^T(κ) t_𝔫} dt_𝔫 ∏_{𝔩 ∈ ℒ(T)} μ_{κ(𝔩)}^{η_𝔩,ι_𝔩}`. -/
theorem fourierHat_treeTerm {n : ℕ} {ι : ℤˣ} {η : Fin 2} (T : trees n ι η) {t : ℝ}
    (ht : 0 ≤ t) (k : Fin d → ℤ) :
    fourierHat (treeTerm ε Q fIni T t) k = treeFourierRHS ε Q fIni n T.1 t k :=
  fourierHat_treeTermAux_eq ε Q fIni T.2 ht k

end WaveTurbulence
