/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.HsSpacePaths

/-!
# Operators on paths in `H^s(𝕋_L^d)`

* `Sobolev.duhamel`: `g ↦ (t ↦ ∫_0^t g)` on `C([0,T], E)`, a bounded `ℝ`-linear operator (no junk
  branch: the integrand is `IccExtend g`);
* `Sobolev.pathLift`: a time-dependent continuous multilinear map applied pointwise in time;
* `PathPair` (`𝒳² = Fin 2 → C([0,T], H^s)` with the maximum of the two component norms),
  `Sobolev.tildeCX` (`\tilde C^η` of eq. (3.40) as a continuous `ℝ`-multilinear map
  `(𝒳²)^5 → 𝒳²`), `Sobolev.duhamelX`.

These are the objects of Sections 3.4–3.6: the operator (3.40), the time integrals in the
remainder terms (3.47), the space `𝒳²` of Section 3.5, and the fixed-point map of
Proposition 3.26.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal ComplexConjugate
open MeasureTheory Set

set_option autoImplicit false

namespace WaveTurbulence

open Torus

/-! ## Generic: the Duhamel integral of a continuous path on `[0,T]` -/

namespace Sobolev

section Duhamel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- `t ↦ ∫_0^t g(τ) dτ` for `g ∈ C([0,T], E)`, `t ∈ [0,T]`. The integrand is the constant extension
`ContinuousMap.IccExtend` of `g` to `ℝ`; only its values on `[0,t] ⊆ [0,T]` enter. -/
def duhamelFun {T : ℝ} (g : C(Icc (0 : ℝ) T, E)) (t : Icc (0 : ℝ) T) : E :=
  ∫ τ in (0 : ℝ)..t, ContinuousMap.IccExtend (t.2.1.trans t.2.2) g τ

omit [CompleteSpace E] in
theorem duhamelFun_eq {T : ℝ} (h : 0 ≤ T) (g : C(Icc (0 : ℝ) T, E)) :
    duhamelFun g = fun t : Icc (0 : ℝ) T ↦ ∫ τ in (0 : ℝ)..(t : ℝ), ContinuousMap.IccExtend h g τ :=
  rfl

omit [CompleteSpace E] in
theorem continuous_duhamelFun {T : ℝ} (g : C(Icc (0 : ℝ) T, E)) : Continuous (duhamelFun g) := by
  rcases le_or_gt 0 T with h | h
  · rw [duhamelFun_eq h]
    exact (intervalIntegral.continuous_primitive
      (fun a b ↦ (ContinuousMap.IccExtend h g).continuous.intervalIntegrable a b) 0).comp
      continuous_subtype_val
  · have : IsEmpty (Icc (0 : ℝ) T) := ⟨fun t ↦ absurd (t.2.1.trans t.2.2) (not_le.mpr h)⟩
    exact continuous_of_discreteTopology

omit [CompleteSpace E] in
theorem norm_duhamelFun_le {T : ℝ} (g : C(Icc (0 : ℝ) T, E)) (t : Icc (0 : ℝ) T) :
    ‖duhamelFun g t‖ ≤ T * ‖g‖ := by
  have h : 0 ≤ T := t.2.1.trans t.2.2
  have hb : ∀ τ ∈ Set.uIoc (0 : ℝ) t, ‖ContinuousMap.IccExtend h g τ‖ ≤ ‖g‖ := fun τ _ ↦ by
    rw [ContinuousMap.coe_IccExtend, Set.IccExtend]
    exact g.norm_coe_le_norm _
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [sub_zero, abs_of_nonneg t.2.1] at hI
  rw [duhamelFun_eq h]
  refine hI.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right t.2.2 (norm_nonneg g)

/-- **The Duhamel operator** `g ↦ (t ↦ ∫_0^t g)` on `C([0,T], E)`, with `‖·‖ ≤ max T 0`. -/
def duhamel (T : ℝ) : C(Icc (0 : ℝ) T, E) →L[ℝ] C(Icc (0 : ℝ) T, E) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ⟨duhamelFun g, continuous_duhamelFun g⟩
      map_add' := fun g₁ g₂ ↦ by
        ext t
        have h : 0 ≤ T := t.2.1.trans t.2.2
        simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, duhamelFun_eq h]
        rw [← intervalIntegral.integral_add
          ((ContinuousMap.IccExtend h g₁).continuous.intervalIntegrable _ _)
          ((ContinuousMap.IccExtend h g₂).continuous.intervalIntegrable _ _)]
        rfl
      map_smul' := fun c g ↦ by
        ext t
        have h : 0 ≤ T := t.2.1.trans t.2.2
        simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, duhamelFun_eq h,
          RingHom.id_apply]
        rw [← intervalIntegral.integral_smul]
        rfl }
    (max T 0) fun g ↦ by
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun t ↦ ?_
      exact (norm_duhamelFun_le g t).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg g))

omit [CompleteSpace E] in
@[simp]
theorem duhamel_apply {T : ℝ} (g : C(Icc (0 : ℝ) T, E)) (t : Icc (0 : ℝ) T) :
    duhamel T g t = ∫ τ in (0 : ℝ)..t, ContinuousMap.IccExtend (t.2.1.trans t.2.2) g τ :=
  rfl

end Duhamel

/-! ## Generic: a time-dependent continuous multilinear map applied pointwise in time -/

section PathLift

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type*} [TopologicalSpace X]
  [CompactSpace X] {E G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] {n : ℕ}

/-- `(u₁,…,u_n) ↦ (x ↦ A(x)(u₁(x),…,u_n(x)))` on `C(X,E)^n`, for `A` jointly continuous and
uniformly bounded by `K`. -/
def pathLift (A : X → ContinuousMultilinearMap 𝕜 (fun _ : Fin n ↦ E) G)
    (hA : Continuous fun p : X × (Fin n → E) ↦ A p.1 p.2) (K : ℝ≥0) (hK : ∀ x, ‖A x‖ ≤ K) :
    ContinuousMultilinearMap 𝕜 (fun _ : Fin n ↦ C(X, E)) C(X, G) :=
  MultilinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun x ↦ A x fun i ↦ u i x,
        hA.comp (continuous_id.prodMk (continuous_pi fun i ↦ (u i).continuous))⟩
      map_update_add' := fun u i a b ↦ by
        ext x
        simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]
        have e : ∀ c : C(X, E), (fun j ↦ Function.update u i c j x) =
            Function.update (fun j ↦ u j x) i (c x) := fun c ↦
          funext fun j ↦ Function.apply_update (fun _ (g : C(X, E)) ↦ g x) u i c j
        rw [e, e, e, ContinuousMap.add_apply, (A x).map_update_add]
      map_update_smul' := fun u i c a ↦ by
        ext x
        simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply]
        have e : ∀ c : C(X, E), (fun j ↦ Function.update u i c j x) =
            Function.update (fun j ↦ u j x) i (c x) := fun c ↦
          funext fun j ↦ Function.apply_update (fun _ (g : C(X, E)) ↦ g x) u i c j
        rw [e, e, ContinuousMap.smul_apply, (A x).map_update_smul] }
    K fun u ↦ by
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun x ↦ ?_
      refine ((A x).le_opNorm _).trans ?_
      gcongr with i
      · exact hK x
      · exact (u i).norm_coe_le_norm x

@[simp]
theorem pathLift_apply (A : X → ContinuousMultilinearMap 𝕜 (fun _ : Fin n ↦ E) G)
    (hA : Continuous fun p : X × (Fin n → E) ↦ A p.1 p.2) (K : ℝ≥0) (hK : ∀ x, ‖A x‖ ≤ K)
    (u : Fin n → C(X, E)) (x : X) :
    pathLift A hA K hK u x = A x fun i ↦ u i x :=
  rfl

end PathLift

end Sobolev

/-! ## The objects on `𝒳² = C([0,T], H^s)²` -/

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {s : ℝ} {hs : (d : ℝ) / 2 < s}

/-- `𝒳² = 𝒞([0,T], H^s(𝕋_L^d))²` with the maximum of the two component norms, as in
Section 3.5. -/
abbrev PathPair (d : ℕ) (L : ℝ) [Fact (0 < L)] (s : ℝ) (hs : (d : ℝ) / 2 < s) (T : ℝ) :=
  Fin 2 → C(Icc (0 : ℝ) T, Sobolev d L s hs)

namespace Sobolev

/-- The constant of `norm_signedOperatorHs_le`, as an `ℝ≥0`. -/
def quinticConst (d : ℕ) (L s : ℝ) (ε : ℝ) (Q : Fin 2 → Multiplier d) (η : Fin 2) : ℝ≥0 :=
  Real.toNNReal (5 ^ (s + 1) * (∑' n : Fin d → ℤ, (1 + sqNorm (freq L n)) ^ (-s)) ^ 2 /
    L ^ (2 * d) * |ε| * ‖Q η‖)

theorem norm_signedOperatorHsCML_le (ε : ℝ) (Q : Fin 2 → Multiplier d) (η : Fin 2) (ι : ℤˣ)
    (t : ℝ) : ‖signedOperatorHsCML (L := L) (hs := hs) ε Q η ι t‖ ≤ quinticConst d L s ε Q η := by
  rw [quinticConst, Real.coe_toNNReal']
  exact MultilinearMap.mkContinuous_norm_le' _ _

theorem continuous_quintic_aux (ε : ℝ) (Q : Fin 2 → Multiplier d) (η : Fin 2) (T : ℝ) :
    Continuous fun p : Icc (0 : ℝ) T × (Fin 5 → Sobolev d L s hs) ↦
      signedOperatorHsCML ε Q η 1 (p.1 : ℝ) p.2 := by
  have e : (fun p : Icc (0 : ℝ) T × (Fin 5 → Sobolev d L s hs) ↦
      signedOperatorHsCML ε Q η 1 (p.1 : ℝ) p.2) =
      fun p ↦ signedOperatorHs ε Q η 1 (p.1 : ℝ) p.2 :=
    funext fun p ↦ signedOperatorHsCML_apply ε Q η 1 _ p.2
  rw [e]
  have h1 : Continuous fun p : Icc (0 : ℝ) T × (Fin 5 → Sobolev d L s hs) ↦ ((p.1 : ℝ), p.2) := by
    fun_prop
  have h2 := (continuous_signedOperatorHs (L := L) (hs := hs) ε Q η 1).comp h1
  exact h2

/-- `C^{η,+}(t, ·)` applied pointwise in time on `C([0,T], H^s)^5` (a `ℂ`-multilinear map). -/
def quinticPath (ε : ℝ) (Q : Fin 2 → Multiplier d) (η : Fin 2) (T : ℝ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin 5 ↦ C(Icc (0 : ℝ) T, Sobolev d L s hs))
      C(Icc (0 : ℝ) T, Sobolev d L s hs) :=
  pathLift (fun t : Icc (0 : ℝ) T ↦ signedOperatorHsCML ε Q η 1 (t : ℝ))
    (continuous_quintic_aux ε Q η T)
    (quinticConst d L s ε Q η) fun t ↦ norm_signedOperatorHsCML_le ε Q η 1 t

/-- Complex conjugation, pointwise in time, as a real-linear map on `C([0,T], H^s)`. -/
def conjPath (T : ℝ) :
    C(Icc (0 : ℝ) T, Sobolev d L s hs) →L[ℝ] C(Icc (0 : ℝ) T, Sobolev d L s hs) :=
  ContinuousLinearMap.compLeftContinuous ℝ (Icc (0 : ℝ) T)
    (conjₗᵢ (d := d) (L := L) (s := s) (hs := hs)).toContinuousLinearEquiv.toContinuousLinearMap

/-- The five real-linear slot maps `u ↦ u^η, \bar u^η, \bar u^η, u^{\bar η}, u^{\bar η}`. -/
def tildeSlots (T : ℝ) (η : Fin 2) :
    Fin 5 → (PathPair d L s hs T →L[ℝ] C(Icc (0 : ℝ) T, Sobolev d L s hs)) :=
  ![ContinuousLinearMap.proj η, (conjPath T).comp (ContinuousLinearMap.proj η),
    (conjPath T).comp (ContinuousLinearMap.proj η), ContinuousLinearMap.proj (1 - η),
    ContinuousLinearMap.proj (1 - η)]

/-- **`\tilde C^η` on `𝒳²`** (eq. (3.40)):
`(u₁,…,u₅) ↦ (η ↦ (t ↦ C^{η,+}(t, u₁^η(t), \overline{u₂^η}(t), \overline{u₃^η}(t), u₄^{\bar η}(t),
u₅^{\bar η}(t))))`, a continuous real-multilinear map `(𝒳²)^5 → 𝒳²`. -/
def tildeCX (ε : ℝ) (Q : Fin 2 → Multiplier d) (T : ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 5 ↦ PathPair d L s hs T) (PathPair d L s hs T) :=
  ContinuousMultilinearMap.pi fun η ↦
    ((quinticPath ε Q η T).restrictScalars ℝ).compContinuousLinearMap (tildeSlots T η)

theorem tildeCX_apply (ε : ℝ) (Q : Fin 2 → Multiplier d) {T : ℝ}
    (u : Fin 5 → PathPair d L s hs T) (η : Fin 2) (t : Icc (0 : ℝ) T) :
    tildeCX ε Q T u η t = signedOperatorHs ε Q η 1 t
      ![u 0 η t, conjugate (u 1 η t), conjugate (u 2 η t), u 3 (1 - η) t, u 4 (1 - η) t] := by
  change signedOperatorHs ε Q η 1 t (fun i ↦ tildeSlots T η i (u i) t) = _
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The Duhamel operator on `𝒳²`, componentwise. -/
def duhamelX (T : ℝ) : PathPair d L s hs T →L[ℝ] PathPair d L s hs T :=
  ContinuousLinearMap.pi fun η ↦ (duhamel T).comp (ContinuousLinearMap.proj η)

theorem duhamelX_apply {T : ℝ} (g : PathPair d L s hs T) (η : Fin 2) (t : Icc (0 : ℝ) T) :
    duhamelX T g η t = ∫ τ in (0 : ℝ)..t, ContinuousMap.IccExtend (t.2.1.trans t.2.2) (g η) τ :=
  rfl

end Sobolev

open Sobolev

end WaveTurbulence
