/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.IsserlisComplex
public import WaveTurbulence.SignedOperator
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The Gaussian initial data and Isserlis' theorem in signed form

The random initial data of eq. (1.6): `μ_k^η = \widehat{f_ini^η}(k)` for `k ∈ ℤ_L^d`,
`η ∈ {0,1}`, with the signed modes `μ_k^{η,+} = μ_k^η`, `μ_k^{η,-} = \overline{μ_{-k}^η}`
(`signedMode`). The centred complex Gaussian vectors `(μ_k^0, μ_k^1)` are independent for distinct
`k` (as a family: mutually independent), and
`E(μ_k^{η,ι} μ_{k'}^{η',ι'}) = δ_{ι+ι',0} δ_{k+k',0} (M^{η,η'}(ιk))^ι`
(`IsGaussianInitialData`). Wave numbers are indexed by `n ∈ ℤ^d`, with `k = n/L = freq L n`.

`isserlis_signed` is Lemma A.1 (Isserlis), eq. (A.1):
`E[∏_j μ_{k_j}^{η_j,ι_j}] = ∑_𝒫 ∏_{{j,j'} ∈ 𝒫} δ_{ι_j+ι_{j'},0} δ_{k_j+k_{j'},0}
M^{η_j,η_{j'}}(ι_j k_j)^{ι_j}`. In each pair `j` denotes the smaller index. The value does not
depend on this choice (`signedPairWeight_comm`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ComplexConjugate

namespace WaveTurbulence

open Torus

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}

/-- The signed modes `μ_k^{η,+} = μ_k^η` and `μ_k^{η,-} = \overline{μ_{-k}^η}`. -/
def signedMode (μ : (Fin d → ℤ) → Fin 2 → Ω → ℂ) (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ)
    (ω : Ω) : ℂ :=
  if ι = 1 then μ k η ω else conj (μ (-k) η ω)

/-- The random initial data of eq. (1.6), probabilistic part: each `(μ_k^0, μ_k^1)` is a centred
complex Gaussian vector; the family of these vectors is mutually independent; and the signed
second moments are
`E(μ_k^{η,ι} μ_{k'}^{η',ι'}) = δ_{ι+ι',0} δ_{k+k',0} (M^{η,η'}(ιk))^ι`. -/
structure IsGaussianInitialData (P : Measure Ω) (L : ℝ) (μ : (Fin d → ℤ) → Fin 2 → Ω → ℂ)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) : Prop where
  hasGaussianLaw : ∀ k, HasGaussianLaw (fun ω η ↦ μ k η ω) P
  indep : iIndepFun (fun k ω η ↦ μ k η ω) P
  integral_eq_zero : ∀ k η, ∫ ω, μ k η ω ∂P = 0
  integral_signedMode_mul : ∀ (k k' : Fin d → ℤ) (η η' : Fin 2) (ι ι' : ℤˣ),
    ∫ ω, signedMode μ η ι k ω * signedMode μ η' ι' k' ω ∂P =
      if ι' = -ι ∧ k + k' = 0 then signConj ι (M η η' (freq L ((ι : ℤ) • k))) else 0

/-- The pair weight `δ_{ι_j+ι_{j'},0} δ_{k_j+k_{j'},0} M^{η_j,η_{j'}}(ι_j k_j)^{ι_j}`. -/
def signedPairWeight (L : ℝ) (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {J : Type*}
    (k : J → Fin d → ℤ) (η : J → Fin 2) (ι : J → ℤˣ) (j j' : J) : ℂ :=
  if ι j' = -ι j ∧ k j + k j' = 0 then
    signConj (ι j) (M (η j) (η j') (freq L ((ι j : ℤ) • k j))) else 0

/-- The pair weight of an unordered pair `{j, j'}` of positions in `Fin n`, evaluated with
`j < j'`: `δ_{ι_j+ι_{j'},0} δ_{k_j+k_{j'},0} M^{η_j,η_{j'}}(ι_j k_j)^{ι_j}`. -/
def pairWeightSym (L : ℝ) (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {n : ℕ}
    (k : Fin n → Fin d → ℤ) (η : Fin n → Fin 2) (ι : Fin n → ℤˣ) : Sym2 (Fin n) → ℂ :=
  Sym2.lift ⟨fun j j' ↦ signedPairWeight L M k η ι (min j j') (max j j'),
    fun j j' ↦ by dsimp only; rw [min_comm, max_comm]⟩

/-- `z ↦ z^ι` as a real-linear map. -/
def signConjCLM (ι : ℤˣ) : ℂ →L[ℝ] ℂ :=
  if ι = 1 then ContinuousLinearMap.id ℝ ℂ else Complex.conjCLE.toContinuousLinearMap

theorem signConjCLM_apply (ι : ℤˣ) (z : ℂ) : signConjCLM ι z = signConj ι z := by
  unfold signConjCLM signConj
  split_ifs <;> simp

theorem signedMode_eq_signConj (μ : (Fin d → ℤ) → Fin 2 → Ω → ℂ) (η : Fin 2) (ι : ℤˣ)
    (k : Fin d → ℤ) (ω : Ω) : signedMode μ η ι k ω = signConj ι (μ ((ι : ℤ) • k) η ω) := by
  rcases Int.units_eq_one_or ι with rfl | rfl <;> simp [signedMode, signConj]

variable {L : ℝ} {μ : (Fin d → ℤ) → Fin 2 → Ω → ℂ} {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ}

namespace IsGaussianInitialData

variable (h : IsGaussianInitialData P L μ M)
include h

theorem integral_signedMode (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ) :
    ∫ ω, signedMode μ η ι k ω ∂P = 0 := by
  unfold signedMode
  split_ifs
  · exact h.integral_eq_zero k η
  · rw [integral_conj, h.integral_eq_zero, map_zero]

/-- Finitely many signed modes are jointly Gaussian. -/
theorem hasGaussianLaw_signedModes {J : Type*} [Finite J] (k : J → Fin d → ℤ) (η : J → Fin 2)
    (ι : J → ℤˣ) :
    HasGaussianLaw (fun ω j ↦ signedMode μ (η j) (ι j) (k j) ω) P := by
  classical
  have := Fintype.ofFinite J
  set K : Finset (Fin d → ℤ) := univ.image fun j ↦ (ι j : ℤ) • k j
  have hmem : ∀ j, (ι j : ℤ) • k j ∈ K := fun j ↦ mem_image_of_mem _ (mem_univ j)
  have hG : HasGaussianLaw (fun ω (q : K) η ↦ μ q.1 η ω) P :=
    iIndepFun.hasGaussianLaw (X := fun (q : K) ω η ↦ μ q.1 η ω)
      (fun q ↦ h.hasGaussianLaw q.1) (h.indep.precomp Subtype.val_injective)
  let Λ : (K → Fin 2 → ℂ) →L[ℝ] (J → ℂ) := ContinuousLinearMap.pi fun j ↦
    (signConjCLM (ι j)).comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ)
      (η j)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K ↦ Fin 2 → ℂ)
        ⟨_, hmem j⟩))
  convert hG.map_fun Λ using 1
  funext ω
  funext j
  simp [Λ, signConjCLM_apply, signedMode_eq_signConj]

/-- The signed covariance, in the notation of `signedPairWeight`. -/
theorem integral_signedMode_mul_eq {J : Type*} (k : J → Fin d → ℤ) (η : J → Fin 2)
    (ι : J → ℤˣ) (j j' : J) :
    ∫ ω, signedMode μ (η j) (ι j) (k j) ω * signedMode μ (η j') (ι j') (k j') ω ∂P =
      signedPairWeight L M k η ι j j' :=
  h.integral_signedMode_mul _ _ _ _ _ _

/-- The pair weight does not depend on the orientation of the pair. -/
theorem signedPairWeight_comm {J : Type*} (k : J → Fin d → ℤ) (η : J → Fin 2)
    (ι : J → ℤˣ) (j j' : J) :
    signedPairWeight L M k η ι j j' = signedPairWeight L M k η ι j' j := by
  rw [← h.integral_signedMode_mul_eq, ← h.integral_signedMode_mul_eq]
  simp only [mul_comm]

/-- Isserlis' theorem for signed modes indexed by an arbitrary finite type, with the
(orientation-independent) pair weights. -/
theorem integral_prod_signedMode {J : Type*} [Finite J] (k : J → Fin d → ℤ) (η : J → Fin 2)
    (ι : J → ℤˣ) (s : Finset J) :
    ∫ ω, ∏ j ∈ s, signedMode μ (η j) (ι j) (k j) ω ∂P =
      ∑ pa ∈ pairings s, ∏ e ∈ pa,
        Sym2.lift ⟨signedPairWeight L M k η ι, h.signedPairWeight_comm k η ι⟩ e := by
  rw [isserlis_complex (h.hasGaussianLaw_signedModes k η ι)
    (fun j ↦ h.integral_signedMode _ _ _) s]
  refine sum_congr rfl fun pa _ ↦ prod_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | h a b => simp only [Sym2.lift_mk, h.integral_signedMode_mul_eq]

/-- **Isserlis' theorem** (Lemma A.1, eq. (A.1)): for `k_j ∈ ℤ_L^d`, `η_j ∈ {0,1}` and
`ι_j ∈ {±}`,
`E[∏_j μ_{k_j}^{η_j,ι_j}] = ∑_𝒫 ∏_{{j,j'} ∈ 𝒫} δ_{ι_j+ι_{j'},0} δ_{k_j+k_{j'},0}
M^{η_j,η_{j'}}(ι_j k_j)^{ι_j}`, the sum running over the pairings of `{1,…,n}`; in each pair
`j < j'`. -/
theorem isserlis_signed {n : ℕ} (k : Fin n → Fin d → ℤ) (η : Fin n → Fin 2) (ι : Fin n → ℤˣ) :
    ∫ ω, ∏ j, signedMode μ (η j) (ι j) (k j) ω ∂P =
      ∑ pa ∈ pairings (univ : Finset (Fin n)), ∏ e ∈ pa, pairWeightSym L M k η ι e := by
  rw [isserlis_complex (h.hasGaussianLaw_signedModes k η ι)
    (fun j ↦ h.integral_signedMode _ _ _) univ]
  refine sum_congr rfl fun pa _ ↦ prod_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | h a b =>
  simp only [pairWeightSym, Sym2.lift_mk]
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab, max_eq_right hab, h.integral_signedMode_mul_eq]
  · rw [min_eq_right hab, max_eq_left hab, ← h.integral_signedMode_mul_eq]
    simp only [mul_comm]

end IsGaussianInitialData

end WaveTurbulence
