/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.Pairings
public import WaveTurbulence.GaussianMoments
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Order.Star.Real

/-!
# Isserlis' (Wick's) theorem for real Gaussian vectors

For a centred jointly Gaussian family `(X_i)_{i ∈ ι}` (finite `ι`) and a finite set `s ⊆ ι`,
`E[∏_{i ∈ s} X_i] = ∑_{𝒫 pairing of s} ∏_{{a,b} ∈ 𝒫} E[X_a X_b]` (`isserlis`).

Repeated variables are allowed: apply the theorem to the family indexed by positions.

Proof: Gaussian integration by parts in the form of the Wick recursion
`E[X_a ∏_{j ∈ S} X_j] = ∑_{b ∈ S} E[X_a X_b] E[∏_{j ∈ S, j ≠ b} X_j]` (`wick_step`). It is obtained
by writing `X_j = α_j X_a + Z_j` with `Z` independent of `X_a` (uncorrelated jointly Gaussian,
`HasGaussianLaw.indepFun_of_covariance_eval`), expanding, and using the Gaussian moment
recursion `E[X_a^{m+2}] = (m+1) E[X_a²] E[X_a^m]`. Induction with the pairing recursion
`sum_prod_pairings_eq` concludes.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace WaveTurbulence

/-! ### A combinatorial identity -/

theorem sum_powerset_card_mul {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (α : ι → R) (m : ℕ → R) (n : Finset ι → R) :
    ∑ T ∈ S.powerset, (T.card : R) * (∏ j ∈ T, α j) * m (T.card - 1) * n (S \ T) =
      ∑ b ∈ S, α b * ∑ T ∈ (S.erase b).powerset,
        (∏ j ∈ T, α j) * m T.card * n ((S.erase b) \ T) := by
  have step : ∀ T ∈ S.powerset, (T.card : R) * (∏ j ∈ T, α j) * m (T.card - 1) * n (S \ T) =
      ∑ b ∈ S, if b ∈ T then
        α b * ((∏ j ∈ T.erase b, α j) * m (T.erase b).card * n (S \ T)) else 0 := by
    intro T hT
    have hTS : T ⊆ S := mem_powerset.mp hT
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hTS]
    rw [sum_congr rfl (g := fun _ ↦ (∏ j ∈ T, α j) * m (T.card - 1) * n (S \ T)) fun b hb ↦ by
      rw [← mul_assoc, ← mul_assoc, mul_prod_erase T α hb, card_erase_of_mem hb]]
    rw [sum_const, nsmul_eq_mul]
    ring
  rw [sum_congr rfl step, sum_comm]
  refine sum_congr rfl fun b hb ↦ ?_
  have hnot : b ∉ S.erase b := notMem_erase b S
  rw [show S.powerset = (insert b (S.erase b)).powerset by rw [insert_erase hb],
    sum_powerset_insert hnot]
  have h1 : ∑ T ∈ (S.erase b).powerset, (if b ∈ T then
      α b * ((∏ j ∈ T.erase b, α j) * m (T.erase b).card * n (S \ T)) else 0) = 0 :=
    sum_eq_zero fun T hT ↦ ite_eq_right fun hbT ↦ hnot (mem_powerset.mp hT hbT)
  rw [h1, zero_add, mul_sum]
  refine sum_congr rfl fun T hT ↦ ?_
  have hbT : b ∉ T := fun h ↦ hnot (mem_powerset.mp hT h)
  rw [ite_eq_left (mem_insert_self b T), erase_insert hbT]
  congr 3
  ext x
  simp only [mem_sdiff, mem_insert, mem_erase, not_or]
  constructor
  · rintro ⟨hx, hxb, hxT⟩
    exact ⟨⟨hxb, hx⟩, hxT⟩
  · rintro ⟨⟨hxb, hx⟩, hxT⟩
    exact ⟨hx, hxb, hxT⟩

/-! ### The Wick recursion -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ι : Type*} [Finite ι]
  [DecidableEq ι]

section Wick

variable {X : ι → Ω → ℝ}

/-- The residual `Z_j = X_j - α_j X_a`. -/
def gaussResid (X : ι → Ω → ℝ) (a : ι) (α : ι → ℝ) (j : ι) (ω : Ω) : ℝ := X j ω - α j * X a ω

omit [Finite ι] [DecidableEq ι] in
theorem integrable_gaussPoly [Fintype ι] (hX : HasGaussianLaw (fun ω i ↦ X i ω) P) {F : (ι → ℝ) → ℝ}
    (hFc : Continuous F) (hF : PolyBounded F) : Integrable (fun ω ↦ F (fun i ↦ X i ω)) P :=
  integrable_comp_of_polyBounded hX hFc hF

omit [DecidableEq ι] in
theorem integrable_pow_mul_prod_resid (hX : HasGaussianLaw (fun ω i ↦ X i ω) P) (a : ι)
    (α : ι → ℝ) (k : ℕ) (V : Finset ι) :
    Integrable (fun ω ↦ X a ω ^ k * ∏ j ∈ V, gaussResid X a α j ω) P := by
  have := Fintype.ofFinite ι
  have hF : PolyBounded (fun x : ι → ℝ ↦ x a ^ k * ∏ j ∈ V, (x j - α j * x a)) :=
    ((PolyBounded.coord a).pow k).mul (PolyBounded.prod V fun j _ ↦
      (PolyBounded.coord j).sub ((PolyBounded.coord a).const_mul (α j)))
  exact integrable_gaussPoly hX (by fun_prop) hF

omit [DecidableEq ι] in
theorem hasGaussianLaw_pair_resid (hX : HasGaussianLaw (fun ω i ↦ X i ω) P) (a : ι)
    (α : ι → ℝ) :
    HasGaussianLaw (fun ω ↦ ((fun _ : Unit ↦ X a ω), fun j ↦ gaussResid X a α j ω)) P := by
  have := Fintype.ofFinite ι
  let L : (ι → ℝ) →L[ℝ] (Unit → ℝ) × (ι → ℝ) :=
    (ContinuousLinearMap.pi fun _ : Unit ↦ ContinuousLinearMap.proj a).prod
      (ContinuousLinearMap.pi fun j ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j -
          α j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) a)
  have h := hX.map_fun L
  convert h using 1
  funext ω
  refine Prod.ext ?_ ?_ <;> funext j <;> simp [L, gaussResid]

variable (hX : HasGaussianLaw (fun ω i ↦ X i ω) P) (hcent : ∀ i, ∫ ω, X i ω ∂P = 0)
include hX hcent

omit [DecidableEq ι] in
theorem integral_gaussResid (a : ι) (α : ι → ℝ) (j : ι) : ∫ ω, gaussResid X a α j ω ∂P = 0 := by
  have := Fintype.ofFinite ι
  have hj : Integrable (X j) P := by
    simpa using integrable_gaussPoly hX (F := fun x ↦ x j) (continuous_apply j)
      (PolyBounded.coord j)
  have ha : Integrable (X a) P := by
    simpa using integrable_gaussPoly hX (F := fun x ↦ x a) (continuous_apply a)
      (PolyBounded.coord a)
  simp only [gaussResid]
  rw [integral_sub hj (ha.const_mul (α j)), integral_const_mul, hcent j, hcent a]
  ring

omit [DecidableEq ι] in
/-- Moments of `X_a`: `E[X_a^{m+2}] = (m+1) E[X_a²] E[X_a^m]`. -/
theorem moment_add_two (a : ι) (m : ℕ) :
    ∫ ω, X a ω ^ (m + 2) ∂P = (m + 1) * (∫ ω, X a ω ^ 2 ∂P) * ∫ ω, X a ω ^ m ∂P := by
  have := Fintype.ofFinite ι
  have hXa : HasGaussianLaw (X a) P := by
    simpa using hX.map_fun (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) a)
  exact integral_pow_add_two_of_hasGaussianLaw hXa (hcent a) m

omit [DecidableEq ι] in
theorem covariance_resid_eq_zero (a : ι) (j : ι) :
    cov[X a, gaussResid X a (fun j ↦ (∫ ω, X a ω * X j ω ∂P) / ∫ ω, X a ω ^ 2 ∂P) j; P] = 0 := by
  have := Fintype.ofFinite ι
  set v := ∫ ω, X a ω ^ 2 ∂P with hv
  set c := ∫ ω, X a ω * X j ω ∂P with hc
  rw [covariance, hcent a,
    integral_gaussResid hX hcent a (fun j ↦ (∫ ω, X a ω * X j ω ∂P) / v) j]
  simp only [sub_zero, gaussResid, mul_sub]
  have h1 : Integrable (fun ω ↦ X a ω * X j ω) P :=
    integrable_gaussPoly hX (F := fun x ↦ x a * x j) (by fun_prop)
      ((PolyBounded.coord a).mul (PolyBounded.coord j))
  have h2 : Integrable (fun ω ↦ X a ω * (c / v * X a ω)) P :=
    integrable_gaussPoly hX (F := fun x ↦ x a * (c / v * x a)) (by fun_prop)
      ((PolyBounded.coord a).mul ((PolyBounded.coord a).const_mul _))
  rw [integral_sub h1 h2]
  have h3 : ∫ ω, X a ω * (c / v * X a ω) ∂P = c / v * v := by
    rw [hv, ← integral_const_mul]
    congr 1
    ext ω
    ring
  rw [h3, ← hc]
  rcases eq_or_ne v 0 with h0 | h0
  · rw [h0, div_zero, zero_mul, sub_zero]
    -- `E[X_a²] = 0` forces `E[X_a X_j] = 0`
    have hsq : (fun ω ↦ X a ω ^ 2) =ᵐ[P] 0 := by
      have hint : Integrable (fun ω ↦ X a ω ^ 2) P :=
        integrable_gaussPoly hX (F := fun x ↦ x a ^ 2) (by fun_prop) ((PolyBounded.coord a).pow 2)
      exact (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg _) hint).mp (hv ▸ h0)
    rw [hc]
    refine integral_eq_zero_of_ae (hsq.mono fun ω hω ↦ ?_)
    simp only [Pi.zero_apply, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true]
      at hω ⊢
    rw [hω, zero_mul]
  · field_simp
    ring

/-- **Wick recursion** (Gaussian integration by parts). -/
theorem wick_step (a : ι) (S : Finset ι) :
    ∫ ω, X a ω * ∏ j ∈ S, X j ω ∂P =
      ∑ b ∈ S, (∫ ω, X a ω * X b ω ∂P) * ∫ ω, ∏ j ∈ S.erase b, X j ω ∂P := by
  have := Fintype.ofFinite ι
  set v := ∫ ω, X a ω ^ 2 ∂P with hv
  set α : ι → ℝ := fun j ↦ (∫ ω, X a ω * X j ω ∂P) / v with hα
  set Z := gaussResid X a α with hZ
  set M : ℕ → ℝ := fun n ↦ ∫ ω, X a ω ^ n ∂P with hM
  set N : Finset ι → ℝ := fun V ↦ ∫ ω, ∏ j ∈ V, Z j ω ∂P with hN
  -- independence of `X_a` and the residuals
  have hind : IndepFun (fun ω (_ : Unit) ↦ X a ω) (fun ω j ↦ Z j ω) P :=
    HasGaussianLaw.indepFun_of_covariance_eval (X := fun (_ : Unit) ↦ X a) (Y := Z)
      (hasGaussianLaw_pair_resid hX a α) fun _ j ↦ covariance_resid_eq_zero hX hcent a j
  have hfact : ∀ (k : ℕ) (V : Finset ι),
      ∫ ω, X a ω ^ k * ∏ j ∈ V, Z j ω ∂P = M k * N V := by
    intro k V
    have h := (hind.comp (φ := fun u : Unit → ℝ ↦ u () ^ k) (ψ := fun z : ι → ℝ ↦ ∏ j ∈ V, z j)
      (by fun_prop) (by fun_prop)).integral_mul_eq_mul_integral
        (by
          have := integrable_gaussPoly hX (F := fun x ↦ x a ^ k) (by fun_prop)
            ((PolyBounded.coord a).pow k)
          exact this.aestronglyMeasurable)
        (by
          have := integrable_pow_mul_prod_resid hX a α 0 V
          simp only [pow_zero, one_mul] at this
          exact this.aestronglyMeasurable)
    simpa [Function.comp_def] using h
  -- expansion of `E[X_a^k ∏_{j ∈ U} X_j]`
  have hexp : ∀ (k : ℕ) (U : Finset ι), ∫ ω, X a ω ^ k * ∏ j ∈ U, X j ω ∂P =
      ∑ T ∈ U.powerset, (∏ j ∈ T, α j) * M (T.card + k) * N (U \ T) := by
    intro k U
    have hpt : ∀ ω, X a ω ^ k * ∏ j ∈ U, X j ω = ∑ T ∈ U.powerset,
        (∏ j ∈ T, α j) * (X a ω ^ (T.card + k) * ∏ j ∈ U \ T, Z j ω) := by
      intro ω
      have hX' : ∀ j, X j ω = α j * X a ω + Z j ω := fun j ↦ by simp [hZ, gaussResid]
      rw [Finset.prod_congr rfl fun j _ ↦ hX' j, prod_add, mul_sum]
      refine sum_congr rfl fun T _ ↦ ?_
      rw [prod_mul_distrib, prod_const, pow_add]
      ring
    simp_rw [hpt]
    rw [integral_finsetSum _ fun T _ ↦
      (integrable_pow_mul_prod_resid hX a α _ _).const_mul _]
    refine sum_congr rfl fun T _ ↦ ?_
    rw [integral_const_mul, hfact]
    ring
  -- the moment recursion in the form needed
  have hmom : ∀ T : Finset ι, M (T.card + 1) = (T.card : ℝ) * v * M (T.card - 1) := by
    intro T
    rcases Nat.eq_zero_or_pos T.card with h | h
    · rw [h]
      simp [hM, hcent a]
    · obtain ⟨n, hn⟩ : ∃ n, T.card = n + 1 := ⟨T.card - 1, by omega⟩
      rw [hn, show n + 1 + 1 = n + 2 by ring, Nat.add_sub_cancel]
      simp only [hM]
      rw [moment_add_two hX hcent a n]
      push_cast
      ring
  -- LHS
  have hL : ∫ ω, X a ω * ∏ j ∈ S, X j ω ∂P =
      v * ∑ T ∈ S.powerset, (T.card : ℝ) * (∏ j ∈ T, α j) * M (T.card - 1) * N (S \ T) := by
    have := hexp 1 S
    simp only [pow_one] at this
    rw [this, mul_sum]
    refine sum_congr rfl fun T _ ↦ ?_
    rw [hmom T]
    ring
  -- RHS
  have hR : ∀ b ∈ S, (∫ ω, X a ω * X b ω ∂P) * ∫ ω, ∏ j ∈ S.erase b, X j ω ∂P =
      v * (α b * ∑ T ∈ (S.erase b).powerset, (∏ j ∈ T, α j) * M T.card * N ((S.erase b) \ T)) := by
    intro b _
    have := hexp 0 (S.erase b)
    simp only [pow_zero, one_mul, add_zero] at this
    rw [this]
    rcases eq_or_ne v 0 with h0 | h0
    · -- degenerate case: `E[X_a X_b] = 0`
      have hcov := covariance_resid_eq_zero hX hcent a b
      have hc0 : ∫ ω, X a ω * X b ω ∂P = 0 := by
        rw [covariance, hcent a, integral_gaussResid hX hcent a _ b] at hcov
        simp only [sub_zero, gaussResid, ← hv, h0, div_zero, zero_mul] at hcov
        exact hcov
      rw [hc0, h0]
      ring
    · simp only [hα]
      field_simp
  rw [hL, sum_congr rfl hR, ← mul_sum, sum_powerset_card_mul]

omit [DecidableEq ι] in
/-- **Isserlis' theorem** (Wick's theorem) for a centred real Gaussian family:
`E[∏_{i ∈ s} X_i] = ∑_{𝒫 pairing of s} ∏_{{a,b} ∈ 𝒫} E[X_a X_b]`. -/
theorem isserlis (s : Finset ι) :
    ∫ ω, ∏ i ∈ s, X i ω ∂P =
      ∑ pa ∈ pairings s, ∏ e ∈ pa, Sym2.lift
        ⟨fun a b ↦ ∫ ω, X a ω * X b ω ∂P, fun a b ↦ by simp only [mul_comm]⟩ e := by
  classical
  have := hX.isProbabilityMeasure
  induction s using Finset.strongInduction with
  | H s ih =>
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp [pairings_empty]
  · rw [sum_prod_pairings_eq ha]
    rw [show (fun ω ↦ ∏ i ∈ s, X i ω) = fun ω ↦ X a ω * ∏ i ∈ s.erase a, X i ω from
      funext fun ω ↦ (mul_prod_erase s (fun i ↦ X i ω) ha).symm]
    rw [wick_step hX hcent a (s.erase a)]
    refine sum_congr rfl fun b hb ↦ ?_
    rw [Sym2.lift_mk, ih _ ((erase_ssubset hb).trans (erase_ssubset ha))]

end Wick

end WaveTurbulence
