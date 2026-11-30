/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.FlowerXBridge
public import WaveTurbulence.FlowerXSolution
public import WaveTurbulence.NeumannInverse
public import WaveTurbulence.IntegralGronwall

/-!
# Deterministic core of Proposition 3.26 (microscopic well-posedness)

This file carries out the proof of Proposition 3.26 for one sample. Everything here is
deterministic: the data `fIni` with its support condition `hz`, the truncation `N` and the horizon
`T` are fixed, and the two input estimates of eq. (3.77) are hypotheses.

* `contrAux_isUnit_one_sub`, `contrAux_isUnit_one_sub_of_pow_le`: the Neumann inversion of `Id - 𝓛`,
  eq. (3.78).
* `contrAux_norm_tildeCX_le`, `contrAux_norm_duhamelX_le`: eq. (3.42) on `𝒳²` and the interval
  length.
* `contrAux_flowerForcingX_eq`, `norm_flowerForcingX_le`: the forcing `𝒲` in the form of
  eq. (3.47), and its bound, eq. (3.79).
* `contrAux_norm_flowerRemainderX_le`, `norm_flowerRemainderX_sub_le`: the bound and the
  Lipschitz bound of the remainder `𝓡` of eq. (3.47).
* `contrAux_isIPSolutionX_eq`: uniqueness in `𝒳²` by Grönwall.
* `contrAux_microPsi_eq_iff`: the fixed points of `Ψ` (eq. (3.76)) are the remainders.
* `flowerContraction_core`: ball invariance (eq. (3.82)), the contraction (eq. (3.81)) and the
  conclusion of Proposition 3.26 for one sample.

Helpers carry the prefix `contrAux_`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal ComplexConjugate
open MeasureTheory Set

set_option autoImplicit false

namespace WaveTurbulence

open Torus Sobolev

/-! ## Generic lemmas -/

section Generic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Neumann inversion for bounded operators on a real Banach space (any `X`, trivial or not). -/
theorem contrAux_isUnit_one_sub [CompleteSpace X] {A : X →L[ℝ] X} {N : ℕ} (h : ‖A ^ N‖ < 1) :
    IsUnit (1 - A) ∧
      ‖Ring.inverse (1 - A)‖ ≤ (∑ j ∈ Finset.range N, ‖A ^ j‖) * (1 - ‖A ^ N‖)⁻¹ := by
  rcases subsingleton_or_nontrivial X with hX | hX
  · have : Subsingleton (X →L[ℝ] X) :=
      ⟨fun f g ↦ ContinuousLinearMap.ext fun x ↦ Subsingleton.elim _ _⟩
    refine ⟨isUnit_of_subsingleton _, ?_⟩
    rw [Subsingleton.elim (Ring.inverse (1 - A)) 0, norm_zero]
    exact mul_nonneg (Finset.sum_nonneg fun j _ ↦ norm_nonneg _) (inv_nonneg.2 (by linarith))
  · exact isUnit_one_sub_of_norm_pow_lt_one h

theorem contrAux_sum_pow_le_two {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) (n : ℕ) :
    ∑ j ∈ Finset.range n, q ^ j ≤ 2 := by
  calc ∑ j ∈ Finset.range n, q ^ j ≤ ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j :=
        Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ hq0 hq j
    _ ≤ 2 := sum_geometric_two_le n

/-- **Inversion of `Id - 𝓛`** (eq. (3.78)): from `‖𝓛^m‖ ≤ C_L q^m`
(`1 ≤ m ≤ N`), `q ≤ 1/2` and `C_L q^N ≤ 1/2`, `Id - 𝓛` is invertible with
`‖(Id - 𝓛)^{-1}‖ ≤ 2 (1 + C_L)`. -/
theorem contrAux_isUnit_one_sub_of_pow_le [CompleteSpace X] {A : X →L[ℝ] X} {N : ℕ} (hN : 1 ≤ N)
    {CL q : ℝ} (hCL : 0 ≤ CL) (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2)
    (hpow : ∀ m, 1 ≤ m → m ≤ N → ‖A ^ m‖ ≤ CL * q ^ m) (hLN : CL * q ^ N ≤ 1 / 2) :
    IsUnit (1 - A) ∧ ‖Ring.inverse (1 - A)‖ ≤ 2 * (1 + CL) := by
  have hN' : ‖A ^ N‖ ≤ 1 / 2 := (hpow N hN le_rfl).trans hLN
  obtain ⟨hU, hinv⟩ := contrAux_isUnit_one_sub (A := A) (N := N) (by linarith)
  refine ⟨hU, hinv.trans ?_⟩
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hsum : ∑ j ∈ Finset.range (M + 1), ‖A ^ j‖ ≤ 1 + CL := by
    rw [Finset.sum_range_succ']
    have h0 : ‖A ^ 0‖ ≤ 1 := by
      rw [pow_zero]
      exact ContinuousLinearMap.norm_id_le
    have h1 : ∑ j ∈ Finset.range M, ‖A ^ (j + 1)‖ ≤ CL := by
      calc ∑ j ∈ Finset.range M, ‖A ^ (j + 1)‖ ≤ ∑ j ∈ Finset.range M, CL * q ^ (j + 1) :=
            Finset.sum_le_sum fun j hj ↦ hpow (j + 1) (by omega)
              (by have := Finset.mem_range.1 hj; omega)
        _ = CL * q * ∑ j ∈ Finset.range M, q ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
        _ ≤ CL * (1 / 2) * 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hq hCL) (contrAux_sum_pow_le_two hq0 hq M)
              (Finset.sum_nonneg fun j _ ↦ pow_nonneg hq0 j) (by positivity)
        _ = CL := by ring
    linarith
  have hinv2 : (1 - ‖A ^ (M + 1)‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  calc (∑ j ∈ Finset.range (M + 1), ‖A ^ j‖) * (1 - ‖A ^ (M + 1)‖)⁻¹
      ≤ (1 + CL) * 2 :=
        mul_le_mul hsum hinv2 (inv_nonneg.2 (by linarith)) (by linarith)
    _ = 2 * (1 + CL) := by ring

set_option linter.unusedVariables false in
/-- A product over `Fin 5` with two distinguished factors. -/
theorem contrAux_prod_le_two (f : Fin 5 → ℝ) (hf : ∀ l, 0 ≤ f l) {i j : Fin 5} (hij : i ≠ j)
    {a b c : ℝ} (hi : f i ≤ a) (hj : f j ≤ b) (hc : ∀ l, l ≠ i → l ≠ j → f l ≤ c)
    (hb : 0 ≤ b) (hc0 : 0 ≤ c) :
    ∏ l, f l ≤ a * b * c ^ 3 := by
  have hj' : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) f hj']
  have hcard : ((Finset.univ.erase i).erase j).card = 3 := by
    rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp
  have hrest : ∏ l ∈ (Finset.univ.erase i).erase j, f l ≤ c ^ 3 := by
    rw [← hcard, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun l _ ↦ hf l) fun l hl ↦ ?_
    obtain ⟨hlj, hl'⟩ := Finset.mem_erase.1 hl
    exact hc l (Finset.mem_erase.1 hl').1 hlj
  have hr0 : 0 ≤ ∏ l ∈ (Finset.univ.erase i).erase j, f l := Finset.prod_nonneg fun l _ ↦ hf l
  calc f i * (f j * ∏ l ∈ (Finset.univ.erase i).erase j, f l) ≤ a * (b * c ^ 3) := by
        refine mul_le_mul hi (mul_le_mul hj hrest hr0 hb) (mul_nonneg (hf j) hr0)
          ((hf i).trans hi)
    _ = a * b * c ^ 3 := by ring

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- A quintic term with at least two slots `v` (positions `i ≠ j`) and the others `F`:
`‖f(…)‖ ≤ ‖f‖ r² (‖F‖ + r)³` for `‖v‖ ≤ r`. -/
theorem contrAux_norm_slot_le (f : ContinuousMultilinearMap ℝ (fun _ : Fin 5 ↦ E) G)
    (p : Fin 5 → Prop) [DecidablePred p] {i j : Fin 5} (hij : i ≠ j) (hi : p i) (hj : p j)
    (F v : E) {r : ℝ} (hv : ‖v‖ ≤ r) :
    ‖f (fun l ↦ if p l then v else F)‖ ≤ ‖f‖ * (r * r * (‖F‖ + r) ^ 3) := by
  have hr : 0 ≤ r := (norm_nonneg v).trans hv
  refine (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg f))
  refine contrAux_prod_le_two _ (fun l ↦ norm_nonneg _) hij ?_ ?_ (fun l _ _ ↦ ?_) hr
    (by positivity)
  · simp only [ite_eq_left hi]; exact hv
  · simp only [ite_eq_left hj]; exact hv
  · split_ifs
    · linarith [norm_nonneg F]
    · linarith

/-- The Lipschitz form: `‖f(…v…) - f(…w…)‖ ≤ 5 ‖f‖ r (‖F‖ + r)³ ‖v - w‖`. -/
theorem contrAux_norm_slot_sub_le (f : ContinuousMultilinearMap ℝ (fun _ : Fin 5 ↦ E) G)
    (p : Fin 5 → Prop) [DecidablePred p] {i j : Fin 5} (hij : i ≠ j) (hi : p i) (hj : p j)
    (F v w : E) {r : ℝ} (hv : ‖v‖ ≤ r) (hw : ‖w‖ ≤ r) :
    ‖f (fun l ↦ if p l then v else F) - f (fun l ↦ if p l then w else F)‖ ≤
      ‖f‖ * (5 * (r * (‖F‖ + r) ^ 3)) * ‖v - w‖ := by
  have hr : 0 ≤ r := (norm_nonneg v).trans hv
  set m₁ : Fin 5 → E := fun l ↦ if p l then v else F
  set m₂ : Fin 5 → E := fun l ↦ if p l then w else F
  refine (f.norm_image_sub_le' m₁ m₂).trans ?_
  have hterm : ∀ a : Fin 5, ∏ b, (if b = a then ‖m₁ a - m₂ a‖ else max ‖m₁ b‖ ‖m₂ b‖) ≤
      ‖v - w‖ * r * (‖F‖ + r) ^ 3 := by
    intro a
    by_cases ha : p a
    · obtain ⟨b, hba, hb⟩ : ∃ b, b ≠ a ∧ p b := by
        by_cases hai : a = i
        · exact ⟨j, fun h ↦ hij (hai.symm.trans h.symm), hj⟩
        · exact ⟨i, Ne.symm hai, hi⟩
      refine contrAux_prod_le_two _ (fun l ↦ ?_) hba.symm ?_ ?_ (fun l hla hlb ↦ ?_) hr
        (by positivity)
      · split_ifs <;> positivity
      · simp only [ite_true, m₁, m₂, ite_eq_left ha]; exact le_rfl
      · simp only [ite_eq_right hba, m₁, m₂, ite_eq_left hb]; exact max_le hv hw
      · simp only [ite_eq_right hla, m₁, m₂]
        split_ifs
        · exact max_le (by linarith [norm_nonneg F]) (by linarith [norm_nonneg F])
        · exact max_le (by linarith) (by linarith)
    · have h0 : ∏ b, (if b = a then ‖m₁ a - m₂ a‖ else max ‖m₁ b‖ ‖m₂ b‖) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ a) (by simp [m₁, m₂, ite_eq_right ha])
      rw [h0]
      positivity
  calc ‖f‖ * ∑ a, ∏ b, (if b = a then ‖m₁ a - m₂ a‖ else max ‖m₁ b‖ ‖m₂ b‖)
      ≤ ‖f‖ * ∑ _a : Fin 5, ‖v - w‖ * r * (‖F‖ + r) ^ 3 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ hterm a) (norm_nonneg f)
    _ = ‖f‖ * (5 * (r * (‖F‖ + r) ^ 3)) * ‖v - w‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

set_option linter.unusedSectionVars false in
/-- `‖∑_{x ∈ s} f x‖ ≤ |s| B` for termwise bounds `B`. -/
theorem contrAux_norm_sum_le {ι' : Type*} (s : Finset ι') (f : ι' → E) {B : ℝ}
    (hB : ∀ x ∈ s, ‖f x‖ ≤ B) : ‖∑ x ∈ s, f x‖ ≤ s.card * B :=
  (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hB).trans_eq (nsmul_eq_mul _ _))

set_option linter.unusedSectionVars false in
/-- **Banach fixed point** on a closed ball, with uniqueness in the ball. -/
theorem contrAux_exists_fixedPoint [CompleteSpace X] (Ψ : X → X) {r K : ℝ} (hK0 : 0 ≤ K)
    (hK : K < 1) (hr : 0 ≤ r) (hmaps : MapsTo Ψ (Metric.closedBall 0 r) (Metric.closedBall 0 r))
    (hlip : ∀ v ∈ Metric.closedBall (0 : X) r, ∀ w ∈ Metric.closedBall (0 : X) r,
      ‖Ψ v - Ψ w‖ ≤ K * ‖v - w‖) :
    ∃ v ∈ Metric.closedBall (0 : X) r, Ψ v = v ∧
      ∀ w ∈ Metric.closedBall (0 : X) r, Ψ w = w → w = v := by
  have hcon : ContractingWith K.toNNReal (hmaps.restrict Ψ _ _) := by
    refine ⟨by rw [Real.toNNReal_lt_one]; exact hK, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [Real.coe_toNNReal _ hK0]
    simp only [MapsTo.restrict, Subtype.dist_eq, dist_eq_norm]
    exact hlip x x.2 y y.2
  obtain ⟨v, hv, hfix, -⟩ := hcon.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hmaps
    (Metric.mem_closedBall_self hr) (edist_ne_top _ _)
  refine ⟨v, hv, hfix, fun w hw hwfix ↦ ?_⟩
  have h := hlip w hw v hv
  rw [hwfix, hfix] at h
  have : ‖w - v‖ ≤ 0 := by nlinarith [norm_nonneg (w - v)]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

end Generic

/-! ## Estimates on `𝒳²` -/

section PathPairEstimates

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {s : ℝ} {hs : (d : ℝ) / 2 < s}
variable (ε : ℝ) (Q : Fin 2 → Multiplier d)

theorem contrAux_norm_apply_le {T : ℝ} (g : PathPair d L s hs T) (η : Fin 2) (t : Icc (0 : ℝ) T) :
    ‖g η t‖ ≤ ‖g‖ :=
  ((g η).norm_coe_le_norm t).trans (norm_le_pi_norm g η)

/-- A bound on `𝒳²` from pointwise bounds. -/
theorem contrAux_norm_le_of_forall {T : ℝ} (g : PathPair d L s hs T) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ (η : Fin 2) (t : Icc (0 : ℝ) T), ‖g η t‖ ≤ B) : ‖g‖ ≤ B :=
  (pi_norm_le_iff_of_nonneg hB).2 fun η ↦ (ContinuousMap.norm_le _ hB).2 (h η)

/-- **Eq. (3.42) on `𝒳²`**: a pointwise bound
`‖C^{η,+}(t, f)‖ ≤ C ∏ ‖f_i‖` gives `‖\tilde C(u₁,…,u₅)‖_{𝒳²} ≤ C ∏ ‖u_i‖_{𝒳²}`. -/
theorem contrAux_norm_tildeCX_le {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (η : Fin 2) (t : ℝ) (f : Fin 5 → Sobolev d L s hs),
      ‖signedOperatorHs ε Q η 1 t f‖ ≤ C * ∏ i, ‖f i‖) {T : ℝ} :
    ‖tildeCX (L := L) (hs := hs) ε Q T‖ ≤ C := by
  refine ContinuousMultilinearMap.opNorm_le_bound hC0 fun u ↦ ?_
  refine contrAux_norm_le_of_forall _ (by positivity) fun η t ↦ ?_
  rw [tildeCX_apply]
  refine (hC η t _).trans (mul_le_mul_of_nonneg_left ?_ hC0)
  refine Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ ?_
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, norm_conjugate] <;>
    exact contrAux_norm_apply_le _ _ _

/-- The Duhamel operator on `𝒳²` has norm at most the interval length. -/
theorem contrAux_norm_duhamelX_le {T : ℝ} (hT : 0 ≤ T) (g : PathPair d L s hs T) :
    ‖duhamelX T g‖ ≤ T * ‖g‖ := by
  refine contrAux_norm_le_of_forall _ (by positivity) fun η t ↦ ?_
  change ‖duhamelFun (g η) t‖ ≤ T * ‖g‖
  exact (norm_duhamelFun_le (g η) t).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm g η) hT)

/-! ### The nonlinear remainder -/

/-- The two `v`-slots of `𝓡³`'s term `i` (positions `≠ i`). -/
theorem contrAux_exists_two_ne (i : Fin 5) : ∃ a b : Fin 5, a ≠ b ∧ a ≠ i ∧ b ≠ i := by
  fin_cases i
  · exact ⟨1, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩

theorem contrAux_update_eq_ite {α : Type*} (i : Fin 5) (v F : α) :
    Function.update (fun _ : Fin 5 ↦ v) i F = fun l ↦ if l ≠ i then v else F := by
  funext l
  by_cases h : l = i
  · subst h; simp
  · simp [h]

set_option linter.unusedVariables false in
theorem contrAux_const_eq_ite {α : Type*} (v F : α) :
    (fun _ : Fin 5 ↦ v) = fun l ↦ if True then v else F :=
  funext fun _ ↦ (ite_eq_left trivial).symm

/-- The integrand of `𝓡` as a sum of quintic terms. -/
def contrAux_remInt {T : ℝ} (F v : PathPair d L s hs T) : PathPair d L s hs T :=
  (∑ i : Fin 5, ∑ j ∈ Finset.Ioi i,
    tildeCX ε Q T fun l ↦ if l = i ∨ l = j then v else F) +
  (∑ i : Fin 5, ∑ j ∈ Finset.Ioi i, ∑ k ∈ Finset.Ioi j,
    tildeCX ε Q T fun l ↦ if l = i ∨ l = j ∨ l = k then v else F) +
  (∑ i : Fin 5, tildeCX ε Q T (Function.update (fun _ ↦ v) i F)) +
  tildeCX ε Q T fun _ ↦ v

theorem contrAux_flowerRemainderX_eq {T : ℝ} (F v : PathPair d L s hs T) :
    flowerRemainderX ε Q F v = duhamelX T (contrAux_remInt ε Q F v) := by
  simp only [flowerRemainderX, flowerRemainder1X, flowerRemainder2X, flowerRemainder3X,
    flowerRemainder4X, contrAux_remInt, map_add]

theorem contrAux_card_Ioi_le (i : Fin 5) : ((Finset.Ioi i).card : ℝ) ≤ 5 := by
  have := Finset.card_le_univ (Finset.Ioi i)
  rw [Fintype.card_fin] at this
  exact_mod_cast this

/-- A double/triple sum over `Fin 5` of terms bounded by `B`. -/
theorem contrAux_norm_sum2_le {T : ℝ} (f : Fin 5 → Fin 5 → PathPair d L s hs T) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ i, ∀ j ∈ Finset.Ioi i, ‖f i j‖ ≤ B) :
    ‖∑ i : Fin 5, ∑ j ∈ Finset.Ioi i, f i j‖ ≤ 25 * B := by
  refine (contrAux_norm_sum_le _ _ (B := 5 * B) fun i _ ↦ ?_).trans ?_
  · exact (contrAux_norm_sum_le _ _ (hB i)).trans
      (mul_le_mul_of_nonneg_right (contrAux_card_Ioi_le i) hB0)
  · simp only [Finset.card_univ, Fintype.card_fin]; norm_num; linarith

theorem contrAux_norm_sum3_le {T : ℝ} (f : Fin 5 → Fin 5 → Fin 5 → PathPair d L s hs T) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ i, ∀ j ∈ Finset.Ioi i, ∀ k ∈ Finset.Ioi j, ‖f i j k‖ ≤ B) :
    ‖∑ i : Fin 5, ∑ j ∈ Finset.Ioi i, ∑ k ∈ Finset.Ioi j, f i j k‖ ≤ 125 * B := by
  refine (contrAux_norm_sum_le _ _ (B := 25 * B) fun i _ ↦ ?_).trans ?_
  · refine (contrAux_norm_sum_le _ _ (B := 5 * B) fun j hj ↦ ?_).trans ?_
    · exact (contrAux_norm_sum_le _ _ (hB i j hj)).trans
        (mul_le_mul_of_nonneg_right (contrAux_card_Ioi_le j) hB0)
    · nlinarith [contrAux_card_Ioi_le i]
  · simp only [Finset.card_univ, Fintype.card_fin]; norm_num; linarith

theorem contrAux_norm_remInt_le {T : ℝ} (F v : PathPair d L s hs T) {r : ℝ} (hv : ‖v‖ ≤ r) :
    ‖contrAux_remInt ε Q F v‖ ≤
      ‖tildeCX (L := L) (hs := hs) ε Q T‖ * (156 * (r * r * (‖F‖ + r) ^ 3)) := by
  have hr : 0 ≤ r := (norm_nonneg v).trans hv
  set B := ‖tildeCX (L := L) (hs := hs) ε Q T‖ * (r * r * (‖F‖ + r) ^ 3) with hBdef
  have hB0 : 0 ≤ B := by positivity
  have h1 : ‖∑ i : Fin 5, ∑ j ∈ Finset.Ioi i,
      tildeCX ε Q T (fun l ↦ if l = i ∨ l = j then v else F)‖ ≤ 25 * B :=
    contrAux_norm_sum2_le _ hB0 fun i j hj ↦
      contrAux_norm_slot_le _ (fun l ↦ l = i ∨ l = j) (ne_of_lt (Finset.mem_Ioi.1 hj))
        (Or.inl rfl) (Or.inr rfl) F v hv
  have h2 : ‖∑ i : Fin 5, ∑ j ∈ Finset.Ioi i, ∑ k ∈ Finset.Ioi j,
      tildeCX ε Q T (fun l ↦ if l = i ∨ l = j ∨ l = k then v else F)‖ ≤ 125 * B :=
    contrAux_norm_sum3_le _ hB0 fun i j hj k _ ↦
      contrAux_norm_slot_le _ (fun l ↦ l = i ∨ l = j ∨ l = k) (ne_of_lt (Finset.mem_Ioi.1 hj))
        (Or.inl rfl) (Or.inr (Or.inl rfl)) F v hv
  have h3 : ‖∑ i : Fin 5, tildeCX ε Q T (Function.update (fun _ ↦ v) i F)‖ ≤ 5 * B := by
    refine (contrAux_norm_sum_le _ _ (B := B) fun i _ ↦ ?_).trans (by simp)
    obtain ⟨a, b, hab, ha, hb⟩ := contrAux_exists_two_ne i
    rw [contrAux_update_eq_ite]
    exact contrAux_norm_slot_le _ (fun l ↦ l ≠ i) hab ha hb F v hv
  have h4 : ‖tildeCX ε Q T (fun _ ↦ v)‖ ≤ B := by
    rw [contrAux_const_eq_ite v F]
    exact contrAux_norm_slot_le _ (fun _ ↦ True) (i := 0) (j := 1) (by decide) trivial trivial
      F v hv
  calc ‖contrAux_remInt ε Q F v‖ ≤ 25 * B + 125 * B + 5 * B + B := by
        unfold contrAux_remInt
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)) h4)
    _ = ‖tildeCX (L := L) (hs := hs) ε Q T‖ * (156 * (r * r * (‖F‖ + r) ^ 3)) := by rw [hBdef]; ring

theorem contrAux_norm_remInt_sub_le {T : ℝ} (F v w : PathPair d L s hs T) {r : ℝ} (hv : ‖v‖ ≤ r)
    (hw : ‖w‖ ≤ r) :
    ‖contrAux_remInt ε Q F v - contrAux_remInt ε Q F w‖ ≤
      ‖tildeCX (L := L) (hs := hs) ε Q T‖ * (780 * (r * (‖F‖ + r) ^ 3)) * ‖v - w‖ := by
  have hr : 0 ≤ r := (norm_nonneg v).trans hv
  set B := ‖tildeCX (L := L) (hs := hs) ε Q T‖ * (5 * (r * (‖F‖ + r) ^ 3)) * ‖v - w‖ with hBdef
  have hB0 : 0 ≤ B := by positivity
  have h1 : ‖(∑ i : Fin 5, ∑ j ∈ Finset.Ioi i,
      tildeCX ε Q T (fun l ↦ if l = i ∨ l = j then v else F)) -
      ∑ i : Fin 5, ∑ j ∈ Finset.Ioi i,
      tildeCX ε Q T (fun l ↦ if l = i ∨ l = j then w else F)‖ ≤ 25 * B := by
    simp only [← Finset.sum_sub_distrib]
    exact contrAux_norm_sum2_le _ hB0 fun i j hj ↦
      contrAux_norm_slot_sub_le _ (fun l ↦ l = i ∨ l = j) (ne_of_lt (Finset.mem_Ioi.1 hj))
        (Or.inl rfl) (Or.inr rfl) F v w hv hw
  have h2 : ‖(∑ i : Fin 5, ∑ j ∈ Finset.Ioi i, ∑ k ∈ Finset.Ioi j,
      tildeCX ε Q T (fun l ↦ if l = i ∨ l = j ∨ l = k then v else F)) -
      ∑ i : Fin 5, ∑ j ∈ Finset.Ioi i, ∑ k ∈ Finset.Ioi j,
      tildeCX ε Q T (fun l ↦ if l = i ∨ l = j ∨ l = k then w else F)‖ ≤ 125 * B := by
    simp only [← Finset.sum_sub_distrib]
    exact contrAux_norm_sum3_le _ hB0 fun i j hj k _ ↦
      contrAux_norm_slot_sub_le _ (fun l ↦ l = i ∨ l = j ∨ l = k) (ne_of_lt (Finset.mem_Ioi.1 hj))
        (Or.inl rfl) (Or.inr (Or.inl rfl)) F v w hv hw
  have h3 : ‖(∑ i : Fin 5, tildeCX ε Q T (Function.update (fun _ ↦ v) i F)) -
      ∑ i : Fin 5, tildeCX ε Q T (Function.update (fun _ ↦ w) i F)‖ ≤ 5 * B := by
    rw [← Finset.sum_sub_distrib]
    refine (contrAux_norm_sum_le _ _ (B := B) fun i _ ↦ ?_).trans (by simp)
    obtain ⟨a, b, hab, ha, hb⟩ := contrAux_exists_two_ne i
    rw [contrAux_update_eq_ite, contrAux_update_eq_ite]
    exact contrAux_norm_slot_sub_le _ (fun l ↦ l ≠ i) hab ha hb F v w hv hw
  have h4 : ‖tildeCX ε Q T (fun _ ↦ v) - tildeCX ε Q T (fun _ ↦ w)‖ ≤ B := by
    rw [contrAux_const_eq_ite v F, contrAux_const_eq_ite w F]
    exact contrAux_norm_slot_sub_le _ (fun _ ↦ True) (i := 0) (j := 1) (by decide) trivial trivial
      F v w hv hw
  have e : contrAux_remInt ε Q F v - contrAux_remInt ε Q F w =
      (((∑ i : Fin 5, ∑ j ∈ Finset.Ioi i,
        tildeCX ε Q T (fun l ↦ if l = i ∨ l = j then v else F)) -
        ∑ i : Fin 5, ∑ j ∈ Finset.Ioi i,
        tildeCX ε Q T (fun l ↦ if l = i ∨ l = j then w else F)) +
      ((∑ i : Fin 5, ∑ j ∈ Finset.Ioi i, ∑ k ∈ Finset.Ioi j,
        tildeCX ε Q T (fun l ↦ if l = i ∨ l = j ∨ l = k then v else F)) -
        ∑ i : Fin 5, ∑ j ∈ Finset.Ioi i, ∑ k ∈ Finset.Ioi j,
        tildeCX ε Q T (fun l ↦ if l = i ∨ l = j ∨ l = k then w else F))) +
      ((∑ i : Fin 5, tildeCX ε Q T (Function.update (fun _ ↦ v) i F)) -
        ∑ i : Fin 5, tildeCX ε Q T (Function.update (fun _ ↦ w) i F)) +
      (tildeCX ε Q T (fun _ ↦ v) - tildeCX ε Q T (fun _ ↦ w)) := by
    unfold contrAux_remInt; abel
  calc ‖contrAux_remInt ε Q F v - contrAux_remInt ε Q F w‖ ≤ 25 * B + 125 * B + 5 * B + B := by
        rw [e]
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)) h4)
    _ = ‖tildeCX (L := L) (hs := hs) ε Q T‖ * (780 * (r * (‖F‖ + r) ^ 3)) * ‖v - w‖ := by
        rw [hBdef]; ring

/-- **Bound on the remainder** `𝓡` of eq. (3.47) on the ball `‖v‖ ≤ r`:
`‖𝓡(v)‖ ≤ 156 T ‖\tilde C‖ r² (‖F‖ + r)³`. -/
theorem contrAux_norm_flowerRemainderX_le {T : ℝ} (hT : 0 ≤ T) (F v : PathPair d L s hs T)
    {r : ℝ} (hv : ‖v‖ ≤ r) :
    ‖flowerRemainderX ε Q F v‖ ≤
      T * (‖tildeCX (L := L) (hs := hs) ε Q T‖ * (156 * (r * r * (‖F‖ + r) ^ 3))) := by
  rw [contrAux_flowerRemainderX_eq]
  exact (contrAux_norm_duhamelX_le hT _).trans
    (mul_le_mul_of_nonneg_left (contrAux_norm_remInt_le ε Q F v hv) hT)

/-- **Lipschitz bound on the remainder** `𝓡` on the ball `‖v‖ ≤ r` (the Lipschitz estimate in
the proof of Proposition 3.26): `‖𝓡(v) - 𝓡(w)‖ ≤ 780 T ‖\tilde C‖ r (‖F‖ + r)³ ‖v - w‖`. -/
theorem norm_flowerRemainderX_sub_le {T : ℝ} (hT : 0 ≤ T) (F v w : PathPair d L s hs T)
    {r : ℝ} (hv : ‖v‖ ≤ r) (hw : ‖w‖ ≤ r) :
    ‖flowerRemainderX ε Q F v - flowerRemainderX ε Q F w‖ ≤
      T * (‖tildeCX (L := L) (hs := hs) ε Q T‖ * (780 * (r * (‖F‖ + r) ^ 3))) * ‖v - w‖ := by
  rw [contrAux_flowerRemainderX_eq, contrAux_flowerRemainderX_eq, ← map_sub]
  refine (contrAux_norm_duhamelX_le hT _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (contrAux_norm_remInt_sub_le ε Q F v w hv hw) hT

/-! ### The forcing -/

variable (fIni : Fin 2 → WienerAlgebra d L)

/-- **The forcing in the form of eq. (3.47)**, on `𝒳²`, with `D` the Duhamel integral:
`𝒲 = D(∑_{0 ≤ n_i ≤ N, N ≤ ∑ n_i} \tilde C(F_{n_1}, …, F_{n_5}))`. -/
theorem contrAux_flowerForcingX_eq {R : ℝ}
    (hz : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode fIni η ι k = 0) (N : ℕ) (T : ℝ) :
    flowerForcingX ε Q (dysonPartialSumX hs ε Q fIni hz N T) (dysonX hs ε Q fIni hz 0 T) =
      duhamelX T (∑ m ∈ (Fintype.piFinset fun _ : Fin 5 ↦ Finset.range (N + 1)).filter
        (fun m ↦ N ≤ ∑ i, m i), tildeCX ε Q T fun i ↦ dysonX hs ε Q fIni hz (m i) T) := by
  funext η
  ext1 t
  apply toWiener_injective
  rw [toWiener_flowerForcingX, flowerForcing_eq_sum]
  refine (bridgeAux_toWiener_duhamelX _ η t _ fun τ ↦ ?_).symm
  rw [bridgeAux_toWiener_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [bridgeAux_toWiener_tildeCX ε Q _ η τ (fun l e ↦ dysonCoeff ε Q fIni (m l) e τ)
    fun l e ↦ rfl]
  rfl

theorem contrAux_dysonPartialSumX_eq {R : ℝ}
    (hz : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode fIni η ι k = 0) (N : ℕ) (T : ℝ) :
    dysonPartialSumX hs ε Q fIni hz N T =
      ∑ j ∈ Finset.range (N + 1), dysonX hs ε Q fIni hz j T := by
  funext η
  simp only [dysonPartialSumX, dysonPartialSumPath, Finset.sum_apply, dysonX]

/-- `‖F_{≤N}‖_{𝒳²} ≤ 2 C_F L^a` from `‖F_j‖ ≤ C_F L^a q^j`, `q ≤ 1/2` (the argument of
eq. (3.80)). -/
theorem norm_dysonPartialSumX_le {R : ℝ}
    (hz : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode fIni η ι k = 0) (N : ℕ) (T : ℝ) {CF q : ℝ} (hCF : 0 ≤ CF) (hq0 : 0 ≤ q)
    (hq : q ≤ 1 / 2) (hF : ∀ j ≤ N, ‖dysonX hs ε Q fIni hz j T‖ ≤ CF * q ^ j) :
    ‖dysonPartialSumX hs ε Q fIni hz N T‖ ≤ 2 * CF := by
  rw [contrAux_dysonPartialSumX_eq]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j ∈ Finset.range (N + 1), ‖dysonX hs ε Q fIni hz j T‖
      ≤ ∑ j ∈ Finset.range (N + 1), CF * q ^ j :=
        Finset.sum_le_sum fun j hj ↦ hF j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    _ = CF * ∑ j ∈ Finset.range (N + 1), q ^ j := by rw [Finset.mul_sum]
    _ ≤ CF * 2 := mul_le_mul_of_nonneg_left (contrAux_sum_pow_le_two hq0 hq _) hCF
    _ = 2 * CF := by ring

/-- **Bound on the forcing** (eq. (3.79)), with the cruder count `(N+1)^5` of the compositions:
`‖𝒲‖ ≤ T ‖\tilde C‖ (N+1)^5 C_F^5 q^N`. -/
theorem norm_flowerForcingX_le {R : ℝ}
    (hz : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode fIni η ι k = 0) (N : ℕ) {T : ℝ} (hT : 0 ≤ T) {CF q : ℝ} (hCF : 0 ≤ CF)
    (hq0 : 0 ≤ q) (hq : q ≤ 1) (hF : ∀ j ≤ N, ‖dysonX hs ε Q fIni hz j T‖ ≤ CF * q ^ j) :
    ‖flowerForcingX ε Q (dysonPartialSumX hs ε Q fIni hz N T) (dysonX hs ε Q fIni hz 0 T)‖ ≤
      T * (‖tildeCX (L := L) (hs := hs) ε Q T‖ * ((N + 1) ^ 5 * (CF ^ 5 * q ^ N))) := by
  rw [contrAux_flowerForcingX_eq]
  refine (contrAux_norm_duhamelX_le hT _).trans (mul_le_mul_of_nonneg_left ?_ hT)
  set S := (Fintype.piFinset fun _ : Fin 5 ↦ Finset.range (N + 1)).filter
    (fun m ↦ N ≤ ∑ i, m i)
  have hterm : ∀ m ∈ S, ‖tildeCX ε Q T fun i ↦ dysonX hs ε Q fIni hz (m i) T‖ ≤
      ‖tildeCX (L := L) (hs := hs) ε Q T‖ * (CF ^ 5 * q ^ N) := by
    intro m hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_filter.1 hm
    have hmi : ∀ i, m i ≤ N := fun i ↦
      Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 hm1 i))
    refine ((tildeCX ε Q T).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    calc ∏ i, ‖dysonX hs ε Q fIni hz (m i) T‖ ≤ ∏ i : Fin 5, CF * q ^ m i :=
          Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ hF _ (hmi i)
      _ = CF ^ 5 * q ^ ∑ i, m i := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Finset.prod_pow_eq_pow_sum]
      _ ≤ CF ^ 5 * q ^ N :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq hm2) (by positivity)
  have hcard : (S.card : ℝ) ≤ (N + 1) ^ 5 := by
    have h1 : S.card ≤ (Fintype.piFinset fun _ : Fin 5 ↦ Finset.range (N + 1)).card :=
      Finset.card_filter_le _ _
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ,
      Fintype.card_fin] at h1
    exact_mod_cast h1
  refine (contrAux_norm_sum_le _ _ hterm).trans ?_
  calc (S.card : ℝ) * (‖tildeCX (L := L) (hs := hs) ε Q T‖ * (CF ^ 5 * q ^ N))
      ≤ (N + 1) ^ 5 * (‖tildeCX (L := L) (hs := hs) ε Q T‖ * (CF ^ 5 * q ^ N)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ‖tildeCX (L := L) (hs := hs) ε Q T‖ * ((N + 1) ^ 5 * (CF ^ 5 * q ^ N)) := by ring

/-! ### Uniqueness in `𝒳²` -/

/-- The difference of two solutions of the interaction-picture equation is a Duhamel integral. -/
theorem contrAux_sub_eq_duhamelX {T : ℝ} {G₁ G₂ : PathPair d L s hs T}
    (h₁ : IsIPSolutionX ε Q fIni G₁) (h₂ : IsIPSolutionX ε Q fIni G₂) (η : Fin 2)
    (t : Icc (0 : ℝ) T) :
    G₁ η t - G₂ η t =
      duhamelX T (tildeCX ε Q T (fun _ ↦ G₁) - tildeCX ε Q T (fun _ ↦ G₂)) η t := by
  apply toWiener_injective
  rw [map_sub, Pi.sub_apply, ContinuousMap.sub_apply, toWiener_sub, toWiener_sub, h₁ η t, h₂ η t]
  abel

/-- Pointwise-in-time Lipschitz bound of `\tilde C^η(τ; G, …, G)`. -/
theorem contrAux_norm_tildeCX_sub_apply_le {T : ℝ} (G₁ G₂ : PathPair d L s hs T) (η : Fin 2)
    (τ : Icc (0 : ℝ) T) {M : ℝ} (hM₁ : ‖G₁‖ ≤ M) (hM₂ : ‖G₂‖ ≤ M) :
    ‖tildeCX ε Q T (fun _ ↦ G₁) η τ - tildeCX ε Q T (fun _ ↦ G₂) η τ‖ ≤
      (quinticConst d L s ε Q η : ℝ) * 5 * M ^ 4 * ‖fun e ↦ G₁ e τ - G₂ e τ‖ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hM₁
  rw [tildeCX_apply, tildeCX_apply, ← signedOperatorHsCML_apply, ← signedOperatorHsCML_apply]
  set m₁ : Fin 5 → Sobolev d L s hs := ![G₁ η τ, conjugate (G₁ η τ), conjugate (G₁ η τ),
    G₁ (1 - η) τ, G₁ (1 - η) τ]
  set m₂ : Fin 5 → Sobolev d L s hs := ![G₂ η τ, conjugate (G₂ η τ), conjugate (G₂ η τ),
    G₂ (1 - η) τ, G₂ (1 - η) τ]
  have hmk : ∀ (G : PathPair d L s hs T), ‖G‖ ≤ M →
      ‖(![G η τ, conjugate (G η τ), conjugate (G η τ), G (1 - η) τ, G (1 - η) τ] :
        Fin 5 → Sobolev d L s hs)‖ ≤ M := by
    intro G hG
    refine (pi_norm_le_iff_of_nonneg hM).2 fun i ↦ ?_
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, norm_conjugate] <;>
      exact (contrAux_norm_apply_le _ _ _).trans hG
  have hdiff : ‖m₁ - m₂‖ ≤ ‖fun e ↦ G₁ e τ - G₂ e τ‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_
    have h0 : ∀ e, ‖G₁ e τ - G₂ e τ‖ ≤ ‖fun e ↦ G₁ e τ - G₂ e τ‖ := fun e ↦
      norm_le_pi_norm (fun e ↦ G₁ e τ - G₂ e τ) e
    have hc : ‖conjugate (G₁ η τ) - conjugate (G₂ η τ)‖ = ‖G₁ η τ - G₂ η τ‖ := by
      rw [show conjugate (G₁ η τ) - conjugate (G₂ η τ) = conjugate (G₁ η τ - G₂ η τ) from
        ((conjₗᵢ (d := d) (L := L) (s := s) (hs := hs)).map_sub _ _).symm, norm_conjugate]
    fin_cases i <;>
      simp only [Pi.sub_apply, m₁, m₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val, hc] <;>
      exact h0 _
  refine ((signedOperatorHsCML ε Q η 1 τ).norm_image_sub_le m₁ m₂).trans ?_
  simp only [Fintype.card_fin]
  have hmax : max ‖m₁‖ ‖m₂‖ ≤ M := max_le (hmk G₁ hM₁) (hmk G₂ hM₂)
  have hA := norm_signedOperatorHsCML_le (L := L) (hs := hs) ε Q η 1 (τ : ℝ)
  have hpow : max ‖m₁‖ ‖m₂‖ ^ (5 - 1) ≤ M ^ 4 :=
    pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) hmax 4
  calc ‖signedOperatorHsCML ε Q η 1 τ‖ * ((5 : ℕ) : ℝ) * max ‖m₁‖ ‖m₂‖ ^ (5 - 1) * ‖m₁ - m₂‖
      ≤ (quinticConst d L s ε Q η : ℝ) * 5 * M ^ 4 * ‖fun e ↦ G₁ e τ - G₂ e τ‖ := by
        push_cast
        gcongr

/-- **Uniqueness in `𝒳²`** (last step of the proof of Proposition 3.26): two solutions of the
interaction-picture equation on `[0,T]` coincide (Grönwall). -/
theorem contrAux_isIPSolutionX_eq {T : ℝ} {G₁ G₂ : PathPair d L s hs T}
    (h₁ : IsIPSolutionX ε Q fIni G₁) (h₂ : IsIPSolutionX ε Q fIni G₂) : G₁ = G₂ := by
  rcases lt_or_ge T 0 with hT | hT
  · funext η
    ext1 t
    exact absurd (t.2.1.trans t.2.2) (not_le.2 hT)
  set M := max ‖G₁‖ ‖G₂‖
  set K : ℝ := ((quinticConst d L s ε Q 0 : ℝ) + quinticConst d L s ε Q 1) * 5 * M ^ 4 with hK
  have hK0 : 0 ≤ K := by positivity
  set D : ℝ → Fin 2 → Sobolev d L s hs := fun τ e ↦
    ContinuousMap.IccExtend hT (G₁ e) τ - ContinuousMap.IccExtend hT (G₂ e) τ with hD
  set u : ℝ → ℝ := fun τ ↦ ‖D τ‖ with hu
  have hDc : Continuous D := continuous_pi fun e ↦
    (ContinuousMap.IccExtend hT (G₁ e)).continuous.sub
      (ContinuousMap.IccExtend hT (G₂ e)).continuous
  have huc : Continuous u := hDc.norm
  have hDval : ∀ τ : Icc (0 : ℝ) T, D τ = fun e ↦ G₁ e τ - G₂ e τ := fun τ ↦ by
    funext e
    simp only [hD, ContinuousMap.coe_IccExtend, Set.IccExtend_val]
  -- the pointwise Lipschitz bound of the integrand
  have hpt : ∀ (η : Fin 2) (τ : Icc (0 : ℝ) T),
      ‖(tildeCX ε Q T (fun _ ↦ G₁) - tildeCX ε Q T (fun _ ↦ G₂)) η τ‖ ≤ K * u τ := by
    intro η τ
    rw [Pi.sub_apply, ContinuousMap.sub_apply]
    refine (contrAux_norm_tildeCX_sub_apply_le ε Q G₁ G₂ η τ (le_max_left _ _)
      (le_max_right _ _)).trans ?_
    rw [hu]
    simp only [hDval τ]
    have hq : (quinticConst d L s ε Q η : ℝ) ≤
        quinticConst d L s ε Q 0 + quinticConst d L s ε Q 1 := by
      fin_cases η
      · simp
      · simp
    rw [hK]
    gcongr
  -- the integral inequality
  have hint : ∀ t ∈ Icc (0 : ℝ) T, u t ≤ 0 + K * ∫ τ in (0 : ℝ)..t, u τ := by
    intro t ht
    rw [zero_add, ← intervalIntegral.integral_const_mul]
    have hI0 : 0 ≤ ∫ τ in (0 : ℝ)..t, K * u τ :=
      intervalIntegral.integral_nonneg ht.1 fun τ _ ↦ mul_nonneg hK0 (norm_nonneg _)
    rw [hu]
    simp only [hDval ⟨t, ht⟩]
    refine (pi_norm_le_iff_of_nonneg hI0).2 fun η ↦ ?_
    rw [contrAux_sub_eq_duhamelX ε Q fIni h₁ h₂ η ⟨t, ht⟩, duhamelX_apply]
    refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (Filter.Eventually.of_forall
      fun τ hτ ↦ ?_) ((continuous_const.mul huc).intervalIntegrable _ _)
    have hτT : τ ∈ Icc (0 : ℝ) T := ⟨hτ.1.le, hτ.2.trans ht.2⟩
    rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ hτT]
    exact hpt η ⟨τ, hτT⟩
  have hG := le_mul_exp_of_le_add_integral le_rfl hK0 huc.continuousOn
    (fun t _ ↦ norm_nonneg _) hint
  funext η
  ext1 t
  have h0 : u t ≤ 0 := by simpa using hG t t.2
  have h1 : D t = 0 := norm_le_zero_iff.1 h0
  rw [hDval t] at h1
  exact sub_eq_zero.1 (congrFun h1 η)

/-! ### Fixed points of `Ψ` -/

/-- **Fixed points of `Ψ` are the remainders** (eqs. (3.76) and (3.46)):
`Ψ(v) = v ↔ v = 𝒲 + 𝓛 v + 𝓡(v)`. -/
theorem contrAux_microPsi_eq_iff {T : ℝ} (F F₀ : PathPair d L s hs T)
    (hU : IsUnit (1 - flowerLinearX ε Q F)) (v : PathPair d L s hs T) :
    microPsi ε Q F F₀ hU v = v ↔
      v = flowerForcingX ε Q F F₀ + flowerLinearX ε Q F v + flowerRemainderX ε Q F v := by
  set U := hU.unit
  have hUv : ∀ x, (U : PathPair d L s hs T →L[ℝ] PathPair d L s hs T) x =
      x - flowerLinearX ε Q F x := fun x ↦ by
    rw [hU.unit_spec]; rfl
  have h1 : ∀ x, (U : PathPair d L s hs T →L[ℝ] PathPair d L s hs T)
      ((↑U⁻¹ : PathPair d L s hs T →L[ℝ] PathPair d L s hs T) x) = x := fun x ↦ by
    rw [← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self]
  have h2 : ∀ x, (↑U⁻¹ : PathPair d L s hs T →L[ℝ] PathPair d L s hs T)
      ((U : PathPair d L s hs T →L[ℝ] PathPair d L s hs T) x) = x := fun x ↦ by
    rw [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]
  set W := flowerForcingX ε Q F F₀
  set Rv := flowerRemainderX ε Q F v
  set Lv := flowerLinearX ε Q F v
  constructor
  · intro h
    have e := congrArg (U : PathPair d L s hs T →L[ℝ] PathPair d L s hs T) h
    rw [microPsi, h1, hUv] at e
    -- e : W + Rv = v - Lv
    rw [eq_sub_iff_add_eq] at e
    rw [← e]
    abel
  · intro h
    have e : W + Rv = (U : PathPair d L s hs T →L[ℝ] PathPair d L s hs T) v := by
      rw [hUv]
      change W + Rv = v - Lv
      rw [eq_sub_iff_add_eq]
      conv_rhs => rw [h]
      abel
    change (↑U⁻¹ : PathPair d L s hs T →L[ℝ] PathPair d L s hs T) (W + Rv) = v
    rw [e, h2]

end PathPairEstimates

/-! ## Ball invariance, contraction, and the conclusion for one sample -/

section Core

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {s : ℝ} {hs : (d : ℝ) / 2 < s}
variable (ε : ℝ) (Q : Fin 2 → Multiplier d) (fIni : Fin 2 → WienerAlgebra d L)

/-- **Ball invariance, contraction and the conclusion of Proposition 3.26 for one sample**, for a
background `F` and `F₀` such that `F + v` solves the interaction-picture equation if and only if
`v = 𝒲 + 𝓛 v + 𝓡(v)` (the remainder equation, eq. (3.46)). The inputs: `‖(Id - 𝓛)^{-1}‖ ≤ K₀`,
`‖𝒲‖ ≤ W_b`, `‖F‖ ≤ C_F`, `‖\tilde C‖ ≤ C_q`, and the two numerical conditions `hball` and `hlip`,
which play the roles of eqs. (3.82) and (3.81). -/
theorem flowerContraction_core {T : ℝ} (hT : 0 ≤ T) (F F₀ : PathPair d L s hs T)
    (hRemEq : ∀ v, IsIPSolutionX ε Q fIni (F + v) ↔
      v = flowerForcingX ε Q F F₀ + flowerLinearX ε Q F v + flowerRemainderX ε Q F v)
    {K₀ Wb CF Cq r : ℝ} (hK₀ : 0 ≤ K₀) (hr : 0 ≤ r) (hCF : 0 ≤ CF)
    (hU : IsUnit (1 - flowerLinearX ε Q F))
    (hinv : ‖Ring.inverse (1 - flowerLinearX ε Q F)‖ ≤ K₀)
    (hW : ‖flowerForcingX ε Q F F₀‖ ≤ Wb) (hFn : ‖F‖ ≤ CF)
    (hCq : ‖tildeCX (L := L) (hs := hs) ε Q T‖ ≤ Cq)
    (hball : K₀ * (Wb + T * (Cq * (156 * (r * r * (CF + r) ^ 3)))) ≤ r)
    (hlip : K₀ * (T * (Cq * (780 * (r * (CF + r) ^ 3)))) < 1) :
    MapsTo (microPsi ε Q F F₀ hU) {v | ‖v‖ ≤ r} {v | ‖v‖ ≤ r} ∧
    (∃ K : ℝ≥0, K < 1 ∧ LipschitzOnWith K (microPsi ε Q F F₀ hU) {v | ‖v‖ ≤ r}) ∧
    ∃ v ∈ {v : PathPair d L s hs T | ‖v‖ ≤ r}, microPsi ε Q F F₀ hU v = v ∧
      (∀ w ∈ {v : PathPair d L s hs T | ‖v‖ ≤ r}, microPsi ε Q F F₀ hU w = w → w = v) ∧
      (∀ w ∈ {v : PathPair d L s hs T | ‖v‖ ≤ r}, IsIPSolutionX ε Q fIni (F + w) ↔ w = v) ∧
      (∀ G : PathPair d L s hs T, IsIPSolutionX ε Q fIni G ↔ G = F + v) ∧
      ∃ f : Fin 2 → ℝ → Sobolev d L s hs,
        (∀ (η : Fin 2) (t : Icc (0 : ℝ) T), f η t = Sobolev.expILaplacian t ((F + v) η t)) ∧
        IsQNLSSolution ε Q T fIni f ∧
        ∀ g, IsQNLSSolution ε Q T fIni g → ∀ η, EqOn (g η) (f η) (Icc 0 T) := by
  set A : PathPair d L s hs T →L[ℝ] PathPair d L s hs T := ↑hU.unit⁻¹ with hAdef
  have hA : ‖A‖ ≤ K₀ := by
    rw [hAdef, ← Ring.inverse_unit, hU.unit_spec]
    exact hinv
  have hPsi : ∀ v,
      microPsi ε Q F F₀ hU v = A (flowerForcingX ε Q F F₀ + flowerRemainderX ε Q F v) :=
    fun v ↦ rfl
  have hCq0 : 0 ≤ Cq := (ContinuousMultilinearMap.opNorm_nonneg _).trans hCq
  have hcube : ∀ x : ℝ, 0 ≤ x → x ≤ r → (‖F‖ + x) ^ 3 ≤ (CF + r) ^ 3 := fun x hx hxr ↦
    pow_le_pow_left₀ (by positivity) (add_le_add hFn hxr) 3
  -- ball invariance
  have hmaps : MapsTo (microPsi ε Q F F₀ hU) {v | ‖v‖ ≤ r} {v | ‖v‖ ≤ r} := by
    intro v hv
    simp only [mem_ofPred_eq] at hv ⊢
    rw [hPsi]
    refine (A.le_opNorm _).trans ?_
    refine (mul_le_mul hA ((norm_add_le _ _).trans (add_le_add hW
      (contrAux_norm_flowerRemainderX_le ε Q hT F v hv))) (norm_nonneg _) hK₀).trans
      (le_trans ?_ hball)
    refine mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left ?_ hT) _) hK₀
    refine mul_le_mul hCq (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by positivity) hCq0
    exact mul_le_mul_of_nonneg_left (hcube r hr le_rfl) (by positivity)
  -- the Lipschitz bound
  set Kc : ℝ := K₀ * (T * (Cq * (780 * (r * (CF + r) ^ 3)))) with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  have hlipb : ∀ v ∈ {v : PathPair d L s hs T | ‖v‖ ≤ r}, ∀ w ∈ {v : PathPair d L s hs T | ‖v‖ ≤ r},
      ‖microPsi ε Q F F₀ hU v - microPsi ε Q F F₀ hU w‖ ≤ Kc * ‖v - w‖ := by
    intro v hv w hw
    simp only [mem_ofPred_eq] at hv hw
    rw [hPsi, hPsi, ← map_sub, add_sub_add_left_eq_sub]
    refine (A.le_opNorm _).trans ?_
    refine (mul_le_mul hA (norm_flowerRemainderX_sub_le ε Q hT F v w hv hw)
      (norm_nonneg _) hK₀).trans ?_
    rw [hKc, mul_assoc K₀]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ hT) (norm_nonneg _)) hK₀
    refine mul_le_mul hCq (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by positivity) hCq0
    exact mul_le_mul_of_nonneg_left (hcube r hr le_rfl) hr
  have hZ : {v : PathPair d L s hs T | ‖v‖ ≤ r} = Metric.closedBall 0 r := by
    ext v; simp
  -- the fixed point
  obtain ⟨v, hv, hfix, huniq⟩ := contrAux_exists_fixedPoint (microPsi ε Q F F₀ hU) hKc0 hlip hr
    (hZ ▸ hmaps) (hZ ▸ hlipb)
  rw [← hZ] at hv huniq
  have hsol : IsIPSolutionX ε Q fIni (F + v) :=
    (hRemEq v).2 ((contrAux_microPsi_eq_iff ε Q F F₀ hU v).1 hfix)
  have hGiff : ∀ G : PathPair d L s hs T, IsIPSolutionX ε Q fIni G ↔ G = F + v := fun G ↦
    ⟨fun h ↦ contrAux_isIPSolutionX_eq ε Q fIni h hsol, fun h ↦ h ▸ hsol⟩
  refine ⟨hmaps, ⟨Kc.toNNReal, by rw [Real.toNNReal_lt_one]; exact hlip,
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩, v, hv, hfix, huniq, fun w hw ↦ ?_,
    hGiff, ?_⟩
  · rw [Real.coe_toNNReal _ hKc0, dist_eq_norm, dist_eq_norm]
    exact hlipb x hx y hy
  · rw [hRemEq, ← contrAux_microPsi_eq_iff ε Q F F₀ hU w]
    exact ⟨huniq w hw, fun h ↦ h ▸ hfix⟩
  · refine ⟨fun η t ↦ Sobolev.expILaplacian t (ContinuousMap.IccExtend hT ((F + v) η) t),
      fun η t ↦ ?_, ?_, fun g hg η t ht ↦ ?_⟩
    · simp only [ContinuousMap.coe_IccExtend, Set.IccExtend_val]
    · exact (isQNLSSolution_iff_isIPSolutionX ε Q fIni (F + v) _ fun η t ↦ by
        simp only [ContinuousMap.coe_IccExtend, Set.IccExtend_val]).2 hsol
    · obtain ⟨G, hG⟩ := exists_pathPair_of_isQNLSSolution ε Q fIni hg
      have hGsol := (isQNLSSolution_iff_isIPSolutionX ε Q fIni G g hG).1 hg
      rw [hG η ⟨t, ht⟩, (hGiff G).1 hGsol]
      simp only [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ ht]

/-- **Proposition 3.26 for one sample, with the Dyson background**: the two input estimates of
eq. (3.77) (`‖F_j‖ ≤ C_F q^j`, `‖𝓛^m‖ ≤ C_L q^m`), `C_L q^N ≤ 1/2`, `q ≤ 1/2`, and the two
numerical conditions `hball` and `hlip` give the full conclusion of the proposition for the given
data. -/
theorem microscopic_contraction_of_bounds {R : ℝ}
    (hz : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode fIni η ι k = 0) {N : ℕ} (hN : 1 ≤ N) {T : ℝ} (hT : 0 ≤ T)
    {CF CL q Cq r : ℝ} (hCF : 0 ≤ CF) (hCL : 0 ≤ CL) (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2)
    (hr : 0 ≤ r) (hCq : ‖tildeCX (L := L) (hs := hs) ε Q T‖ ≤ Cq)
    (hF : ∀ j ≤ N, ‖dysonX hs ε Q fIni hz j T‖ ≤ CF * q ^ j)
    (hLm : ∀ m, 1 ≤ m → m ≤ N →
      ‖flowerLinearX ε Q (dysonPartialSumX hs ε Q fIni hz N T) ^ m‖ ≤ CL * q ^ m)
    (hLN : CL * q ^ N ≤ 1 / 2)
    (hball : 2 * (1 + CL) * (T * (Cq * ((N + 1) ^ 5 * (CF ^ 5 * q ^ N))) +
      T * (Cq * (156 * (r * r * (2 * CF + r) ^ 3)))) ≤ r)
    (hlip : 2 * (1 + CL) * (T * (Cq * (780 * (r * (2 * CF + r) ^ 3)))) < 1) :
    ∃ hU : IsUnit (1 - flowerLinearX ε Q (dysonPartialSumX hs ε Q fIni hz N T)),
      MapsTo (microPsi ε Q (dysonPartialSumX hs ε Q fIni hz N T) (dysonX hs ε Q fIni hz 0 T) hU)
        {v | ‖v‖ ≤ r} {v | ‖v‖ ≤ r} ∧
      (∃ K : ℝ≥0, K < 1 ∧ LipschitzOnWith K (microPsi ε Q (dysonPartialSumX hs ε Q fIni hz N T)
        (dysonX hs ε Q fIni hz 0 T) hU) {v | ‖v‖ ≤ r}) ∧
      ∃ v ∈ {v : PathPair d L s hs T | ‖v‖ ≤ r}, microPsi ε Q (dysonPartialSumX hs ε Q fIni hz N T)
          (dysonX hs ε Q fIni hz 0 T) hU v = v ∧
        (∀ w ∈ {v : PathPair d L s hs T | ‖v‖ ≤ r}, microPsi ε Q
          (dysonPartialSumX hs ε Q fIni hz N T) (dysonX hs ε Q fIni hz 0 T) hU w = w → w = v) ∧
        (∀ w ∈ {v : PathPair d L s hs T | ‖v‖ ≤ r},
          IsIPSolutionX ε Q fIni (dysonPartialSumX hs ε Q fIni hz N T + w) ↔ w = v) ∧
        (∀ G : PathPair d L s hs T,
          IsIPSolutionX ε Q fIni G ↔ G = dysonPartialSumX hs ε Q fIni hz N T + v) ∧
        ∃ f : Fin 2 → ℝ → Sobolev d L s hs,
          (∀ (η : Fin 2) (t : Icc (0 : ℝ) T),
            f η t = Sobolev.expILaplacian t ((dysonPartialSumX hs ε Q fIni hz N T + v) η t)) ∧
          IsQNLSSolution ε Q T fIni f ∧
          ∀ g, IsQNLSSolution ε Q T fIni g → ∀ η, EqOn (g η) (f η) (Icc 0 T) := by
  obtain ⟨hU, hinv⟩ := contrAux_isUnit_one_sub_of_pow_le hN hCL hq0 hq hLm hLN
  have hCq0 : 0 ≤ Cq := (ContinuousMultilinearMap.opNorm_nonneg _).trans hCq
  refine ⟨hU, flowerContraction_core ε Q fIni hT _ _ (isIPSolutionX_add_iff ε Q fIni hz N)
    (by positivity) hr (by positivity) hU hinv
    ((norm_flowerForcingX_le ε Q fIni hz N hT hCF hq0 (by linarith) hF).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCq (by positivity)) hT))
    (norm_dysonPartialSumX_le ε Q fIni hz N T hCF hq0 hq hF) hCq ?_ hlip⟩
  rw [mul_add] at hball ⊢
  exact hball

end Core

end WaveTurbulence
