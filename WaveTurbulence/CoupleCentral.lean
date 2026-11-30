/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.CoupleSplit
public import WaveTurbulence.SummedCoupleCount
public import WaveTurbulence.SignRule
public import WaveTurbulence.ResolventIntegrals
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Per-couple inputs of the summed couple estimate

Steps of the proof of Proposition 3.16 (summed couple estimate) for a single couple.

* `sum_nodeFactor_le_cutWeight`: summing the piece estimate over the labellings gives, for the
  weighted decoration sum `F_{C,<'}(ξ, k)` of eq. (3.34),
  `F_{C,<'}(ξ, k) ≤ K^n ν^{-n} ∑_λ ε'^{θ h(λ)}`, uniformly in `ξ` and `k`, for a gain base `ε'`
  with `ε ≤ ε' ≤ 1` and `1/L ≤ √ε'`.
* `abs_tailPhase_le`: on the supported decorations `|ω_𝔫(<')| ≤ 6 d n ((2n+1)(R+1))²`.
* `nodeResonance_eq_zero_of_isResonant`: at a resonant node `Ω_𝔫 = 0`, by the quintic sign rule
  `ι_𝔫 = ∑_i ι_{𝔫ᵢ}`.
* `norm_orderedCoupleTerm_le_resonant`: the bound (3.38) on the ordered terms of a fully resonant
  couple, with explicit constants.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree Finset Torus MeasureTheory
open scoped NNReal

namespace Couple

variable {C : Couple} {d : ℕ} {e : Fin (Fintype.card C.Node) ≃ C.Node}

/-- **The weighted estimate summed over the pieces.** -/
theorem sum_nodeFactor_le_cutWeight {n₁ n₂ : ℕ} {ι₁ ι₂ : ℤˣ} {η₁ η₂ : Fin 2}
    (hT : C.T ∈ trees n₁ ι₁ η₁) (hT' : C.T' ∈ trees n₂ ι₂ η₂) (he : e ∈ C.compatibleOrders)
    (hd : 0 < d) {L ε ε' ν ξ R : ℝ} (hL : 1 ≤ L) (hε : 0 < ε) (hεε' : ε ≤ ε') (hε'1 : ε' ≤ 1)
    (hLε' : 1 / L ≤ Real.sqrt ε') (hν : 0 < ν) {P : ℕ} (hP : 5 * d + 1 ≤ P)
    {Q : Fin 2 → Multiplier d} {BQ : ℝ} (hBQ : ∀ η, ‖Q η‖ ≤ BQ) {K : Fin 2 → ℝ≥0}
    (hK : ∀ η, LipschitzWith (K η) fun p ↦ Q η p) (hQint : ∀ η, Integrable fun p ↦ Q η p)
    (hR : 0 ≤ R) {Ctr : ℝ} (hCtr : ∀ w, C.neutralConst d P Q BQ K w ≤ Ctr)
    (hgood : ∀ q ≤ 5 * d,
      goodConst L ε ν P BQ ((2 * Fintype.card C.Node + 1) * ⌈R * L⌉) q ≤ ε' ^ (1 / 4 : ℝ))
    (k : Fin d → ℤ) :
    (L ^ (2 * Fintype.card C.Node * d))⁻¹ *
      ∑ κ ∈ C.boundedDecos L R k, ∏ w, C.nodeFactor e L ε ν ξ Q (C.vtxWave κ.1) w ≤
      max ((2 * R + 3) ^ (2 * d) * max Ctr 1) (max BQ 1 * (2 * R + 3) ^ (2 * d) * 9 ^ d) ^
          Fintype.card C.Node * (ν ^ Fintype.card C.Node)⁻¹ *
        C.cutWeight e (1 / (40 * P)) ε' := by
  classical
  rw [sum_eq_sum_piece (e := e) L ε R k, mul_sum, cutWeight, mul_sum]
  refine sum_le_sum fun lab _ ↦ ?_
  split_ifs with hadm
  · refine (weighted_piece_bound (ξ := ξ) hT hT' he hd hL hε hεε' hε'1 hLε' hν hP hBQ hK hQint hR
      hCtr hgood k lab hadm).trans (le_of_eq ?_)
    congr 2
    rw [cutComplexity]
    push_cast
    ring
  · push Not at hadm
    obtain ⟨w, hw, hdeg⟩ := hadm
    rw [piece_eq_empty hw hdeg, sum_empty, mul_zero, mul_zero]

/-- `|K| ≤ (2n+1)(R+1)` coordinatewise for the wave numbers of the supported decorations. -/
theorem abs_freq_vtxWave_le {L R : ℝ} (hL : 1 ≤ L) {k : Fin d → ℤ}
    {κ : C.Decorations d k} (hκ : κ ∈ C.boundedDecos L R k) (v : C.Vtx) (j : Fin d) :
    |freq L (C.vtxWave κ.1 v) j| ≤ (2 * Fintype.card C.Node + 1) * (R + 1) := by
  have hL0 : 0 < L := by linarith
  have h1 := C.abs_vtxWave_le (fun p j ↦ abs_le_of_mem_boundedDecos hκ p j) v j
  have h2 : ((⌈R * L⌉ : ℤ) : ℝ) ≤ (R + 1) * L := by
    have := Int.ceil_lt_add_one (R * L)
    nlinarith
  have h1' : |(C.vtxWave κ.1 v j : ℝ)| ≤ (2 * Fintype.card C.Node + 1) * ((R + 1) * L) := by
    have : |(C.vtxWave κ.1 v j : ℝ)| ≤ ((2 * Fintype.card C.Node + 1) * ⌈R * L⌉ : ℤ) := by
      exact_mod_cast h1
    push_cast at this
    refine this.trans ?_
    gcongr
  simp only [freq, abs_div, abs_of_pos hL0]
  rw [div_le_iff₀ hL0]
  linarith

theorem sqNorm_freq_vtxWave_le {L R : ℝ} (hL : 1 ≤ L) {k : Fin d → ℤ}
    {κ : C.Decorations d k} (hκ : κ ∈ C.boundedDecos L R k) (v : C.Vtx) :
    sqNorm (freq L (C.vtxWave κ.1 v)) ≤ d * ((2 * Fintype.card C.Node + 1) * (R + 1)) ^ 2 := by
  unfold sqNorm
  calc ∑ j, freq L (C.vtxWave κ.1 v) j ^ 2
      ≤ ∑ _j : Fin d, ((2 * Fintype.card C.Node + 1) * (R + 1)) ^ 2 :=
        sum_le_sum fun j _ ↦ by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_freq_vtxWave_le hL hκ v j) 2
    _ = d * ((2 * Fintype.card C.Node + 1) * (R + 1)) ^ 2 := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **The tail phases are polynomially bounded** on the supported decorations. -/
theorem abs_tailPhase_le {L R : ℝ} (hL : 1 ≤ L) (hR : 0 ≤ R) {k : Fin d → ℤ}
    {κ : C.Decorations d k} (hκ : κ ∈ C.boundedDecos L R k) (w : C.Node) :
    |C.tailPhase L κ.1 e w| ≤
      6 * d * Fintype.card C.Node * ((2 * Fintype.card C.Node + 1) * (R + 1)) ^ 2 := by
  set B := d * ((2 * Fintype.card C.Node + 1) * (R + 1)) ^ 2
  have hB : 0 ≤ B := by positivity
  have hsign : ∀ ι : ℤˣ, |((ι : ℤ) : ℝ)| = 1 := fun ι ↦ by
    rcases Int.units_eq_one_or ι with rfl | rfl <;> simp
  have hres : ∀ v, |C.nodeResonance L κ.1 v| ≤ 6 * B := by
    intro v
    rw [nodeResonance_eq]
    have h0 := sqNorm_freq_vtxWave_le hL hκ (C.nodeVtx v)
    have hsum : |((C.nodeSign v : ℤ) : ℝ) * ∑ i, ((C.vtxSign (C.child v i) : ℤ) : ℝ) *
        sqNorm (freq L (C.vtxWave κ.1 (C.child v i)))| ≤ 5 * B := by
      rw [abs_mul, hsign, one_mul]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i, |((C.vtxSign (C.child v i) : ℤ) : ℝ) *
            sqNorm (freq L (C.vtxWave κ.1 (C.child v i)))|
          ≤ ∑ _i : Fin 5, B := sum_le_sum fun i _ ↦ by
            rw [abs_mul, hsign, one_mul, abs_of_nonneg (sum_nonneg fun j _ ↦ sq_nonneg _)]
            exact sqNorm_freq_vtxWave_le hL hκ _
        _ = 5 * B := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
    have hn0 : 0 ≤ sqNorm (freq L (C.vtxWave κ.1 (C.nodeVtx v))) :=
      sum_nonneg fun j _ ↦ sq_nonneg _
    calc |sqNorm (freq L (C.vtxWave κ.1 (C.nodeVtx v))) - ((C.nodeSign v : ℤ) : ℝ) *
          ∑ i, ((C.vtxSign (C.child v i) : ℤ) : ℝ) * sqNorm (freq L (C.vtxWave κ.1 (C.child v i)))|
        ≤ |sqNorm (freq L (C.vtxWave κ.1 (C.nodeVtx v)))| + |((C.nodeSign v : ℤ) : ℝ) *
          ∑ i, ((C.vtxSign (C.child v i) : ℤ) : ℝ) *
            sqNorm (freq L (C.vtxWave κ.1 (C.child v i)))| := abs_sub _ _
      _ ≤ B + 5 * B := by rw [abs_of_nonneg hn0]; exact add_le_add h0 hsum
      _ = 6 * B := by ring
  unfold tailPhase
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ v', |(if e.symm w ≤ e.symm v' then ((C.nodeSign v' : ℤ) : ℝ) * C.nodeResonance L κ.1 v'
        else 0)|
      ≤ ∑ _v' : C.Node, 6 * B := sum_le_sum fun v' _ ↦ by
        split_ifs
        · rw [abs_mul, hsign, one_mul]
          exact hres v'
        · simp only [abs_zero]
          positivity
    _ = 6 * d * Fintype.card C.Node * ((2 * Fintype.card C.Node + 1) * (R + 1)) ^ 2 := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        simp only [B]
        ring

/-! ### Resonant nodes -/

/-- The signs of the children of a node sum to the sign of the node. -/
theorem sum_vtxSign_child {n₁ n₂ : ℕ} {ι₁ ι₂ : ℤˣ} {η₁ η₂ : Fin 2}
    (hT : C.T ∈ trees n₁ ι₁ η₁) (hT' : C.T' ∈ trees n₂ ι₂ η₂) (v : C.Node) :
    ∑ i, (C.vtxSign (C.child v i) : ℤ) = (C.vtxSign (C.nodeVtx v) : ℤ) := by
  rw [← C.sum_kcoeff hT hT' (C.nodeVtx v), kcoeff_nodeVtx]
  simp only [Finset.sum_apply]
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ (C.sum_kcoeff hT hT' _).symm

theorem vtxSign_nodeVtx (v : C.Node) : C.vtxSign (C.nodeVtx v) = C.nodeSign v := by
  rcases v with v | v <;> rfl

/-- **Resonant nodes have vanishing local phase.** -/
theorem nodeResonance_eq_zero_of_isResonant {n₁ n₂ : ℕ} {ι₁ ι₂ : ℤˣ} {η₁ η₂ : Fin 2}
    (hT : C.T ∈ trees n₁ ι₁ η₁) (hT' : C.T' ∈ trees n₂ ι₂ η₂) {v : C.Node}
    (h : C.IsResonant d v) (L : ℝ) (κ : C.Decoration d) : C.nodeResonance L κ v = 0 := by
  obtain ⟨π, ⟨hs01, hm01⟩, ⟨hs23, hm23⟩⟩ := h
  -- wave numbers of the cancelling pairs
  have hw : ∀ a b : Fin 5, C.momentum d (C.child v a) + C.momentum d (C.child v b) = 0 →
      C.vtxWave κ (C.child v a) + C.vtxWave κ (C.child v b) = 0 := by
    intro a b hab
    funext j
    have := congrFun (congrArg (fun F ↦ F (fun m j ↦ (κ m j : ℝ))) hab) j
    simp only [LinearMap.add_apply, momentum_apply_cast, Pi.add_apply, LinearMap.zero_apply,
      Pi.zero_apply] at this
    simp only [Pi.add_apply, Pi.zero_apply]
    exact_mod_cast this
  have h01 := hw _ _ hm01
  have h23 := hw _ _ hm23
  set K : Fin 5 → Fin d → ℤ := fun i ↦ C.vtxWave κ (C.child v (π i))
  set s : Fin 5 → ℝ := fun i ↦ ((C.vtxSign (C.child v (π i)) : ℤ) : ℝ)
  have hK1 : K 1 = -K 0 := eq_neg_of_add_eq_zero_right h01
  have hK3 : K 3 = -K 2 := eq_neg_of_add_eq_zero_right h23
  have hs1 : s 1 = -s 0 := by
    have : ((C.vtxSign (C.child v (π 0)) : ℤ) : ℝ) + C.vtxSign (C.child v (π 1)) = 0 := by
      exact_mod_cast hs01
    simp only [s]
    linarith
  have hs3 : s 3 = -s 2 := by
    have : ((C.vtxSign (C.child v (π 2)) : ℤ) : ℝ) + C.vtxSign (C.child v (π 3)) = 0 := by
      exact_mod_cast hs23
    simp only [s]
    linarith
  -- the node wave number and sign
  have hnode : C.vtxWave κ (C.nodeVtx v) = K 4 := by
    have hk : C.kcoeff (C.nodeVtx v) = ∑ i, C.kcoeff (C.child v i) := C.kcoeff_nodeVtx v
    have : C.vtxWave κ (C.nodeVtx v) = ∑ i, C.vtxWave κ (C.child v i) := by
      simp only [vtxWave, hk, Finset.sum_apply, sum_smul]
      rw [sum_comm]
    rw [this, ← Equiv.sum_comp π, Fin.sum_univ_five]
    simp only [K] at hK1 hK3 ⊢
    rw [hK1, hK3]
    abel
  have hsig : ((C.nodeSign v : ℤ) : ℝ) = s 4 := by
    have h1 := sum_vtxSign_child hT hT' v
    rw [vtxSign_nodeVtx] at h1
    have h2 : ((C.nodeSign v : ℤ) : ℝ) = ∑ i, ((C.vtxSign (C.child v i) : ℤ) : ℝ) := by
      exact_mod_cast h1.symm
    rw [h2, ← Equiv.sum_comp π, Fin.sum_univ_five]
    simp only [s] at hs1 hs3 ⊢
    rw [hs1, hs3]
    ring
  have hsq : ∀ z : Fin d → ℤ, sqNorm (freq L (-z)) = sqNorm (freq L z) := fun z ↦ by
    rw [freq_neg, sqNorm_neg]
  have hι := sq_units (C.nodeSign v)
  rw [nodeResonance_eq, ← Equiv.sum_comp π, Fin.sum_univ_five, hnode]
  change sqNorm (freq L (K 4)) - ((C.nodeSign v : ℤ) : ℝ) * (s 0 * sqNorm (freq L (K 0)) +
    s 1 * sqNorm (freq L (K 1)) + s 2 * sqNorm (freq L (K 2)) + s 3 * sqNorm (freq L (K 3)) +
    s 4 * sqNorm (freq L (K 4))) = 0
  rw [hK1, hK3, hsq, hsq, hs1, hs3, ← hsig]
  linear_combination (-sqNorm (freq L (K 4))) * hι

/-- The resolvent weight of `ν - iξ` is a power of its norm. -/
theorem inv_norm_pow_eq_resolventWeight {ν : ℝ} (hν : 0 < ν) (p : ℕ) (ξ : ℝ) :
    (‖(ν : ℂ) - Complex.I * (ξ : ℂ)‖ ^ p)⁻¹ = resolventWeight ν p ξ := by
  unfold resolventWeight
  congr 1
  have h := norm_resolvent_sq ν ξ
  have hn : ‖(ν : ℂ) - Complex.I * (ξ : ℂ)‖ = Real.sqrt (ν ^ 2 + ξ ^ 2) := by
    rw [← h, Real.sqrt_sq (norm_nonneg _)]
  rw [hn, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  ring_nf

/-- **The fully resonant ordered couple terms** (eq. (3.38)): if every node is resonant,
`|J_C^{<'}(ε^{-1}t, k)| ≤ (e^n/2π) B_M^{2n+1} (2R+3)^{2nd} B_Q^n π ν^{-n}` with `ν = n/δ`. -/
theorem norm_orderedCoupleTerm_le_resonant {n₁ n₂ : ℕ} {ι₁ ι₂ : ℤˣ} {η₁ η₂ : Fin 2}
    (hT : C.T ∈ trees n₁ ι₁ η₁) (hT' : C.T' ∈ trees n₂ ι₂ η₂)
    (hres : ∀ v, C.IsResonant d v) (e : Fin (Fintype.card C.Node) ≃ C.Node) {δ : ℝ}
    (hδ : 0 < δ) {t : ℝ} (ht : t ≤ δ) {L : ℝ} (hL : 1 ≤ L) {R : ℝ} (hR : 0 ≤ R) {BM : ℝ}
    {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ} (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) (ε : ℝ) {Q : Fin 2 → Multiplier d}
    {BQ : ℝ} (hBQ : ∀ η, ‖Q η‖ ≤ BQ) (k : Fin d → ℤ) (hn : 1 ≤ Fintype.card C.Node) :
    ‖C.orderedCoupleTerm ε L δ Q M t k e‖ ≤
      Real.exp (Fintype.card C.Node) / (2 * Real.pi) * BM ^ (2 * Fintype.card C.Node + 1) *
        ((2 * R + 3) ^ (2 * Fintype.card C.Node * d) * BQ ^ Fintype.card C.Node *
          (Real.pi * (Fintype.card C.Node / δ) ^ (1 - ((Fintype.card C.Node : ℝ) + 1)))) := by
  have hL0 : 0 < L := by linarith
  have hBQ0 : 0 ≤ BQ := (norm_nonneg _).trans (hBQ 0)
  have hν : (0 : ℝ) < Fintype.card C.Node / δ := div_pos (by exact_mod_cast hn) hδ
  have hp : (2 : ℝ) ≤ (Fintype.card C.Node : ℝ) + 1 := by
    have : (1 : ℝ) ≤ Fintype.card C.Node := by exact_mod_cast hn
    linarith
  -- the tail phases vanish
  have htail : ∀ (κ : C.Decoration d) w, C.tailPhase L κ e w = 0 := by
    intro κ w
    unfold tailPhase
    refine sum_eq_zero fun v' _ ↦ ?_
    rw [nodeResonance_eq_zero_of_isResonant hT hT' (hres v') L κ]
    simp
  have hpt : ∀ (κ : C.Decorations d k) (ξ : ℝ),
      C.majorant e L ε (Fintype.card C.Node / δ) Q κ.1 ξ ≤
        BQ ^ Fintype.card C.Node *
          resolventWeight (Fintype.card C.Node / δ) ((Fintype.card C.Node : ℝ) + 1) ξ := by
    intro κ ξ
    have hfac : ∀ w, C.nodeFactor e L ε (Fintype.card C.Node / δ) ξ Q (C.vtxWave κ.1) w ≤
        BQ * ‖((Fintype.card C.Node / δ : ℝ) : ℂ) - Complex.I * (ξ : ℂ)‖⁻¹ := by
      intro w
      unfold nodeFactor
      rw [coordTail_vtxWave, htail, mul_zero, add_zero, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (norm_coordWeight_le L hBQ _ w) (by positivity)
    have hprod : ∏ w, C.nodeFactor e L ε (Fintype.card C.Node / δ) ξ Q (C.vtxWave κ.1) w ≤
        (BQ * ‖((Fintype.card C.Node / δ : ℝ) : ℂ) - Complex.I * (ξ : ℂ)‖⁻¹) ^
          Fintype.card C.Node := by
      rw [← card_univ, ← prod_const]
      exact prod_le_prod₀ (fun w _ ↦ nodeFactor_nonneg _ _ _ _ _ _ _) fun w _ ↦ hfac w
    have hrw := inv_norm_pow_eq_resolventWeight hν (Fintype.card C.Node + 1) ξ
    rw [show ((Fintype.card C.Node : ℝ) + 1) = ((Fintype.card C.Node + 1 : ℕ) : ℝ) by
      push_cast; ring, ← hrw]
    unfold majorant
    calc ‖((Fintype.card C.Node / δ : ℝ) : ℂ) - Complex.I * (ξ : ℂ)‖⁻¹ *
          ∏ w, C.nodeFactor e L ε (Fintype.card C.Node / δ) ξ Q (C.vtxWave κ.1) w
        ≤ ‖((Fintype.card C.Node / δ : ℝ) : ℂ) - Complex.I * (ξ : ℂ)‖⁻¹ *
            (BQ * ‖((Fintype.card C.Node / δ : ℝ) : ℂ) - Complex.I * (ξ : ℂ)‖⁻¹) ^
              Fintype.card C.Node :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = BQ ^ Fintype.card C.Node *
            (‖((Fintype.card C.Node / δ : ℝ) : ℂ) - Complex.I * (ξ : ℂ)‖ ^
              (Fintype.card C.Node + 1))⁻¹ := by
          rw [mul_pow, inv_pow, pow_succ, mul_inv]
          ring
  set B := C.boundedDecos L R k
  have hint := integral_resolvent_le hν.ne' hp
  have hrwint := integrable_resolventWeight hν.ne' hp
  set I := ∫ s, resolventWeight (Fintype.card C.Node / δ) ((Fintype.card C.Node : ℝ) + 1) s
  have hI0 : 0 ≤ I := integral_nonneg fun s ↦ resolventWeight_nonneg _ _ _
  have hlint : ∫⁻ ξ, ∑ κ ∈ B, ENNReal.ofReal (C.majorant e L ε (Fintype.card C.Node / δ) Q κ.1 ξ) ≤
      ENNReal.ofReal (B.card * BQ ^ Fintype.card C.Node *
        (Real.pi * |(Fintype.card C.Node / δ : ℝ)| ^ (1 - ((Fintype.card C.Node : ℝ) + 1)))) := by
    calc ∫⁻ ξ, ∑ κ ∈ B, ENNReal.ofReal (C.majorant e L ε (Fintype.card C.Node / δ) Q κ.1 ξ)
        ≤ ∫⁻ ξ, (B.card : ENNReal) * ENNReal.ofReal (BQ ^ Fintype.card C.Node) *
            ENNReal.ofReal (resolventWeight (Fintype.card C.Node / δ)
              ((Fintype.card C.Node : ℝ) + 1) ξ) := by
          refine lintegral_mono fun ξ ↦ ?_
          rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← nsmul_eq_mul, ← sum_const]
          exact sum_le_sum fun κ _ ↦ ENNReal.ofReal_le_ofReal (hpt κ ξ)
      _ = (B.card : ENNReal) * ENNReal.ofReal (BQ ^ Fintype.card C.Node) * ENNReal.ofReal I := by
          rw [lintegral_const_mul (f := fun ξ : ℝ ↦ ENNReal.ofReal (resolventWeight
              (Fintype.card C.Node / δ) ((Fintype.card C.Node : ℝ) + 1) ξ)) _
            (ENNReal.measurable_ofReal.comp (continuous_resolventWeight hν.ne' _).measurable),
            ofReal_integral_eq_lintegral_ofReal hrwint
              (Filter.Eventually.of_forall fun s ↦ resolventWeight_nonneg _ _ _)]
      _ ≤ (B.card : ENNReal) * ENNReal.ofReal (BQ ^ Fintype.card C.Node) *
            ENNReal.ofReal (Real.pi * |(Fintype.card C.Node / δ : ℝ)| ^
              (1 - ((Fintype.card C.Node : ℝ) + 1))) := by
          gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
  have hB0 : 0 ≤ B.card * BQ ^ Fintype.card C.Node *
      (Real.pi * |(Fintype.card C.Node / δ : ℝ)| ^ (1 - ((Fintype.card C.Node : ℝ) + 1))) := by
    positivity
  have hmain := norm_orderedCoupleTerm_le e hδ ht hL0 hR hMb hM ε Q k hn hB0 hlint
  refine hmain.trans ?_
  have hBM : 0 ≤ BM := (norm_nonneg _).trans (hMb 0 0 0)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [abs_of_pos hν]
  have hcard : (L ^ (2 * Fintype.card C.Node * d))⁻¹ * B.card ≤
      (2 * R + 3) ^ (2 * Fintype.card C.Node * d) := by
    have h2 : (B.card : ℝ) ≤ ((ballFinset L R d).card : ℝ) ^ (2 * Fintype.card C.Node) := by
      exact_mod_cast C.card_boundedDecos_le L R k
    have h3 : ((ballFinset L R d).card : ℝ) ≤ ((2 * R + 3) * L) ^ d := card_ballFinset_le hL hR
    rw [inv_mul_le_iff₀ (by positivity)]
    calc (B.card : ℝ) ≤ (((2 * R + 3) * L) ^ d) ^ (2 * Fintype.card C.Node) :=
          h2.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) h3 _)
      _ = L ^ (2 * Fintype.card C.Node * d) * (2 * R + 3) ^ (2 * Fintype.card C.Node * d) := by
          rw [← pow_mul, mul_pow, mul_comm d (2 * Fintype.card C.Node)]
          ring
  calc (L ^ (2 * Fintype.card C.Node * d))⁻¹ * (B.card * BQ ^ Fintype.card C.Node *
        (Real.pi * (Fintype.card C.Node / δ : ℝ) ^ (1 - ((Fintype.card C.Node : ℝ) + 1))))
      = ((L ^ (2 * Fintype.card C.Node * d))⁻¹ * B.card) * (BQ ^ Fintype.card C.Node *
          (Real.pi * (Fintype.card C.Node / δ : ℝ) ^ (1 - ((Fintype.card C.Node : ℝ) + 1)))) := by
        ring
    _ ≤ (2 * R + 3) ^ (2 * Fintype.card C.Node * d) * (BQ ^ Fintype.card C.Node *
          (Real.pi * (Fintype.card C.Node / δ : ℝ) ^ (1 - ((Fintype.card C.Node : ℝ) + 1)))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

end Couple

end WaveTurbulence
