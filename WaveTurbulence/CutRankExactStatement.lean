/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.CutRankExactDichotomy
public import WaveTurbulence.CutRankExactCount
public import WaveTurbulence.SummedCoupleAsymptotics
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The weighted cut-rank estimate (Lemma 3.13) and the claims it rests on

`weighted_cut_rank_estimate_rat` collects, in three conjuncts, the claims of Section 3.2 of the
paper that lead to the bound (3.24) of Lemma 3.13 (global resolvent bound).
1. The coordinate system, for every couple `C` and node-time order `<'`: the free set
   `N = C.freeSet (C.edgeEnum e)` of the greedy spanning forest (Proposition 3.5 and the
   coordinates `I` of Section 3.2):
   * unimodular: the integer matrix of `κ ↦ (K_C(g)(κ))_{g ∈ N}` has an integer inverse, and the
     change of variables is a bijection of the lattices;
   * output momentum: the free root coordinate is `K_C(r_2)(κ) = -k` on `𝒟_k(C)`;
   * `2n` free child coordinates, grouped by nodes, `j_𝔫 ∈ {0, …, 4}`, `∑ j_𝔫 = 2n`;
   * eq. (3.15) for `ω_𝔫(<')` and for `ι_𝔫 Ω_𝔫`, with `H_𝔫 ∈ Sym_{j_𝔫}(ℤ)`, and
     `ℓ_𝔫, c_𝔫` depending only on the later coordinates;
   * `Q_μ` and `ω_μ(<')` do not depend on `X_𝔫` when `𝔫 <' μ`;
   * neutral nodes (Lemma 3.11): `j_𝔫 ≤ 2` and `j_𝔫` disjoint opposite-sign pairs with
     `|K_C(u)(κ) + K_C(v)(κ)| < ε^{1/2}`;
   * the dichotomy (Corollary 3.15): nonempty pieces of couples with a nonresonant node have
     `g + r ≥ 1`, and fully resonant couples have `g = r = 0`.
2. The pairing count for a fixed local pattern, used in the proof of Proposition 3.16.
3. The estimate (3.24) for `d ≥ 1` and every `β > 0`, with `P = 5d + 2` and
   `θ = min(1, 2β) (32P)⁻¹` (gain base `ε' = ε^{min(1,2β)}`); `Λ` depends only on `d, R, β` and
   the norms `‖Q‖_∞ ≤ B_Q`, `Lip(Q) ≤ K`, `‖Q_ι^η‖_{L¹} ≤ I`; the threshold `L₀` depends on `δ`.

Lemma 3.13 is stated with `P = 6d + 2`, hence with a smaller `θ`; since `ε ≤ 1`, the bound here
implies it.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree Finset Torus MeasureTheory
open scoped NNReal

namespace Couple

variable {C : Couple} {d : ℕ} {e : Fin (Fintype.card C.Node) ≃ C.Node}

theorem traceConst_mono {P : ℕ} {BQ : ℝ} (hBQ : 0 ≤ BQ) (K : ℝ≥0) {I₁ I₂ : ℝ} (h : I₁ ≤ I₂) :
    traceConst d P BQ K I₁ ≤ traceConst d P BQ K I₂ := by
  unfold traceConst
  gcongr

theorem neutralConst_le {P : ℕ} {Q : Fin 2 → Multiplier d} {BQ : ℝ} (hBQ : 0 ≤ BQ) (K : ℝ≥0)
    {I : ℝ} (hI : ∀ η ι, ∫ p, ‖signedMultiplier (Q η) ι p‖ ≤ I) (w : C.Node) :
    C.neutralConst d P Q BQ (fun _ ↦ K) w ≤ traceConst d P BQ K I :=
  traceConst_mono hBQ K (hI _ _)

/-- The tail phase of a decoration, in the group of `𝔫` (eq. (3.15)). -/
theorem tailPhase_eq_quad (L : ℝ) (w : C.Node) (κ : C.Decoration d) :
    C.tailPhase L κ e w =
      ∑ u, ∑ v, ((C.phaseH e w u v : ℤ) : ℝ) *
          (freq L (C.vtxWave κ (C.child w u.1)) ⬝ᵥ freq L (C.vtxWave κ (C.child w v.1))) +
        2 * ∑ u, (C.phaseSlope e L (C.vtxWave κ) w u ⬝ᵥ freq L (C.vtxWave κ (C.child w u.1))) +
        C.phaseTailConst e L (C.vtxWave κ) w := by
  rw [← C.coordTail_vtxWave (C.edgeEnum e), coordTail_eq]

/-- The signed local phase of a decoration, in the group of `𝔫`. -/
theorem signedNodeResonance_eq_quad (L : ℝ) (w : C.Node) (κ : C.Decoration d) :
    ((C.nodeSign w : ℤ) : ℝ) * C.nodeResonance L κ w =
      ∑ u, ∑ v, ((C.phaseH e w u v : ℤ) : ℝ) *
          (freq L (C.vtxWave κ (C.child w u.1)) ⬝ᵥ freq L (C.vtxWave κ (C.child w v.1))) +
        2 * ∑ u, (C.phaseSlope e L (C.vtxWave κ) w u ⬝ᵥ freq L (C.vtxWave κ (C.child w u.1))) +
        C.phaseLocalConst e L (C.vtxWave κ) w := by
  rw [← C.coordRes_vtxWave (C.edgeEnum e), signedRes_eq]

/-- `Q_μ` and `ω_μ(<')` do not depend on the group of `𝔫` when `𝔫 <' μ`. -/
theorem later_independent (L : ℝ) (Q : Fin 2 → Multiplier d) {w μ : C.Node}
    (hlt : e.symm w < e.symm μ) {κ κ' : C.Decoration d}
    (h : ∀ g ∈ C.freeSet (C.edgeEnum e), (∀ i, g ≠ C.child w i) →
      C.vtxWave κ g = C.vtxWave κ' g) :
    C.nodeWeight L Q κ μ = C.nodeWeight L Q κ' μ ∧ C.tailPhase L κ e μ = C.tailPhase L κ' e μ := by
  have hag : C.AgreeFrom e (e.symm μ) (C.vtxWave κ) (C.vtxWave κ') := by
    intro g hg hle
    refine h g hg fun i hgi ↦ ?_
    rw [hgi, edgeEnum_symm_child] at hle
    rw [Fin.lt_def] at hlt
    have := i.2
    omega
  refine ⟨?_, ?_⟩
  · rw [← C.coordWeight_vtxWave (C.edgeEnum e), ← C.coordWeight_vtxWave (C.edgeEnum e),
      coordWeight_congr L Q hag]
  · rw [← C.coordTail_vtxWave (C.edgeEnum e), ← C.coordTail_vtxWave (C.edgeEnum e),
      coordTail_congr L hag]

end Couple

open Couple

/-- **The weighted cut-rank estimate** (Lemma 3.13, with the claims of Section 3.2 behind it),
for `d ≥ 1` and every `β > 0`.

Let `d ≥ 1`, `β > 0`, `R > 0`, `ε = L^{-1/β}`, `P = 5d + 2`, `θ = min(1, 2β) (32P)⁻¹`. The
coefficient norms are `‖Q^η‖_∞ ≤ B_Q`, `Lip(Q^η) ≤ K` and `‖Q_ι^η‖_{L¹} ≤ I`
(`Q_ι^η = signedMultiplier (Q η) ι`).

1. For every couple `C` and node-time order `<'` (enumeration `e`), the momentum-coordinate
   system `N = C.freeSet (C.edgeEnum e)` of the greedy spanning forest is unimodular, has the output
   momentum as free root coordinate (`K_C(r_2) = -k`), and `2n` free child coordinates grouped as
   `X_𝔫` with `j_𝔫 ∈ {0,…,4}`, `∑ j_𝔫 = 2n`. The tail phase and the signed local phase are
   `∑_{u,v} (H_𝔫)_{uv} x_u·x_v + 2 ∑_u ℓ_{𝔫,u}·x_u + c_𝔫` with `H_𝔫` symmetric integer and
   `ℓ_𝔫, c_𝔫` depending only on the later coordinates; `Q_μ`, `ω_μ(<')` do not depend on `X_𝔫` for
   `𝔫 <' μ`. Neutral nodes have `j_𝔫 ≤ 2` and `j_𝔫` disjoint opposite-sign child pairs with
   `|K_C(u)(κ)+K_C(v)(κ)| < ε^{1/2}`. Every nonempty piece of a couple with a nonresonant node has
   `g + r ≥ 1`; for fully resonant couples every nonempty piece has `g = r = 0`.
2. For fixed trees, node-time order and local pattern, at most `(2n+1)^{2r}(g+r+1)!` Wick
   pairings have mismatch rank `r`.
3. There is `Λ > 0` depending only on `d, R, β, B_Q, K, I` such that for every `δ ∈ (0, 1]` there
   is `L₀` such that for `L ≥ L₀`, every couple with `1 ≤ n ≤ |ln ε|³`, every order, every piece
   `b`, uniformly in `k` and `ξ`,
   `L^{-2nd} ∑_{κ ∈ 𝒟^b_{k,R}(C)} ∏_𝔫 A_𝔫(κ,ξ) ≤ Λ^{n+1} (δ/n)^n ε^{θ(g+r)}`.
The factor `min(1, 2β)` comes from the gain base `ε' = ε^{min(1,2β)}` (`gainBase_spec`). -/
theorem weighted_cut_rank_estimate_rat {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β) {R : ℝ}
    (hR : 0 < R) (BQ I : ℝ) (K : ℝ≥0) :
    (∀ (C : Couple) {n₁ n₂ : ℕ} {ι₁ ι₂ : ℤˣ} {η₁ η₂ : Fin 2}, C.T ∈ trees n₁ ι₁ η₁ →
      C.T' ∈ trees n₂ ι₂ η₂ → ∀ e ∈ C.compatibleOrders,
      (C.coordMatrix e * C.coordMatrixInv e = 1 ∧ C.coordMatrixInv e * C.coordMatrix e = 1) ∧
      Function.Bijective (C.coordMap (d := d) e) ∧
      C.rootR ∈ C.freeSet (C.edgeEnum e) ∧
      (∀ (k : Fin d → ℤ) (κ : C.Decorations d k), C.vtxWave κ.1 C.rootR = -k) ∧
      ((C.freeSet (C.edgeEnum e)).erase C.rootR).card = 2 * Fintype.card C.Node ∧
      (∀ g ∈ (C.freeSet (C.edgeEnum e)).erase C.rootR, ∃ w i, g = C.child w i) ∧
      (∀ w, C.nodeDeg e w ≤ 4) ∧ ∑ w, C.nodeDeg e w = 2 * Fintype.card C.Node ∧
      (∀ w, (C.phaseH e w).IsSymm) ∧
      (∀ (L : ℝ) (w : C.Node) (κ : C.Decoration d),
        C.tailPhase L κ e w =
          ∑ u, ∑ v, ((C.phaseH e w u v : ℤ) : ℝ) *
              (freq L (C.vtxWave κ (C.child w u.1)) ⬝ᵥ freq L (C.vtxWave κ (C.child w v.1))) +
            2 * ∑ u, (C.phaseSlope e L (C.vtxWave κ) w u ⬝ᵥ
              freq L (C.vtxWave κ (C.child w u.1))) +
            C.phaseTailConst e L (C.vtxWave κ) w ∧
        ((C.nodeSign w : ℤ) : ℝ) * C.nodeResonance L κ w =
          ∑ u, ∑ v, ((C.phaseH e w u v : ℤ) : ℝ) *
              (freq L (C.vtxWave κ (C.child w u.1)) ⬝ᵥ freq L (C.vtxWave κ (C.child w v.1))) +
            2 * ∑ u, (C.phaseSlope e L (C.vtxWave κ) w u ⬝ᵥ
              freq L (C.vtxWave κ (C.child w u.1))) +
            C.phaseLocalConst e L (C.vtxWave κ) w) ∧
      (∀ (L : ℝ) (w : C.Node) (κ κ' : C.Decoration d),
        (∀ g ∈ C.freeSet (C.edgeEnum e), 5 * ((e.symm w : ℕ) + 1) ≤ ((C.edgeEnum e).symm g : ℕ) →
          C.vtxWave κ g = C.vtxWave κ' g) →
        C.phaseSlope e L (C.vtxWave κ) w = C.phaseSlope e L (C.vtxWave κ') w ∧
        C.phaseTailConst e L (C.vtxWave κ) w = C.phaseTailConst e L (C.vtxWave κ') w ∧
        C.phaseLocalConst e L (C.vtxWave κ) w = C.phaseLocalConst e L (C.vtxWave κ') w) ∧
      (∀ (L : ℝ) (Q : Fin 2 → Multiplier d) (w μ : C.Node), e.symm w < e.symm μ →
        ∀ κ κ' : C.Decoration d, (∀ g ∈ C.freeSet (C.edgeEnum e), (∀ i, g ≠ C.child w i) →
          C.vtxWave κ g = C.vtxWave κ' g) →
        C.nodeWeight L Q κ μ = C.nodeWeight L Q κ' μ ∧ C.tailPhase L κ e μ = C.tailPhase L κ' e μ) ∧
      (∀ (L ε : ℝ) (κ : C.Decoration d) (w : C.Node), C.IsNeutralAt e L ε (C.vtxWave κ) w →
        C.nodeDeg e w ≤ 2 ∧ ∃ S : Finset (Fin 5 × Fin 5), S.card = C.nodeDeg e w ∧
          (∀ p ∈ S, p.1 ≠ p.2 ∧
            (C.vtxSign (C.child w p.1) : ℤ) = -(C.vtxSign (C.child w p.2) : ℤ) ∧
            Real.sqrt (sqNorm (freq L (C.vtxWave κ (C.child w p.1) +
              C.vtxWave κ (C.child w p.2)))) < ε ^ (1 / 2 : ℝ)) ∧
          ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
      (∀ (L ε R' : ℝ), 0 < ε → ∀ (k : Fin d → ℤ) (b : C.Node → Bool),
        (C.pieceE e L ε R' k b).Nonempty →
        ((∃ w, ¬C.IsResonant d w) → 1 ≤ C.goodDeg e b + C.cutRank e b) ∧
        ((∀ w, C.IsResonant d w) → C.goodDeg e b = 0 ∧ C.cutRank e b = 0))) ∧
    (∀ (C : Couple) (e : Fin (Fintype.card C.Node) ≃ C.Node), e ∈ C.compatibleOrders →
      ∀ (Fr : C.Node → Finset (Fin 5)) (par : C.Node → Fin 5 → Fin 5) (b : C.Node → Bool)
        (r : ℕ),
        Nat.card {σ : C.CouplingMaps // C.RealizesPattern e Fr par b σ ∧
          (C.withσ σ).cutRank e b = r} ≤
        (2 * Fintype.card C.Node + 1) ^ (2 * r) *
          ((∑ w, if b w = true then 0 else (Fr w).card) + r + 1).factorial) ∧
    (∃ Λ > 0, ∀ δ, 0 < δ → δ ≤ 1 → ∃ L₀ > 0, ∀ L, L₀ ≤ L →
      ∀ Q : Fin 2 → Multiplier d, (∀ η, ‖Q η‖ ≤ BQ) → (∀ η, LipschitzWith K fun p ↦ Q η p) →
        (∀ η, Integrable fun p ↦ Q η p) → (∀ η ι, ∫ p, ‖signedMultiplier (Q η) ι p‖ ≤ I) →
      ∀ (C : Couple) {n₁ n₂ : ℕ} {ι₁ ι₂ : ℤˣ} {η₁ η₂ : Fin 2}, C.T ∈ trees n₁ ι₁ η₁ →
        C.T' ∈ trees n₂ ι₂ η₂ → 1 ≤ Fintype.card C.Node →
        (Fintype.card C.Node : ℝ) ≤ |Real.log (L ^ (-1 / β))| ^ 3 →
      ∀ e ∈ C.compatibleOrders, ∀ (b : C.Node → Bool) (k : Fin d → ℤ) (ξ : ℝ),
        (L ^ (2 * Fintype.card C.Node * d))⁻¹ *
            ∑ κ ∈ C.pieceE e L (L ^ (-1 / β)) R k b,
              ∏ w, C.resolventFactor e L (L ^ (-1 / β)) δ ξ Q κ.1 w ≤
          Λ ^ (Fintype.card C.Node + 1) * (δ / Fintype.card C.Node) ^ Fintype.card C.Node *
            (L ^ (-1 / β)) ^ (min 1 (2 * β) * (32 * ((5 * d + 2 : ℕ) : ℝ))⁻¹ *
              ((C.goodDeg e b + C.cutRank e b : ℕ) : ℝ))) := by
  have hd0 : 0 < d := hd
  have hκ0 : 0 < min 1 (2 * β) := lt_min one_pos (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · -- 1. the coordinate system
    intro C n₁ n₂ ι₁ ι₂ η₁ η₂ hT hT' e he
    refine ⟨coordMatrix_unimodular, coordMap_bijective, rootR_mem_freeSet hT hT',
      fun k κ ↦ vtxWave_rootR_of_mem κ, card_freeSet_erase_rootR hT hT',
      fun g hg ↦ exists_child_of_mem_freeSet hd0 hT hT' he (mem_of_mem_erase hg)
        (ne_of_mem_erase hg), fun w ↦ ?_, ?_, fun w ↦ phaseH_isSymm w,
      fun L w κ ↦ ⟨tailPhase_eq_quad L w κ, signedNodeResonance_eq_quad L w κ⟩,
      fun L w κ κ' h ↦ ?_, fun L Q w μ hlt κ κ' h ↦ later_independent L Q hlt h,
      fun L ε κ w h ↦ exists_neutral_pairs he κ h,
      fun L ε R' hε k b hne ↦ ⟨fun hnr ↦ one_le_goodDeg_add_cutRank hd0 he hne hnr,
        fun hres ↦ goodDeg_eq_zero_and_cutRank_eq_zero hd0 he hε hne hres⟩⟩
    · have := groupDeg_le_four he (e.symm w)
      rwa [groupDeg_eq_nodeDeg, Equiv.apply_symm_apply] at this
    · rw [← sum_groupDeg hd0 he, ← Equiv.sum_comp e]
      rfl
    · have hag : C.AgreeFrom e (e.symm w + 1) (C.vtxWave κ) (C.vtxWave κ') := h
      exact ⟨phaseSlope_congr L hag, phaseTailConst_congr L hag, phaseLocalConst_congr L hag⟩
  · -- 2. the pairing count
    intro C e he Fr par b r
    have he' : ∀ σ : C.CouplingMaps, e ∈ (C.withσ σ).compatibleOrders := fun σ ↦ by
      rw [compatibleOrders_withσ]
      exact he
    have heq : Nat.card {σ : C.CouplingMaps // C.RealizesPattern e Fr par b σ ∧
        (C.withσ σ).cutRank e b = r} = Nat.card {σ : C.CouplingMaps //
          C.RealizesPattern e Fr par b σ ∧ (C.withσ σ).mismatchRank e b = r} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun σ ↦ by
        have h := cutRank_eq_mismatchRank (C := C.withσ σ) (he' σ) b
        exact and_congr_right fun _ ↦ ⟨fun h' ↦ h.symm.trans h', fun h' ↦ h.trans h'⟩)
    rw [heq]
    exact card_pairings_mismatchRank_le he Fr par b r
  · -- 3. the estimate
    set P : ℕ := 5 * d + 2 with hPdef
    have hP : 5 * d + 1 ≤ P := by omega
    set Ctr : ℝ := traceConst d P BQ K I
    set A : ℝ := (2 * R + 3) ^ (2 * d) * (max Ctr 1 * Real.sqrt (5 * d))
    set B : ℝ := max BQ 1 * (2 * R + 3) ^ (2 * d) * 9 ^ d
    have hR3 : (1 : ℝ) ≤ 2 * R + 3 := by linarith
    have hs1 : 1 ≤ Real.sqrt (5 * d) := by
      rw [Real.le_sqrt (by norm_num) (by positivity), one_pow]
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd0
      linarith
    have hA1 : 1 ≤ A := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR3)
      (one_le_mul_of_one_le_of_one_le (le_max_right _ _) hs1)
    have hΛ1 : 1 ≤ max A B := hA1.trans (le_max_left _ _)
    refine ⟨max A B, by linarith, fun δ hδ hδ1 ↦ ?_⟩
    obtain ⟨ε₀, hε₀, hε₀1, hsmall⟩ :=
      exists_poly_log_mul_rpow_le (BQ ^ P * 2 ^ (P + 1) * (10 * (R + 1)) ^ (5 * d) * 7 / δ)
        (15 * d + 3) (c := min 1 (2 * β) / 4) (by positivity)
    have hβ0 : 0 < β := hβ
    refine ⟨max 1 (ε₀ ^ (-β)), by positivity, fun L hL Q hBQ hK hQint hI C n₁ n₂ ι₁ ι₂ η₁ η₂
      hT hT' hn hnl e he b k ξ ↦ ?_⟩
    have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
    have hL0 : 0 < L := by linarith
    have hε : 0 < L ^ (-1 / β) := Real.rpow_pos_of_pos hL0 _
    have hneg : -1 / β ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hβ0.le
    have hεε₀ : L ^ (-1 / β) ≤ ε₀ := by
      have h1 : ε₀ ^ (-β) ≤ L := (le_max_right _ _).trans hL
      calc L ^ (-1 / β) ≤ (ε₀ ^ (-β)) ^ (-1 / β) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h1 hneg
        _ = ε₀ := by
            rw [← Real.rpow_mul hε₀.le, show -β * (-1 / β) = 1 by field_simp, Real.rpow_one]
    obtain ⟨hε'0, hεε', hε'1, hLε'⟩ := gainBase_spec hL1 hβ
    have hA := hsmall _ hε hεε₀
    set ε : ℝ := L ^ (-1 / β) with hεdef
    set ε' : ℝ := ε ^ min 1 (2 * β) with hε'def
    have hA' : BQ ^ P * 2 ^ (P + 1) * (10 * (R + 1)) ^ (5 * d) * 7 / δ *
        (|Real.log ε| + 1) ^ (15 * d + 3) * ε' ^ (1 / 4 : ℝ) ≤ 1 := by
      rw [hε'def, ← Real.rpow_mul hε.le, show min 1 (2 * β) * (1 / 4 : ℝ) = min 1 (2 * β) / 4 by
        ring]
      exact hA
    set ℓ : ℝ := |Real.log ε| + 1 with hℓdef
    have hℓ1 : 1 ≤ ℓ := by linarith [abs_nonneg (Real.log ε)]
    have hℓn : (Fintype.card C.Node : ℝ) + 1 ≤ ℓ ^ 3 := add_one_le_of_le_log_cube hnl
    have hBQ0 : 0 ≤ BQ := (norm_nonneg _).trans (hBQ 0)
    have hgood : ∀ q ≤ 5 * d, goodConst L ε ((Fintype.card C.Node : ℝ) / δ) P BQ
        ((2 * Fintype.card C.Node + 1) * ⌈R * L⌉) q ≤ ε' ^ (1 / 4 : ℝ) := fun q hq ↦
      goodConst_le_of_small hL1 hε hεε' hLε' hδ hδ1 hn hR.le hBQ0 hq hℓ1 hℓn hA'
    have hn1 : (1 : ℝ) ≤ Fintype.card C.Node := by exact_mod_cast hn
    have hν : (0 : ℝ) < Fintype.card C.Node / δ := div_pos (by linarith) hδ
    simp only [resolventFactor_eq]
    have hRHS0 : 0 ≤ max A B ^ (Fintype.card C.Node + 1) *
        (δ / Fintype.card C.Node) ^ Fintype.card C.Node *
        ε ^ (min 1 (2 * β) * (32 * ((5 * d + 2 : ℕ) : ℝ))⁻¹ *
          ((C.goodDeg e b + C.cutRank e b : ℕ) : ℝ)) := by
      have : 0 ≤ max A B := by linarith
      positivity
    by_cases hne : (C.pieceE e L ε R k b).Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty, mul_zero]
      exact hRHS0
    obtain ⟨κ₀, hκ₀⟩ := hne
    have hadm : ∀ w, b w = true → C.IsDeg e w := fun w hw ↦
      isDeg_of_isNeutralAt he (((mem_filter.mp hκ₀).2 w).mpr hw)
    have hCtr : ∀ w, C.neutralConst d P Q BQ (fun _ ↦ K) w ≤ Ctr :=
      fun w ↦ neutralConst_le hBQ0 K hI w
    have hw := weighted_pieceE_bound (ξ := ξ) hT hT' he hd0 hL1 hε hεε' hε'1 hLε' hν hP hBQ
      (K := fun _ ↦ K) hK hQint hR.le hCtr hgood k b hadm
    refine hw.trans ?_
    rw [← goodDeg_eq_sum, ← cutRank_eq_mismatchRank he]
    have hexp : ε' ^ (((C.goodDeg e b + C.cutRank e b : ℕ) : ℝ) / (32 * (P : ℝ))) =
        ε ^ (min 1 (2 * β) * (32 * ((5 * d + 2 : ℕ) : ℝ))⁻¹ *
          ((C.goodDeg e b + C.cutRank e b : ℕ) : ℝ)) := by
      rw [hε'def, ← Real.rpow_mul hε.le, div_eq_inv_mul, mul_assoc]
    rw [hexp]
    have hinv : ((((Fintype.card C.Node : ℝ) / δ) ^ Fintype.card C.Node)⁻¹) =
        (δ / Fintype.card C.Node) ^ Fintype.card C.Node := by
      rw [← inv_pow, inv_div]
    rw [hinv]
    have hpow : max A B ^ Fintype.card C.Node ≤ max A B ^ (Fintype.card C.Node + 1) :=
      pow_le_pow_right₀ hΛ1 (Nat.le_succ _)
    gcongr

end WaveTurbulence
