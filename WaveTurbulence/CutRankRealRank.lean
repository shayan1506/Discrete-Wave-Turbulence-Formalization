/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.CutRankExactStatement
public import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The mismatch rank as the rank of the real linear momentum maps

In eq. (3.18) of the paper, `r` is the rank of the linear momentum maps `∑_{𝔩 ∈ S} K_C(𝔩)`,
`S ∈ 𝒮_b(C)`, not of their values at a decoration. This file relates that rank to the rational
rank of the integer coefficient vectors used in the proofs.

* `realCutRank e b`: the rank over `ℝ` of the linear maps
  `∑_{𝔩 ∈ S} K_C(𝔩) : (ℝ^d)^{ℒ(C)_+} → ℝ^d`, `S ∈ 𝒮_b`.
* `finrank_span_intCast_real_eq_rat`: integer vectors have the same rank over `ℝ` and over `ℚ`
  (via `linearIndependent_algebraMap_comp_iff`).
* `realCutRank_eq_cutRank`: for `d ≥ 1`, `realCutRank = cutRank`.
* `weighted_cut_rank_estimate_real`: the weighted cut-rank estimate (Lemma 3.13 and the claims
  behind it) with `r` the real rank, for `d ≥ 1` and every `β > 0`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree Finset Torus MeasureTheory
open scoped NNReal

/-- **Integer vectors have the same rank over `ℝ` and over `ℚ`.** -/
theorem finrank_span_intCast_real_eq_rat {ι P : Type*} [Finite ι] [Finite P] (v : ι → P → ℤ) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun i p ↦ (v i p : ℝ))) =
      Module.finrank ℚ (Submodule.span ℚ (Set.range fun i p ↦ (v i p : ℚ))) := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℚ fun i p ↦ (v i p : ℚ)
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite P
  -- independence over `ℤ`, hence over `ℝ`
  have hliZ : LinearIndependent ℤ fun k ↦ v (a k) := by
    rw [← linearIndependent_algebraMap_comp_iff (S := ℚ)]
    convert hli using 1
    funext k p
    simp
  have hliR : LinearIndependent ℝ fun k p ↦ (v (a k) p : ℝ) := by
    have := (linearIndependent_algebraMap_comp_iff (S := ℝ)).mpr hliZ
    convert this using 1
    funext k p
    simp
  -- the real spans agree
  have hspanR : Submodule.span ℝ (Set.range fun k p ↦ (v (a k) p : ℝ)) =
      Submodule.span ℝ (Set.range fun i p ↦ (v i p : ℝ)) := by
    refine le_antisymm (Submodule.span_mono ?_) ?_
    · rintro _ ⟨k, rfl⟩
      exact ⟨a k, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hmem : (fun p ↦ (v i p : ℚ)) ∈ Submodule.span ℚ
          (Set.range fun k p ↦ (v (a k) p : ℚ)) := by
        have : (fun p ↦ (v i p : ℚ)) ∈ Submodule.span ℚ (Set.range fun i p ↦ (v i p : ℚ)) :=
          Submodule.subset_span ⟨i, rfl⟩
        rw [← hspan] at this
        exact this
      obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℚ |>.mp hmem
      refine Submodule.mem_span_range_iff_exists_fun ℝ |>.mpr ⟨fun k ↦ (c k : ℝ), ?_⟩
      funext p
      have := congrFun hc p
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      have h2 := congrArg (fun q : ℚ ↦ (q : ℝ)) this
      simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] at h2
      exact h2
  have h1 := finrank_span_eq_card hliR
  rw [hspanR] at h1
  have h2 : Module.finrank ℚ (Submodule.span ℚ (Set.range fun i p ↦ (v i p : ℚ))) =
      Fintype.card κ := by
    have := finrank_span_eq_card hli
    rw [hspan] at this
    exact this
  rw [h1, h2]

namespace Couple

variable {C : Couple} {d : ℕ} {e : Fin (Fintype.card C.Node) ≃ C.Node}

variable (C) in
/-- **The real rank** `r = rank {∑_{𝔩 ∈ S} K_C(𝔩) : S ∈ 𝒮_b}` (eq. (3.18)), taken for
the real linear momentum maps `(ℝ^d)^{ℒ(C)_+} → ℝ^d`. -/
def realCutRank (d : ℕ) (e : Fin (Fintype.card C.Node) ≃ C.Node) (lab : C.Node → Bool) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ
    ((fun S ↦ ∑ l ∈ S, C.leafMomentum d l) '' (C.selSets e lab : Set _)))

variable (C) in
/-- The real linear map `c ↦ ∑_m c_m · proj_m` from coefficient vectors to momentum maps. -/
def realizeR (d : ℕ) : (C.PosLeaf → ℝ) →ₗ[ℝ] ((C.PosLeaf → Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) where
  toFun c := ∑ m, c m • LinearMap.proj m
  map_add' c c' := by simp [add_smul, sum_add_distrib]
  map_smul' r c := by simp [smul_sum, mul_smul]

theorem realizeR_injective (hd : 0 < d) : Function.Injective (C.realizeR d) := by
  classical
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  funext m
  have h2 := LinearMap.congr_fun hc (Pi.single m fun _ ↦ (1 : ℝ))
  have h3 := congrFun h2 (⟨0, hd⟩ : Fin d)
  change (∑ m', c m' • LinearMap.proj m') (Pi.single m fun _ ↦ (1 : ℝ)) (⟨0, hd⟩ : Fin d) =
    (0 : Fin d → ℝ) (⟨0, hd⟩ : Fin d) at h3
  rw [LinearMap.sum_apply, Finset.sum_apply,
    sum_eq_single m (fun b _ hb ↦ by simp [hb]) (by simp)] at h3
  simpa using h3

theorem sum_leafMomentum_eq (S : Finset (CoupleLeaf C.T C.T')) :
    ∑ l ∈ S, C.leafMomentum d l = C.realizeR d fun p ↦ (C.setMomentum S p : ℝ) := by
  have h1 : ∀ c : C.PosLeaf → ℤ, C.realize d c = C.realizeR d fun p ↦ (c p : ℝ) := fun c ↦ rfl
  have h2 : (fun p ↦ (C.setMomentum S p : ℤ)) = ∑ l ∈ S, C.leafCoeff l := by
    funext p
    simp [setMomentum, Finset.sum_apply]
  simp only [leafMomentum_eq_realize]
  rw [← map_sum, ← h2]
  exact h1 _

/-- **The real rank is the rational rank**: for `d ≥ 1`, `realCutRank = cutRank`. -/
theorem realCutRank_eq_cutRank (hd : 0 < d) (lab : C.Node → Bool) :
    C.realCutRank d e lab = C.cutRank e lab := by
  classical
  have himg : (fun S ↦ ∑ l ∈ S, C.leafMomentum d l) '' (C.selSets e lab : Set _) =
      C.realizeR d '' ((fun S p ↦ (C.setMomentum S p : ℝ)) '' (C.selSets e lab : Set _)) := by
    rw [Set.image_image]
    exact Set.image_congr fun S _ ↦ sum_leafMomentum_eq S
  unfold realCutRank cutRank
  rw [himg, Submodule.span_image,
    LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (realizeR_injective hd) _).symm,
    Set.image_eq_range, Set.image_eq_range]
  exact finrank_span_intCast_real_eq_rat
    (fun S : (C.selSets e lab : Set (Finset (CoupleLeaf C.T C.T'))) ↦ C.setMomentum S.1)

end Couple

open Couple

/-- **The weighted cut-rank estimate** (Lemma 3.13 and the claims of Section 3.2 behind it), for
`d ≥ 1` and every `β > 0` (`P = 5d + 2`, `θ = min(1, 2β) (32P)⁻¹`), with the rank `r` taken
literally, as in eq. (3.18), as the rank of the real linear momentum maps `∑_{𝔩 ∈ S} K_C(𝔩)`,
`S ∈ 𝒮_b` (`realCutRank`). Corollary of `weighted_cut_rank_estimate_rat` and
`realCutRank_eq_cutRank`. -/
theorem weighted_cut_rank_estimate_real {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β) {R : ℝ}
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
        ((∃ w, ¬C.IsResonant d w) → 1 ≤ C.goodDeg e b + C.realCutRank d e b) ∧
        ((∀ w, C.IsResonant d w) → C.goodDeg e b = 0 ∧ C.realCutRank d e b = 0))) ∧
    (∀ (C : Couple) (e : Fin (Fintype.card C.Node) ≃ C.Node), e ∈ C.compatibleOrders →
      ∀ (Fr : C.Node → Finset (Fin 5)) (par : C.Node → Fin 5 → Fin 5) (b : C.Node → Bool)
        (r : ℕ),
        Nat.card {σ : C.CouplingMaps // C.RealizesPattern e Fr par b σ ∧
          (C.withσ σ).realCutRank d e b = r} ≤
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
              ((C.goodDeg e b + C.realCutRank d e b : ℕ) : ℝ))) := by
  have hd0 : 0 < d := hd
  obtain ⟨h1, h2, h3⟩ := weighted_cut_rank_estimate_rat hd hβ hR BQ I K
  refine ⟨?_, ?_, ?_⟩
  · intro C n₁ n₂ ι₁ ι₂ η₁ η₂ hT hT' e he
    simp only [realCutRank_eq_cutRank hd0]
    exact h1 C hT hT' e he
  · intro C e he Fr par b r
    refine (Nat.card_congr (Equiv.subtypeEquivRight fun σ ↦ ?_)).trans_le (h2 C e he Fr par b r)
    have h := realCutRank_eq_cutRank (C := C.withσ σ) (e := e) hd0 b
    exact and_congr_right fun _ ↦ ⟨fun h' ↦ h.symm.trans h', fun h' ↦ h.trans h'⟩
  · simp only [realCutRank_eq_cutRank hd0]
    exact h3

end WaveTurbulence
