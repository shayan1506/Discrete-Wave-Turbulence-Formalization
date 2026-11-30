/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.FlowerCutRankFamily
public import WaveTurbulence.FlowerCutRankMismatch
public import WaveTurbulence.FlowerCouples
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Counting flower classes: restricted patterns, the flower `σ` subset and the shifted series

The counting part of the library's proof of Proposition 3.24 (flower-kernel estimate): the
per-class bound, the count of the coupling maps by rank, and the summation over the complexities
in the last display of the proof of Proposition 3.24. The same counts serve for the time
derivatives of the flower kernels.

Setting (as in `FlowerCutRankFamily` and `FlowerCutRankMismatch`): a couple `C` whose trees are
fixed while the coupling map varies, a compatible enumeration `e`, a block mask `blk` (`none` at
the `q` pinned nodes: `q = 2` for the flower kernels, `q = 4` for their time derivatives), and a
labelling `λ` (`true` = neutral) at the non-pinned nodes. The flower complexity is
`h = g + (r-1)₊` (`Couple.flowerComplexity`): `g` is the good degree of the non-pinned nodes and
`r` the rank of the restricted selected rows.

## The per-class bound (behind eq. (3.68))

* `Couple.famPiece_flower_class_bound`: `L^{-2nd} ∑_{κ ∈ b} ∏_𝔫 A_𝔫(κ) ≤ Λ^n W ε'^{θh}` with
  `θ = 1/(40P)`, `Λ = flowerClassConst`, `W = famWeight`, for a gain base `ε'` with
  `ε ≤ ε' ≤ 1` and `1/L ≤ √ε'` (in the application `ε' = ε^{min(1,2β)}`, `gainBase_spec`). It
  feeds the rank volume `flower_sum_le_rank_volume_half` (`FlowerCutRankMismatch.lean`) into the
  Hölder bound `famPiece_weighted_bound` (`FlowerCutRankFamily.lean`).

## Restricted patterns and the flower `σ` subset (the pairing count, eq. (3.27))

* `Couple.card_filter_patRank_le`: in any set `S` of coupling maps, at most
  `((s+1)²+1)^r (2n - s + r + 1)!` have pattern rank `r` (`card_patRank_eq_le`, the library's form
  of Lemma 3.14). The flower condition `σ(𝔣₀) = 𝔣₁` only selects a subset.
* `Couple.sum_pattern_flower_le`: let the pattern be valid with `s ≤ 2n`, and let `G σ` be a
  good degree with `s + G σ ≤ 2n ≤ s + G σ + c`. Then
  `∑_{σ ∈ S} φ(G σ + (r_σ-1)₊) ≤ flowerSeries n c φ`.
* `Couple.flowerWeight C e blk φ = ∑_{λ admissible} φ(h(λ))`.
  `Couple.sum_couplingMaps_flowerWeight_le` bounds its sum over `σ ∈ S` by
  `200000^n flowerSeries n (4q) φ`. The restricted patterns are valid
  (`validPat_selPairs_flowerLab`), `s + g + p = 2n`, and `p ≤ 4q`.
* `sum_flowerCoupleFinset_le`: a nonnegative sum over `\tilde 𝒞` is at most the sum over the
  flower-tree pairs and the coupling maps with `σ(𝔣₀) = 𝔣₁`.

## The complexity series (the summation over the complexities in the proof of Proposition 3.24)

* `flowerSeries n c φ = ∑_{g, r ≤ 2n} ((2n+1)²+1)^r (g+r+c+1)! φ(g + (r-1)₊)`. The weights are
  `posWeight θ ε` (`h ≥ 1`) and `zeroWeight` (`h = 0`), with `ε^{θh} = zeroWeight + posWeight`.
* `shiftedSeries n c θ ε = ∑_{h=1}^{4n} ((2n+1)²+1)^{h+1} (h+c+2)! ε^{θh}`: `(h+10)!` for the
  flower kernels and `(h+18)!` for their time derivatives. `flowerSeries_posWeight_le`:
  `flowerSeries n c φ₊ ≤ (2n+1)² shiftedSeries`.
* `shiftedSeries_small` and `exists_eps_flowerSeries`: for `n ≤ |ln ε|³` and small `ε`,
  `flowerSeries n c φ₊ ≤ ε^{θ/2}` and `flowerSeries n c (h ↦ ε^{θh}) ≤ 9 (c+2)! 4^n`.
* `flowerSeries_zeroWeight_le`, `flowerSeries_zeroWeight_le_pow`: `≤ 2((2n+1)²+1)(c+2)!` and
  `≤ 8 (c+2)! 4^n`.
* `Couple.exists_eps_sum_couplingMaps_flowerWeight`: the combined counting statement over
  `σ ∈ S`.

## Zero complexity

* `Couple.blockDamp` (`ν_b = s_b/δ`) and `Couple.famWeight_blockDamp_le`:
  `W ≤ δ^{∑ s_b}/∏ s_b!`. The right side bounds the volume of the product of the block simplices,
  so both cases carry the same order factor.

## Comparison with the proof in the paper

* The double sum over `(g, r)` contains every multiplicity. The reduction to a single sum over
  `h` costs `(2n+1)²` (`flowerSeries_posWeight_le`), and the polylogarithmic smallness absorbs it.
* The co-tree, and with it `g`, `p`, the degenerate nodes and the partners, depends on `σ`. As in
  the library's proof of Proposition 3.16, the patterns `(𝒮_b, p)` are enumerated, and the good
  degree is summed over; only `s + g ≤ 2n ≤ s + g + 4q` is used.
* Spanning forests are encoded as in the library's proof of Proposition 3.16, with
  `((s+1)²+1)^r` in place of the factor `(s+1)^{2r}` of eq. (3.27). The library takes
  `θ = 1/(40P)` (the internal choice of `FlowerCutRankFamily`) in place of the paper's
  `θ = min{1,2β}/(32P)`; the factor `min{1,2β}` enters through the gain base `ε'`. The constants
  are explicit.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree Finset Torus MeasureTheory
open scoped NNReal

namespace FlowerCutRank

/-- The constant of the flower class bound: the maximum of the Hölder constant `famHolderConst`
(`FlowerCutRankFamily.lean`) and the rank-volume constant `max(B_Q,1)(2R+3)^{2d} 9^d`
(`FlowerCutRankMismatch.lean`). -/
def flowerClassConst (d p : ℕ) (R Ctr BQ : ℝ) : ℝ :=
  max (famHolderConst d p R Ctr) (max BQ 1 * (2 * R + 3) ^ (2 * d) * 9 ^ d)

theorem one_le_flowerClassConst {d p : ℕ} {R : ℝ} (hR : 0 ≤ R) (Ctr BQ : ℝ) :
    1 ≤ flowerClassConst d p R Ctr BQ :=
  (one_le_famHolderConst hR Ctr).trans (le_max_left _ _)

end FlowerCutRank

namespace Couple

variable {C : Couple} {d : ℕ} {e : Fin (Fintype.card C.Node) ≃ C.Node}

/-! ### The flower complexity and the per-class bound -/

variable (C) in
/-- The **flower complexity** `h = g + (r-1)₊` of a labelling:
`g` is the good degree of the non-pinned nodes (`flowerGoodDeg`) and `r` the rank of the restricted
selected rows (`mismatchRank` of `flowerLab blk λ`); `(r-1)₊` is the truncated `r - 1`. -/
def flowerComplexity (e : Fin (Fintype.card C.Node) ≃ C.Node) (blk : C.Node → Option (Fin 4))
    (lab : C.Node → Bool) : ℕ :=
  C.flowerGoodDeg e blk lab + (C.mismatchRank e (flowerLab blk lab) - 1)

/-- The good degree `famGoodDeg` of `FlowerCutRankFamily` is the good degree `flowerGoodDeg` of
`FlowerCutRankMismatch`. -/
theorem famGoodDeg_eq_flowerGoodDeg (blk : C.Node → Option (Fin 4)) (lab : C.Node → Bool) :
    C.famGoodDeg e blk lab = C.flowerGoodDeg e blk lab := by
  rw [famGoodDeg, famGoodSet, flowerGoodDeg, sum_filter]

variable {blk : C.Node → Option (Fin 4)} {L ε : ℝ} {ν ξ : Fin 4 → ℝ} {Q : Fin 2 → Multiplier d}

/-- **The flower class bound** (the per-class bound behind eq. (3.68); it serves also for the
time derivatives of the flower kernels), with `θ = 1/(40P)`: for a decoration class `b` (`famPiece`,
flower momentum fixed, Gaussian leaves in `B_R`, classification `λ` at the non-pinned nodes),
`L^{-2nd} ∑_{κ ∈ b} ∏_𝔫 A_𝔫(κ) ≤ Λ^n W ε^{θ h}`, where `W = ∏_b ν_b^{-s_b}` (`famWeight`),
`h = g + (r-1)₊` (`flowerComplexity`) and `Λ = flowerClassConst d p R C_tr B_Q`.
It combines the Hölder bound `famPiece_weighted_bound` with the rank volume
`flower_sum_le_rank_volume_half` (with `r` replaced by `(r-1)₊`). -/
theorem famPiece_flower_class_bound (he : e ∈ C.compatibleOrders) (hd : 0 < d) (hL : 1 ≤ L)
    (hε : 0 < ε) {ε' : ℝ} (hεε' : ε ≤ ε') (hε'1 : ε' ≤ 1) (hLε' : 1 / L ≤ Real.sqrt ε') {P : ℕ}
    (hP : 5 * d + 1 ≤ P)
    {BQ : ℝ} (hBQ : ∀ η, ‖Q η‖ ≤ BQ) {K : Fin 2 → ℝ≥0}
    (hK : ∀ η, LipschitzWith (K η) fun p ↦ Q η p) (hQint : ∀ η, Integrable fun p ↦ Q η p)
    {R : ℝ} (hR : 0 ≤ R) (hn : 1 ≤ Fintype.card C.Node) {p : ℕ}
    (hpin : (univ.filter fun a : Fin (Fintype.card C.Node) ↦ blk (e a) = none).card ≤ p)
    (hν : ∀ w b, blk w = some b → 0 < ν b) {Ctr : ℝ}
    (hCtr : ∀ w, blk w ≠ none → C.neutralConst d P Q BQ K w ≤ Ctr)
    (hgood : ∀ w b, blk w = some b → ∀ q ≤ 5 * d,
      goodConst L ε (ν b) P BQ ((2 * Fintype.card C.Node + 1) * ⌈R * L⌉) q ≤ ε' ^ (1 / 4 : ℝ))
    (k : Fin d → ℤ) (p₀ : C.PosLeaf) (k₀ : Fin d → ℤ) (lab : C.Node → Bool) :
    (L ^ (2 * Fintype.card C.Node * d))⁻¹ *
        ∑ κ ∈ C.famPiece e blk L ε R k p₀ k₀ lab,
          ∏ w, C.maskFactor e blk L ε ν ξ Q (C.vtxWave κ.1) w ≤
      FlowerCutRank.flowerClassConst d p R Ctr BQ ^ Fintype.card C.Node *
        C.famWeight blk ν * ε' ^ (1 / (40 * (P : ℝ)) * (C.flowerComplexity e blk lab : ℝ)) := by
  have hrank := flower_sum_le_rank_volume_half (ξ := ξ) hd hL hε hεε' hε'1 hLε' hR hν hBQ p₀ k₀
    (C.famPiece e blk L ε R k p₀ k₀ lab) famPiece_spec
  rw [← famWeight_eq_prod_blocks] at hrank
  have h := famPiece_weighted_bound (ξ := ξ) he hd hL hε (hε.trans_le hεε') hε'1 hP hBQ hK hQint
    hR hn hpin hν hCtr hgood k p₀ k₀ lab (by positivity) hrank
  refine h.trans (le_of_eq ?_)
  rw [famGoodDeg_eq_flowerGoodDeg, flowerComplexity]
  congr 2
  push_cast
  ring

end Couple

/-! ### The flower complexity series -/

/-- **The flower complexity series** (the double sum over `g, r` in the last display of the proof
of Proposition 3.24): for a weight `φ` on complexities,
`∑_{g ≤ 2n} ∑_{r ≤ 2n} ((2n+1)²+1)^r (g + r + c + 1)! φ(g + (r-1)₊)`.
With `c = 4q` (`q` pinned nodes) the factorial is the paper's `(g + r + 9)!` for the flower kernels
(`q = 2`), and `(g + r + 17)!` for their time derivatives (`q = 4`). The pair `(g, r)` runs over
all good degrees and ranks, so the multiplicity of a complexity `h` is built in. -/
def flowerSeries (n c : ℕ) (φ : ℕ → ℝ) : ℝ :=
  ∑ g ∈ range (2 * n + 1), ∑ r ∈ range (2 * n + 1),
    (((2 * n + 1) ^ 2 + 1 : ℕ) : ℝ) ^ r * ((g + r + c + 1).factorial : ℝ) * φ (g + (r - 1))

theorem flowerSeries_nonneg (n c : ℕ) {φ : ℕ → ℝ} (hφ : ∀ h, 0 ≤ φ h) :
    0 ≤ flowerSeries n c φ :=
  sum_nonneg fun g _ ↦ sum_nonneg fun r _ ↦ mul_nonneg (by positivity) (hφ _)

theorem flowerSeries_add (n c : ℕ) (φ ψ : ℕ → ℝ) :
    flowerSeries n c (fun h ↦ φ h + ψ h) = flowerSeries n c φ + flowerSeries n c ψ := by
  unfold flowerSeries
  rw [← sum_add_distrib]
  refine sum_congr rfl fun g _ ↦ ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun r _ ↦ by ring

namespace Couple

/-! ### Restricted patterns: the count for one pattern -/

open Classical in
/-- **The pairing count for one pattern, on a subset of coupling maps** (eq. (3.27), restricted
to a subset such as the coupling maps with `σ(𝔣₀) = 𝔣₁`): for any set `S` of coupling maps, at
most `((s+1)²+1)^r ((2n+1) - (s+1-r) + 1)!` of them have pattern rank `r`. -/
theorem card_filter_patRank_le (C : Couple) {sel : Finset (C.Node × Fin 5)}
    {par : C.Node → Fin 5 → Fin 5} (hv : C.ValidPat sel par) (S : Finset C.CouplingMaps)
    (r : ℕ) :
    (S.filter fun σ ↦ patRank C sel par σ = r).card ≤ ((sel.card + 1) ^ 2 + 1) ^ r *
      (2 * Fintype.card C.Node + 1 - (sel.card + 1 - r) + 1).factorial := by
  have h := card_patRank_eq_le hv r
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  exact (card_le_card (filter_subset_filter _ (subset_univ S))).trans h

open Classical in
/-- **The rank sum for one restricted pattern.** Let `(sel, par)` be a valid pattern with
`s ≤ 2n` pairs, `G σ` a good degree depending on the coupling map, and `c` a bound on the pinned
degree, so that `s + G σ ≤ 2n ≤ s + G σ + c` (the identity `s + g + p = 2n` with `0 ≤ p ≤ 4q`).
Then for any set `S` of coupling maps (e.g. the flower subset `σ(𝔣₀) = 𝔣₁`),
`∑_{σ ∈ S} φ(G σ + (r_σ - 1)₊) ≤ flowerSeries n c φ`: the maps of good degree `g` and rank `r`
number at most `((s+1)²+1)^r (2n - s + r + 1)! ≤ ((2n+1)²+1)^r (g + r + c + 1)!`. -/
theorem sum_pattern_flower_le (C : Couple) {sel : Finset (C.Node × Fin 5)}
    {par : C.Node → Fin 5 → Fin 5} (hv : C.ValidPat sel par)
    (hs : sel.card ≤ 2 * Fintype.card C.Node) (c : ℕ) (G : C.CouplingMaps → ℕ) {φ : ℕ → ℝ}
    (hφ : ∀ h, 0 ≤ φ h) (S : Finset C.CouplingMaps) :
    ∑ σ ∈ S, (if sel.card + G σ ≤ 2 * Fintype.card C.Node ∧
        2 * Fintype.card C.Node ≤ sel.card + G σ + c then
      φ (G σ + (patRank C sel par σ - 1)) else 0) ≤
      flowerSeries (Fintype.card C.Node) c φ := by
  classical
  set n := Fintype.card C.Node with hn
  set s := sel.card with hsdef
  set S' := S.filter fun σ ↦ s + G σ ≤ 2 * n ∧ 2 * n ≤ s + G σ + c with hS'
  rw [← sum_filter]
  have hmaps : ∀ σ ∈ S', (G σ, patRank C sel par σ) ∈ range (2 * n + 1) ×ˢ range (2 * n + 1) := by
    intro σ hσ
    have h1 := (mem_filter.mp hσ).2
    have h2 := patRank_le C sel par σ
    simp only [mem_product, mem_range]
    omega
  rw [← sum_fiberwise_of_maps_to hmaps, sum_product]
  unfold flowerSeries
  refine sum_le_sum fun g _ ↦ sum_le_sum fun r _ ↦ ?_
  set F := S'.filter fun σ ↦ (G σ, patRank C sel par σ) = (g, r) with hF
  have hval : ∀ σ ∈ F, φ (G σ + (patRank C sel par σ - 1)) = φ (g + (r - 1)) := by
    intro σ hσ
    have h := (mem_filter.mp hσ).2
    simp only [Prod.mk.injEq] at h
    rw [h.1, h.2]
  rw [sum_congr rfl hval, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hφ _)
  -- the count
  have hcard : F.card ≤ ((2 * n + 1) ^ 2 + 1) ^ r * (g + r + c + 1).factorial := by
    rcases F.eq_empty_or_nonempty with hFe | ⟨σ₀, hσ₀⟩
    · rw [hFe, card_empty]
      exact Nat.zero_le _
    obtain ⟨hσ₀S', hσ₀gr⟩ := mem_filter.mp hσ₀
    obtain ⟨-, hσ₀c⟩ := mem_filter.mp hσ₀S'
    simp only [Prod.mk.injEq] at hσ₀gr
    obtain ⟨hg, hr⟩ := hσ₀gr
    have hrs : r ≤ s := hr ▸ patRank_le C sel par σ₀
    have hsub : F ⊆ S.filter fun σ ↦ patRank C sel par σ = r := by
      intro σ hσ
      obtain ⟨hσS', hσgr⟩ := mem_filter.mp hσ
      simp only [Prod.mk.injEq] at hσgr
      exact mem_filter.mpr ⟨(mem_filter.mp hσS').1, hσgr.2⟩
    refine (card_le_card hsub).trans ((card_filter_patRank_le C hv S r).trans ?_)
    refine Nat.mul_le_mul (Nat.pow_le_pow_left ?_ r) (Nat.factorial_le ?_)
    · have h1 : sel.card + 1 ≤ 2 * n + 1 := by omega
      exact Nat.add_le_add_right (Nat.pow_le_pow_left h1 2) 1
    · rw [hg] at hσ₀c
      omega
  exact_mod_cast hcard

end Couple

namespace Couple

/-! ### The flower weight summed over the flower `σ` subset -/

open Classical in
/-- **The flower weight** `∑_λ φ(h(λ))` of a couple, for a fixed enumeration `e` and block mask
`blk`: the sum over the labellings `λ` that are `false` at the pinned nodes (`famLabels`) and whose
non-pinned neutral nodes are degenerate (the other classes are empty, `famPiece_eq_empty`), of the
weight `φ` of the flower complexity `h = g + (r-1)₊`. With `φ(h) = ε^{θh}` this is the flower
analogue of `cutWeight` (the library's proof of Proposition 3.16). -/
def flowerWeight (C : Couple) (e : Fin (Fintype.card C.Node) ≃ C.Node)
    (blk : C.Node → Option (Fin 4)) (φ : ℕ → ℝ) : ℝ :=
  ∑ lab ∈ C.famLabels blk,
    if ∀ w, blk w ≠ none → lab w = true → C.IsDeg e w then φ (C.flowerComplexity e blk lab)
    else 0

theorem flowerWeight_nonneg (C : Couple) (e : Fin (Fintype.card C.Node) ≃ C.Node)
    (blk : C.Node → Option (Fin 4)) {φ : ℕ → ℝ} (hφ : ∀ h, 0 ≤ φ h) :
    0 ≤ C.flowerWeight e blk φ :=
  sum_nonneg fun lab _ ↦ by split_ifs <;> [exact hφ _; exact le_rfl]

open Classical in
/-- **The flower weights summed over coupling maps**, for fixed trees (the base couple `C`), a
compatible enumeration `e` and a block mask `blk` with at most `q` pinned nodes: for any set `S`
of coupling maps (the flower subset `σ(𝔣₀) = 𝔣₁` in the application),
`∑_{σ ∈ S} ∑_λ φ(h_σ(λ)) ≤ 200000^n flowerSeries n (4q) φ`.
Here `200000 = 2 · 2^5 · 5^5` counts the labels, selected sets and partner functions per node (the
restricted patterns `(𝒮_b, p)` of `C_σ` are valid, `validPat_selPairs_flowerLab`), and the count of
coupling maps per pattern and rank is `sum_pattern_flower_le`, with `s + g + p = 2n`, `p ≤ 4q`
(`card_selPairs_flowerLab_add`, `flowerPinDeg_le_of_card`). -/
theorem sum_couplingMaps_flowerWeight_le (C : Couple) {e : Fin (Fintype.card C.Node) ≃ C.Node}
    (he : e ∈ C.compatibleOrders) {blk : C.Node → Option (Fin 4)} {q : ℕ}
    (hq : (univ.filter fun a : Fin (Fintype.card C.Node) ↦ blk (e a) = none).card ≤ q)
    {φ : ℕ → ℝ} (hφ : ∀ h, 0 ≤ φ h) (S : Finset C.CouplingMaps) :
    ∑ σ ∈ S, (C.withσ σ).flowerWeight e blk φ ≤
      (200000 : ℝ) ^ Fintype.card C.Node * flowerSeries (Fintype.card C.Node) (4 * q) φ := by
  -- the pattern terms
  set T : (C.Node → Bool) → (Finset (C.Node × Fin 5) × (C.Node → Fin 5 → Fin 5)) →
      C.CouplingMaps → ℝ := fun lab p σ ↦
    if C.ValidPat p.1 p.2 ∧ p.1.card ≤ 2 * Fintype.card C.Node then
      (if p.1.card + (C.withσ σ).flowerGoodDeg e blk lab ≤ 2 * Fintype.card C.Node ∧
          2 * Fintype.card C.Node ≤ p.1.card + (C.withσ σ).flowerGoodDeg e blk lab + 4 * q then
        φ ((C.withσ σ).flowerGoodDeg e blk lab + (patRank C p.1 p.2 σ - 1)) else 0)
    else 0 with hTdef
  have hT0 : ∀ lab p σ, 0 ≤ T lab p σ := fun lab p σ ↦ by
    simp only [hTdef]
    split_ifs <;> first | exact hφ _ | exact le_rfl
  have hpt : ∀ σ : C.CouplingMaps,
      (C.withσ σ).flowerWeight e blk φ ≤ ∑ lab : C.Node → Bool, ∑ p, T lab p σ := by
    intro σ
    have hcardσ : Fintype.card (C.withσ σ).Node = Fintype.card C.Node := rfl
    have he' : e ∈ (C.withσ σ).compatibleOrders := by
      rw [compatibleOrders_withσ]
      exact he
    unfold flowerWeight
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun lab _ _ ↦ ?_).trans
      (sum_le_sum fun lab _ ↦ ?_)
    · split_ifs
      · exact hφ _
      · exact le_rfl
    · split_ifs with hadm
      · have hv : (C.withσ σ).ValidPat ((C.withσ σ).selPairs e (flowerLab blk lab))
            ((C.withσ σ).partner e) :=
          validPat_selPairs_flowerLab (C := C.withσ σ) (blk := blk) (lab := lab) he' hadm
        have hadd : Finset.card (α := C.Node × Fin 5)
            ((C.withσ σ).selPairs e (flowerLab blk lab)) +
            (C.withσ σ).flowerGoodDeg e blk lab + (C.withσ σ).flowerPinDeg e blk =
              2 * Fintype.card C.Node :=
          card_selPairs_flowerLab_add (C := C.withσ σ) (d := 1) one_pos he'
        have hpin : (C.withσ σ).flowerPinDeg e blk ≤ 4 * q :=
          flowerPinDeg_le_of_card (C := C.withσ σ) he' hq
        have hr := mismatchRank_withσ C σ he' (flowerLab blk lab)
        refine le_trans ?_ (single_le_sum (f := fun p ↦ T lab p σ) (fun p _ ↦ hT0 lab p σ)
          (mem_univ ((C.withσ σ).selPairs e (flowerLab blk lab), (C.withσ σ).partner e)))
        simp only [hTdef]
        rw [ite_eq_left ⟨hv, by omega⟩, ite_eq_left ⟨by omega, by omega⟩]
        unfold flowerComplexity
        exact (congrArg (fun x ↦ φ ((C.withσ σ).flowerGoodDeg e blk lab + (x - 1))) hr).le
      · exact sum_nonneg fun p _ ↦ hT0 lab p σ
  have hpat : ∀ lab p, ∑ σ ∈ S, T lab p σ ≤ flowerSeries (Fintype.card C.Node) (4 * q) φ := by
    intro lab p
    by_cases hp : C.ValidPat p.1 p.2 ∧ p.1.card ≤ 2 * Fintype.card C.Node
    · simp only [hTdef, ite_eq_left hp]
      exact sum_pattern_flower_le C hp.1 hp.2 (4 * q)
        (fun σ ↦ (C.withσ σ).flowerGoodDeg e blk lab) hφ S
    · simp only [hTdef, ite_eq_right_iff.mpr (fun h ↦ absurd h hp), sum_const_zero]
      exact flowerSeries_nonneg (Fintype.card C.Node) (4 * q) hφ
  calc ∑ σ ∈ S, (C.withσ σ).flowerWeight e blk φ
      ≤ ∑ σ ∈ S, ∑ lab : C.Node → Bool, ∑ p, T lab p σ := sum_le_sum fun σ _ ↦ hpt σ
    _ = ∑ lab : C.Node → Bool, ∑ p, ∑ σ ∈ S, T lab p σ := by
        rw [sum_comm]
        exact sum_congr rfl fun lab _ ↦ sum_comm
    _ ≤ ∑ _lab : C.Node → Bool, ∑ _p : Finset (C.Node × Fin 5) × (C.Node → Fin 5 → Fin 5),
          flowerSeries (Fintype.card C.Node) (4 * q) φ :=
        sum_le_sum fun lab _ ↦ sum_le_sum fun p _ ↦ hpat lab p
    _ = (200000 : ℝ) ^ Fintype.card C.Node * flowerSeries (Fintype.card C.Node) (4 * q) φ := by
        rw [sum_const, sum_const, card_univ, card_univ, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc]
        congr 1
        have hc : Fintype.card (C.Node → Bool) *
            Fintype.card (Finset (C.Node × Fin 5) × (C.Node → Fin 5 → Fin 5)) =
            200000 ^ Fintype.card C.Node := by
          rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_prod, Fintype.card_finset,
            Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin]
          rw [mul_comm (Fintype.card C.Node) 5, pow_mul, ← mul_pow, ← mul_pow]
          norm_num
        exact_mod_cast hc

end Couple

namespace Couple

variable {C : Couple} {d : ℕ} {e : Fin (Fintype.card C.Node) ≃ C.Node}
variable {blk : C.Node → Option (Fin 4)} {L ε : ℝ} {ν ξ : Fin 4 → ℝ} {Q : Fin 2 → Multiplier d}

end Couple

namespace Couple

end Couple

/-! ### The shifted complexity series and its smallness -/

/-- The positive-complexity weight `φ₊(h) = ε^{θh}` for `h ≥ 1` and `φ₊(0) = 0`. -/
def posWeight (θ ε : ℝ) (h : ℕ) : ℝ := if 1 ≤ h then ε ^ (θ * h) else 0

/-- The zero-complexity weight `φ₀(h) = [h = 0]`. -/
def zeroWeight (h : ℕ) : ℝ := if h = 0 then 1 else 0

theorem posWeight_nonneg (θ : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (h : ℕ) : 0 ≤ posWeight θ ε h := by
  unfold posWeight
  split_ifs <;> positivity

/-- `ε^{θh} = φ₀(h) + φ₊(h)`. -/
theorem rpow_eq_zeroWeight_add_posWeight (θ ε : ℝ) (h : ℕ) :
    ε ^ (θ * h) = zeroWeight h + posWeight θ ε h := by
  unfold zeroWeight posWeight
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simp
  · have h0 : h ≠ 0 := by omega
    have h1 : 1 ≤ h := hh
    simp [h0, h1]

/-- **The shifted complexity series** (the single sum over `h` in the last display of the proof of
Proposition 3.24): `∑_{h=1}^{4n} ((2n+1)²+1)^{h+1} (h + c + 2)! ε^{θh}`. With `c = 4q` the
factorial is `(h + 10)!` for the flower kernels (`q = 2`) and `(h + 18)!` for their time
derivatives (`q = 4`); the factor `((2n+1)²+1)^{h+1}` comes from the library's encoding of
spanning forests (`card_patRank_eq_le`). -/
def shiftedSeries (n c : ℕ) (θ ε : ℝ) : ℝ :=
  ∑ h ∈ Icc 1 (4 * n), (((2 * n + 1) ^ 2 + 1 : ℕ) : ℝ) ^ (h + 1) * ((h + c + 2).factorial : ℝ) *
    ε ^ (θ * h)

theorem shiftedSeries_nonneg (n c : ℕ) (θ : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ shiftedSeries n c θ ε :=
  sum_nonneg fun h _ ↦ by positivity

/-- **From the double sum to the shifted series**: a pair `(g, r)` of complexity
`h = g + (r-1)₊ ≥ 1` has `r ≤ h + 1` and `g + r ≤ h + 1`, so its term is at most the `h`-th term of
the shifted series; the `(2n+1)²` pairs account for the multiplicity of each `h` (the role of the
factor `h + 1` in the proof of Proposition 3.24). -/
theorem flowerSeries_posWeight_le (n c : ℕ) (θ : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    flowerSeries n c (posWeight θ ε) ≤
      ((2 * n + 1 : ℕ) : ℝ) ^ 2 * shiftedSeries n c θ ε := by
  have hS0 := shiftedSeries_nonneg n c θ hε
  have hA1 : (1 : ℝ) ≤ (((2 * n + 1) ^ 2 + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_left 1 _
  have hterm : ∀ g ∈ range (2 * n + 1), ∀ r ∈ range (2 * n + 1),
      (((2 * n + 1) ^ 2 + 1 : ℕ) : ℝ) ^ r * ((g + r + c + 1).factorial : ℝ) *
        posWeight θ ε (g + (r - 1)) ≤ shiftedSeries n c θ ε := by
    intro g hg r hr
    have hg' := mem_range.mp hg
    have hr' := mem_range.mp hr
    unfold posWeight
    split_ifs with h1
    · set h := g + (r - 1) with hhdef
      have hmem : h ∈ Icc 1 (4 * n) := mem_Icc.mpr ⟨h1, by omega⟩
      refine le_trans ?_ (single_le_sum (f := fun h ↦ (((2 * n + 1) ^ 2 + 1 : ℕ) : ℝ) ^ (h + 1) *
        ((h + c + 2).factorial : ℝ) * ε ^ (θ * h)) (fun h _ ↦ by positivity) hmem)
      refine mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_right₀ hA1 (by omega)) ?_
        (by positivity) (by positivity)) (by positivity)
      exact_mod_cast Nat.factorial_le (by omega)
    · rw [mul_zero]
      exact hS0
  unfold flowerSeries
  calc ∑ g ∈ range (2 * n + 1), ∑ r ∈ range (2 * n + 1),
        (((2 * n + 1) ^ 2 + 1 : ℕ) : ℝ) ^ r * ((g + r + c + 1).factorial : ℝ) *
          posWeight θ ε (g + (r - 1))
      ≤ ∑ _g ∈ range (2 * n + 1), ∑ _r ∈ range (2 * n + 1), shiftedSeries n c θ ε :=
        sum_le_sum fun g hg ↦ sum_le_sum fun r hr ↦ hterm g hg r hr
    _ = ((2 * n + 1 : ℕ) : ℝ) ^ 2 * shiftedSeries n c θ ε := by
        rw [sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul]
        push_cast
        ring

/-- `(h + m)! ≤ m! (h + m)^h`. -/
theorem cntAux_factorial_add_le (h m : ℕ) : (h + m).factorial ≤ m.factorial * (h + m) ^ h := by
  have h1 := Nat.factorial_mul_descFactorial (n := h + m) (k := h) (by omega)
  rw [show h + m - h = m by omega] at h1
  rw [← h1]
  exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)

/-- **The complexity series for small `ε`** (the last inequality of the summation in the proof of
Proposition 3.24): with `ℓ = |ln ε| + 1`, so that
`n + 1 ≤ ℓ³` when `n ≤ |ln ε|³`, the condition `400 (c+6) (c+2)! ℓ^{24} ε^{θ/2} ≤ 1` gives
`(2n+1)² S_n(ε) ≤ ε^{θ/2}`. (Each term is at most `A (c+2)! y^h` with `A = (2n+1)²+1`,
`y = A (4n+c+2) ε^θ ≤ 1`; there are `4n` terms.) -/
theorem shiftedSeries_small {ε θ ℓ : ℝ} {n c : ℕ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hθ : 0 < θ)
    (hℓ1 : 1 ≤ ℓ) (hℓ : (n : ℝ) + 1 ≤ ℓ ^ 3)
    (hsmall : 400 * ((c : ℝ) + 6) * (c + 2).factorial * ℓ ^ 24 * ε ^ (θ / 2) ≤ 1) :
    ((2 * n + 1 : ℕ) : ℝ) ^ 2 * shiftedSeries n c θ ε ≤ ε ^ (θ / 2) := by
  set A : ℝ := (((2 * n + 1) ^ 2 + 1 : ℕ) : ℝ) with hAdef
  set B : ℝ := 4 * (n : ℝ) + c + 2 with hBdef
  set F : ℝ := ((c + 2).factorial : ℝ) with hFdef
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hF1 : (1 : ℝ) ≤ F := by
    have : 1 ≤ (c + 2).factorial := Nat.factorial_pos _
    rw [hFdef]
    exact_mod_cast this
  have hA : A = (2 * (n : ℝ) + 1) ^ 2 + 1 := by rw [hAdef]; push_cast; ring
  have hA1 : 1 ≤ A := by rw [hA]; nlinarith
  have hB0 : 0 ≤ B := by positivity
  have hεθ0 : 0 ≤ ε ^ θ := by positivity
  have hεθ2 : ε ^ θ ≤ ε ^ (θ / 2) := Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith)
  have hεθ : ε ^ θ = ε ^ (θ / 2) * ε ^ (θ / 2) := by
    rw [← Real.rpow_add hε]
    ring_nf
  have hεθ20 : 0 ≤ ε ^ (θ / 2) := by positivity
  -- polylogarithmic bounds
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hℓ3 : 1 ≤ ℓ ^ 3 := one_le_pow₀ hℓ1
  have h2n : 2 * (n : ℝ) + 1 ≤ 2 * ℓ ^ 3 := by linarith
  have h2n2 : (2 * (n : ℝ) + 1) ^ 2 ≤ 4 * ℓ ^ 6 := by
    calc (2 * (n : ℝ) + 1) ^ 2 ≤ (2 * ℓ ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) h2n 2
      _ = 4 * ℓ ^ 6 := by ring
  have hℓ6 : 1 ≤ ℓ ^ 6 := one_le_pow₀ hℓ1
  have hAℓ : A ≤ 5 * ℓ ^ 6 := by rw [hA]; linarith
  have hBℓ : B ≤ (c + 6) * ℓ ^ 3 := by
    rw [hBdef]
    have : (c : ℝ) + 2 ≤ (c + 2) * ℓ ^ 3 := le_mul_of_one_le_right (by positivity) hℓ3
    nlinarith
  have h4n : 4 * (n : ℝ) ≤ 4 * ℓ ^ 3 := by linarith
  have hℓ9 : ℓ ^ 9 ≤ ℓ ^ 24 := pow_le_pow_right₀ hℓ1 (by norm_num)
  -- the ratio `y`
  set y : ℝ := A * B * ε ^ θ with hydef
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 := by
    calc y ≤ (5 * ℓ ^ 6) * ((c + 6) * ℓ ^ 3) * ε ^ (θ / 2) := by
          rw [hydef]
          gcongr
      _ = 5 * ((c : ℝ) + 6) * ℓ ^ 9 * ε ^ (θ / 2) := by ring
      _ ≤ (400 * F) * ((c : ℝ) + 6) * ℓ ^ 24 * ε ^ (θ / 2) := by
          gcongr
          linarith
      _ = 400 * ((c : ℝ) + 6) * F * ℓ ^ 24 * ε ^ (θ / 2) := by ring
      _ ≤ 1 := hsmall
  -- each term
  have hterm : ∀ h ∈ Icc 1 (4 * n), A ^ (h + 1) * ((h + c + 2).factorial : ℝ) * ε ^ (θ * h) ≤
      A * F * y := by
    intro h hh
    obtain ⟨hh1, hh2⟩ := mem_Icc.mp hh
    have hfact : ((h + c + 2).factorial : ℝ) ≤ F * B ^ h := by
      have h1 := cntAux_factorial_add_le h (c + 2)
      have h2 : (h + (c + 2)) ^ h ≤ (4 * n + c + 2) ^ h := Nat.pow_le_pow_left (by omega) h
      have h3 : (h + c + 2).factorial ≤ (c + 2).factorial * (4 * n + c + 2) ^ h := by
        rw [show h + c + 2 = h + (c + 2) by ring]
        exact h1.trans (Nat.mul_le_mul_left _ h2)
      rw [hFdef, hBdef]
      exact_mod_cast h3
    have hrp : ε ^ (θ * h) = (ε ^ θ) ^ h := by
      rw [Real.rpow_mul hε.le, Real.rpow_natCast]
    have hyh : y ^ h ≤ y := pow_le_of_le_one hy0 hy1 (by omega)
    calc A ^ (h + 1) * ((h + c + 2).factorial : ℝ) * ε ^ (θ * h)
        ≤ A ^ (h + 1) * (F * B ^ h) * (ε ^ θ) ^ h := by
          rw [hrp]
          gcongr
      _ = A * F * y ^ h := by
          rw [hydef, mul_pow, mul_pow, pow_succ]
          ring
      _ ≤ A * F * y := by gcongr
  have hS : shiftedSeries n c θ ε ≤ 4 * n * (A * F * y) := by
    unfold shiftedSeries
    calc ∑ h ∈ Icc 1 (4 * n), (((2 * n + 1) ^ 2 + 1 : ℕ) : ℝ) ^ (h + 1) *
          ((h + c + 2).factorial : ℝ) * ε ^ (θ * h)
        ≤ ∑ _h ∈ Icc 1 (4 * n), A * F * y := sum_le_sum hterm
      _ = 4 * n * (A * F * y) := by
          rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
          push_cast
          ring
  have hcast : ((2 * n + 1 : ℕ) : ℝ) ^ 2 = (2 * (n : ℝ) + 1) ^ 2 := by push_cast; ring
  rw [hcast]
  calc (2 * (n : ℝ) + 1) ^ 2 * shiftedSeries n c θ ε
      ≤ (2 * (n : ℝ) + 1) ^ 2 * (4 * n * (A * F * y)) := by gcongr
    _ = (2 * (n : ℝ) + 1) ^ 2 * (4 * n) * A ^ 2 * B * F * ε ^ θ := by
        rw [hydef]
        ring
    _ ≤ (4 * ℓ ^ 6) * (4 * ℓ ^ 3) * (5 * ℓ ^ 6) ^ 2 * ((c + 6) * ℓ ^ 3) * F * ε ^ θ := by
        gcongr
    _ = (400 * ((c : ℝ) + 6) * F * ℓ ^ 24 * ε ^ (θ / 2)) * ε ^ (θ / 2) := by
        rw [hεθ]
        ring
    _ ≤ 1 * ε ^ (θ / 2) := mul_le_mul_of_nonneg_right hsmall hεθ20
    _ = ε ^ (θ / 2) := one_mul _

/-- `(2n+1)² + 1 ≤ 4 · 4^n`. -/
theorem cntAux_sq_add_one_le (n : ℕ) : (((2 * n + 1) ^ 2 + 1 : ℕ) : ℝ) ≤ 4 * 4 ^ n := by
  have h1 : (2 * n + 1) ^ 2 + 1 ≤ 4 * (n + 1) ^ 2 := by
    have : (2 * n + 1) ^ 2 + 1 + (4 * n + 2) = 4 * (n + 1) ^ 2 := by ring
    omega
  have h2 : (n + 1) ^ 2 ≤ 4 ^ n := by
    have h := Nat.lt_two_pow_self (n := n)
    calc (n + 1) ^ 2 ≤ (2 ^ n) ^ 2 := Nat.pow_le_pow_left h 2
      _ = 4 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  exact_mod_cast h1.trans (Nat.mul_le_mul_left 4 h2)

/-- **The zero-complexity count**: only `(g, r) ∈ {(0,0), (0,1)}` have `h = 0`, so
`flowerSeries n c φ₀ ≤ 2 ((2n+1)²+1) (c+2)!`. -/
theorem flowerSeries_zeroWeight_le (n c : ℕ) :
    flowerSeries n c zeroWeight ≤
      2 * ((((2 * n + 1) ^ 2 + 1 : ℕ) : ℝ) * ((c + 2).factorial : ℝ)) := by
  set A : ℝ := (((2 * n + 1) ^ 2 + 1 : ℕ) : ℝ) with hAdef
  set X : ℝ := A * ((c + 2).factorial : ℝ) with hXdef
  have hA1 : (1 : ℝ) ≤ A := by rw [hAdef]; exact_mod_cast Nat.le_add_left 1 _
  have hX0 : 0 ≤ X := by positivity
  have hterm : ∀ g ∈ range (2 * n + 1), ∀ r ∈ range (2 * n + 1),
      A ^ r * ((g + r + c + 1).factorial : ℝ) * zeroWeight (g + (r - 1)) ≤
        if g = 0 ∧ r ≤ 1 then X else 0 := by
    intro g _ r _
    unfold zeroWeight
    by_cases h0 : g + (r - 1) = 0
    · have hgr : g = 0 ∧ r ≤ 1 := by omega
      rw [ite_eq_left h0, ite_eq_left hgr, mul_one, hXdef]
      refine mul_le_mul (pow_le_pow_right₀ hA1 hgr.2 |>.trans_eq (pow_one A)) ?_
        (by positivity) (by positivity)
      exact_mod_cast Nat.factorial_le (by omega)
    · rw [ite_eq_right h0, mul_zero]
      split_ifs <;> [exact hX0; exact le_rfl]
  unfold flowerSeries
  calc ∑ g ∈ range (2 * n + 1), ∑ r ∈ range (2 * n + 1),
        A ^ r * ((g + r + c + 1).factorial : ℝ) * zeroWeight (g + (r - 1))
      ≤ ∑ g ∈ range (2 * n + 1), ∑ r ∈ range (2 * n + 1), (if g = 0 ∧ r ≤ 1 then X else 0) :=
        sum_le_sum fun g hg ↦ sum_le_sum fun r hr ↦ hterm g hg r hr
    _ = ∑ x ∈ range (2 * n + 1) ×ˢ range (2 * n + 1), (if x.1 = 0 ∧ x.2 ≤ 1 then X else 0) :=
        (sum_product (range (2 * n + 1)) (range (2 * n + 1))
          fun x ↦ if x.1 = 0 ∧ x.2 ≤ 1 then X else 0).symm
    _ = ((range (2 * n + 1) ×ˢ range (2 * n + 1)).filter fun x ↦ x.1 = 0 ∧ x.2 ≤ 1).card * X := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ 2 * X := by
        refine mul_le_mul_of_nonneg_right ?_ hX0
        have hsub : ((range (2 * n + 1) ×ˢ range (2 * n + 1)).filter
            fun x ↦ x.1 = 0 ∧ x.2 ≤ 1) ⊆ (range 2).image fun r ↦ (0, r) := by
          intro x hx
          obtain ⟨-, hx1, hx2⟩ := mem_filter.mp hx
          exact mem_image.mpr ⟨x.2, mem_range.mpr (by omega), by rw [← hx1]⟩
        have := (card_le_card hsub).trans card_image_le
        rw [card_range] at this
        exact_mod_cast this

/-- `ε^{θh} = φ₀(h) + φ₊(h)` at the level of the series. -/
theorem flowerSeries_rpow_eq (n c : ℕ) (θ ε : ℝ) :
    flowerSeries n c (fun h ↦ ε ^ (θ * h)) =
      flowerSeries n c zeroWeight + flowerSeries n c (posWeight θ ε) := by
  rw [← flowerSeries_add]
  congr 1
  funext h
  exact rpow_eq_zeroWeight_add_posWeight θ ε h

/-- The zero-complexity series in the form `Λ^n`: `flowerSeries n c φ₀ ≤ 8 (c+2)! 4^n`. -/
theorem flowerSeries_zeroWeight_le_pow (n c : ℕ) :
    flowerSeries n c zeroWeight ≤ 8 * ((c + 2).factorial : ℝ) * 4 ^ n := by
  refine (flowerSeries_zeroWeight_le n c).trans ?_
  have hA := cntAux_sq_add_one_le n
  have hF : (0 : ℝ) ≤ ((c + 2).factorial : ℝ) := by positivity
  nlinarith

/-- **The complexity series for small `ε`, polylogarithmic form** (uniformly for `n ≤ |ln ε|³`
and sufficiently small `ε`): for every `c` and `θ > 0` there is `ε₀ ∈ (0, 1]` such that for
`ε ≤ ε₀` and `n ≤ |ln ε|³`,
* `flowerSeries n c φ₊ ≤ ε^{θ/2}` (positive complexity);
* `flowerSeries n c (h ↦ ε^{θh}) ≤ 9 (c+2)! 4^n` (all complexities). -/
theorem exists_eps_flowerSeries (c : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ ε₀ > 0, ε₀ ≤ 1 ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ n : ℕ, (n : ℝ) ≤ |Real.log ε| ^ 3 →
      flowerSeries n c (posWeight θ ε) ≤ ε ^ (θ / 2) ∧
        flowerSeries n c (fun h ↦ ε ^ (θ * h)) ≤ 9 * ((c + 2).factorial : ℝ) * 4 ^ n := by
  obtain ⟨ε₀, hε₀, hε₀1, h⟩ :=
    exists_poly_log_mul_rpow_le (400 * ((c : ℝ) + 6) * ((c + 2).factorial : ℝ)) 24 (half_pos hθ)
  refine ⟨ε₀, hε₀, hε₀1, fun ε hε hεε₀ n hn ↦ ?_⟩
  have hε1 : ε ≤ 1 := hεε₀.trans hε₀1
  have hsmall := h ε hε hεε₀
  have hℓ := add_one_le_of_le_log_cube hn
  have hℓ1 : 1 ≤ |Real.log ε| + 1 := by linarith [abs_nonneg (Real.log ε)]
  have hpos : flowerSeries n c (posWeight θ ε) ≤ ε ^ (θ / 2) :=
    (flowerSeries_posWeight_le n c θ hε.le).trans (shiftedSeries_small hε hε1 hθ hℓ1 hℓ hsmall)
  refine ⟨hpos, ?_⟩
  rw [flowerSeries_rpow_eq]
  have hz := flowerSeries_zeroWeight_le_pow n c
  have hεθ : ε ^ (θ / 2) ≤ 1 := Real.rpow_le_one hε.le hε1 (by linarith)
  have h4 : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  have hF : (1 : ℝ) ≤ ((c + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  nlinarith

namespace Couple

/-- **The flower weights over the flower `σ` subset, for small `ε`** (the complete counting input of
the summation in the proof of Proposition 3.24). There is `ε₀ ∈ (0, 1]` such that for
`ε ≤ ε₀`, all trees (base couple `C`) with `n = |𝒩(C)| ≤ |ln ε|³`, every compatible enumeration `e`,
every block mask with at most `q` pinned nodes and every set `S` of coupling maps:
* `∑_{σ ∈ S} ∑_λ φ₊(h) ≤ 200000^n ε^{θ/2}` (positive complexity);
* `∑_{σ ∈ S} ∑_λ ε^{θh} ≤ 9 (4q+2)! 800000^n` (all complexities). -/
theorem exists_eps_sum_couplingMaps_flowerWeight (q : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ ε₀ > 0, ε₀ ≤ 1 ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ (C : Couple)
      (e : Fin (Fintype.card C.Node) ≃ C.Node), e ∈ C.compatibleOrders →
      ∀ blk : C.Node → Option (Fin 4),
        (univ.filter fun a : Fin (Fintype.card C.Node) ↦ blk (e a) = none).card ≤ q →
        (Fintype.card C.Node : ℝ) ≤ |Real.log ε| ^ 3 → ∀ S : Finset C.CouplingMaps,
          ∑ σ ∈ S, (C.withσ σ).flowerWeight e blk (posWeight θ ε) ≤
              (200000 : ℝ) ^ Fintype.card C.Node * ε ^ (θ / 2) ∧
            ∑ σ ∈ S, (C.withσ σ).flowerWeight e blk (fun h ↦ ε ^ (θ * h)) ≤
              9 * ((4 * q + 2).factorial : ℝ) * (800000 : ℝ) ^ Fintype.card C.Node := by
  obtain ⟨ε₀, hε₀, hε₀1, h⟩ := exists_eps_flowerSeries (4 * q) hθ
  refine ⟨ε₀, hε₀, hε₀1, fun ε hε hεε₀ C e he blk hq hn S ↦ ?_⟩
  obtain ⟨h1, h2⟩ := h ε hε hεε₀ (Fintype.card C.Node) hn
  have hP0 : (0 : ℝ) ≤ (200000 : ℝ) ^ Fintype.card C.Node := by positivity
  refine ⟨(sum_couplingMaps_flowerWeight_le C he hq (posWeight_nonneg θ hε.le) S).trans
    (mul_le_mul_of_nonneg_left h1 hP0), ?_⟩
  refine (sum_couplingMaps_flowerWeight_le C he hq (fun h ↦ by positivity) S).trans
    ((mul_le_mul_of_nonneg_left h2 hP0).trans_eq ?_)
  rw [show (800000 : ℝ) = 200000 * 4 by norm_num, mul_pow]
  ring

end Couple

/-! ### Block dampings: the weight against the zero-complexity simplex volume -/

namespace Couple

/-- The block dampings `ν_b = s_b/δ` with `s_b = #{𝔫 : blk 𝔫 = some b}`: a nonempty time block
with `s` nodes gets the damping parameter `ν = s/δ` of the resolvent identity (Lemma 3.3). -/
def blockDamp (C : Couple) (blk : C.Node → Option (Fin 4)) (δ : ℝ) (b : Fin 4) : ℝ :=
  ((univ.filter fun w ↦ blk w = some b).card : ℝ) / δ

/-- **The weight is at most the zero-complexity simplex volume**: with `ν_b = s_b/δ`,
`W = ∏_b ν_b^{-s_b} = ∏_b δ^{s_b}/s_b^{s_b} ≤ δ^{∑_b s_b}/∏_b s_b!` (`s! ≤ s^s`). The right side
bounds the volume of the product of the block simplices, so the positive-complexity classes
(weight `W`) and the zero-complexity classes (simplex volume) share the same order factor. -/
theorem famWeight_blockDamp_le {C : Couple} (blk : C.Node → Option (Fin 4)) {δ : ℝ}
    (hδ : 0 < δ) :
    C.famWeight blk (C.blockDamp blk δ) ≤
      δ ^ (∑ b : Fin 4, (univ.filter fun w ↦ blk w = some b).card) /
        ∏ b : Fin 4, ((univ.filter fun w ↦ blk w = some b).card.factorial : ℝ) := by
  rw [famWeight_eq_prod_blocks, ← prod_pow_eq_pow_sum, ← prod_div_distrib]
  refine prod_le_prod₀ (fun b _ ↦ inv_nonneg.mpr (by unfold blockDamp; positivity)) fun b _ ↦ ?_
  set s := (univ.filter fun w ↦ blk w = some b).card
  have hdamp : C.blockDamp blk δ b = (s : ℝ) / δ := rfl
  rw [hdamp, div_pow, inv_div]
  refine div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast Nat.factorial_pos s) ?_
  exact_mod_cast Nat.factorial_le_pow s

end Couple

/-! ### The flower `σ` subset at the level of flower couples -/

open Classical in
/-- **The flower `σ` subset**: a nonnegative sum over the flower couples
`\tilde 𝒞_{m₁,4b₁,m₂,4b₂}` is at most the sum over the flower trees `T₀, T₁` of the class (with
`T_i ∈ 𝒯_{b_i}`) and over the coupling maps `σ` of `(T₀, T₁)` with `σ(𝔣₀) = 𝔣₁`. For fixed trees
and a base couple `C₀ = (T₀, T₁, σ₀)`, the inner index set is a `Finset C₀.CouplingMaps` and
`⟨T₀, T₁, σ⟩.toCouple = C₀.withσ σ` (definitionally), the setting of
`sum_couplingMaps_flowerWeight_le` with `S` the filter. -/
theorem sum_flowerCoupleFinset_le {N m₁ b₁ m₂ b₂ : ℕ} {hm₁ : 1 ≤ m₁} {hm₂ : 1 ≤ m₂}
    {η η' η𝔣 η𝔣' : Fin 2} {ι ι𝔣 : ℤˣ} (f : FlowerCouple N m₁ m₂ η η' ι → ℝ)
    (hf : ∀ C, 0 ≤ f C) :
    ∑ C ∈ flowerCoupleFinset N m₁ b₁ m₂ b₂ hm₁ hm₂ η η' ι ι𝔣 η𝔣 η𝔣', f C ≤
      ∑ T₀ ∈ (flowerTreesLeavesSC N m₁ (4 * b₁) ι η ι𝔣 η𝔣).filter
          (fun T₀ ↦ T₀.toTree ∈ trees b₁ ι η),
        ∑ T₁ ∈ (flowerTreesLeavesSC N m₂ (4 * b₂) (-ι) η' (-ι𝔣) η𝔣').filter
            (fun T₁ ↦ T₁.toTree ∈ trees b₂ (-ι) η'),
          ∑ σ ∈ (univ : Finset {σ : CoupleLeaf T₀.toTree T₁.toTree →
              CoupleLeaf T₀.toTree T₁.toTree // IsCouplingMap σ}).filter
              (fun σ ↦ σ.1 (Sum.inl T₀.flowerLeaf) = Sum.inr T₁.flowerLeaf),
            f ⟨T₀, T₁, σ.1, σ.2⟩ := by
  classical
  set A := (flowerTreesLeavesSC N m₁ (4 * b₁) ι η ι𝔣 η𝔣).filter
    (fun T₀ ↦ T₀.toTree ∈ trees b₁ ι η) with hA
  set B := (flowerTreesLeavesSC N m₂ (4 * b₂) (-ι) η' (-ι𝔣) η𝔣').filter
    (fun T₁ ↦ T₁.toTree ∈ trees b₂ (-ι) η') with hB
  set X := A.sigma fun T₀ ↦ B.sigma fun T₁ ↦
    (univ : Finset {σ : CoupleLeaf T₀.toTree T₁.toTree →
      CoupleLeaf T₀.toTree T₁.toTree // IsCouplingMap σ}).filter
      (fun σ ↦ σ.1 (Sum.inl T₀.flowerLeaf) = Sum.inr T₁.flowerLeaf) with hX
  let Φ : (Σ T₀ : FlowerTree N m₁ ι η, Σ T₁ : FlowerTree N m₂ (-ι) η',
      {σ : CoupleLeaf T₀.toTree T₁.toTree → CoupleLeaf T₀.toTree T₁.toTree // IsCouplingMap σ}) →
      FlowerCouple N m₁ m₂ η η' ι := fun x ↦ ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
  have hsub : flowerCoupleFinset N m₁ b₁ m₂ b₂ hm₁ hm₂ η η' ι ι𝔣 η𝔣 η𝔣' ⊆ X.image Φ := by
    intro C hC
    obtain ⟨⟨hT₀, hT₁⟩, hF₀, hF₁, hσ⟩ := (Set.Finite.mem_toFinset _).mp hC
    refine mem_image.mpr ⟨⟨C.T₀, C.T₁, ⟨C.σ, C.isCouplingMap⟩⟩, ?_, rfl⟩
    simp only [hX, hA, hB, mem_sigma, mem_filter, mem_univ, true_and]
    exact ⟨⟨hF₀, hT₀⟩, ⟨hF₁, hT₁⟩, hσ⟩
  calc ∑ C ∈ flowerCoupleFinset N m₁ b₁ m₂ b₂ hm₁ hm₂ η η' ι ι𝔣 η𝔣 η𝔣', f C
      ≤ ∑ C ∈ X.image Φ, f C := sum_le_sum_of_subset_of_nonneg hsub fun C _ _ ↦ hf C
    _ ≤ ∑ x ∈ X, f (Φ x) := sum_image_le_of_nonneg fun C _ ↦ hf C
    _ = _ := by
        rw [hX, sum_sigma]
        exact sum_congr rfl fun T₀ _ ↦ by rw [sum_sigma]

/-- Sanity check: for a base couple `C₀ = (T₀, T₁, σ₀)`, the flower couple `⟨T₀, T₁, σ⟩` has
underlying couple `C₀.withσ σ`. -/
example {N m₁ m₂ : ℕ} {η η' : Fin 2} {ι : ℤˣ} (T₀ : FlowerTree N m₁ ι η)
    (T₁ : FlowerTree N m₂ (-ι) η')
    (σ₀ σ : {σ : CoupleLeaf T₀.toTree T₁.toTree → CoupleLeaf T₀.toTree T₁.toTree //
      IsCouplingMap σ}) :
    (⟨T₀, T₁, σ.1, σ.2⟩ : FlowerCouple N m₁ m₂ η η' ι).toCouple =
      (⟨T₀.toTree, T₁.toTree, σ₀.1, σ₀.2⟩ : Couple).withσ σ := rfl

end WaveTurbulence
