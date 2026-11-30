/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.FlowerCutRankNode
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The mismatch volume with the flower column removed

The rank volume of the library's proof of Proposition 3.24 (flower-kernel estimate): the
restricted selected pairs, with `|𝒮_b| ≥ 2n - 8 - g`, and the rank volume bound (the analogue of
eq. (3.67)); and the same for the time derivatives of the flower kernels, with `s ≥ 2n - 16 - g`.

Setting (as in `FlowerCutRankMask`/`FlowerCutRankNode`): a couple `C`, a compatible enumeration `e`
(the concatenated node-time orders), a block mask `blk` (`blk 𝔫 = none` at the pinned nodes), and a
labelling `λ`. Neutrality is `IsNeutral` (Definition 3.9, in coordinatewise form) at the
non-pinned nodes; labels at pinned nodes are ignored.

**Restricted selected pairs.** `Couple.flowerLab blk λ` is `λ` at the non-pinned nodes and `false`
at the pinned ones, so `selPairs`, `mismatchRank` (= `r`), `validPat_selPairs`,
`mismatchRank_withσ` and `card_selPairs` of the proof of Lemma 3.13 apply verbatim to it:
* `validPat_selPairs_flowerLab`: the restricted selected pairs form a valid pattern if the
  non-pinned neutral nodes are degenerate;
* `card_selPairs_flowerLab_add`: `s + g + p = 2n`, with `g = flowerGoodDeg` (non-pinned good
  degree) and `p = flowerPinDeg` (pinned degree); `flowerPinDeg_le_of_card`: `p ≤ 4q` for at most
  `q` pinned nodes (`p ≤ 8` for the flower kernels, `p ≤ 16` for their time derivatives), so
  `s ≥ 2n - 4q - g`.

**Rank volume.** The flower leaf `p₀` (the positive one of `𝔣₀, 𝔣₁`) carries the fixed momentum `k₀`
(`± k_𝔣`); it is not summed. Deleting its column from the selected rows lowers their rank by at
most one (`FlowerCutRank.finrank_span_le_restrict_add_one`), so `(r-1)₊ = r - 1` (truncated)
independent restricted rows with pivots among the `2n` non-flower coordinates remain
(`FlowerCutRank.card_le_of_finrank_le`); the mismatch values of the restricted rows lie in
translates of the small box. The output constraint is not used. For a set `S` of decorations of
output `k` with `κ(p₀) = k₀`, the other momenta in `[-M₀,M₀]^d` and classification `λ` at
non-pinned nodes (the hypothesis shape of `Couple.maskPiece_sum_pow_le`):
* `card_flower_le_rows`: `|S| ≤ |[-M₀,M₀]^d|^{2n-(r-1)₊} |small|^{(r-1)₊}`;
* `flower_card_le_mismatch` (analogue of `card_piece_le`, `M₀ = ⌈RL⌉`):
  `L^{-2nd}|S| ≤ (2R+3)^{d(2n-(r-1)₊)} (2√ε + 1/L)^{d(r-1)₊}`;
* `flower_rank_volume_bound` (the analogue of eq. (3.67)):
  `L^{-2nd}|S| ≤ Λ^n ε'^{(d/2)(r-1)₊}` for a gain base `ε'` with `ε ≤ ε'` and `L⁻¹ ≤ ε'^{1/2}`
  (in the application `ε' = ε^{min(1,2β)}`), `Λ = (2R+3)^{2d} 9^d`;
* `flower_sum_le_rank_volume` (analogue of `piece_le_mismatch`): the masked weighted sum
  `L^{-2nd} ∑_{κ∈S} ∏_𝔫 A_𝔫(κ)` is at most `∏_b (B_Q/ν_b)^{n_b}` times the rank volume bound
  (pinned factors are `1`, `n_b = #{𝔫 | blk 𝔫 = some b}`);
* `flower_sum_le_rank_volume_half`: the form
  `≤ (max(B_Q,1)(2R+3)^{2d} 9^d)^n ∏_b ν_b^{-n_b} ε^{(r-1)₊/2}` used in the geometric mean (as in
  `combine_bounds`).

Compared with eq. (3.67), the library has `(r-1)₊` in place of `r` (it deletes the flower column
instead of using that `K_C(𝔣₀)` is not in the span of the selected rows), the factor
`ε'^{(d/2)(r-1)₊}` with the gain base `ε' = ε^{min(1,2β)}` in place of `ε^{dr min{β,1/2}}`, and
the constant `Λ^n` in place of `Λ^{n+1}`, for `n` nodes.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open Finset

namespace FlowerCutRank

set_option linter.unusedDecidableInType false in
set_option linter.unusedFintypeInType false in
/-- A subspace of `ℚ^ι` whose vectors vanish off `p₀` has dimension at most one. -/
theorem mmAux_finrank_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] (p₀ : ι)
    (U : Submodule ℚ (ι → ℚ)) (hU : ∀ x ∈ U, ∀ p, p ≠ p₀ → x p = 0) :
    Module.finrank ℚ U ≤ 1 := by
  have hle : U ≤ Submodule.span ℚ {(Pi.single p₀ 1 : ι → ℚ)} := by
    intro x hx
    rw [Submodule.mem_span_singleton]
    refine ⟨x p₀, ?_⟩
    funext p
    by_cases hp : p = p₀
    · subst hp
      simp
    · simp [hp, hU x hx p hp]
  have h1 : Module.finrank ℚ U ≤
      Module.finrank ℚ (Submodule.span ℚ {(Pi.single p₀ 1 : ι → ℚ)}) :=
    Submodule.finrank_mono hle
  rw [finrank_span_singleton (Pi.single_ne_zero_iff.mpr one_ne_zero)] at h1
  exact h1

set_option linter.unusedFintypeInType false in
/-- Deleting one column lowers the rank of a family of rows by at most one. -/
theorem finrank_span_le_restrict_add_one {σ ι : Type*} [Fintype ι] (v : σ → ι → ℚ) (p₀ : ι) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range v)) ≤
      Module.finrank ℚ (Submodule.span ℚ (Set.range fun s (p : {p // p ≠ p₀}) ↦ v s p)) + 1 := by
  classical
  set W := Submodule.span ℚ (Set.range v)
  set ρ : (ι → ℚ) →ₗ[ℚ] ({p // p ≠ p₀} → ℚ) := LinearMap.funLeft ℚ ℚ Subtype.val
  have hrange : (Set.range fun s (p : {p // p ≠ p₀}) ↦ v s p) = ρ '' Set.range v := by
    rw [← Set.range_comp]
    rfl
  have hmap : Submodule.span ℚ (Set.range fun s (p : {p // p ≠ p₀}) ↦ v s p) = W.map ρ := by
    rw [hrange, Submodule.span_image]
  rw [hmap]
  have h1 := LinearMap.finrank_range_add_finrank_ker (ρ.domRestrict W)
  rw [LinearMap.range_domRestrict] at h1
  have hker : Module.finrank ℚ (LinearMap.ker (ρ.domRestrict W)) ≤ 1 := by
    rw [← Submodule.finrank_map_subtype_eq]
    refine mmAux_finrank_le_one p₀ _ ?_
    rintro x ⟨y, hy, rfl⟩ p hp
    rw [SetLike.mem_coe, LinearMap.mem_ker] at hy
    have := congrFun hy ⟨p, hp⟩
    simpa [ρ] using this
  omega

set_option linter.unusedDecidableInType false in
/-- **Pivot count with a rank lower bound**: if the rows `f_s` have rank at least `m` over `ℚ`,
every `κ ∈ T` has its coordinates in `B` and the value of row `s` in `V_s`, with `|V_s| ≤ N`, then
`|T| ≤ |B|^{|ι| - m} N^m`. -/
theorem card_le_of_finrank_le {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Finite σ] {d m N : ℕ}
    (f : σ → ι → ℤ)
    (hm : m ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range fun s p ↦ (f s p : ℚ))))
    (B : Finset (Fin d → ℤ)) (V : σ → Finset (Fin d → ℤ)) (hV : ∀ s, (V s).card ≤ N)
    (T : Finset (ι → Fin d → ℤ))
    (hT : ∀ κ ∈ T, (∀ p, κ p ∈ B) ∧ ∀ s, ∑ p, f s p • κ p ∈ V s) :
    T.card ≤ B.card ^ (Fintype.card ι - m) * N ^ m := by
  classical
  obtain ⟨κ', a, ha, hspan, hli⟩ := exists_linearIndependent' ℚ (fun s p ↦ (f s p : ℚ))
  have : Finite κ' := Finite.of_injective a ha
  have := Fintype.ofFinite κ'
  have hcard : Fintype.card κ' =
      Module.finrank ℚ (Submodule.span ℚ (Set.range fun s p ↦ (f s p : ℚ))) := by
    have h1 := finrank_span_eq_card hli
    rw [hspan] at h1
    exact h1.symm
  have hm' : m ≤ Fintype.card κ' := hcard ▸ hm
  let g : Fin m ↪ κ' := (Fin.castLEEmb hm').trans (Fintype.equivFin κ').symm.toEmbedding
  have hli2 : LinearIndependent ℚ (fun i p ↦ ((f (a (g i)) p : ℤ) : ℚ)) :=
    hli.comp g g.injective
  have hcount := card_le_of_rows (fun i ↦ f (a (g i))) hli2 B (fun i ↦ V (a (g i))) T
    fun κ hκ ↦ ⟨(hT κ hκ).1, fun i ↦ (hT κ hκ).2 _⟩
  refine hcount.trans (Nat.mul_le_mul_left _ ?_)
  calc ∏ i, (V (a (g i))).card ≤ N ^ (univ : Finset (Fin m)).card :=
        prod_le_pow_card _ _ _ fun i _ ↦ hV _
    _ = N ^ m := by rw [card_univ, Fintype.card_fin]

/-- The pointwise bound of a masked node factor of block `o`: `1` at a pinned node (`o = none`)
and `B_Q/ν_b` in block `b`. -/
def blockBound (BQ : ℝ) (ν : Fin 4 → ℝ) : Option (Fin 4) → ℝ
  | none => 1
  | some b => BQ / ν b

theorem blockBound_nonneg {BQ : ℝ} (hBQ : 0 ≤ BQ) {ν : Fin 4 → ℝ} (o : Option (Fin 4))
    (hν : ∀ b, o = some b → 0 < ν b) : 0 ≤ blockBound BQ ν o := by
  rcases o with _ | b
  · exact zero_le_one
  · exact div_nonneg hBQ (hν b rfl).le

/-- The product of the pointwise bounds: `∏_𝔫 = ∏_b (B_Q/ν_b)^{n_b}`, `n_b = #{𝔫 | blk 𝔫 = b}`
(pinned nodes contribute `1`). -/
theorem prod_blockBound {N : Type*} [Fintype N] (blk : N → Option (Fin 4)) (BQ : ℝ)
    (ν : Fin 4 → ℝ) :
    ∏ w, blockBound BQ ν (blk w) =
      ∏ b : Fin 4, (BQ / ν b) ^ (univ.filter fun w ↦ blk w = some b).card := by
  classical
  rw [← Finset.prod_fiberwise' univ blk (blockBound BQ ν), Fintype.prod_option]
  simp only [prod_const, blockBound, one_pow, one_mul]

/-- `ε^{(d/2) m} ≤ ε^{m/2}` for `d ≥ 1`, `0 < ε ≤ 1`. -/
theorem rpow_rank_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {d : ℕ} (hd : 0 < d) (m : ℕ) :
    ε ^ ((d : ℝ) / 2 * (m : ℝ)) ≤ ε ^ ((m : ℝ) / 2) := by
  refine Real.rpow_le_rpow_of_exponent_ge hε hε1 ?_
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

/-- The block sizes add up to at most the number of nodes: `∑_b n_b ≤ |N|`. -/
theorem sum_card_block_le {N : Type*} [Fintype N] (blk : N → Option (Fin 4)) :
    ∑ b : Fin 4, (univ.filter fun w ↦ blk w = some b).card ≤ Fintype.card N := by
  classical
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset N))
    (t := (univ : Finset (Option (Fin 4)))) (f := blk) fun _ _ ↦ mem_univ _
  rw [Fintype.sum_option, card_univ] at h
  omega

/-- `ν_b^{-n_b} ≥ 0` when the dampings of nonempty blocks are positive. -/
theorem inv_block_nonneg {N : Type*} [Fintype N] (blk : N → Option (Fin 4)) {ν : Fin 4 → ℝ}
    (hν : ∀ w b, blk w = some b → 0 < ν b) (b : Fin 4) :
    0 ≤ (ν b ^ (univ.filter fun w ↦ blk w = some b).card)⁻¹ := by
  rcases Nat.eq_zero_or_pos (univ.filter fun w ↦ blk w = some b).card with h0 | hpos
  · rw [h0, pow_zero, inv_one]
    exact zero_le_one
  · obtain ⟨w, hw⟩ := card_pos.mp hpos
    have := hν w b (mem_filter.mp hw).2
    positivity

/-- `∏_b (B_Q/ν_b)^{n_b} ≤ max(B_Q,1)^{|N|} ∏_b ν_b^{-n_b}` (positive dampings on nonempty
blocks). -/
theorem prod_block_le {N : Type*} [Fintype N] (blk : N → Option (Fin 4)) {BQ : ℝ}
    (hBQ : 0 ≤ BQ) {ν : Fin 4 → ℝ} (hν : ∀ w b, blk w = some b → 0 < ν b) :
    ∏ b : Fin 4, (BQ / ν b) ^ (univ.filter fun w ↦ blk w = some b).card ≤
      max BQ 1 ^ Fintype.card N *
        ∏ b : Fin 4, (ν b ^ (univ.filter fun w ↦ blk w = some b).card)⁻¹ := by
  classical
  have hcase : ∀ b : Fin 4, (univ.filter fun w ↦ blk w = some b).card = 0 ∨ 0 < ν b := by
    intro b
    rcases Nat.eq_zero_or_pos (univ.filter fun w ↦ blk w = some b).card with h0 | hpos
    · exact Or.inl h0
    · obtain ⟨w, hw⟩ := card_pos.mp hpos
      exact Or.inr (hν w b (mem_filter.mp hw).2)
  have hle : ∀ b : Fin 4, (BQ / ν b) ^ (univ.filter fun w ↦ blk w = some b).card ≤
      max BQ 1 ^ (univ.filter fun w ↦ blk w = some b).card *
        (ν b ^ (univ.filter fun w ↦ blk w = some b).card)⁻¹ := by
    intro b
    rcases hcase b with h0 | hνb
    · rw [h0]
      simp
    · rw [div_pow, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hBQ (le_max_left _ _) _) (by positivity)
  have hnn : ∀ b : Fin 4, 0 ≤ (BQ / ν b) ^ (univ.filter fun w ↦ blk w = some b).card := by
    intro b
    rcases hcase b with h0 | hνb
    · rw [h0, pow_zero]
      exact zero_le_one
    · exact pow_nonneg (div_nonneg hBQ hνb.le) _
  have hnn' : ∀ b : Fin 4, 0 ≤ (ν b ^ (univ.filter fun w ↦ blk w = some b).card)⁻¹ := by
    intro b
    rcases hcase b with h0 | hνb
    · rw [h0, pow_zero, inv_one]
      exact zero_le_one
    · positivity
  calc ∏ b : Fin 4, (BQ / ν b) ^ (univ.filter fun w ↦ blk w = some b).card
      ≤ ∏ b : Fin 4, (max BQ 1 ^ (univ.filter fun w ↦ blk w = some b).card *
          (ν b ^ (univ.filter fun w ↦ blk w = some b).card)⁻¹) :=
        prod_le_prod₀ (fun b _ ↦ hnn b) fun b _ ↦ hle b
    _ = (∏ b : Fin 4, max BQ 1 ^ (univ.filter fun w ↦ blk w = some b).card) *
          ∏ b : Fin 4, (ν b ^ (univ.filter fun w ↦ blk w = some b).card)⁻¹ := prod_mul_distrib
    _ ≤ max BQ 1 ^ Fintype.card N *
          ∏ b : Fin 4, (ν b ^ (univ.filter fun w ↦ blk w = some b).card)⁻¹ := by
        refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun b _ ↦ hnn' b)
        rw [prod_pow_eq_pow_sum]
        exact pow_le_pow_right₀ (le_max_right _ _) (sum_card_block_le blk)

end FlowerCutRank

namespace Couple

variable {C : Couple} {d : ℕ} {e : Fin (Fintype.card C.Node) ≃ C.Node}

/-! ### Restricted labellings and selected pairs -/

/-- The **restricted labelling**: `λ` at the non-pinned nodes and `false` at the pinned nodes
(`blk 𝔫 = none`). Its selected pairs `C.selPairs e (flowerLab blk λ)` are the free children of the
non-pinned nodes labelled neutral. -/
def flowerLab (blk : C.Node → Option (Fin 4)) (lab : C.Node → Bool) : C.Node → Bool :=
  fun w ↦ lab w && (blk w).isSome

variable {blk : C.Node → Option (Fin 4)} {lab : C.Node → Bool}

theorem flowerLab_eq_true {w : C.Node} :
    flowerLab blk lab w = true ↔ lab w = true ∧ blk w ≠ none := by
  simp [flowerLab, Option.isSome_iff_ne_none]

/-- **Restricted patterns** (analogue of `validPat_selPairs`): if the non-pinned nodes labelled
neutral are degenerate, the restricted selected pairs form a valid pattern. -/
theorem validPat_selPairs_flowerLab (he : e ∈ C.compatibleOrders)
    (hadm : ∀ w, blk w ≠ none → lab w = true → C.IsDeg e w) :
    C.ValidPat (C.selPairs e (flowerLab blk lab)) (C.partner e) :=
  validPat_selPairs he fun w hw ↦ hadm w (flowerLab_eq_true.mp hw).2 (flowerLab_eq_true.mp hw).1

/-! ### The selected-pair count `s + g + p = 2n` -/

variable (C) in
/-- The good degree `g = ∑_{non-pinned good 𝔫} j_𝔫`. -/
def flowerGoodDeg (e : Fin (Fintype.card C.Node) ≃ C.Node) (blk : C.Node → Option (Fin 4))
    (lab : C.Node → Bool) : ℕ :=
  ∑ a, if blk (e a) ≠ none ∧ lab (e a) = false then C.groupDeg e a else 0

variable (C) in
/-- The pinned degree `p = ∑_{pinned 𝔫} j_𝔫`. -/
def flowerPinDeg (e : Fin (Fintype.card C.Node) ≃ C.Node) (blk : C.Node → Option (Fin 4)) : ℕ :=
  ∑ a, if blk (e a) = none then C.groupDeg e a else 0

/-- The good degree (`goodDeg`) of the restricted labelling is `g + p`. -/
theorem goodDeg_flowerLab :
    (∑ a, if flowerLab blk lab (e a) then 0 else C.groupDeg e a) =
      C.flowerGoodDeg e blk lab + C.flowerPinDeg e blk := by
  rw [flowerGoodDeg, flowerPinDeg, ← sum_add_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rcases hb : blk (e a) with _ | b <;> cases hl : lab (e a) <;> simp [flowerLab, hb, hl]

/-- **`s + g + p = 2n`**, with `s` the number of restricted selected pairs. -/
theorem card_selPairs_flowerLab_add (hd : 0 < d) (he : e ∈ C.compatibleOrders) :
    (C.selPairs e (flowerLab blk lab)).card + C.flowerGoodDeg e blk lab + C.flowerPinDeg e blk =
      2 * Fintype.card C.Node := by
  have h := card_selPairs_add_good (d := d) hd he (flowerLab blk lab)
  rw [goodDeg_flowerLab] at h
  omega

/-- `p ≤ 4 · #pinned` (each node has `j_𝔫 ≤ 4`). -/
theorem flowerPinDeg_le (he : e ∈ C.compatibleOrders) :
    C.flowerPinDeg e blk ≤ 4 * (univ.filter fun a ↦ blk (e a) = none).card := by
  rw [flowerPinDeg, ← sum_filter, mul_comm]
  exact (sum_le_card_nsmul _ _ _ fun a _ ↦ mask_groupDeg_le_four he a).trans_eq (smul_eq_mul _ _)

/-- `p ≤ 4q` if at most `q` nodes are pinned: `p ≤ 8` for the flower kernels (`q = 2`), `p ≤ 16`
for their time derivatives (`q = 4`). -/
theorem flowerPinDeg_le_of_card (he : e ∈ C.compatibleOrders) {q : ℕ}
    (hq : (univ.filter fun a ↦ blk (e a) = none).card ≤ q) : C.flowerPinDeg e blk ≤ 4 * q :=
  (flowerPinDeg_le he).trans (by omega)

/-! ### The rank volume with the flower column removed -/

/-- The rank is at most `|ℒ(C)_+| = 2n + 1`. -/
theorem flower_mismatchRank_le (lab : C.Node → Bool) :
    C.mismatchRank e lab ≤ 2 * Fintype.card C.Node + 1 := by
  unfold mismatchRank
  refine (Submodule.finrank_le _).trans ?_
  rw [Module.finrank_fintype_fun_eq_card, card_posLeaf]

/-- The value of a mismatch row at a decoration: `∑_p G_{𝔫,i}(p) κ(p) = G_{𝔫,i}(κ)`. -/
theorem flower_sum_selRow_smul (κ : C.Decoration d) (s : C.Node × Fin 5) :
    ∑ p, C.selRow e s p • κ p = C.mismatch e (C.vtxWave κ) s.1 s.2 := by
  simp only [selRow, mismatch, coordWave_vtxWave, vtxWave, Pi.add_apply, add_smul,
    sum_add_distrib]

/-- `|[-⌈RL⌉, ⌈RL⌉]^d| ≤ ((2R+3)L)^d`. -/
theorem flower_card_box_le {L R : ℝ} (hL : 1 ≤ L) (hR : 0 ≤ R) :
    ((box (d := d) ⌈R * L⌉).card : ℝ) ≤ ((2 * R + 3) * L) ^ d := by
  rw [box, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
  have hN : ((⌈R * L⌉ + 1 - -⌈R * L⌉).toNat : ℝ) ≤ (2 * R + 3) * L := by
    have h0 : 0 ≤ ⌈R * L⌉ := Int.ceil_nonneg (mul_nonneg hR (by linarith))
    rw [show ⌈R * L⌉ + 1 - -⌈R * L⌉ = 2 * ⌈R * L⌉ + 1 by ring]
    have hcast : (((2 * ⌈R * L⌉ + 1).toNat : ℕ) : ℝ) = ((2 * ⌈R * L⌉ + 1 : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    rw [hcast]
    push_cast
    have := Int.ceil_lt_add_one (R * L)
    nlinarith
  push_cast
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hN d

/-- `|[⌈-√ε L⌉, ⌊√ε L⌋]^d| ≤ (2√ε L + 1)^d`. -/
theorem flower_card_small_le {L ε : ℝ} (hL : 0 < L) :
    ((Fintype.piFinset fun _ : Fin d ↦ Icc ⌈-(Real.sqrt ε * L)⌉ ⌊Real.sqrt ε * L⌋).card : ℝ) ≤
      (2 * Real.sqrt ε * L + 1) ^ d := by
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow]
  refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ d
  have := card_Icc_ceil_floor_le (A := -(Real.sqrt ε * L)) (B := Real.sqrt ε * L)
    (by nlinarith [Real.sqrt_nonneg ε])
  linarith

/-- **Flower rank volume, counting form.** Let `S` be a set of decorations of output
`k` whose distinguished positive leaf `p₀` (the positive flower) carries the fixed momentum `k₀`,
whose other positive-leaf momenta lie in `[-M₀, M₀]^d`, and whose classification at the
non-pinned nodes is `λ`. With `r` the rank of the restricted selected rows (`mismatchRank` of
`flowerLab blk λ`), `|S| ≤ |[-M₀,M₀]^d|^{2n - (r-1)₊} |small|^{(r-1)₊}`: deleting the flower column
lowers the rank by at most one, and the pivots run over the `2n` non-flower coordinates. The
output constraint and `k₀` are not used (uniformity in `k, k_𝔣`). -/
theorem card_flower_le_rows {L ε : ℝ} (hL : 0 < L) {k : Fin d → ℤ} (p₀ : C.PosLeaf)
    (k₀ : Fin d → ℤ) {M₀ : ℤ} (S : Finset (C.Decorations d k))
    (hS : ∀ κ ∈ S, κ.1 p₀ = k₀ ∧ (∀ p, p ≠ p₀ → ∀ j, |κ.1 p j| ≤ M₀) ∧
      ∀ w, blk w ≠ none → (C.IsNeutral e L ε (C.vtxWave κ.1) w ↔ lab w = true)) :
    S.card ≤ (box (d := d) M₀).card ^
        (2 * Fintype.card C.Node - (C.mismatchRank e (flowerLab blk lab) - 1)) *
      (Fintype.piFinset fun _ : Fin d ↦ Icc ⌈-(Real.sqrt ε * L)⌉ ⌊Real.sqrt ε * L⌋).card ^
        (C.mismatchRank e (flowerLab blk lab) - 1) := by
  classical
  set small : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun _ : Fin d ↦ Icc ⌈-(Real.sqrt ε * L)⌉ ⌊Real.sqrt ε * L⌋ with hsmall
  have hι : Fintype.card {p : C.PosLeaf // p ≠ p₀} = 2 * Fintype.card C.Node := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, card_posLeaf]
    omega
  let f : C.selPairs e (flowerLab blk lab) → {p : C.PosLeaf // p ≠ p₀} → ℤ :=
    fun s p ↦ C.selRow e s.1 p.1
  have hm : C.mismatchRank e (flowerLab blk lab) - 1 ≤
      Module.finrank ℚ (Submodule.span ℚ (Set.range fun s p ↦ (f s p : ℚ))) :=
    Nat.sub_le_of_le_add (FlowerCutRank.finrank_span_le_restrict_add_one
      (fun s : C.selPairs e (flowerLab blk lab) ↦ fun p ↦ (C.selRow e s.1 p : ℚ)) p₀)
  let V : C.selPairs e (flowerLab blk lab) → Finset (Fin d → ℤ) :=
    fun s ↦ small.map (addRightEmbedding (-(C.selRow e s.1 p₀ • k₀)))
  have hV : ∀ s, (V s).card ≤ small.card := fun s ↦ (card_map _).le
  let res : C.Decorations d k → {p : C.PosLeaf // p ≠ p₀} → Fin d → ℤ := fun κ p ↦ κ.1 p.1
  have hinj : Set.InjOn res S := by
    intro κ hκ κ' hκ' h
    apply Subtype.ext
    funext p
    by_cases hp : p = p₀
    · subst hp
      rw [(hS κ hκ).1, (hS κ' hκ').1]
    · exact congrFun h ⟨p, hp⟩
  have hT : ∀ x ∈ S.image res, (∀ p, x p ∈ box M₀) ∧ ∀ s, ∑ p, f s p • x p ∈ V s := by
    intro x hx
    obtain ⟨κ, hκ, rfl⟩ := mem_image.mp hx
    obtain ⟨h0, hb, hneu⟩ := hS κ hκ
    refine ⟨fun p ↦ ?_, fun s ↦ ?_⟩
    · rw [box, Fintype.mem_piFinset]
      intro j
      exact mem_Icc.mpr (abs_le.mp (hb p.1 p.2 j))
    · obtain ⟨hl, hf⟩ := (mem_filter.mp s.2).2
      obtain ⟨hlab, hblk⟩ := flowerLab_eq_true.mp hl
      have hN := ((hneu s.1.1 hblk).mpr hlab).2 s.1.2 hf
      have hsplit := Fintype.sum_eq_add_sum_subtype_ne (fun p ↦ C.selRow e s.1 p • κ.1 p) p₀
      rw [flower_sum_selRow_smul, h0] at hsplit
      rw [mem_map]
      refine ⟨C.mismatch e (C.vtxWave κ.1) s.1.1 s.1.2, ?_, ?_⟩
      · rw [hsmall, Fintype.mem_piFinset]
        intro c
        have hc := hN c
        rw [abs_lt, lt_div_iff₀ hL, div_lt_iff₀ hL] at hc
        rw [mem_Icc]
        constructor
        · exact Int.ceil_le.mpr (by linarith [hc.1])
        · exact Int.le_floor.mpr (by linarith [hc.2])
      · simp only [addRightEmbedding_apply, f, res]
        rw [hsplit]
        abel
  have hcount := FlowerCutRank.card_le_of_finrank_le f hm (box M₀) V hV (S.image res) hT
  rw [card_image_of_injOn hinj, hι] at hcount
  exact hcount

/-- **Flower rank volume** (before absorbing constants): with
`M₀ = ⌈RL⌉`,
`L^{-2nd} |S| ≤ (2R+3)^{d(2n - (r-1)₊)} (2√ε + 1/L)^{d (r-1)₊}`
(the analogue of `card_piece_le`, whose exponent is `r`). -/
theorem flower_card_le_mismatch {L ε R : ℝ} (hL : 1 ≤ L) (hR : 0 ≤ R) {k : Fin d → ℤ}
    (p₀ : C.PosLeaf) (k₀ : Fin d → ℤ) (S : Finset (C.Decorations d k))
    (hS : ∀ κ ∈ S, κ.1 p₀ = k₀ ∧ (∀ p, p ≠ p₀ → ∀ j, |κ.1 p j| ≤ ⌈R * L⌉) ∧
      ∀ w, blk w ≠ none → (C.IsNeutral e L ε (C.vtxWave κ.1) w ↔ lab w = true)) :
    (L ^ (2 * Fintype.card C.Node * d))⁻¹ * S.card ≤
      (2 * R + 3) ^ (d * (2 * Fintype.card C.Node - (C.mismatchRank e (flowerLab blk lab) - 1))) *
        (2 * Real.sqrt ε + 1 / L) ^ (d * (C.mismatchRank e (flowerLab blk lab) - 1)) := by
  have hL0 : 0 < L := by linarith
  have hcount := card_flower_le_rows hL0 p₀ k₀ S hS
  obtain ⟨m, hmdef⟩ : ∃ m, m = C.mismatchRank e (flowerLab blk lab) - 1 := ⟨_, rfl⟩
  rw [← hmdef] at hcount ⊢
  have hm : m ≤ 2 * Fintype.card C.Node := by
    have := flower_mismatchRank_le (C := C) (e := e) (flowerLab blk lab)
    omega
  have hcountR : (S.card : ℝ) ≤ (((2 * R + 3) * L) ^ d) ^ (2 * Fintype.card C.Node - m) *
      ((2 * Real.sqrt ε * L + 1) ^ d) ^ m := by
    have h1 : (S.card : ℝ) ≤ ((box (d := d) ⌈R * L⌉).card : ℝ) ^ (2 * Fintype.card C.Node - m) *
        ((Fintype.piFinset fun _ : Fin d ↦
          Icc ⌈-(Real.sqrt ε * L)⌉ ⌊Real.sqrt ε * L⌋).card : ℝ) ^ m := by
      exact_mod_cast hcount
    refine h1.trans ?_
    gcongr
    · exact flower_card_box_le hL hR
    · exact flower_card_small_le hL0
  rw [inv_mul_le_iff₀ (by positivity)]
  refine hcountR.trans (le_of_eq ?_)
  have hLsplit : L ^ (2 * Fintype.card C.Node * d) =
      L ^ (d * (2 * Fintype.card C.Node - m)) * L ^ (d * m) := by
    rw [← pow_add]
    congr 1
    rw [← mul_add, Nat.sub_add_cancel hm, mul_comm]
  have h1 : (2 * Real.sqrt ε * L + 1) = (2 * Real.sqrt ε + 1 / L) * L := by
    field_simp
  rw [← pow_mul, ← pow_mul, mul_pow, h1, mul_pow, hLsplit,
    mul_comm d (2 * Fintype.card C.Node - m)]
  ring

/-- **Flower rank volume** in the form of eq. (3.67): for a gain base `ε'` with `ε ≤ ε'` and
`L⁻¹ ≤ ε'^{1/2}` (in the application `ε' = ε^{min(1,2β)}`),
`L^{-2nd} |S| ≤ Λ^n ε'^{(d/2)(r-1)₊}` with `Λ = (2R+3)^{2d} 9^d`. -/
theorem flower_rank_volume_bound {L ε ε' R : ℝ} (hL : 1 ≤ L) (hε : 0 < ε) (hεε' : ε ≤ ε')
    (hLε' : 1 / L ≤ Real.sqrt ε') (hR : 0 ≤ R) {k : Fin d → ℤ} (p₀ : C.PosLeaf)
    (k₀ : Fin d → ℤ) (S : Finset (C.Decorations d k))
    (hS : ∀ κ ∈ S, κ.1 p₀ = k₀ ∧ (∀ p, p ≠ p₀ → ∀ j, |κ.1 p j| ≤ ⌈R * L⌉) ∧
      ∀ w, blk w ≠ none → (C.IsNeutral e L ε (C.vtxWave κ.1) w ↔ lab w = true)) :
    (L ^ (2 * Fintype.card C.Node * d))⁻¹ * S.card ≤
      ((2 * R + 3) ^ (2 * d) * 9 ^ d) ^ Fintype.card C.Node *
        ε' ^ ((d : ℝ) / 2 * ((C.mismatchRank e (flowerLab blk lab) - 1 : ℕ) : ℝ)) := by
  have hε' : 0 < ε' := hε.trans_le hεε'
  refine (flower_card_le_mismatch hL hR p₀ k₀ S hS).trans ?_
  obtain ⟨m, hmdef⟩ : ∃ m, m = C.mismatchRank e (flowerLab blk lab) - 1 := ⟨_, rfl⟩
  rw [← hmdef]
  have hm : m ≤ 2 * Fintype.card C.Node := by
    have := flower_mismatchRank_le (C := C) (e := e) (flowerLab blk lab)
    omega
  have hR3 : (1 : ℝ) ≤ 2 * R + 3 := by linarith
  have hsq0 : 0 ≤ Real.sqrt ε' := Real.sqrt_nonneg ε'
  have hsqε : Real.sqrt ε ≤ Real.sqrt ε' := Real.sqrt_le_sqrt hεε'
  have hb2 : (2 * R + 3) ^ (d * (2 * Fintype.card C.Node - m)) ≤
      ((2 * R + 3) ^ (2 * d)) ^ Fintype.card C.Node := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hR3 (by
      calc d * (2 * Fintype.card C.Node - m) ≤ d * (2 * Fintype.card C.Node) :=
            Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ = 2 * d * Fintype.card C.Node := by ring)
  have hb3 : (2 * Real.sqrt ε + 1 / L) ^ (d * m) ≤
      (9 ^ d) ^ Fintype.card C.Node * ε' ^ ((d : ℝ) / 2 * (m : ℝ)) := by
    have h3 : 2 * Real.sqrt ε + 1 / L ≤ 3 * Real.sqrt ε' := by linarith
    have hpow : Real.sqrt ε' ^ (d * m) = ε' ^ ((d : ℝ) / 2 * (m : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hε'.le]
      congr 1
      push_cast
      ring
    calc (2 * Real.sqrt ε + 1 / L) ^ (d * m) ≤ (3 * Real.sqrt ε') ^ (d * m) :=
          pow_le_pow_left₀ (by positivity) h3 _
      _ = 3 ^ (d * m) * Real.sqrt ε' ^ (d * m) := mul_pow _ _ _
      _ ≤ (9 ^ d) ^ Fintype.card C.Node * ε' ^ ((d : ℝ) / 2 * (m : ℝ)) := by
          rw [hpow]
          gcongr
          calc (3 : ℝ) ^ (d * m) ≤ 3 ^ (d * (2 * Fintype.card C.Node)) :=
                pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hm)
            _ = (9 ^ d) ^ Fintype.card C.Node := by
                rw [← pow_mul, show (9 : ℝ) = 3 ^ 2 by norm_num, ← pow_mul]
                ring_nf
  calc (2 * R + 3) ^ (d * (2 * Fintype.card C.Node - m)) * (2 * Real.sqrt ε + 1 / L) ^ (d * m)
      ≤ ((2 * R + 3) ^ (2 * d)) ^ Fintype.card C.Node *
          ((9 ^ d) ^ Fintype.card C.Node * ε' ^ ((d : ℝ) / 2 * (m : ℝ))) := by
        gcongr
    _ = ((2 * R + 3) ^ (2 * d) * 9 ^ d) ^ Fintype.card C.Node *
          ε' ^ ((d : ℝ) / 2 * (m : ℝ)) := by
        rw [mul_pow]
        ring

/-! ### The weighted mismatch bound -/

section Weighted

variable {L ε : ℝ} {ν ξ : Fin 4 → ℝ} {Q : Fin 2 → Multiplier d}

/-- The pointwise bound of a masked factor: `1` at pinned nodes, `B_Q/ν_b` in block `b`. -/
theorem maskFactor_le_blockBound (hν : ∀ w b, blk w = some b → 0 < ν b) {BQ : ℝ}
    (hBQ : ∀ η, ‖Q η‖ ≤ BQ) (X : C.Vtx → Fin d → ℤ) (w : C.Node) :
    C.maskFactor e blk L ε ν ξ Q X w ≤ FlowerCutRank.blockBound BQ ν (blk w) := by
  rcases hb : blk w with _ | b
  · rw [maskFactor_of_none hb]
    rfl
  · exact maskFactor_le_of_bound hb (hν w b hb) hBQ X

/-- **The weighted mismatch bound with the rank factor of eq. (3.67)**: for a gain base `ε'` with
`ε ≤ ε'` and `L⁻¹ ≤ ε'^{1/2}`,
`L^{-2nd} ∑_{κ ∈ S} ∏_𝔫 A_𝔫(κ) ≤ ∏_b (B_Q/ν_b)^{n_b} · Λ^n ε'^{(d/2)(r-1)₊}`,
`Λ = (2R+3)^{2d} 9^d`, `n_b = #{𝔫 | blk 𝔫 = some b}`. -/
theorem flower_sum_le_rank_volume {R ε' : ℝ} (hL : 1 ≤ L) (hε : 0 < ε) (hεε' : ε ≤ ε')
    (hLε' : 1 / L ≤ Real.sqrt ε') (hR : 0 ≤ R) (hν : ∀ w b, blk w = some b → 0 < ν b) {BQ : ℝ}
    (hBQ : ∀ η, ‖Q η‖ ≤ BQ) {k : Fin d → ℤ} (p₀ : C.PosLeaf) (k₀ : Fin d → ℤ)
    (S : Finset (C.Decorations d k))
    (hS : ∀ κ ∈ S, κ.1 p₀ = k₀ ∧ (∀ p, p ≠ p₀ → ∀ j, |κ.1 p j| ≤ ⌈R * L⌉) ∧
      ∀ w, blk w ≠ none → (C.IsNeutral e L ε (C.vtxWave κ.1) w ↔ lab w = true)) :
    (L ^ (2 * Fintype.card C.Node * d))⁻¹ *
      ∑ κ ∈ S, ∏ w, C.maskFactor e blk L ε ν ξ Q (C.vtxWave κ.1) w ≤
      (∏ b : Fin 4, (BQ / ν b) ^ (univ.filter fun w ↦ blk w = some b).card) *
        (((2 * R + 3) ^ (2 * d) * 9 ^ d) ^ Fintype.card C.Node *
          ε' ^ ((d : ℝ) / 2 * ((C.mismatchRank e (flowerLab blk lab) - 1 : ℕ) : ℝ))) := by
  have hL0 : 0 < L := by linarith
  have hBQ0 : 0 ≤ BQ := (norm_nonneg _).trans (hBQ 0)
  have hpt : ∀ κ ∈ S, ∏ w, C.maskFactor e blk L ε ν ξ Q (C.vtxWave κ.1) w ≤
      ∏ w, FlowerCutRank.blockBound BQ ν (blk w) := fun κ _ ↦
    prod_le_prod₀ (fun w _ ↦ maskFactor_nonneg _ _) fun w _ ↦ maskFactor_le_blockBound hν hBQ _ w
  have hB0 : 0 ≤ ∏ w, FlowerCutRank.blockBound BQ ν (blk w) :=
    prod_nonneg fun w _ ↦ FlowerCutRank.blockBound_nonneg hBQ0 _ fun b hb ↦ hν w b hb
  rw [← FlowerCutRank.prod_blockBound]
  calc (L ^ (2 * Fintype.card C.Node * d))⁻¹ *
        ∑ κ ∈ S, ∏ w, C.maskFactor e blk L ε ν ξ Q (C.vtxWave κ.1) w
      ≤ (L ^ (2 * Fintype.card C.Node * d))⁻¹ *
          (S.card * ∏ w, FlowerCutRank.blockBound BQ ν (blk w)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum hpt
    _ = (∏ w, FlowerCutRank.blockBound BQ ν (blk w)) *
          ((L ^ (2 * Fintype.card C.Node * d))⁻¹ * S.card) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
          (flower_rank_volume_bound hL hε hεε' hLε' hR p₀ k₀ S hS) hB0

/-- **The weighted mismatch bound in the shape of `combine_bounds`** (for the geometric mean with
the Hölder bound):
for `d ≥ 1` and a gain base `ε'` with `ε ≤ ε' ≤ 1` and `L⁻¹ ≤ ε'^{1/2}`,
`L^{-2nd} ∑_{κ ∈ S} ∏_𝔫 A_𝔫(κ) ≤ (max(B_Q,1)(2R+3)^{2d} 9^d)^n ∏_b ν_b^{-n_b} ε'^{(r-1)₊/2}`. -/
theorem flower_sum_le_rank_volume_half {R ε' : ℝ} (hd : 0 < d) (hL : 1 ≤ L) (hε : 0 < ε)
    (hεε' : ε ≤ ε') (hε'1 : ε' ≤ 1) (hLε' : 1 / L ≤ Real.sqrt ε') (hR : 0 ≤ R)
    (hν : ∀ w b, blk w = some b → 0 < ν b) {BQ : ℝ} (hBQ : ∀ η, ‖Q η‖ ≤ BQ) {k : Fin d → ℤ}
    (p₀ : C.PosLeaf) (k₀ : Fin d → ℤ) (S : Finset (C.Decorations d k))
    (hS : ∀ κ ∈ S, κ.1 p₀ = k₀ ∧ (∀ p, p ≠ p₀ → ∀ j, |κ.1 p j| ≤ ⌈R * L⌉) ∧
      ∀ w, blk w ≠ none → (C.IsNeutral e L ε (C.vtxWave κ.1) w ↔ lab w = true)) :
    (L ^ (2 * Fintype.card C.Node * d))⁻¹ *
      ∑ κ ∈ S, ∏ w, C.maskFactor e blk L ε ν ξ Q (C.vtxWave κ.1) w ≤
      (max BQ 1 * (2 * R + 3) ^ (2 * d) * 9 ^ d) ^ Fintype.card C.Node *
        (∏ b : Fin 4, (ν b ^ (univ.filter fun w ↦ blk w = some b).card)⁻¹) *
        ε' ^ (((C.mismatchRank e (flowerLab blk lab) - 1 : ℕ) : ℝ) / 2) := by
  have hBQ0 : 0 ≤ BQ := (norm_nonneg _).trans (hBQ 0)
  have hR3 : (1 : ℝ) ≤ 2 * R + 3 := by linarith
  have hε' : 0 < ε' := hε.trans_le hεε'
  refine (flower_sum_le_rank_volume (ξ := ξ) hL hε hεε' hLε' hR hν hBQ p₀ k₀ S hS).trans ?_
  set m := C.mismatchRank e (flowerLab blk lab) - 1
  set Pν := ∏ b : Fin 4, (ν b ^ (univ.filter fun w ↦ blk w = some b).card)⁻¹
  have hPν : 0 ≤ Pν := prod_nonneg fun b _ ↦ FlowerCutRank.inv_block_nonneg blk hν b
  have hΛ0 : 0 ≤ ((2 * R + 3) ^ (2 * d) * 9 ^ d) ^ Fintype.card C.Node := by positivity
  calc (∏ b : Fin 4, (BQ / ν b) ^ (univ.filter fun w ↦ blk w = some b).card) *
        (((2 * R + 3) ^ (2 * d) * 9 ^ d) ^ Fintype.card C.Node *
          ε' ^ ((d : ℝ) / 2 * (m : ℝ)))
      ≤ (max BQ 1 ^ Fintype.card C.Node * Pν) *
          (((2 * R + 3) ^ (2 * d) * 9 ^ d) ^ Fintype.card C.Node * ε' ^ ((m : ℝ) / 2)) := by
        exact mul_le_mul (FlowerCutRank.prod_block_le blk hBQ0 hν)
          (mul_le_mul_of_nonneg_left (FlowerCutRank.rpow_rank_le hε' hε'1 hd m) hΛ0)
          (by positivity) (mul_nonneg (by positivity) hPν)
    _ = (max BQ 1 * (2 * R + 3) ^ (2 * d) * 9 ^ d) ^ Fintype.card C.Node * Pν *
          ε' ^ ((m : ℝ) / 2) := by
        rw [mul_assoc (max BQ 1), mul_pow (max BQ 1)]
        ring

end Weighted

end Couple

end WaveTurbulence
