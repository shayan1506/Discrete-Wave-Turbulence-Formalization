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
# The flower family and the Hölder step

The Hölder step of the library's proof of Proposition 3.24 (flower-kernel estimate), for one
decoration class: the decorations of a flower couple with the flower momentum fixed (as the set
`𝒟_{k,k_𝔣,R}(C)` in the proof of Proposition 3.24), their classes `b` (good/neutral prescriptions
at the non-pinned nodes, as in eq. (3.17)), Hölder's inequality over the successive co-tree
coordinate groups, the pointwise resolvent bounds, and the geometric mean with the rank bound,
which gives the per-class bound behind eq. (3.68).

Fix a couple `C`, a compatible enumeration `e`, a block mask `blk` (pinned nodes: `none`), block
dampings `ν_b > 0` and frequencies `ξ_b`, and a distinguished positive leaf `p₀` carrying the fixed
momentum `k₀` (flower: `p₀` the positive one of `𝔣₀, 𝔣₁`, `k₀ = ±k_𝔣`, `exists_posLeaf_of_σ_eq`).

* **Weight.** `famWeight blk ν = ∏_𝔫 ν_{blk 𝔫}^{-1}` (pinned: `1`) and `famWeight_eq_prod_blocks`:
  it equals the product `∏_b ν_b^{-s_b}` over the time blocks.
* **Fibre.** `famDecos L R k p₀ k₀`: decorations of output `k` with `κ(p₀) = k₀` and the other
  positive leaves in `B_R`; `card_famDecos_le`: `#famDecos ≤ #B_R^{2n}` (the output constraint is
  disregarded), `famDecos_mass_le`: `L^{-2nd} #famDecos ≤ (2R+3)^{2nd}`, uniformly in `k, k₀`.
* **Classes.** `famPiece … lab`: the fibre with classification `λ` at the non-pinned nodes;
  `famLabels` (the labellings, `false` at the pinned nodes), `famPiece_eq_filter`,
  `famPiece_eq_empty` (a non-degenerate node labelled neutral gives an empty class).
* **Hölder.** `famSet_holder` (any set `S` with `κ(p₀) = k₀`, other leaves `≤ M₀`, classification
  `λ` and mass `L^{-2nd} #S ≤ V`): `F_S^P ≤ V^{P-1} ∏_a c_a`, from `maskPiece_sum_pow_le`;
  `famPiece_holder` (`S` = a class, `V = (2R+3)^{2nd}`, `M₀ = ⌈RL⌉`).
* **Constants.** `famPiece_prod_const_le`: `∏_a c_a ≤ (7(R+1))^{4pd} (2^{4pd})^n · max(C_tr,1)^n W^P
  γ^{g'}` (pinned part by `prod_pinned_maskNodeConst_le`; neutral `≤ C_tr/ν_b^P`; good
  `≤ γ/ν_b^P`); `g'` = number of good non-pinned nodes (`famGoodSet`).
* **Good-family bound.** `famPiece_holder_bound`: `F_b^P ≤ A^{nP} W^P γ^{g'}` with
  `A = famHolderConst d p R C_tr = (2R+3)^{2d} max(C_tr,1) (7(R+1))^{4pd} 2^{4pd}`.
* **Geometric mean.** `FlowerCutRank.fam_combine_bounds` (`combine_bounds` with an arbitrary weight
  `W ≥ 0`) and `famPiece_weighted_bound`: from the rank bound `F_b ≤ B^n W ε^{r/2}` (to be used with
  `r = (r_b - 1)₊`), `F_b ≤ max(A,B)^n W ε^{(g+r)/(40P)}`, `g = famGoodDeg` (good non-pinned
  degree, `g ≤ 4g'`).

**Comparison with the paper.** `θ = 1/(40P)` in place of the paper's `θ = min{1,2β}/(32P)` (the
internal choice of the library's proof of Proposition 3.16: each good node gains `ε^{1/4}` in the
`P`-th power and `g ≤ 5g'`; the factor `min{1,2β}` enters through the gain base); the constant
`Λ^{n+1}` is `A^n` (`n ≥ 1`). The rank factor enters through the abstract `ε^{r/2}`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree Finset Torus MeasureTheory
open scoped NNReal

namespace FlowerCutRank

/-- **Geometric mean with an arbitrary weight** (the analogue of `combine_bounds`, with the weight
`W` in place of `(ν^n)⁻¹`). From
`F^P ≤ A^{nP} W^P (ε^{1/4})^{g'}` with `g ≤ 5g'` and `F ≤ B^n W ε^{r/2}`,
`F ≤ max(A,B)^n W ε^{(g+r)/(40P)}`. In the flower setting `W = ∏_b ν_b^{-s_b}` and `r` is the
restricted rank `(r-1)₊` (pass `r - 1`). -/
theorem fam_combine_bounds {F A B W ε : ℝ} {n g g' r P : ℕ} (hF : 0 ≤ F) (hP : 1 ≤ P)
    (hA : 1 ≤ A) (hB : 0 ≤ B) (hW : 0 ≤ W) (hε : 0 < ε) (hε1 : ε ≤ 1) (hg : g ≤ 5 * g')
    (h1 : F ^ P ≤ A ^ (n * P) * W ^ P * (ε ^ (1 / 4 : ℝ)) ^ g')
    (h2 : F ≤ B ^ n * W * ε ^ ((r : ℝ) / 2)) :
    F ≤ max A B ^ n * W * ε ^ (((g + r : ℕ) : ℝ) / (40 * P)) := by
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  -- the `P`-th root of the first bound
  have hX : F ≤ A ^ n * W * ε ^ ((g' : ℝ) / (4 * P)) := by
    have hrhs : A ^ (n * P) * W ^ P * (ε ^ (1 / 4 : ℝ)) ^ g' =
        (A ^ n * W * ε ^ ((g' : ℝ) / (4 * P))) ^ P := by
      rw [mul_pow, mul_pow, pow_mul, ← Real.rpow_natCast (ε ^ ((g' : ℝ) / (4 * P))),
        ← Real.rpow_mul hε.le, ← Real.rpow_natCast (ε ^ (1 / 4 : ℝ)), ← Real.rpow_mul hε.le]
      congr 2
      field_simp
    rw [hrhs] at h1
    have hA0 : 0 ≤ A := by linarith
    exact (pow_le_pow_iff_left₀ hF (by positivity) (by omega)).mp h1
  have hX' : F ≤ A ^ n * W * ε ^ ((g : ℝ) / (20 * P)) := by
    have hA0 : 0 ≤ A := by linarith
    refine hX.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine Real.rpow_le_rpow_of_exponent_ge hε hε1 ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (g : ℝ) ≤ 5 * g' := by exact_mod_cast hg
    nlinarith
  -- the geometric mean
  have hA0 : 0 ≤ A := by linarith
  have hsq : F ^ 2 ≤ (A ^ n * W * ε ^ ((g : ℝ) / (20 * P))) *
      (B ^ n * W * ε ^ ((r : ℝ) / 2)) := by
    rw [sq]
    exact mul_le_mul hX' h2 hF (by positivity)
  have hM : A ^ n * B ^ n ≤ (max A B ^ n) ^ 2 := by
    rw [← mul_pow, sq, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hA0 hB)
      (mul_le_mul (le_max_left A B) (le_max_right A B) hB (by linarith [le_max_left A B])) n
  have hexp : ε ^ ((g : ℝ) / (20 * P)) * ε ^ ((r : ℝ) / 2) ≤
      (ε ^ (((g + r : ℕ) : ℝ) / (40 * P))) ^ 2 := by
    rw [← Real.rpow_add hε, ← Real.rpow_natCast (ε ^ (((g + r : ℕ) : ℝ) / (40 * P))),
      ← Real.rpow_mul hε.le]
    refine Real.rpow_le_rpow_of_exponent_ge hε hε1 ?_
    push_cast
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have : ((g : ℝ) + r) / (40 * P) * 2 = g / (20 * P) + r * (1 / (20 * P)) := by
      field_simp
      ring
    rw [this]
    have h20 : (r : ℝ) * (1 / (20 * (P : ℝ))) ≤ (r : ℝ) / 2 := by
      have : (1 : ℝ) / (20 * P) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (1 : ℝ) ≤ P := by exact_mod_cast hP
        linarith
      nlinarith
    linarith
  have hfinal : F ^ 2 ≤ (max A B ^ n * W * ε ^ (((g + r : ℕ) : ℝ) / (40 * P))) ^ 2 := by
    refine hsq.trans ?_
    have e1 : (A ^ n * W * ε ^ ((g : ℝ) / (20 * P))) * (B ^ n * W * ε ^ ((r : ℝ) / 2)) =
        (A ^ n * B ^ n) * W ^ 2 * (ε ^ ((g : ℝ) / (20 * P)) * ε ^ ((r : ℝ) / 2)) := by ring
    rw [e1, mul_pow, mul_pow]
    have h0 : 0 ≤ ε ^ ((g : ℝ) / (20 * P)) * ε ^ ((r : ℝ) / 2) := by positivity
    calc A ^ n * B ^ n * W ^ 2 * (ε ^ ((g : ℝ) / (20 * P)) * ε ^ ((r : ℝ) / 2))
        ≤ (max A B ^ n) ^ 2 * W ^ 2 * (ε ^ ((g : ℝ) / (20 * P)) * ε ^ ((r : ℝ) / 2)) := by
          gcongr
      _ ≤ (max A B ^ n) ^ 2 * W ^ 2 * (ε ^ (((g + r : ℕ) : ℝ) / (40 * P))) ^ 2 := by gcongr
  have hA1 : 0 ≤ max A B := hA0.trans (le_max_left A B)
  exact (pow_le_pow_iff_left₀ hF (by positivity) (by norm_num)).mp hfinal

end FlowerCutRank

namespace Couple

variable {C : Couple} {d : ℕ} {e : Fin (Fintype.card C.Node) ≃ C.Node}

/-! ### Block dampings and the weight `∏_b ν_b^{-s_b}` -/

/-- The damping of the block of a node: `ν_b` in block `b`, and `1` at a pinned node. -/
def famDamp (blk : C.Node → Option (Fin 4)) (ν : Fin 4 → ℝ) (w : C.Node) : ℝ :=
  Option.elim (blk w) 1 ν

/-- The weight `∏_{𝔫 non-pinned} ν_{blk 𝔫}^{-1}` (`= ∏_b ν_b^{-s_b}`,
`famWeight_eq_prod_blocks`). -/
def famWeight (blk : C.Node → Option (Fin 4)) (ν : Fin 4 → ℝ) : ℝ :=
  ∏ w, (C.famDamp blk ν w)⁻¹

theorem famDamp_of_none {blk : C.Node → Option (Fin 4)} {w : C.Node} (hw : blk w = none)
    (ν : Fin 4 → ℝ) : C.famDamp blk ν w = 1 := by
  simp [famDamp, hw]

theorem famDamp_of_some {blk : C.Node → Option (Fin 4)} {w : C.Node} {b : Fin 4}
    (hw : blk w = some b) (ν : Fin 4 → ℝ) : C.famDamp blk ν w = ν b := by
  simp [famDamp, hw]

theorem famDamp_pos {blk : C.Node → Option (Fin 4)} {ν : Fin 4 → ℝ}
    (hν : ∀ w b, blk w = some b → 0 < ν b) (w : C.Node) : 0 < C.famDamp blk ν w := by
  rcases hw : blk w with _ | b
  · rw [famDamp_of_none hw]
    exact one_pos
  · rw [famDamp_of_some hw]
    exact hν w b hw

theorem famWeight_pos {blk : C.Node → Option (Fin 4)} {ν : Fin 4 → ℝ}
    (hν : ∀ w b, blk w = some b → 0 < ν b) : 0 < C.famWeight blk ν :=
  prod_pos fun w _ ↦ inv_pos.mpr (famDamp_pos hν w)

/-- **The weight as a product over the blocks**: `∏_𝔫 ν_{blk 𝔫}^{-1} = ∏_b ν_b^{-s_b}`,
`s_b = #{𝔫 : blk 𝔫 = b}` (an empty block contributes `1`). -/
theorem famWeight_eq_prod_blocks (blk : C.Node → Option (Fin 4)) (ν : Fin 4 → ℝ) :
    C.famWeight blk ν = ∏ b : Fin 4, (ν b ^ (univ.filter fun w ↦ blk w = some b).card)⁻¹ := by
  classical
  have h := prod_fiberwise' (univ : Finset C.Node) blk (fun o ↦ (Option.elim o 1 ν)⁻¹)
  simp only [famWeight, famDamp]
  rw [← h, Fintype.prod_option]
  simp only [Option.elim, inv_one, prod_const_one, one_mul, prod_const, inv_pow]

/-! ### The flower fibre -/

variable (C) in
/-- **The flower fibre**: decorations of output `k` whose distinguished positive leaf `p₀` carries
the momentum `k₀` and whose other positive leaves lie in `B_R` (in the flower setting `p₀` is the
positive one of `𝔣₀, 𝔣₁`, `k₀ = ±k_𝔣`, and the other positive leaves are Gaussian, as in the set
`𝒟_{k,k_𝔣,R}(C)` of the proof of Proposition 3.24). -/
def famDecos (L R : ℝ) (k : Fin d → ℤ) (p₀ : C.PosLeaf) (k₀ : Fin d → ℤ) :
    Finset (C.Decorations d k) :=
  (Fintype.piFinset fun p : C.PosLeaf ↦ if p = p₀ then {k₀} else ballFinset L R d).subtype
    fun κ ↦ C.nodeWaveLeft κ [] = k

theorem mem_famDecos {L R : ℝ} {k : Fin d → ℤ} {p₀ : C.PosLeaf} {k₀ : Fin d → ℤ}
    {κ : C.Decorations d k} :
    κ ∈ C.famDecos L R k p₀ k₀ ↔ κ.1 p₀ = k₀ ∧ ∀ p, p ≠ p₀ → κ.1 p ∈ ballFinset L R d := by
  simp only [famDecos, mem_subtype, Fintype.mem_piFinset]
  constructor
  · intro h
    refine ⟨by simpa using h p₀, fun p hp ↦ by simpa [hp] using h p⟩
  · rintro ⟨h0, h1⟩ p
    by_cases hp : p = p₀
    · subst hp
      simp [h0]
    · simpa [hp] using h1 p hp

/-- **The fibre count with the flower momentum fixed**: `#𝒟 ≤ #B_R^{2n}` (the output constraint is
disregarded). -/
theorem card_famDecos_le (L R : ℝ) (k : Fin d → ℤ) (p₀ : C.PosLeaf) (k₀ : Fin d → ℤ) :
    (C.famDecos L R k p₀ k₀).card ≤ (ballFinset L R d).card ^ (2 * Fintype.card C.Node) := by
  classical
  let φ : C.Decorations d k → (↥{p : C.PosLeaf | p ≠ p₀} → Fin d → ℤ) := fun κ p ↦ κ.1 p.1
  have hmaps : ∀ κ ∈ C.famDecos L R k p₀ k₀,
      φ κ ∈ Fintype.piFinset fun _ : ↥{p : C.PosLeaf | p ≠ p₀} ↦ ballFinset L R d := by
    intro κ hκ
    exact Fintype.mem_piFinset.mpr fun p ↦ (mem_famDecos.mp hκ).2 p.1 p.2
  have hinj : Set.InjOn φ (C.famDecos L R k p₀ k₀) := by
    intro κ hκ κ' hκ' h
    refine Subtype.ext (funext fun p ↦ ?_)
    by_cases hp : p = p₀
    · rw [hp, (mem_famDecos.mp hκ).1, (mem_famDecos.mp hκ').1]
    · exact congrFun h ⟨p, hp⟩
  refine (card_le_card_of_injOn φ hmaps hinj).trans_eq ?_
  rw [Fintype.card_piFinset, prod_const, card_univ, Set.card_ne_eq, C.card_posLeaf]
  congr 1

/-- The normalized fibre mass: `L^{-2nd} #𝒟 ≤ (2R+3)^{2nd}`. -/
theorem famDecos_mass_le {L R : ℝ} (hL : 1 ≤ L) (hR : 0 ≤ R) (k : Fin d → ℤ) (p₀ : C.PosLeaf)
    (k₀ : Fin d → ℤ) :
    (L ^ (2 * Fintype.card C.Node * d))⁻¹ * ((C.famDecos L R k p₀ k₀).card : ℝ) ≤
      (2 * R + 3) ^ (2 * Fintype.card C.Node * d) := by
  have hL0 : 0 < L := by linarith
  have h2 : ((C.famDecos L R k p₀ k₀).card : ℝ) ≤
      ((ballFinset L R d).card : ℝ) ^ (2 * Fintype.card C.Node) := by
    exact_mod_cast C.card_famDecos_le L R k p₀ k₀
  have h3 : ((ballFinset L R d).card : ℝ) ≤ ((2 * R + 3) * L) ^ d := card_ballFinset_le hL hR
  have h4 : ((ballFinset L R d).card : ℝ) ^ (2 * Fintype.card C.Node) ≤
      (((2 * R + 3) * L) ^ d) ^ (2 * Fintype.card C.Node) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) h3 _
  rw [inv_mul_le_iff₀ (by positivity)]
  calc ((C.famDecos L R k p₀ k₀).card : ℝ)
      ≤ (((2 * R + 3) * L) ^ d) ^ (2 * Fintype.card C.Node) := h2.trans h4
    _ = L ^ (2 * Fintype.card C.Node * d) * (2 * R + 3) ^ (2 * Fintype.card C.Node * d) := by
        rw [← pow_mul, mul_pow, mul_comm d (2 * Fintype.card C.Node)]
        ring

/-! ### Pieces of the flower fibre -/

variable (C) in
/-- **A decoration class** `b` (as `𝒟^b_{k,k_𝔣,R}(C)` in the proof of Proposition 3.24): the
flower fibre with prescribed classification
`λ` at the non-pinned nodes (`λ 𝔫 = true` for neutral). -/
def famPiece (e : Fin (Fintype.card C.Node) ≃ C.Node) (blk : C.Node → Option (Fin 4))
    (L ε R : ℝ) (k : Fin d → ℤ) (p₀ : C.PosLeaf) (k₀ : Fin d → ℤ) (lab : C.Node → Bool) :
    Finset (C.Decorations d k) :=
  (C.famDecos L R k p₀ k₀).filter fun κ ↦ ∀ w, blk w ≠ none →
    (C.IsNeutral e L ε (C.vtxWave κ.1) w ↔ lab w = true)

/-- The membership facts of a piece, in the form of the hypothesis of `maskPiece_sum_pow_le` with
`M₀ = ⌈RL⌉`. -/
theorem famPiece_spec {blk : C.Node → Option (Fin 4)} {L ε R : ℝ} {k : Fin d → ℤ}
    {p₀ : C.PosLeaf} {k₀ : Fin d → ℤ} {lab : C.Node → Bool} :
    ∀ κ ∈ C.famPiece e blk L ε R k p₀ k₀ lab, κ.1 p₀ = k₀ ∧
      (∀ p, p ≠ p₀ → ∀ j, |κ.1 p j| ≤ ⌈R * L⌉) ∧
      ∀ w, blk w ≠ none → (C.IsNeutral e L ε (C.vtxWave κ.1) w ↔ lab w = true) := by
  intro κ hκ
  obtain ⟨h1, h2⟩ := mem_filter.mp hκ
  obtain ⟨h0, hb⟩ := mem_famDecos.mp h1
  refine ⟨h0, fun p hp j ↦ ?_, h2⟩
  have := hb p hp
  simp only [ballFinset, mem_filter, Fintype.mem_piFinset, mem_Icc] at this
  exact abs_le.mpr (this.1 j)

/-! ### The Hölder step -/

variable {blk : C.Node → Option (Fin 4)} {L ε : ℝ} {ν ξ : Fin 4 → ℝ} {Q : Fin 2 → Multiplier d}

/-- **Hölder on the flower fibre**, for an arbitrary set `S` of decorations with the flower leaf
`p₀` fixed at `k₀`, the other positive leaves bounded by `M₀`, the classification `λ` at the
non-pinned nodes, and normalized mass `L^{-2nd} #S ≤ V`:
`(L^{-2nd} ∑_{κ ∈ S} ∏_𝔫 A_𝔫(κ))^P ≤ V^{P-1} ∏_a c_a` (masked constants `c_a` of `maskNodeConst`,
`M = (2n+1)M₀`). Uniform in `k₀`. -/
theorem famSet_holder (he : e ∈ C.compatibleOrders) (hd : 0 < d) (hL : 1 ≤ L)
    (hε : 0 < ε) {P : ℕ} (hP : 5 * d + 1 ≤ P) {BQ : ℝ} (hBQ : ∀ η, ‖Q η‖ ≤ BQ)
    {K : Fin 2 → ℝ≥0} (hK : ∀ η, LipschitzWith (K η) fun p ↦ Q η p)
    (hQint : ∀ η, Integrable fun p ↦ Q η p) {M₀ : ℤ} (hM₀ : 0 ≤ M₀) (k : Fin d → ℤ)
    (lab : C.Node → Bool) (hν : ∀ w b, blk w = some b → 0 < ν b) (p₀ : C.PosLeaf)
    (k₀ : Fin d → ℤ) (S : Finset (C.Decorations d k))
    (hS : ∀ κ ∈ S, κ.1 p₀ = k₀ ∧ (∀ p, p ≠ p₀ → ∀ j, |κ.1 p j| ≤ M₀) ∧
      ∀ w, blk w ≠ none → (C.IsNeutral e L ε (C.vtxWave κ.1) w ↔ lab w = true))
    {V : ℝ} (hV : (L ^ (2 * Fintype.card C.Node * d))⁻¹ * (S.card : ℝ) ≤ V) :
    ((L ^ (2 * Fintype.card C.Node * d))⁻¹ *
        ∑ κ ∈ S, ∏ w, C.maskFactor e blk L ε ν ξ Q (C.vtxWave κ.1) w) ^ P ≤
      V ^ (P - 1) *
        ∏ a, C.maskNodeConst e blk L ε ν P Q BQ K ((2 * Fintype.card C.Node + 1) * M₀) lab a := by
  have hL0 : 0 < L := by linarith
  set N := 2 * Fintype.card C.Node * d with hN
  set c := ∏ a, C.maskNodeConst e blk L ε ν P Q BQ K ((2 * Fintype.card C.Node + 1) * M₀) lab a
  have hP1 : P = (P - 1) + 1 := by omega
  have hjensen := pow_sum_le_card_mul_sum_pow (s := S)
    (f := fun κ ↦ ∏ w, C.maskFactor e blk L ε ν ξ Q (C.vtxWave κ.1) w)
    (fun κ _ ↦ prod_nonneg fun w _ ↦ maskFactor_nonneg _ _) (P - 1)
  rw [← hP1] at hjensen
  simp only [← prod_pow] at hjensen
  have hmain := maskPiece_sum_pow_le (ξ := ξ) he hd hL hε hP hBQ hK hQint hM₀ k lab hν p₀ k₀ S hS
  have hLN : 0 < L ^ N := pow_pos hL0 N
  have hm0 : 0 ≤ (L ^ N)⁻¹ * (S.card : ℝ) := mul_nonneg (inv_nonneg.mpr hLN.le) (Nat.cast_nonneg _)
  have hV0 : 0 ≤ V := hm0.trans hV
  have hsum0 : 0 ≤ (L ^ N)⁻¹ *
      ∑ κ ∈ S, ∏ w, C.maskFactor e blk L ε ν ξ Q (C.vtxWave κ.1) w ^ P :=
    mul_nonneg (inv_nonneg.mpr hLN.le) (sum_nonneg fun κ _ ↦ prod_nonneg fun w _ ↦
      pow_nonneg (maskFactor_nonneg _ _) _)
  calc ((L ^ N)⁻¹ * ∑ κ ∈ S, ∏ w, C.maskFactor e blk L ε ν ξ Q (C.vtxWave κ.1) w) ^ P
      = ((L ^ N)⁻¹) ^ P *
          (∑ κ ∈ S, ∏ w, C.maskFactor e blk L ε ν ξ Q (C.vtxWave κ.1) w) ^ P := mul_pow _ _ _
    _ ≤ ((L ^ N)⁻¹) ^ P * ((S.card : ℝ) ^ (P - 1) *
          ∑ κ ∈ S, ∏ w, C.maskFactor e blk L ε ν ξ Q (C.vtxWave κ.1) w ^ P) :=
        mul_le_mul_of_nonneg_left hjensen (by positivity)
    _ = ((L ^ N)⁻¹ * (S.card : ℝ)) ^ (P - 1) * ((L ^ N)⁻¹ *
          ∑ κ ∈ S, ∏ w, C.maskFactor e blk L ε ν ξ Q (C.vtxWave κ.1) w ^ P) := by
        have hx : ((L ^ N)⁻¹) ^ P = ((L ^ N)⁻¹) ^ (P - 1) * (L ^ N)⁻¹ := by
          rw [← pow_succ, ← hP1]
        rw [hx, mul_pow]
        ring
    _ ≤ V ^ (P - 1) * ((L ^ N)⁻¹ * (L ^ N * c)) :=
        mul_le_mul (pow_le_pow_left₀ hm0 hV (P - 1))
          (mul_le_mul_of_nonneg_left hmain (inv_nonneg.mpr hLN.le)) hsum0
          (pow_nonneg hV0 _)
    _ = V ^ (P - 1) * c := by rw [inv_mul_cancel_left₀ hLN.ne']

/-- **Hölder on a decoration class**: with the
normalized fibre mass `(2R+3)^{2nd}` and `M₀ = ⌈RL⌉`,
`(L^{-2nd} ∑_{κ ∈ b} ∏_𝔫 A_𝔫(κ))^P ≤ ((2R+3)^{2nd})^{P-1} ∏_a c_a`. -/
theorem famPiece_holder (he : e ∈ C.compatibleOrders) (hd : 0 < d) (hL : 1 ≤ L)
    (hε : 0 < ε) {P : ℕ} (hP : 5 * d + 1 ≤ P) {BQ : ℝ} (hBQ : ∀ η, ‖Q η‖ ≤ BQ)
    {K : Fin 2 → ℝ≥0} (hK : ∀ η, LipschitzWith (K η) fun p ↦ Q η p)
    (hQint : ∀ η, Integrable fun p ↦ Q η p) {R : ℝ} (hR : 0 ≤ R) (k : Fin d → ℤ)
    (lab : C.Node → Bool) (hν : ∀ w b, blk w = some b → 0 < ν b) (p₀ : C.PosLeaf)
    (k₀ : Fin d → ℤ) :
    ((L ^ (2 * Fintype.card C.Node * d))⁻¹ *
        ∑ κ ∈ C.famPiece e blk L ε R k p₀ k₀ lab,
          ∏ w, C.maskFactor e blk L ε ν ξ Q (C.vtxWave κ.1) w) ^ P ≤
      ((2 * R + 3) ^ (2 * Fintype.card C.Node * d)) ^ (P - 1) *
        ∏ a, C.maskNodeConst e blk L ε ν P Q BQ K
          ((2 * Fintype.card C.Node + 1) * ⌈R * L⌉) lab a := by
  have hL0 : 0 < L := by linarith
  have hM₀ : (0 : ℤ) ≤ ⌈R * L⌉ := Int.ceil_nonneg (mul_nonneg hR hL0.le)
  refine famSet_holder he hd hL hε hP hBQ hK hQint hM₀ k lab hν p₀ k₀ _ famPiece_spec ?_
  refine le_trans ?_ (C.famDecos_mass_le hL hR k p₀ k₀)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact_mod_cast card_filter_le _ _

/-! ### Good nodes and degrees -/

variable (C) in
/-- The positions of the **good non-pinned** nodes of a labelling. -/
def famGoodSet (e : Fin (Fintype.card C.Node) ≃ C.Node) (blk : C.Node → Option (Fin 4))
    (lab : C.Node → Bool) : Finset (Fin (Fintype.card C.Node)) :=
  univ.filter fun a ↦ blk (e a) ≠ none ∧ lab (e a) = false

variable (C) in
/-- The **good degree** `g = ∑_{𝔫 good, non-pinned} j_𝔫` (only the non-pinned nodes count). -/
def famGoodDeg (e : Fin (Fintype.card C.Node) ≃ C.Node) (blk : C.Node → Option (Fin 4))
    (lab : C.Node → Bool) : ℕ :=
  ∑ a ∈ C.famGoodSet e blk lab, C.groupDeg e a

/-- `g ≤ 4 · #(good non-pinned nodes)`. -/
theorem famGoodDeg_le (he : e ∈ C.compatibleOrders) (blk : C.Node → Option (Fin 4))
    (lab : C.Node → Bool) : C.famGoodDeg e blk lab ≤ 4 * (C.famGoodSet e blk lab).card := by
  unfold famGoodDeg
  calc ∑ a ∈ C.famGoodSet e blk lab, C.groupDeg e a ≤ ∑ _a ∈ C.famGoodSet e blk lab, 4 :=
        sum_le_sum fun a _ ↦ mask_groupDeg_le_four he a
    _ = 4 * (C.famGoodSet e blk lab).card := by rw [sum_const, smul_eq_mul, mul_comm]

/-! ### The per-node constants -/

/-- **The product of the masked constants**: the pinned part is at most
`(7(R+1))^{4pd} (2^{4pd})^n` (`prod_pinned_maskNodeConst_le`); a non-pinned node of block `b`
contributes `C_tr/ν_b^P` if neutral and `γ/ν_b^P` if good, where `γ` bounds the good constants
(in the application `γ = ε'^{1/4}`, by `goodConst_le_of_small`). Hence
`∏_a c_a ≤ (7(R+1))^{4pd} (2^{4pd})^n · max(C_tr,1)^n W^P γ^{g'}`, with `W = famWeight` and
`g' = #(good non-pinned nodes)`. -/
theorem famPiece_prod_const_le (he : e ∈ C.compatibleOrders) (hL : 1 ≤ L) {R : ℝ}
    (hR : 0 ≤ R) (hn : 1 ≤ Fintype.card C.Node) {p : ℕ}
    (hpin : (univ.filter fun a : Fin (Fintype.card C.Node) ↦ blk (e a) = none).card ≤ p)
    (hν : ∀ w b, blk w = some b → 0 < ν b) {P : ℕ} {BQ : ℝ} (hBQ : 0 ≤ BQ) (K : Fin 2 → ℝ≥0)
    {Ctr γ : ℝ} (hγ : 0 ≤ γ) (hCtr : ∀ w, blk w ≠ none → C.neutralConst d P Q BQ K w ≤ Ctr)
    (hgood : ∀ w b, blk w = some b → ∀ q ≤ 5 * d,
      goodConst L ε (ν b) P BQ ((2 * Fintype.card C.Node + 1) * ⌈R * L⌉) q ≤ γ)
    (lab : C.Node → Bool) :
    ∏ a, C.maskNodeConst e blk L ε ν P Q BQ K ((2 * Fintype.card C.Node + 1) * ⌈R * L⌉) lab a ≤
      (7 * (R + 1)) ^ (4 * p * d) * ((2 : ℝ) ^ (4 * p * d)) ^ Fintype.card C.Node *
        (max Ctr 1 ^ Fintype.card C.Node * C.famWeight blk ν ^ P *
          γ ^ (C.famGoodSet e blk lab).card) := by
  classical
  have hL0 : 0 < L := by linarith
  set M : ℤ := (2 * Fintype.card C.Node + 1) * ⌈R * L⌉ with hMdef
  have hM : 0 ≤ M := mul_nonneg (by positivity) (Int.ceil_nonneg (mul_nonneg hR hL0.le))
  set C₁ := max Ctr 1 with hC₁def
  have hC₁ : 1 ≤ C₁ := le_max_right _ _
  set c := fun a ↦ C.maskNodeConst e blk L ε ν P Q BQ K M lab a with hcdef
  set D : Fin (Fintype.card C.Node) → ℝ := fun a ↦ (C.famDamp blk ν (e a))⁻¹ with hDdef
  set f : Fin (Fintype.card C.Node) → ℝ := fun a ↦ if lab (e a) = true then C₁ else γ with hfdef
  set NP := univ.filter fun a : Fin (Fintype.card C.Node) ↦ ¬blk (e a) = none with hNP
  have hc0 : ∀ a, 0 ≤ c a := fun a ↦
    maskNodeConst_nonneg hL0 P hBQ K hM lab a fun b hb ↦ hν _ b hb
  -- the pinned part
  have hpinned := prod_pinned_maskNodeConst_le (ε := ε) (ν := ν) (Q := Q) he hL hR hn hpin P BQ
    K lab
  -- the non-pinned part
  have hnp : ∀ a ∈ NP, c a ≤ f a * D a ^ P := by
    intro a ha
    have hb' := (mem_filter.mp ha).2
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hb'
    have hνb := hν _ b hb
    have hD : D a = (ν b)⁻¹ := by simp only [hDdef, famDamp_of_some hb]
    have hca : c a = (if lab (e a) then C.neutralConst d P Q BQ K (e a) else
        goodConst L ε (ν b) P BQ M (C.groupDeg e a * d)) / ν b ^ P := by
      simp only [hcdef, maskNodeConst, hb]
    rw [hca, hD, inv_pow, ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    simp only [hfdef]
    split_ifs with hl
    · exact (hCtr _ hb').trans (le_max_left _ _)
    · refine hgood _ b hb _ ?_
      have := mask_groupDeg_le_four he a
      have : C.groupDeg e a * d ≤ 4 * d := Nat.mul_le_mul_right d this
      omega
  have hNPprod : ∏ a ∈ NP, c a ≤ (∏ a ∈ NP, f a) * (∏ a ∈ NP, D a) ^ P := by
    rw [← prod_pow, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun a _ ↦ hc0 a) hnp
  have hDprod : ∏ a ∈ NP, D a = C.famWeight blk ν := by
    rw [prod_filter_of_ne]
    · simp only [hDdef, famWeight]
      exact Equiv.prod_comp e (fun w ↦ (C.famDamp blk ν w)⁻¹)
    · intro a _ ha hb
      apply ha
      simp only [hDdef, famDamp_of_none hb, inv_one]
  have hfprod : ∏ a ∈ NP, f a ≤ C₁ ^ Fintype.card C.Node * γ ^ (C.famGoodSet e blk lab).card := by
    simp only [hfdef]
    rw [prod_ite, prod_const, prod_const]
    have hset : NP.filter (fun a ↦ ¬lab (e a) = true) = C.famGoodSet e blk lab := by
      ext a
      simp [hNP, famGoodSet]
    rw [hset]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC₁ ?_) (pow_nonneg hγ _)
    exact (card_le_univ _).trans (by simp)
  have hsplit := prod_filter_mul_prod_filter_not (univ : Finset (Fin (Fintype.card C.Node)))
    (fun a ↦ blk (e a) = none) c
  have hW0 : 0 ≤ C.famWeight blk ν := (famWeight_pos hν).le
  rw [← hsplit]
  calc (∏ a ∈ univ.filter (fun a ↦ blk (e a) = none), c a) * ∏ a ∈ NP, c a
      ≤ ((7 * (R + 1)) ^ (4 * p * d) * ((2 : ℝ) ^ (4 * p * d)) ^ Fintype.card C.Node) *
          ((C₁ ^ Fintype.card C.Node * γ ^ (C.famGoodSet e blk lab).card) *
            C.famWeight blk ν ^ P) := by
        refine mul_le_mul hpinned ?_ (prod_nonneg fun a _ ↦ hc0 a) (by positivity)
        refine hNPprod.trans ?_
        rw [hDprod]
        exact mul_le_mul_of_nonneg_right hfprod (pow_nonneg hW0 _)
    _ = _ := by ring

end Couple

namespace FlowerCutRank

/-- The constant `A` of the flower Hölder bound: `(2R+3)^{2d} max(C_tr,1) (7(R+1))^{4pd} 2^{4pd}`
(fibre mass, neutral constants, and the `p` pinned nodes). -/
def famHolderConst (d p : ℕ) (R Ctr : ℝ) : ℝ :=
  (2 * R + 3) ^ (2 * d) * max Ctr 1 * ((7 * (R + 1)) ^ (4 * p * d) * 2 ^ (4 * p * d))

theorem one_le_famHolderConst {d p : ℕ} {R : ℝ} (hR : 0 ≤ R) (Ctr : ℝ) :
    1 ≤ famHolderConst d p R Ctr := by
  unfold famHolderConst
  have h1 : (1 : ℝ) ≤ (2 * R + 3) ^ (2 * d) := one_le_pow₀ (by linarith)
  have h2 : (1 : ℝ) ≤ max Ctr 1 := le_max_right _ _
  have h3 : (1 : ℝ) ≤ (7 * (R + 1)) ^ (4 * p * d) := one_le_pow₀ (by linarith)
  have h4 : (1 : ℝ) ≤ 2 ^ (4 * p * d) := one_le_pow₀ (by norm_num)
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2)
    (one_le_mul_of_one_le_of_one_le h3 h4)

/-- The arithmetic of the Hölder bound: the fibre mass `((2R+3)^{2nd})^{P-1}`, the pinned constants
`(7(R+1))^{4pd} (2^{4pd})^n` and the neutral constants `C₁^n` are at most `A^{nP}`. -/
theorem fam_holder_arith {R C₁ W γ : ℝ} {n P p d g : ℕ} (hR : 0 ≤ R) (hC₁ : 1 ≤ C₁)
    (hn : 1 ≤ n) (hP : 1 ≤ P) (hW : 0 ≤ W) (hγ : 0 ≤ γ) :
    ((2 * R + 3) ^ (2 * n * d)) ^ (P - 1) *
        ((7 * (R + 1)) ^ (4 * p * d) * ((2 : ℝ) ^ (4 * p * d)) ^ n *
          (C₁ ^ n * W ^ P * γ ^ g)) ≤
      ((2 * R + 3) ^ (2 * d) * C₁ * ((7 * (R + 1)) ^ (4 * p * d) * 2 ^ (4 * p * d))) ^ (n * P) *
        W ^ P * γ ^ g := by
  have hR3 : (1 : ℝ) ≤ 2 * R + 3 := by linarith
  have hR7 : (1 : ℝ) ≤ (7 * (R + 1)) ^ (4 * p * d) := one_le_pow₀ (by linarith)
  have h2 : (1 : ℝ) ≤ 2 ^ (4 * p * d) := one_le_pow₀ (by norm_num)
  have hnP : n ≤ n * P := Nat.le_mul_of_pos_right n (by omega)
  have hV : ((2 * R + 3) ^ (2 * n * d)) ^ (P - 1) ≤ ((2 * R + 3) ^ (2 * d)) ^ (n * P) := by
    rw [← pow_mul, ← pow_mul]
    exact pow_le_pow_right₀ hR3 (by
      calc 2 * n * d * (P - 1) ≤ 2 * n * d * P := Nat.mul_le_mul_left _ (Nat.sub_le P 1)
        _ = 2 * d * (n * P) := by ring)
  have hpinc : (7 * (R + 1)) ^ (4 * p * d) * ((2 : ℝ) ^ (4 * p * d)) ^ n ≤
      ((7 * (R + 1)) ^ (4 * p * d) * 2 ^ (4 * p * d)) ^ (n * P) := by
    calc (7 * (R + 1)) ^ (4 * p * d) * ((2 : ℝ) ^ (4 * p * d)) ^ n
        ≤ ((7 * (R + 1)) ^ (4 * p * d)) ^ n * ((2 : ℝ) ^ (4 * p * d)) ^ n := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (7 * (R + 1)) ^ (4 * p * d) = ((7 * (R + 1)) ^ (4 * p * d)) ^ 1 :=
                (pow_one _).symm
            _ ≤ ((7 * (R + 1)) ^ (4 * p * d)) ^ n := pow_le_pow_right₀ hR7 hn
      _ = ((7 * (R + 1)) ^ (4 * p * d) * 2 ^ (4 * p * d)) ^ n := (mul_pow _ _ _).symm
      _ ≤ ((7 * (R + 1)) ^ (4 * p * d) * 2 ^ (4 * p * d)) ^ (n * P) :=
          pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hR7 h2) hnP
  have hC₁n : C₁ ^ n ≤ C₁ ^ (n * P) := pow_le_pow_right₀ hC₁ hnP
  have hC₀ : (0 : ℝ) ≤ C₁ := by linarith
  calc ((2 * R + 3) ^ (2 * n * d)) ^ (P - 1) *
        ((7 * (R + 1)) ^ (4 * p * d) * ((2 : ℝ) ^ (4 * p * d)) ^ n * (C₁ ^ n * W ^ P * γ ^ g))
      = (((2 * R + 3) ^ (2 * n * d)) ^ (P - 1) * C₁ ^ n *
          ((7 * (R + 1)) ^ (4 * p * d) * ((2 : ℝ) ^ (4 * p * d)) ^ n)) * (W ^ P * γ ^ g) := by
        ring
    _ ≤ (((2 * R + 3) ^ (2 * d)) ^ (n * P) * C₁ ^ (n * P) *
          ((7 * (R + 1)) ^ (4 * p * d) * 2 ^ (4 * p * d)) ^ (n * P)) * (W ^ P * γ ^ g) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        gcongr
    _ = _ := by rw [mul_pow, mul_pow]; ring

end FlowerCutRank

namespace Couple

variable {C : Couple} {d : ℕ} {e : Fin (Fintype.card C.Node) ≃ C.Node}
variable {blk : C.Node → Option (Fin 4)} {L ε : ℝ} {ν ξ : Fin 4 → ℝ} {Q : Fin 2 → Multiplier d}

/-- **The flower good-family bound**:
`F_b^P ≤ A^{nP} W^P γ^{g'}`, where `F_b = L^{-2nd} ∑_{κ ∈ b} ∏_𝔫 A_𝔫(κ)` is the normalized sum over
the decoration class `b` (flower momentum fixed, Gaussian leaves in `B_R`, classification `λ` at the
non-pinned nodes), `A = famHolderConst d p R C_tr`, `W = ∏_b ν_b^{-s_b}` (`famWeight`), `γ` bounds
the good constants (`γ = ε^{1/4}`), and `g'` is the number of good non-pinned nodes. The pinned
constants and the fibre mass are absorbed into `A^{nP}` (`n ≥ 1`). -/
theorem famPiece_holder_bound (he : e ∈ C.compatibleOrders) (hd : 0 < d) (hL : 1 ≤ L)
    (hε : 0 < ε) {P : ℕ} (hP : 5 * d + 1 ≤ P) {BQ : ℝ} (hBQ : ∀ η, ‖Q η‖ ≤ BQ)
    {K : Fin 2 → ℝ≥0} (hK : ∀ η, LipschitzWith (K η) fun p ↦ Q η p)
    (hQint : ∀ η, Integrable fun p ↦ Q η p) {R : ℝ} (hR : 0 ≤ R)
    (hn : 1 ≤ Fintype.card C.Node) {p : ℕ}
    (hpin : (univ.filter fun a : Fin (Fintype.card C.Node) ↦ blk (e a) = none).card ≤ p)
    (hν : ∀ w b, blk w = some b → 0 < ν b) {Ctr γ : ℝ} (hγ : 0 ≤ γ)
    (hCtr : ∀ w, blk w ≠ none → C.neutralConst d P Q BQ K w ≤ Ctr)
    (hgood : ∀ w b, blk w = some b → ∀ q ≤ 5 * d,
      goodConst L ε (ν b) P BQ ((2 * Fintype.card C.Node + 1) * ⌈R * L⌉) q ≤ γ)
    (k : Fin d → ℤ) (p₀ : C.PosLeaf) (k₀ : Fin d → ℤ) (lab : C.Node → Bool) :
    ((L ^ (2 * Fintype.card C.Node * d))⁻¹ *
        ∑ κ ∈ C.famPiece e blk L ε R k p₀ k₀ lab,
          ∏ w, C.maskFactor e blk L ε ν ξ Q (C.vtxWave κ.1) w) ^ P ≤
      FlowerCutRank.famHolderConst d p R Ctr ^ (Fintype.card C.Node * P) *
        C.famWeight blk ν ^ P * γ ^ (C.famGoodSet e blk lab).card := by
  have hBQ0 : 0 ≤ BQ := (norm_nonneg _).trans (hBQ 0)
  have hH := famPiece_holder (ξ := ξ) he hd hL hε hP hBQ hK hQint hR k lab hν p₀ k₀
  have hc := famPiece_prod_const_le (ε := ε) (Q := Q) he hL hR hn hpin hν hBQ0 K hγ hCtr hgood lab
  have hR3 : (1 : ℝ) ≤ 2 * R + 3 := by linarith
  refine hH.trans ((mul_le_mul_of_nonneg_left hc (pow_nonneg (pow_nonneg (by linarith) _) _)).trans
    ?_)
  exact FlowerCutRank.fam_holder_arith hR (le_max_right Ctr 1) hn (by omega)
    (famWeight_pos hν).le hγ

/-- **The flower weighted class bound** (the per-class bound behind eq. (3.68), with
`θ = 1/(40P)`): given the rank (mismatch) bound `F_b ≤ B^n W ε'^{r/2}` (the rank volume,
eq. (3.67), with the pointwise resolvent bounds, to be supplied with `r = (r_b - 1)₊`), the good
constants at most `ε'^{1/4}`, and the neutral constants at most `C_tr`,
`F_b ≤ max(A, B)^n W ε'^{(g+r)/(40P)}`, where `g = famGoodDeg` and `W = ∏_b ν_b^{-s_b}`. Here
`ε' ∈ (0, 1]` is the gain base (in the application `ε' = ε^{min(1,2β)}`). -/
theorem famPiece_weighted_bound (he : e ∈ C.compatibleOrders) (hd : 0 < d) (hL : 1 ≤ L)
    (hε : 0 < ε) {ε' : ℝ} (hε' : 0 < ε') (hε'1 : ε' ≤ 1) {P : ℕ} (hP : 5 * d + 1 ≤ P) {BQ : ℝ}
    (hBQ : ∀ η, ‖Q η‖ ≤ BQ)
    {K : Fin 2 → ℝ≥0} (hK : ∀ η, LipschitzWith (K η) fun p ↦ Q η p)
    (hQint : ∀ η, Integrable fun p ↦ Q η p) {R : ℝ} (hR : 0 ≤ R)
    (hn : 1 ≤ Fintype.card C.Node) {p : ℕ}
    (hpin : (univ.filter fun a : Fin (Fintype.card C.Node) ↦ blk (e a) = none).card ≤ p)
    (hν : ∀ w b, blk w = some b → 0 < ν b) {Ctr : ℝ}
    (hCtr : ∀ w, blk w ≠ none → C.neutralConst d P Q BQ K w ≤ Ctr)
    (hgood : ∀ w b, blk w = some b → ∀ q ≤ 5 * d,
      goodConst L ε (ν b) P BQ ((2 * Fintype.card C.Node + 1) * ⌈R * L⌉) q ≤ ε' ^ (1 / 4 : ℝ))
    (k : Fin d → ℤ) (p₀ : C.PosLeaf) (k₀ : Fin d → ℤ) (lab : C.Node → Bool) {B : ℝ} (hB : 0 ≤ B)
    {r : ℕ}
    (hrank : (L ^ (2 * Fintype.card C.Node * d))⁻¹ *
        ∑ κ ∈ C.famPiece e blk L ε R k p₀ k₀ lab,
          ∏ w, C.maskFactor e blk L ε ν ξ Q (C.vtxWave κ.1) w ≤
      B ^ Fintype.card C.Node * C.famWeight blk ν * ε' ^ ((r : ℝ) / 2)) :
    (L ^ (2 * Fintype.card C.Node * d))⁻¹ *
        ∑ κ ∈ C.famPiece e blk L ε R k p₀ k₀ lab,
          ∏ w, C.maskFactor e blk L ε ν ξ Q (C.vtxWave κ.1) w ≤
      max (FlowerCutRank.famHolderConst d p R Ctr) B ^ Fintype.card C.Node *
        C.famWeight blk ν * ε' ^ (((C.famGoodDeg e blk lab + r : ℕ) : ℝ) / (40 * P)) := by
  have hL0 : 0 < L := by linarith
  have hF0 : 0 ≤ (L ^ (2 * Fintype.card C.Node * d))⁻¹ *
      ∑ κ ∈ C.famPiece e blk L ε R k p₀ k₀ lab,
        ∏ w, C.maskFactor e blk L ε ν ξ Q (C.vtxWave κ.1) w :=
    mul_nonneg (by positivity) (sum_nonneg fun κ _ ↦ prod_nonneg fun w _ ↦
      maskFactor_nonneg _ _)
  have h1 := famPiece_holder_bound (ξ := ξ) he hd hL hε hP hBQ hK hQint hR hn hpin hν
    (by positivity) hCtr hgood k p₀ k₀ lab
  have hg : C.famGoodDeg e blk lab ≤ 5 * (C.famGoodSet e blk lab).card :=
    (famGoodDeg_le he blk lab).trans (Nat.mul_le_mul_right _ (by norm_num))
  exact FlowerCutRank.fam_combine_bounds hF0 (by omega)
    (FlowerCutRank.one_le_famHolderConst hR Ctr) hB (famWeight_pos hν).le hε' hε'1 hg h1 hrank

/-! ### The partition of the flower fibre into decoration classes -/

variable (C) in
/-- The classification of a decoration at the non-pinned nodes (`true` = neutral); `false` at the
pinned nodes. -/
def famLabOf (e : Fin (Fintype.card C.Node) ≃ C.Node) (blk : C.Node → Option (Fin 4)) (L ε : ℝ)
    {k : Fin d → ℤ} (κ : C.Decorations d k) : C.Node → Bool :=
  fun w ↦ if blk w = none then false else decide (C.IsNeutral e L ε (C.vtxWave κ.1) w)

variable (C) in
/-- The admissible labellings: `false` at the pinned nodes. -/
def famLabels (blk : C.Node → Option (Fin 4)) : Finset (C.Node → Bool) :=
  univ.filter fun lab ↦ ∀ w, blk w = none → lab w = false

theorem famPiece_eq_filter {R : ℝ} {k : Fin d → ℤ} {p₀ : C.PosLeaf} {k₀ : Fin d → ℤ}
    {lab : C.Node → Bool} (hlab : lab ∈ C.famLabels blk) :
    C.famPiece e blk L ε R k p₀ k₀ lab =
      (C.famDecos L R k p₀ k₀).filter fun κ ↦ C.famLabOf e blk L ε κ = lab := by
  have hlab' := (mem_filter.mp hlab).2
  refine filter_congr fun κ _ ↦ ?_
  constructor
  · intro h
    funext w
    simp only [famLabOf]
    by_cases hb : blk w = none
    · rw [ite_eq_left hb, hlab' w hb]
    · rw [ite_eq_right hb]
      by_cases hw : C.IsNeutral e L ε (C.vtxWave κ.1) w
      · rw [decide_eq_true hw, ((h w hb).mp hw)]
      · rw [decide_eq_false hw]
        cases hl : lab w
        · rfl
        · exact absurd ((h w hb).mpr hl) hw
  · rintro rfl w hb
    simp [famLabOf, hb]

/-- A class with a non-pinned node labelled neutral that is not degenerate is empty (analogue of
`piece_eq_empty`); so only labellings with `λ 𝔫 = true → 𝔫` degenerate contribute. -/
theorem famPiece_eq_empty {R : ℝ} {k : Fin d → ℤ} {p₀ : C.PosLeaf} {k₀ : Fin d → ℤ}
    {lab : C.Node → Bool} {w : C.Node} (hb : blk w ≠ none) (hw : lab w = true)
    (hdeg : ¬C.IsDeg e w) : C.famPiece e blk L ε R k p₀ k₀ lab = ∅ := by
  refine filter_eq_empty_iff.mpr fun κ _ h ↦ ?_
  exact hdeg ((h w hb).mpr hw).1

/-! ### The flower leaf -/

/-- **The positive flower leaf**: if `σ(l₀) = l₁` (in the flower setting `l₀ = 𝔣₀`, `l₁ = 𝔣₁`), one
of `l₀, l₁` is a positive leaf `p₀`, with `κ(p₀) = s K_C(l₀)(κ)` for a sign `s = ±1`, and every
other positive leaf differs from `l₀` and `l₁` (it is a Gaussian leaf). Hence on
`𝒟_{k,k_𝔣}(C)` the leaf `p₀` carries the fixed momentum `k₀ = s k_𝔣`. -/
theorem exists_posLeaf_of_σ_eq {l₀ l₁ : CoupleLeaf C.T C.T'} (h : C.σ l₀ = l₁) :
    ∃ (p₀ : C.PosLeaf) (s : ℤ), (s = 1 ∨ s = -1) ∧ (p₀.1 = l₀ ∨ p₀.1 = l₁) ∧
      (∀ κ : C.Decoration d, κ p₀ = s • C.leafWave κ l₀) ∧
      ∀ p : C.PosLeaf, p ≠ p₀ → p.1 ≠ l₀ ∧ p.1 ≠ l₁ := by
  rcases C.sign_eq_one_or_neg_one l₀ with h0 | h0
  · refine ⟨⟨l₀, h0⟩, 1, Or.inl rfl, Or.inl rfl, fun κ ↦ ?_, fun p hp ↦ ⟨?_, ?_⟩⟩
    · rw [one_smul, C.leafWave_pos κ ⟨l₀, h0⟩]
    · exact fun he ↦ hp (Subtype.ext he)
    · intro he
      have h1 : coupleLeafSign l₁ = -1 := h ▸ C.sign_σ_of_pos h0
      have h2 := p.2
      rw [he, h1] at h2
      exact absurd h2 (by decide)
  · have h1 : coupleLeafSign l₁ = 1 := h ▸ C.sign_σ_of_neg h0
    refine ⟨⟨l₁, h1⟩, -1, Or.inr rfl, Or.inr rfl, fun κ ↦ ?_, fun p hp ↦ ⟨?_, ?_⟩⟩
    · have hs := C.leafWave_add_leafWave_σ κ l₀
      rw [h, C.leafWave_pos κ ⟨l₁, h1⟩] at hs
      rw [neg_one_smul, eq_neg_iff_add_eq_zero, add_comm]
      exact hs
    · intro he
      have h2 := p.2
      rw [he, h0] at h2
      exact absurd h2 (by decide)
    · exact fun he ↦ hp (Subtype.ext he)

end Couple

end WaveTurbulence
