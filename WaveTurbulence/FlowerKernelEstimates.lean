/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.FlowerKernelSum
public import WaveTurbulence.FlowerDerivZero
public import WaveTurbulence.FlowerEnvelopeCouple
public import WaveTurbulence.SummedCoupleAsymptotics
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The summed flower-couple kernel estimates

The couple sums of the library's proof of Proposition 3.24 (flower-kernel estimate): the bound
`∑_C |𝒢_C| ≤ Λ ε² L^{2d} 𝔮(k_𝔣)² (Λδ)^{n-2}` over the flower couples with `n` nodes (in the
paper, the bound of `E|𝒴|²` by `Λ ε² L^{2d} 𝔮(k_𝔣)² (Λδ)^{n/2-2}`, for couples with `n/2`
nodes), and its analogue for the time derivatives of the flower kernels.

* `flowerKernel_pinned_bound` (the core lemma): per-couple coefficients `c_C, c'_C` with
  `|𝒢_C| ≤ c_C B`, `|𝒢'_C| ≤ c'_C B` for every bound `B` on the two pinned coefficients, and
  `∑ c_C ≤ Λ ε² L^{2d} (Λδ)^{n-2}`, `∑ c'_C ≤ Λ ε² L^{2d} (Λδ)^{n-4}` (`n ≥ 4`); for `n < 4` the
  derivative sum vanishes (`derivKernel_sum_eq_zero_of_lt_four`).
* `flowerKernel_envelope_bound` (ratio form): the core lemma with `B = 𝔮(k_𝔣)²`
  (`FlowerCouple.norm_pinnedWeight_mul_le_flowerEnv`).

The core lemma and the ratio form hold for `d ≥ 1` and every `β > 0`: the flower complexity
weights are taken in the gain base `ε' = ε^κ`, `κ = min(1, 2β)` (`gainBase_spec`: `ε ≤ ε' ≤ 1`,
`1/L ≤ √ε'`), whose weights `ε'^{θ'h} = ε^{κθ'h}` are those of the counting statement
`Couple.exists_eps_sum_couplingMaps_flowerWeight` with the exponent `κθ'`.

## Constants

`B_Q = ‖Q 0‖ + ‖Q 1‖`, `P = 5d + 2`, `θ = 1/(40P)` (in the gain base `ε'`), `C_tr` as in the
node bounds of Lemma 3.12,
`Λ₂ = max(flowerClassConst(q = 2), flowerClassConst(q = 4), (2R+3)^{2d} max(B_Q,1))`,
`c₁ = 160 · 8 · 800000 · e · max(B_M,1)² max(Λ₂,1)`, `A₀ = 4 X₄ · 9 · 18! · max(B_Q,1)²`
(`X₄ = xiGainConst 4`), `Λ = max(A₀ c₁⁴, c₁)`, `δ₀ = 1`; `L₀` makes `ε = L^{-1/β}` satisfy the
good-node condition of `goodConst_le_of_small` (with `ε'^{1/4} = ε^{κ/4}`) and the count
conditions of `Couple.exists_eps_sum_couplingMaps_flowerWeight` (with `κθ/4`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Complex Finset
open scoped Real NNReal

namespace WaveTurbulence

open Torus

/-- `goodConst` is monotone in the damping `ν ≥ 0`. -/
theorem kerAux_goodConst_mono {L ε ν ν' : ℝ} {P : ℕ} {BQ : ℝ} {M : ℤ} {q : ℕ} (hL : 0 < L)
    (hε : 0 ≤ ε) (hνν' : ν ≤ ν') (hBQ : 0 ≤ BQ) (hM : 0 ≤ M) :
    Couple.goodConst L ε ν P BQ M q ≤ Couple.goodConst L ε ν' P BQ M q := by
  unfold Couple.goodConst
  have hM' : (0 : ℝ) ≤ (((4 * M + 1 : ℤ)) : ℝ) / L := by
    have : (0 : ℝ) ≤ ((4 * M + 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ 4 * M + 1)
    positivity
  have hA : 0 ≤ BQ ^ P * 2 ^ (P + 1) * ((((4 * M + 1 : ℤ)) : ℝ) / L) ^ (q - 1) := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hA
  have h1 : Real.sqrt (ν * ε) ≤ Real.sqrt (ν' * ε) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hνν' hε)
  have h2 : ν * Real.sqrt ε ≤ ν' * Real.sqrt ε :=
    mul_le_mul_of_nonneg_right hνν' (Real.sqrt_nonneg ε)
  linarith

/-- **The final arithmetic**: with `c₁ = 160 · 8 · 800000 · e · max(B_M,1)² max(Λ₂,1)`,
`4 · 160^n · ε² L^{-2d(n-1)} e^{n-e} B_M^{2n} Z X L^{2nd} Λ₂^n · 9 F 800000^n · δ^{n-e} 8^n
  ≤ (4 X 9 F Z) ε² L^{2d} c₁^e (c₁ δ)^{n-e}`. -/
theorem kerAux_final_arith {ε L δ BM Λ₂ X F Z : ℝ} {n d e : ℕ} (hL : 0 < L) (hδ : 0 ≤ δ)
    (he : e ≤ n) (hn : 1 ≤ n) (hBM : 0 ≤ BM) (hΛ₂ : 0 ≤ Λ₂) (hX : 0 ≤ X) (hF : 0 ≤ F)
    (hZ : 0 ≤ Z) :
    4 * 160 ^ n * (ε ^ 2 * (L ^ (2 * d * (n - 1)))⁻¹ * Real.exp ((n : ℝ) - e) * BM ^ (2 * n) *
      (Z * (X * (L ^ (2 * n * d) * Λ₂ ^ n) * (9 * F * (800000 : ℝ) ^ n) *
        (δ ^ (n - e) * 8 ^ n)))) ≤
    (4 * X * 9 * F * Z) * ε ^ 2 * L ^ (2 * d) *
      ((160 * 8 * 800000 * Real.exp 1 * max BM 1 ^ 2 * max Λ₂ 1) ^ e *
        ((160 * 8 * 800000 * Real.exp 1 * max BM 1 ^ 2 * max Λ₂ 1) * δ) ^ (n - e)) := by
  set c₁ : ℝ := 160 * 8 * 800000 * Real.exp 1 * max BM 1 ^ 2 * max Λ₂ 1 with hc₁
  have hLpow : (L ^ (2 * d * (n - 1)))⁻¹ * L ^ (2 * n * d) = L ^ (2 * d) := by
    have : 2 * n * d = 2 * d * (n - 1) + 2 * d := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      ring
    rw [this, pow_add, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hL.ne'), one_mul]
  have hexp : Real.exp ((n : ℝ) - e) ≤ Real.exp 1 ^ n := by
    rw [← Real.exp_nat_mul, mul_one]
    exact Real.exp_le_exp.mpr (by linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)])
  have hBMp : BM ^ (2 * n) ≤ (max BM 1 ^ 2) ^ n := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ hBM (le_max_left _ _) 2) n
  have hΛp : Λ₂ ^ n ≤ max Λ₂ 1 ^ n := pow_le_pow_left₀ hΛ₂ (le_max_left _ _) n
  have hprod : 160 ^ n * Real.exp ((n : ℝ) - e) * BM ^ (2 * n) * Λ₂ ^ n * (800000 : ℝ) ^ n *
      8 ^ n ≤ c₁ ^ n := by
    rw [hc₁, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]
    have h1 : (0 : ℝ) ≤ 160 ^ n := by positivity
    calc (160 : ℝ) ^ n * Real.exp ((n : ℝ) - e) * BM ^ (2 * n) * Λ₂ ^ n * 800000 ^ n * 8 ^ n
        ≤ 160 ^ n * Real.exp 1 ^ n * (max BM 1 ^ 2) ^ n * max Λ₂ 1 ^ n * 800000 ^ n * 8 ^ n := by
          gcongr
      _ = 160 ^ n * 8 ^ n * 800000 ^ n * Real.exp 1 ^ n * (max BM 1 ^ 2) ^ n *
          max Λ₂ 1 ^ n := by ring
  have hc : c₁ ^ e * (c₁ * δ) ^ (n - e) = c₁ ^ n * δ ^ (n - e) := by
    rw [mul_pow c₁ δ, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' he]
  rw [hc]
  have hA0 : 0 ≤ 4 * X * 9 * F * Z * ε ^ 2 * L ^ (2 * d) := by positivity
  calc 4 * 160 ^ n * (ε ^ 2 * (L ^ (2 * d * (n - 1)))⁻¹ * Real.exp ((n : ℝ) - e) *
        BM ^ (2 * n) * (Z * (X * (L ^ (2 * n * d) * Λ₂ ^ n) * (9 * F * (800000 : ℝ) ^ n) *
          (δ ^ (n - e) * 8 ^ n))))
      = (4 * X * 9 * F * Z * ε ^ 2 * ((L ^ (2 * d * (n - 1)))⁻¹ * L ^ (2 * n * d))) *
          (160 ^ n * Real.exp ((n : ℝ) - e) * BM ^ (2 * n) * Λ₂ ^ n * (800000 : ℝ) ^ n * 8 ^ n) *
          δ ^ (n - e) := by ring
    _ = (4 * X * 9 * F * Z * ε ^ 2 * L ^ (2 * d)) *
          (160 ^ n * Real.exp ((n : ℝ) - e) * BM ^ (2 * n) * Λ₂ ^ n * (800000 : ℝ) ^ n * 8 ^ n) *
          δ ^ (n - e) := by rw [hLpow]
    _ ≤ (4 * X * 9 * F * Z * ε ^ 2 * L ^ (2 * d)) * c₁ ^ n * δ ^ (n - e) := by
        gcongr
    _ = 4 * X * 9 * F * Z * ε ^ 2 * L ^ (2 * d) * (c₁ ^ n * δ ^ (n - e)) := by ring

/-! ### The core lemma -/

/-- **The core lemma (pinned-weight form)**: for each class there are weights `c_C, c'_C ≥ 0`,
summing to
`Λ ε² L^{2d} (Λδ)^{n-2}` (resp. `(Λδ)^{n-4}` for `n ≥ 4`), such that for every `0 ≤ t_𝔣 ≤ t ≤ δ`,
`k, k_𝔣` and every bound `B ≥ 0` on `|Q_{P(𝔣₀)} Q_{P(𝔣₁)}|` over `𝒟_{k,k_𝔣}(C)`,
`|𝒢_C| ≤ c_C B` and `|𝒢'_C| ≤ c'_C B`. -/
theorem flowerKernel_pinned_bound {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    (Q : Fin 2 → Multiplier d) (hQint : ∀ η, Integrable fun p ↦ Q η p)
    (hQlip : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {R BM : ℝ} (hR : 0 < R)
    (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) :
    ∃ Λ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ L₀ > (0 : ℝ), ∀ L, L₀ ≤ L →
      ∀ (N : ℕ) {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (b₁ b₂ : ℕ)
        (η η' η𝔣 η𝔣' : Fin 2) (ι ι𝔣 : ℤˣ),
        2 ≤ b₁ + b₂ → ((b₁ + b₂ : ℕ) : ℝ) ≤ |Real.log (L ^ (-1 / β))| ^ 3 →
        ∃ c c' : FlowerCouple N m₁ m₂ η η' ι → ℝ,
          (∀ C, 0 ≤ c C ∧ 0 ≤ c' C) ∧
          (∀ C (hC : C ∈ flowerCoupleFinset N m₁ b₁ m₂ b₂ hm₁ hm₂ η η' ι ι𝔣 η𝔣 η𝔣')
            (t s : ℝ) (k k𝔣 : Fin d → ℤ), 0 ≤ s → s ≤ t → t ≤ δ → ∀ B : ℝ, 0 ≤ B →
            (∀ κ : C.Decorations d k k𝔣,
              ‖C.toCouple.nodeWeight L Q κ.1.1 (Sum.inl (C.T₀.flowerParent hm₁))‖ *
                ‖C.toCouple.nodeWeight L Q κ.1.1 (Sum.inr (C.T₁.flowerParent hm₂))‖ ≤ B) →
            ‖C.kernel (L ^ (-1 / β)) L Q M hm₁ hm₂ (FlowerCouple.σ_flowerLeaf_of_mem hC)
                t s k k𝔣‖ ≤ c C * B ∧
              ‖C.derivKernel (L ^ (-1 / β)) L Q M hm₁ hm₂ (FlowerCouple.σ_flowerLeaf_of_mem hC)
                t s k k𝔣‖ ≤ c' C * B) ∧
          ∑ C ∈ flowerCoupleFinset N m₁ b₁ m₂ b₂ hm₁ hm₂ η η' ι ι𝔣 η𝔣 η𝔣', c C ≤
            Λ * (L ^ (-1 / β)) ^ 2 * L ^ (2 * d) * (Λ * δ) ^ (b₁ + b₂ - 2) ∧
          (4 ≤ b₁ + b₂ → ∑ C ∈ flowerCoupleFinset N m₁ b₁ m₂ b₂ hm₁ hm₂ η η' ι ι𝔣 η𝔣 η𝔣', c' C ≤
            Λ * (L ^ (-1 / β)) ^ 2 * L ^ (2 * d) * (Λ * δ) ^ (b₁ + b₂ - 4)) := by
  have hd0 : 0 < d := hd
  have hκ0 : 0 < min 1 (2 * β) := lt_min one_pos (by linarith)
  choose K hK using hQlip
  -- the constants
  set BQ : ℝ := ‖Q 0‖ + ‖Q 1‖ with hBQdef
  have hBQ : ∀ η, ‖Q η‖ ≤ BQ := Fin.forall_fin_two.mpr
    ⟨le_add_of_nonneg_right (norm_nonneg _), le_add_of_nonneg_left (norm_nonneg _)⟩
  have hBQ0 : 0 ≤ BQ := by positivity
  have hBM0 : 0 ≤ BM := (norm_nonneg _).trans (hMb 0 0 0)
  set p : ℕ := 5 * d + 2 with hp
  have hP : 5 * d + 1 ≤ p := by omega
  have hθ'0 : 0 < min 1 (2 * β) * (1 / (40 * (p : ℝ)) / 4) := mul_pos hκ0 (by positivity)
  have htr0 : ∀ η (ι : ℤˣ),
      0 ≤ traceConst d p BQ (K η) (∫ x, ‖signedMultiplier (Q η) ι x‖) := by
    intro η ι
    have : 0 ≤ ∫ x, ‖signedMultiplier (Q η) ι x‖ := integral_nonneg fun x ↦ norm_nonneg _
    unfold traceConst
    positivity
  set Ctr : ℝ := ∑ η : Fin 2, ∑ ι : ℤˣ,
    traceConst d p BQ (K η) (∫ x, ‖signedMultiplier (Q η) ι x‖) with hCtrdef
  have hCtr : ∀ (C : Couple) w, C.neutralConst d p Q BQ K w ≤ Ctr := by
    intro C w
    unfold Couple.neutralConst
    exact (single_le_sum (f := fun ι : ℤˣ ↦ traceConst d p BQ (K (C.nodeColour w))
        (∫ x, ‖signedMultiplier (Q (C.nodeColour w)) ι x‖)) (fun ι _ ↦ htr0 _ ι)
        (mem_univ (C.nodeSign w))).trans
      (single_le_sum (f := fun η : Fin 2 ↦ ∑ ι : ℤˣ,
        traceConst d p BQ (K η) (∫ x, ‖signedMultiplier (Q η) ι x‖))
        (fun η _ ↦ sum_nonneg fun ι _ ↦ htr0 η ι) (mem_univ (C.nodeColour w)))
  set Λ₂ : ℝ := max (max (FlowerCutRank.flowerClassConst d 2 R Ctr BQ)
    (FlowerCutRank.flowerClassConst d 4 R Ctr BQ)) ((2 * R + 3) ^ (2 * d) * max BQ 1) with hΛ₂def
  have hΛ₂2 : FlowerCutRank.flowerClassConst d 2 R Ctr BQ ≤ Λ₂ :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hΛ₂4 : FlowerCutRank.flowerClassConst d 4 R Ctr BQ ≤ Λ₂ :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hΛ₂' : (2 * R + 3) ^ (2 * d) * max BQ 1 ≤ Λ₂ := le_max_right _ _
  have hΛ₂0 : 0 ≤ Λ₂ := le_trans (by positivity) hΛ₂'
  set c₁ : ℝ := 160 * 8 * 800000 * Real.exp 1 * max BM 1 ^ 2 * max Λ₂ 1 with hc₁
  have hc₁1 : 1 ≤ c₁ := by
    have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have hm1 : 1 ≤ max BM 1 ^ 2 := one_le_pow₀ (le_max_right _ _)
    have hl1 : 1 ≤ max Λ₂ 1 := le_max_right _ _
    have h1 : (1 : ℝ) ≤ 160 * 8 * 800000 := by norm_num
    calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
      _ ≤ (160 * 8 * 800000) * Real.exp 1 * max BM 1 ^ 2 * max Λ₂ 1 := by gcongr
  set A₀ : ℝ := 4 * FlowerXi.xiGainConst 4 * 9 * ((4 * 4 + 2).factorial : ℝ) * max BQ 1 ^ 2
    with hA₀
  have hX0 := FlowerXi.xiGainConst_nonneg 4
  have hA₀0 : 0 ≤ A₀ := by positivity
  set Λ : ℝ := max (A₀ * c₁ ^ 4) c₁ with hΛdef
  have hΛc₁ : c₁ ≤ Λ := le_max_right _ _
  have hΛA : A₀ * c₁ ^ 4 ≤ Λ := le_max_left _ _
  have hΛ0 : 0 < Λ := lt_of_lt_of_le (by linarith) hΛc₁
  refine ⟨Λ, hΛ0, 1, one_pos, fun δ hδ hδ1 ↦ ?_⟩
  -- the smallness conditions
  obtain ⟨ε₀, hε₀, hε₀1, hsmall⟩ := exists_eps_and
    (exists_poly_log_mul_rpow_le (BQ ^ p * 2 ^ (p + 1) * (10 * (R + 1)) ^ (5 * d) * 7 / δ)
      (15 * d + 3) (c := min 1 (2 * β) / 4) (by positivity))
    (exists_eps_and (Couple.exists_eps_sum_couplingMaps_flowerWeight 2 hθ'0)
      (Couple.exists_eps_sum_couplingMaps_flowerWeight 4 hθ'0))
  have hβ0 : 0 < β := hβ
  refine ⟨max 1 (ε₀ ^ (-β)), by positivity, fun L hL ↦ ?_⟩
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
  have hε1 : L ^ (-1 / β) ≤ 1 := hεε₀.trans hε₀1
  obtain ⟨hε'0, hεε', hε'1, hLε'⟩ := gainBase_spec hL1 hβ
  obtain ⟨hA1, hcnt2, hcnt4⟩ := hsmall _ hε hεε₀
  intro N m₁ m₂ hm₁ hm₂ b₁ b₂ η η' η𝔣 η𝔣' ι ι𝔣 hn2 hnl
  set ε : ℝ := L ^ (-1 / β) with hεdef
  set ε' : ℝ := ε ^ min 1 (2 * β) with hε'def
  have hA1' : BQ ^ p * 2 ^ (p + 1) * (10 * (R + 1)) ^ (5 * d) * 7 / δ *
      (|Real.log ε| + 1) ^ (15 * d + 3) * ε' ^ (1 / 4 : ℝ) ≤ 1 := by
    rw [hε'def, ← Real.rpow_mul hε.le, show min 1 (2 * β) * (1 / 4 : ℝ) = min 1 (2 * β) / 4 by
      ring]
    exact hA1
  -- the weights in the gain base `ε' = ε^κ` are the weights `ε^{κθ'h}` of the counting statement
  have hw : (fun h : ℕ ↦ ε' ^ (1 / (40 * (p : ℝ)) / 4 * (h : ℝ))) =
      fun h : ℕ ↦ ε ^ (min 1 (2 * β) * (1 / (40 * (p : ℝ)) / 4) * (h : ℝ)) := by
    funext h
    rw [hε'def, ← Real.rpow_mul hε.le, mul_assoc]
  have hcount2 : FlowerCouple.CountHyp 2 (1 / (40 * (p : ℝ)) / 4) ε ε' := by
    intro C e he blk hq hn S
    rw [hw]
    exact (hcnt2 C e he blk hq hn S).2
  have hcount4 : FlowerCouple.CountHyp 4 (1 / (40 * (p : ℝ)) / 4) ε ε' := by
    intro C e he blk hq hn S
    rw [hw]
    exact (hcnt4 C e he blk hq hn S).2
  have hℓ1 : 1 ≤ |Real.log ε| + 1 := by linarith [abs_nonneg (Real.log ε)]
  have hgood : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ |Real.log ε| ^ 3 → ∀ ν', 0 ≤ ν' →
      ν' ≤ (n : ℝ) / δ → ∀ q' ≤ 5 * d,
        Couple.goodConst L ε ν' p BQ ((2 * (n : ℤ) + 1) * ⌈R * L⌉) q' ≤ ε' ^ (1 / 4 : ℝ) := by
    intro n hn hnl' ν' _ hνn q' hq'
    have hM0 : (0 : ℤ) ≤ (2 * (n : ℤ) + 1) * ⌈R * L⌉ :=
      mul_nonneg (by positivity) (Int.ceil_nonneg (by positivity))
    exact (kerAux_goodConst_mono hL0 hε.le hνn hBQ0 hM0).trans
      (goodConst_le_of_small hL1 hε hεε' hLε' hδ hδ1 hn hR.le hBQ0 hq' hℓ1
        (add_one_le_of_le_log_cube hnl') hA1')
  refine ⟨fun C ↦ C.kernelCoef d p ε ε' L δ Λ₂ BM hm₁ hm₂,
    fun C ↦ C.derivCoef d p ε ε' L δ Λ₂ BM BQ hm₁ hm₂,
    fun C ↦ ⟨FlowerCouple.kernelCoef_nonneg hm₁ hm₂ hε'0.le hL0.le hδ hΛ₂0 hBM0,
      FlowerCouple.derivCoef_nonneg hm₁ hm₂ hε'0.le hL0.le hδ hΛ₂0 hBM0⟩, ?_, ?_, ?_⟩
  · -- the pointwise bounds
    intro C hC t s k k𝔣 hs hst ht B hB0 hB
    have hcard : Fintype.card C.toCouple.Node = b₁ + b₂ := FlowerCouple.card_node_eq_of_mem hC
    have hn1 : 1 ≤ Fintype.card C.toCouple.Node := by omega
    have hnl' : (Fintype.card C.toCouple.Node : ℝ) ≤ |Real.log ε| ^ 3 := by
      rw [hcard]
      exact hnl
    exact ⟨C.norm_kernel_le_kernelCoef hm₁ hm₂ (FlowerCouple.σ_flowerLeaf_of_mem hC) hd0 hL1 hε
        hεε' hε'1 hLε' hδ hP hBQ hK hQint hR.le hMb hM hn1 (fun w ↦ hCtr _ w)
        (hgood _ hn1 hnl') hΛ₂2 hΛ₂' hs hst ht k k𝔣 hB0 hB,
      C.norm_derivKernel_le_derivCoef hm₁ hm₂ (FlowerCouple.σ_flowerLeaf_of_mem hC) hd0 hL1 hε
        hεε' hε'1 hLε' hδ hP hBQ hK hQint hR.le hMb hM hn1 (fun w ↦ hCtr _ w)
        (hgood _ hn1 hnl') hΛ₂4 hΛ₂' hs hst ht k k𝔣 hB0 hB⟩
  · -- the kernel sum
    refine (FlowerCouple.sum_flowerCoupleFinset_kernelCoef_le hm₁ hm₂ hε'0.le hL0.le hδ hδ1 hΛ₂0
      hBM0 hcount2 hnl).trans ?_
    have key := kerAux_final_arith (ε := ε) (L := L) (δ := δ) (BM := BM) (Λ₂ := Λ₂)
      (X := FlowerXi.xiGainConst 4) (F := ((4 * 2 + 2).factorial : ℝ)) (Z := 1)
      (n := b₁ + b₂) (d := d) (e := 2) hL0 hδ.le hn2 (by omega) hBM0 hΛ₂0 hX0 (by positivity)
      zero_le_one
    rw [← hc₁] at key
    refine le_trans (le_of_eq ?_) (key.trans ?_)
    · push_cast
      ring
    · have h1 : 4 * FlowerXi.xiGainConst 4 * 9 * ((4 * 2 + 2).factorial : ℝ) * 1 * c₁ ^ 2 ≤ Λ := by
        refine le_trans ?_ hΛA
        have hf : ((4 * 2 + 2).factorial : ℝ) ≤ ((4 * 4 + 2).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le (by norm_num)
        have hq : (1 : ℝ) ≤ max BQ 1 ^ 2 := one_le_pow₀ (le_max_right _ _)
        have hc : c₁ ^ 2 ≤ c₁ ^ 4 := pow_le_pow_right₀ hc₁1 (by norm_num)
        rw [hA₀]
        gcongr
      calc 4 * FlowerXi.xiGainConst 4 * 9 * ((4 * 2 + 2).factorial : ℝ) * 1 * ε ^ 2 *
            L ^ (2 * d) * (c₁ ^ 2 * (c₁ * δ) ^ (b₁ + b₂ - 2))
          = (4 * FlowerXi.xiGainConst 4 * 9 * ((4 * 2 + 2).factorial : ℝ) * 1 * c₁ ^ 2) *
              ε ^ 2 * L ^ (2 * d) * (c₁ * δ) ^ (b₁ + b₂ - 2) := by ring
        _ ≤ Λ * ε ^ 2 * L ^ (2 * d) * (Λ * δ) ^ (b₁ + b₂ - 2) := by gcongr
  · -- the derivative sum
    intro hn4
    refine (FlowerCouple.sum_flowerCoupleFinset_derivCoef_le hm₁ hm₂ hε'0.le hL0.le hδ hδ1 hΛ₂0
      hBM0 hcount4 hnl).trans ?_
    have key := kerAux_final_arith (ε := ε) (L := L) (δ := δ) (BM := BM) (Λ₂ := Λ₂)
      (X := FlowerXi.xiGainConst 4) (F := ((4 * 4 + 2).factorial : ℝ)) (Z := BQ ^ 2)
      (n := b₁ + b₂) (d := d) (e := 4) hL0 hδ.le hn4 (by omega) hBM0 hΛ₂0 hX0 (by positivity)
      (sq_nonneg _)
    rw [← hc₁] at key
    refine le_trans (le_of_eq ?_) (key.trans ?_)
    · push_cast
      ring
    · have h1 : 4 * FlowerXi.xiGainConst 4 * 9 * ((4 * 4 + 2).factorial : ℝ) * BQ ^ 2 * c₁ ^ 4 ≤
          Λ := by
        refine le_trans ?_ hΛA
        have hq : BQ ^ 2 ≤ max BQ 1 ^ 2 := pow_le_pow_left₀ hBQ0 (le_max_left _ _) 2
        rw [hA₀]
        gcongr
      calc 4 * FlowerXi.xiGainConst 4 * 9 * ((4 * 4 + 2).factorial : ℝ) * BQ ^ 2 * ε ^ 2 *
            L ^ (2 * d) * (c₁ ^ 4 * (c₁ * δ) ^ (b₁ + b₂ - 4))
          = (4 * FlowerXi.xiGainConst 4 * 9 * ((4 * 4 + 2).factorial : ℝ) * BQ ^ 2 * c₁ ^ 4) *
              ε ^ 2 * L ^ (2 * d) * (c₁ * δ) ^ (b₁ + b₂ - 4) := by ring
        _ ≤ Λ * ε ^ 2 * L ^ (2 * d) * (Λ * δ) ^ (b₁ + b₂ - 4) := by gcongr

/-! ### The ratio form -/

/-- **The ratio form** (`Σ_C sup |𝒢_C| / 𝔮(k_𝔣)² ≤ Λ ε² L^{2d} (Λδ)^{n-2}`, the couple sum in the
proof of Proposition 3.24, and the derivative analogue), in junk-free multiplier form:
`c_C = sup |𝒢_C|/𝔮(k_𝔣)²`, so that `|𝒢_C(t,t_𝔣,k,k_𝔣)| ≤ c_C 𝔮(k_𝔣)²` for all
`0 ≤ t_𝔣 ≤ t ≤ δ`, `k, k_𝔣`, and `Σ c_C ≤ …`. (This equals the ratio form in `ℝ≥0∞`, where
`x/0 = ⊤` for `x ≠ 0`.) From the core lemma and the envelope fact with `B = 𝔮(k_𝔣)²`. -/
theorem flowerKernel_envelope_bound {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    (Q : Fin 2 → Multiplier d) (hQint : ∀ η, Integrable fun p ↦ Q η p)
    (hQlip : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {R BM : ℝ} (hR : 0 < R)
    (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) :
    ∃ Λ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ L₀ > (0 : ℝ), ∀ L, L₀ ≤ L →
      ∀ (N : ℕ) {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (b₁ b₂ : ℕ)
        (η η' η𝔣 η𝔣' : Fin 2) (ι ι𝔣 : ℤˣ),
        2 ≤ b₁ + b₂ → ((b₁ + b₂ : ℕ) : ℝ) ≤ |Real.log (L ^ (-1 / β))| ^ 3 →
        ∃ c c' : FlowerCouple N m₁ m₂ η η' ι → ℝ,
          (∀ C, 0 ≤ c C ∧ 0 ≤ c' C) ∧
          (∀ C (hC : C ∈ flowerCoupleFinset N m₁ b₁ m₂ b₂ hm₁ hm₂ η η' ι ι𝔣 η𝔣 η𝔣')
            (t s : ℝ) (k k𝔣 : Fin d → ℤ), 0 ≤ s → s ≤ t → t ≤ δ →
            ‖C.kernel (L ^ (-1 / β)) L Q M hm₁ hm₂ (FlowerCouple.σ_flowerLeaf_of_mem hC)
                t s k k𝔣‖ ≤ c C * flowerEnv Q (freq L k𝔣) ^ 2 ∧
              ‖C.derivKernel (L ^ (-1 / β)) L Q M hm₁ hm₂ (FlowerCouple.σ_flowerLeaf_of_mem hC)
                t s k k𝔣‖ ≤ c' C * flowerEnv Q (freq L k𝔣) ^ 2) ∧
          ∑ C ∈ flowerCoupleFinset N m₁ b₁ m₂ b₂ hm₁ hm₂ η η' ι ι𝔣 η𝔣 η𝔣', c C ≤
            Λ * (L ^ (-1 / β)) ^ 2 * L ^ (2 * d) * (Λ * δ) ^ (b₁ + b₂ - 2) ∧
          (4 ≤ b₁ + b₂ → ∑ C ∈ flowerCoupleFinset N m₁ b₁ m₂ b₂ hm₁ hm₂ η η' ι ι𝔣 η𝔣 η𝔣', c' C ≤
            Λ * (L ^ (-1 / β)) ^ 2 * L ^ (2 * d) * (Λ * δ) ^ (b₁ + b₂ - 4)) := by
  obtain ⟨Λ, hΛ, δ₀, hδ₀, H⟩ := flowerKernel_pinned_bound hd hβ Q hQint hQlip M hR hMb hM
  refine ⟨Λ, hΛ, δ₀, hδ₀, fun δ hδ hδδ₀ ↦ ?_⟩
  obtain ⟨L₀, hL₀, H⟩ := H δ hδ hδδ₀
  refine ⟨L₀, hL₀, ?_⟩
  intro L hL N m₁ m₂ hm₁ hm₂ b₁ b₂ η η' η𝔣 η𝔣' ι ι𝔣 hn hnl
  obtain ⟨c, c', hc0, hpt, hsum, hsum'⟩ := H L hL N hm₁ hm₂ b₁ b₂ η η' η𝔣 η𝔣' ι ι𝔣 hn hnl
  refine ⟨c, c', hc0, fun C hC t s k k𝔣 hs hst ht ↦ ?_, hsum, hsum'⟩
  exact hpt C hC t s k k𝔣 hs hst ht _ (sq_nonneg _)
    (fun κ ↦ C.norm_pinnedWeight_mul_le_flowerEnv hm₁ hm₂ (FlowerCouple.σ_flowerLeaf_of_mem hC)
      L Q κ)

end WaveTurbulence
