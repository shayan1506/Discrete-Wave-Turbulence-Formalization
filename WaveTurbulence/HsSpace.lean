/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.SignedOperatorBounds
public import Mathlib.Algebra.Module.ZLattice.Summable
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The Sobolev space `H^s(𝕋_L^d)`, `s > d/2`

* `Sobolev d L s hs` (`hs : (d : ℝ) / 2 < s`): the continuous functions `f ∈ A(𝕋_L^d)` with
  `∑_{k ∈ ℤ_L^d} ⟨k⟩^{2s} |f̂(k)|² < ∞`, `⟨k⟩^{2s} = (1 + |k|²)^s`, `k = freq L n = n/L`; the
  summand is the one of `hsNormSq`. For `s > d/2` every `H^s` class has exactly one continuous
  representative, and it lies in `A` (its Fourier coefficients are summable, by Cauchy–Schwarz
  against `∑_k ⟨k⟩^{-2s}`), so this is all of `H^s(𝕋_L^d)`.
* The norm `‖u‖_{H^s} = (∑_k ⟨k⟩^{2s}|û(k)|²)^{1/2}` and the inner product
  `∑_k ⟨k⟩^{2s} \overline{û(k)} v̂(k)`, both induced by the isometry
  `toEll2ₗᵢ : H^s ≃ₗᵢ ℓ²(ℤ^d)`, `u ↦ (⟨k⟩^s û(k))_k`; the space is complete.
* The embedding `H^s ↪ A`: `tsum_norm_fourierHat_le`, `toWienerCLM`, and the bound
  `Sobolev.exists_tsum_norm_fourierHat_le` of eq. (3.41), uniform in the box sizes `L ≥ 1` of
  the paper (`1 ≤ 2πL` at the library's box `L`).
* The quintic operator `signedOperatorHs` (the Wiener-algebra operator `C_η^ι` of Definition 2.1,
  by `rfl`), the bound `Sobolev.exists_norm_signedOperatorHs_le` behind eq. (3.42), uniform in
  the box sizes `L ≥ 1` of the paper, and joint continuity in time and arguments.
* Construction from Fourier coefficients (`ofCoeff`, through
  `WienerAlgebra.existsUnique_fourierHat_eq`) and trigonometric polynomials (`ofFinsupp`).
* Continuity criteria for families in `H^s`. The Dyson coefficients as paths in `H^s` are in
  `HsSpaceDyson.lean`, and the relation with `hsNormSq` is in `HsSpaceNorm.lean`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal ComplexConjugate
open MeasureTheory Filter Topology

set_option autoImplicit false

namespace WaveTurbulence

open Torus

variable {d : ℕ}

/-! ### The weight `⟨k⟩^{2s} = (1 + |k|²)^s` and the lattice sum `∑_k ⟨k⟩^{-2s}` -/

theorem sqNorm_nonneg (k : Fin d → ℝ) : 0 ≤ sqNorm k :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem one_add_sqNorm_pos (k : Fin d → ℝ) : 0 < 1 + sqNorm k := by
  have := sqNorm_nonneg k
  linarith

/-- `(⟨k⟩^s)² = ⟨k⟩^{2s}`, i.e. `((1 + |k|²)^{s/2})² = (1 + |k|²)^s`. -/
theorem one_add_sqNorm_rpow_half_sq (k : Fin d → ℝ) (s : ℝ) :
    ((1 + sqNorm k) ^ (s / 2)) ^ 2 = (1 + sqNorm k) ^ s := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (one_add_sqNorm_pos k).le]
  norm_num

private theorem summable_norm_intCast_rpow {r : ℝ} (hr : r < -(d : ℝ)) :
    Summable fun z : Fin d → ℤ ↦ ‖(fun i ↦ (z i : ℝ))‖ ^ r := by
  set b := Pi.basisFun ℝ (Fin d)
  set Lt := Submodule.span ℤ (Set.range b)
  have hrank : Module.finrank ℤ Lt = d := by
    rw [finrank_span_eq_card (b.linearIndependent.restrict_scalars' ℤ)]
    simp
  have hs := ZLattice.summable_norm_rpow Lt r (by rw [hrank]; exact hr)
  have hmem : ∀ z : Fin d → ℤ, (fun i ↦ (z i : ℝ)) ∈ Lt := by
    intro z
    rw [b.mem_span_iff_repr_mem ℤ]
    intro i
    simp [b]
  let e : (Fin d → ℤ) ≃ Lt :=
    { toFun := fun z ↦ ⟨fun i ↦ (z i : ℝ), hmem z⟩
      invFun := fun x ↦ fun i ↦ Classical.choose ((b.mem_span_iff_repr_mem ℤ x.1).1 x.2 i)
      left_inv := by
        intro z
        funext i
        simp [b]
      right_inv := by
        intro x
        apply Subtype.ext
        funext i
        have h := Classical.choose_spec ((b.mem_span_iff_repr_mem ℤ x.1).1 x.2 i)
        simpa [b] using h }
  have := (e.summable_iff (f := fun z : Lt ↦ ‖z‖ ^ r)).2 hs
  simpa [e, Function.comp_def] using this

private theorem sq_norm_le_sqNorm (v : Fin d → ℝ) : ‖v‖ ^ 2 ≤ sqNorm v := by
  have h : ‖v‖ ≤ Real.sqrt (sqNorm v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j ↦ v j ^ 2)
      (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i))
  calc ‖v‖ ^ 2 ≤ Real.sqrt (sqNorm v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = sqNorm v := Real.sq_sqrt (sqNorm_nonneg v)

/-- **Lattice sum** `∑_{k ∈ ℤ_L^d} ⟨k⟩^{-2s} < ∞` for `s > d/2`. -/
theorem summable_one_add_sqNorm_rpow_neg {L : ℝ} (hL : 0 < L) {s : ℝ} (hs : (d : ℝ) / 2 < s) :
    Summable fun n : Fin d → ℤ ↦ (1 + sqNorm (freq L n)) ^ (-s) := by
  have hs0 : 0 < s := lt_of_le_of_lt (by positivity) hs
  have hlat := summable_norm_intCast_rpow (d := d) (r := -(2 * s)) (by linarith)
  have hite : Summable fun z : Fin d → ℤ ↦ if z = 0 then (1 : ℝ) else 0 :=
    (hasSum_ite_eq 0 1).summable
  refine Summable.of_nonneg_of_le (fun n ↦ (Real.rpow_pos_of_pos (one_add_sqNorm_pos _) _).le)
    (fun n ↦ ?_) ((hlat.mul_left ((L ^ 2) ^ s)).add hite)
  by_cases hn : n = 0
  · subst hn
    simp only [ite_true]
    have h1 : (1 + sqNorm (freq L (0 : Fin d → ℤ))) ^ (-s) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos
        (by linarith [sqNorm_nonneg (freq L (0 : Fin d → ℤ))]) (by linarith)
    have h2 : 0 ≤ (L ^ 2) ^ s * ‖(fun i ↦ (((0 : Fin d → ℤ) i : ℤ) : ℝ))‖ ^ (-(2 * s)) := by
      positivity
    linarith
  · simp only [hn, ite_false, add_zero]
    set v : Fin d → ℝ := fun i ↦ (n i : ℝ) with hv_def
    have hv : 0 < ‖v‖ := by
      rw [norm_pos_iff]
      intro h
      apply hn
      funext i
      have := congrFun h i
      simpa [v] using this
    have hfreq : sqNorm (freq L n) = sqNorm v / L ^ 2 := by
      simp only [sqNorm, freq, v, div_pow, Finset.sum_div]
    have hle : ‖v‖ ^ 2 / L ^ 2 ≤ 1 + sqNorm (freq L n) := by
      rw [hfreq]
      have := div_le_div_of_nonneg_right (sq_norm_le_sqNorm v) (sq_nonneg L)
      linarith
    calc (1 + sqNorm (freq L n)) ^ (-s) ≤ (‖v‖ ^ 2 / L ^ 2) ^ (-s) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
      _ = (L ^ 2) ^ s * ‖v‖ ^ (-(2 * s)) := by
          rw [Real.div_rpow (by positivity) (by positivity),
            Real.rpow_neg (by positivity : (0 : ℝ) ≤ L ^ 2), div_inv_eq_mul, mul_comm]
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
          congr 1
          push_cast
          ring

/-- **Lattice-point bound, uniform in `L ≥ L₀`** (the bound behind the second inequality of
eq. (3.41)): for `L₀ > 0`, `∑_{k ∈ ℤ_L^d} ⟨k⟩^{-2s} ≤ C L^d` for every `L ≥ L₀`, with
`C = C(d, s, L₀)`. -/
theorem exists_tsum_one_add_sqNorm_rpow_neg_le {s : ℝ} (hs : (d : ℝ) / 2 < s) {L₀ : ℝ}
    (hL₀ : 0 < L₀) :
    ∃ C > (0 : ℝ), ∀ L : ℝ, L₀ ≤ L →
      ∑' n : Fin d → ℤ, (1 + sqNorm (freq L n)) ^ (-s) ≤ C * L ^ d := by
  have hs0 : 0 < s := lt_of_le_of_lt (by positivity) hs
  set g : (Fin d → ℤ) → ℝ := fun m ↦ (1 + sqNorm (freq 1 m)) ^ (-s) with hg_def
  have hgs : Summable g := summable_one_add_sqNorm_rpow_neg one_pos hs
  have hg0 : ∀ m, 0 ≤ g m := fun m ↦ (Real.rpow_pos_of_pos (one_add_sqNorm_pos _) _).le
  set S₁ := ∑' m, g m with hS₁_def
  have hS₁ : 0 < S₁ := by
    have h1 := hgs.le_tsum 0 (fun m _ ↦ hg0 m)
    have h0 : g 0 = 1 := by simp [hg_def, sqNorm, freq]
    linarith
  set K : ℝ := (2 * d + 2) ^ s with hK_def
  have hK0 : 0 < K := by positivity
  refine ⟨(1 + L₀⁻¹) ^ d * K * S₁, by positivity, fun L hL ↦ ?_⟩
  have hL0 : 0 < L := hL₀.trans_le hL
  set q : ℕ := ⌈L⌉₊ with hq_def
  have hLq : L ≤ q := Nat.le_ceil L
  have hq0 : (0 : ℝ) < q := by linarith
  have hq2 : (q : ℝ) ≤ (1 + L₀⁻¹) * L := by
    have h1 := Nat.ceil_lt_add_one hL0.le
    have h2 : 1 ≤ L₀⁻¹ * L := by
      rw [inv_mul_eq_div, one_le_div hL₀]
      exact hL
    linarith
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq0
  -- the injection `n ↦ (⌊n/q⌋, n mod q)` of `ℤ^d` into `ℤ^d × {0,…,q-1}^d`
  let Ψ : (Fin d → ℤ) → (Fin d → ℤ) × (Fin d → Fin q) := fun n ↦
    (fun j ↦ n j / q, fun j ↦ ⟨(n j % q).toNat, by
      have h1 := Int.toNat_of_nonneg (Int.emod_nonneg (n j) hqz.ne')
      have h2 := Int.emod_lt_of_pos (n j) hqz
      omega⟩)
  have hΨ : Function.Injective Ψ := by
    intro n n' h
    simp only [Ψ, Prod.mk.injEq] at h
    funext j
    have h1 := congrFun h.1 j
    have h2 := congrArg (fun r : Fin q ↦ ((r : ℕ) : ℤ)) (congrFun h.2 j)
    simp only [Int.toNat_of_nonneg (Int.emod_nonneg _ hqz.ne')] at h2
    rw [← Int.mul_ediv_add_emod (n j) q, ← Int.mul_ediv_add_emod (n' j) q, h1, h2]
  -- pointwise bound `⟨n/L⟩^{-2s} ≤ (2d+2)^s ⟨⌊n/q⌋⟩^{-2s}`
  have hcoord : ∀ (n : Fin d → ℤ) (j : Fin d),
      (((n j / q : ℤ) : ℝ)) ^ 2 ≤ 2 * ((n j : ℝ) / q) ^ 2 + 2 := by
    intro n j
    have e : (n j : ℝ) = q * ((n j / q : ℤ) : ℝ) + ((n j % q : ℤ) : ℝ) := by
      exact_mod_cast (Int.mul_ediv_add_emod (n j) q).symm
    have r0 : (0 : ℝ) ≤ ((n j % q : ℤ) : ℝ) := by exact_mod_cast Int.emod_nonneg (n j) hqz.ne'
    have r1 : ((n j % q : ℤ) : ℝ) < q := by exact_mod_cast Int.emod_lt_of_pos (n j) hqz
    have hb0 : 0 ≤ ((n j % q : ℤ) : ℝ) / q := div_nonneg r0 hq0.le
    have hb1 : ((n j % q : ℤ) : ℝ) / q < 1 := (div_lt_one hq0).mpr r1
    have ha : (n j : ℝ) / q = ((n j / q : ℤ) : ℝ) + ((n j % q : ℤ) : ℝ) / q := by
      rw [e]
      field_simp
    rw [ha]
    nlinarith [sq_nonneg (((n j / q : ℤ) : ℝ) + 2 * (((n j % q : ℤ) : ℝ) / q))]
  have hpt : ∀ n : Fin d → ℤ, (1 + sqNorm (freq L n)) ^ (-s) ≤ K * g (Ψ n).1 := by
    intro n
    have hA : 1 + sqNorm (freq (q : ℝ) n) ≤ 1 + sqNorm (freq L n) := by
      have h : sqNorm (freq (q : ℝ) n) ≤ sqNorm (freq L n) := Finset.sum_le_sum fun j _ ↦ by
        simp only [freq]
        rw [div_pow, div_pow]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (pow_le_pow_left₀ hL0.le hLq 2)
      linarith
    have hB : 1 + sqNorm (freq 1 (Ψ n).1) ≤ (2 * d + 2) * (1 + sqNorm (freq L n)) := by
      have h1 : sqNorm (freq 1 (Ψ n).1) ≤ 2 * sqNorm (freq (q : ℝ) n) + 2 * d := by
        simp only [sqNorm, freq, Ψ, div_one, Finset.mul_sum]
        calc ∑ j, (((n j / q : ℤ) : ℝ)) ^ 2 ≤ ∑ j : Fin d, (2 * ((n j : ℝ) / q) ^ 2 + 2) :=
              Finset.sum_le_sum fun j _ ↦ hcoord n j
          _ = ∑ j, 2 * ((n j : ℝ) / q) ^ 2 + 2 * d := by
              rw [Finset.sum_add_distrib]
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
      have h2 := sqNorm_nonneg (freq (q : ℝ) n)
      have h3 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      nlinarith
    have hpos := one_add_sqNorm_pos (freq L n)
    calc (1 + sqNorm (freq L n)) ^ (-s)
        = (2 * d + 2) ^ s * ((2 * d + 2) * (1 + sqNorm (freq L n))) ^ (-s) := by
          rw [Real.mul_rpow (by positivity) hpos.le, ← mul_assoc,
            ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, one_mul]
      _ ≤ K * g (Ψ n).1 := by
          refine mul_le_mul_of_nonneg_left ?_ hK0.le
          exact Real.rpow_le_rpow_of_nonpos (one_add_sqNorm_pos _) hB (by linarith)
  -- `∑_{(m,r)} K g(m) = K S₁ q^d`
  have hG : HasSum (fun x : (Fin d → ℤ) × (Fin d → Fin q) ↦ K * (g x.1 * 1))
      (K * (S₁ * ∑ _r : Fin d → Fin q, (1 : ℝ))) :=
    (hgs.hasSum.mul (hasSum_fintype fun _ : Fin d → Fin q ↦ (1 : ℝ))
      (hgs.mul_of_nonneg (Summable.of_finite) hg0 fun _ ↦ zero_le_one)).mul_left K
  have hcard : ∑ _r : Fin d → Fin q, (1 : ℝ) = (q : ℝ) ^ d := by simp
  calc ∑' n : Fin d → ℤ, (1 + sqNorm (freq L n)) ^ (-s)
      ≤ ∑' x : (Fin d → ℤ) × (Fin d → Fin q), K * (g x.1 * 1) := by
        refine Summable.tsum_le_tsum_of_inj Ψ hΨ (fun x _ ↦ ?_) (fun n ↦ ?_)
          (summable_one_add_sqNorm_rpow_neg hL0 hs) hG.summable
        · exact mul_nonneg hK0.le (mul_nonneg (hg0 _) zero_le_one)
        · rw [mul_one]
          exact hpt n
    _ = K * (S₁ * (q : ℝ) ^ d) := by rw [hG.tsum_eq, hcard]
    _ ≤ K * (S₁ * ((1 + L₀⁻¹) * L) ^ d) := by gcongr
    _ = (1 + L₀⁻¹) ^ d * K * S₁ * L ^ d := by rw [mul_pow]; ring

/-- **Cauchy–Schwarz against `∑_k ⟨k⟩^{-2s}`** (the first inequality of eq. (3.41), for
sequences): if `s > d/2` and `∑_k ⟨k⟩^{2s} |c(k)|² < ∞`, then `c ∈ ℓ¹` and
`∑_k |c(k)| ≤ (∑_k ⟨k⟩^{-2s})^{1/2} (∑_k ⟨k⟩^{2s} |c(k)|²)^{1/2}`. -/
theorem summable_norm_and_tsum_norm_le {L : ℝ} (hL : 0 < L) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    {c : (Fin d → ℤ) → ℂ} (hc : Summable fun n ↦ (1 + sqNorm (freq L n)) ^ s * ‖c n‖ ^ 2) :
    (Summable fun n ↦ ‖c n‖) ∧
      ∑' n, ‖c n‖ ≤ Real.sqrt (∑' n : Fin d → ℤ, (1 + sqNorm (freq L n)) ^ (-s)) *
        Real.sqrt (∑' n, (1 + sqNorm (freq L n)) ^ s * ‖c n‖ ^ 2) := by
  have hw0 : ∀ n : Fin d → ℤ, 0 < 1 + sqNorm (freq L n) := fun n ↦ one_add_sqNorm_pos _
  have hf2 : Summable fun n : Fin d → ℤ ↦ ((1 + sqNorm (freq L n)) ^ (-s / 2)) ^ (2 : ℝ) := by
    refine (summable_one_add_sqNorm_rpow_neg hL hs).congr fun n ↦ ?_
    rw [Real.rpow_two, one_add_sqNorm_rpow_half_sq]
  have hg2 : Summable fun n ↦ ((1 + sqNorm (freq L n)) ^ (s / 2) * ‖c n‖) ^ (2 : ℝ) := by
    refine hc.congr fun n ↦ ?_
    rw [Real.rpow_two, mul_pow, one_add_sqNorm_rpow_half_sq]
  have h := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two
    (fun n ↦ (Real.rpow_pos_of_pos (hw0 n) _).le)
    (fun n ↦ mul_nonneg (Real.rpow_pos_of_pos (hw0 n) _).le (norm_nonneg (c n))) hf2 hg2
  have heq : ∀ n, (1 + sqNorm (freq L n)) ^ (-s / 2) *
      ((1 + sqNorm (freq L n)) ^ (s / 2) * ‖c n‖) = ‖c n‖ := by
    intro n
    rw [← mul_assoc, ← Real.rpow_add (hw0 n)]
    ring_nf
    simp
  simp only [heq, Real.rpow_two, mul_pow, one_add_sqNorm_rpow_half_sq] at h
  refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]

/-! ### The weighted five-fold convolution estimate -/

/-- **The weight inequality** `⟨k₁ + ⋯ + k_m⟩^s ≤ m^s ∑_i ⟨k_i⟩^s` for `m ≥ 1`, `s ≥ 0`, written
with `⟨k⟩^s = (1 + |k|²)^{s/2}`; the paper uses it, as `⟨∑ k_i⟩^s ≤ Λ ∑ ⟨k_i⟩^s`, to prove
eq. (3.42). -/
theorem one_add_sqNorm_sum_rpow_le (L : ℝ) {m : ℕ} (hm : m ≠ 0) {s : ℝ} (hs : 0 ≤ s)
    (p : Fin m → Fin d → ℤ) :
    (1 + sqNorm (freq L (∑ i, p i))) ^ (s / 2) ≤
      (m : ℝ) ^ s * ∑ i, (1 + sqNorm (freq L (p i))) ^ (s / 2) := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero hm⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, -, hi₀⟩ :=
    Finset.exists_max_image Finset.univ (fun i ↦ sqNorm (freq L (p i))) hne
  set M := sqNorm (freq L (p i₀)) with hM
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hm)
  have hM0 : 0 ≤ M := sqNorm_nonneg _
  have hsum : sqNorm (freq L (∑ i, p i)) ≤ (m : ℝ) ^ 2 * M := by
    rw [freq_sum]
    calc sqNorm (∑ i, freq L (p i)) = ∑ j, (∑ i, freq L (p i) j) ^ 2 := by
          simp only [sqNorm, Finset.sum_apply]
      _ ≤ ∑ j, (m : ℝ) * ∑ i, freq L (p i) j ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m)))
            (f := fun i ↦ freq L (p i) j)
          simpa using this
      _ = (m : ℝ) * ∑ i, sqNorm (freq L (p i)) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          rfl
      _ ≤ (m : ℝ) * ∑ _i : Fin m, M := by
          gcongr with i
          exact hi₀ i (Finset.mem_univ _)
      _ = (m : ℝ) ^ 2 * M := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have h1 : 1 + sqNorm (freq L (∑ i, p i)) ≤ (m : ℝ) ^ 2 * (1 + M) := by
    have : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    nlinarith
  calc (1 + sqNorm (freq L (∑ i, p i))) ^ (s / 2) ≤ ((m : ℝ) ^ 2 * (1 + M)) ^ (s / 2) :=
        Real.rpow_le_rpow (one_add_sqNorm_pos _).le h1 (by linarith)
    _ = (m : ℝ) ^ s * (1 + M) ^ (s / 2) := by
        rw [Real.mul_rpow (by positivity) (by linarith), ← Real.rpow_natCast,
          ← Real.rpow_mul (by positivity)]
        congr 2
        push_cast
        ring
    _ ≤ (m : ℝ) ^ s * ∑ i, (1 + sqNorm (freq L (p i))) ^ (s / 2) := by
        gcongr
        exact Finset.single_le_sum (f := fun i ↦ (1 + sqNorm (freq L (p i))) ^ (s / 2))
          (fun i _ ↦ (Real.rpow_pos_of_pos (one_add_sqNorm_pos _) _).le) (Finset.mem_univ i₀)

/-- Cauchy–Schwarz for nonnegative series: `(∑ f μ)² ≤ (∑ f² μ)(∑ μ)`. -/
private theorem summable_and_sq_tsum_mul_le {ι : Type*} {f μ : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hμ : ∀ i, 0 ≤ μ i) (h1 : Summable fun i ↦ f i ^ 2 * μ i) (h2 : Summable μ) :
    (Summable fun i ↦ f i * μ i) ∧
      (∑' i, f i * μ i) ^ 2 ≤ (∑' i, f i ^ 2 * μ i) * ∑' i, μ i := by
  have hF : ∀ i, 0 ≤ f i * Real.sqrt (μ i) := fun i ↦ mul_nonneg (hf i) (Real.sqrt_nonneg _)
  have hF2 : Summable fun i ↦ (f i * Real.sqrt (μ i)) ^ (2 : ℝ) :=
    h1.congr fun i ↦ by rw [Real.rpow_two, mul_pow, Real.sq_sqrt (hμ i)]
  have hG2 : Summable fun i ↦ (Real.sqrt (μ i)) ^ (2 : ℝ) :=
    h2.congr fun i ↦ by rw [Real.rpow_two, Real.sq_sqrt (hμ i)]
  have h := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two hF
    (fun i ↦ Real.sqrt_nonneg _) hF2 hG2
  have heq : ∀ i, f i * Real.sqrt (μ i) * Real.sqrt (μ i) = f i * μ i := fun i ↦ by
    rw [mul_assoc, Real.mul_self_sqrt (hμ i)]
  have heq2 : ∀ i, (f i * Real.sqrt (μ i)) ^ (2 : ℝ) = f i ^ 2 * μ i := fun i ↦ by
    rw [Real.rpow_two, mul_pow, Real.sq_sqrt (hμ i)]
  have heq3 : ∀ i, (Real.sqrt (μ i)) ^ (2 : ℝ) = μ i := fun i ↦ by
    rw [Real.rpow_two, Real.sq_sqrt (hμ i)]
  simp only [heq, heq2, heq3] at h
  refine ⟨h.1, ?_⟩
  have hA : 0 ≤ ∑' i, f i ^ 2 * μ i := tsum_nonneg fun i ↦ mul_nonneg (sq_nonneg _) (hμ i)
  have hB : 0 ≤ ∑' i, μ i := tsum_nonneg hμ
  have h0 : 0 ≤ ∑' i, f i * μ i := tsum_nonneg fun i ↦ mul_nonneg (hf i) (hμ i)
  calc (∑' i, f i * μ i) ^ 2
      ≤ ((∑' i, f i ^ 2 * μ i) ^ (1 / (2 : ℝ)) * (∑' i, μ i) ^ (1 / (2 : ℝ))) ^ 2 :=
        pow_le_pow_left₀ h0 h.2 2
    _ = (∑' i, f i ^ 2 * μ i) * ∑' i, μ i := by
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hA,
          ← Real.rpow_mul hB]
        norm_num

/-- Counting on a fibre: `∑_{k₁+⋯+k_m = k} ∏_{i ≠ j} c_i(k_i) ≤ ∏_{i ≠ j} ∑_x c_i(x)`. -/
private theorem summable_and_tsum_fiber_prod_erase_le {m : ℕ} (j : Fin m)
    (c : Fin m → (Fin d → ℤ) → ℝ) (hc0 : ∀ i k, 0 ≤ c i k) (hc : ∀ i, i ≠ j → Summable (c i))
    (k : Fin d → ℤ) :
    (Summable fun p : {p : Fin m → Fin d → ℤ // ∑ i, p i = k} ↦
        ∏ i ∈ Finset.univ.erase j, c i (p.1 i)) ∧
      ∑' p : {p : Fin m → Fin d → ℤ // ∑ i, p i = k}, ∏ i ∈ Finset.univ.erase j, c i (p.1 i) ≤
        ∏ i ∈ Finset.univ.erase j, ∑' x, c i x := by
  classical
  set c' : Fin m → (Fin d → ℤ) → ℝ := fun i x ↦
    if i = j then (if x = 0 then 1 else 0) else c i x with hc'_def
  have hc'0 : ∀ i x, 0 ≤ c' i x := by
    intro i x
    simp only [hc'_def]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
    · exact hc0 i x
  have hc's : ∀ i, Summable (c' i) := by
    intro i
    by_cases hi : i = j
    · simp only [hc'_def, hi, ite_true]
      exact (hasSum_ite_eq 0 1).summable
    · simp only [hc'_def, hi, ite_false]
      exact hc i hi
  have hG := hasSum_prod_pi_of_nonneg m c' hc'0 hc's
  have hval : ∏ i, ∑' x, c' i x = ∏ i ∈ Finset.univ.erase j, ∑' x, c i x := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [hc'_def, ite_true]
    rw [tsum_ite_eq, one_mul]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp [Finset.ne_of_mem_erase hi]
  let e : {p : Fin m → Fin d → ℤ // ∑ i, p i = k} → (Fin m → Fin d → ℤ) :=
    fun p ↦ Function.update p.1 j 0
  have he : Function.Injective e := by
    intro p p' h
    apply Subtype.ext
    have hne : ∀ l ∈ Finset.univ.erase j, p.1 l = p'.1 l := fun l hl ↦ by
      have := congrFun h l
      simpa [e, Function.update_of_ne (Finset.ne_of_mem_erase hl)] using this
    funext i
    by_cases hi : i = j
    · subst hi
      have h1 := Finset.add_sum_erase Finset.univ p.1 (Finset.mem_univ i)
      have h2 := Finset.add_sum_erase Finset.univ p'.1 (Finset.mem_univ i)
      rw [p.2, Finset.sum_congr rfl hne] at h1
      rw [p'.2] at h2
      exact add_right_cancel (h1.trans h2.symm)
    · exact hne i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
  have hGe : ∀ p, (fun q : Fin m → Fin d → ℤ ↦ ∏ i, c' i (q i)) (e p) =
      ∏ i ∈ Finset.univ.erase j, c i (p.1 i) := by
    intro p
    simp only [e]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [hc'_def, Function.update_self, ite_true, one_mul]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hij := Finset.ne_of_mem_erase hi
    simp [hij]
  have hsum : Summable fun p : {p : Fin m → Fin d → ℤ // ∑ i, p i = k} ↦
      ∏ i ∈ Finset.univ.erase j, c i (p.1 i) :=
    (hG.summable.comp_injective he).congr hGe
  refine ⟨hsum, ?_⟩
  rw [← hval, ← hG.tsum_eq]
  exact Summable.tsum_le_tsum_of_inj e he
    (fun q _ ↦ Finset.prod_nonneg fun i _ ↦ hc'0 i _) (fun p ↦ (hGe p).ge) hsum hG.summable

/-- **Young's inequality on fibres** `ℓ² * ℓ¹ * ⋯ * ℓ¹ ⊆ ℓ²`: if `c_j ∈ ℓ²` and `c_i ∈ ℓ¹` for
`i ≠ j` (all nonnegative), then `B(k) = ∑_{k₁+⋯+k_m=k} ∏_i c_i(k_i)` satisfies
`∑_k B(k)² ≤ (∑_k c_j(k)²) (∏_{i ≠ j} ∑_k c_i(k))²`. -/
private theorem fiber_young {m : ℕ} (j : Fin m) (c : Fin m → (Fin d → ℤ) → ℝ)
    (hc0 : ∀ i k, 0 ≤ c i k) (hcj : Summable fun k ↦ c j k ^ 2)
    (hc : ∀ i, i ≠ j → Summable (c i)) :
    (∀ k, Summable fun p : {p : Fin m → Fin d → ℤ // ∑ i, p i = k} ↦ ∏ i, c i (p.1 i)) ∧
      (Summable fun k ↦
        (∑' p : {p : Fin m → Fin d → ℤ // ∑ i, p i = k}, ∏ i, c i (p.1 i)) ^ 2) ∧
      ∑' k, (∑' p : {p : Fin m → Fin d → ℤ // ∑ i, p i = k}, ∏ i, c i (p.1 i)) ^ 2 ≤
        (∑' k, c j k ^ 2) * (∏ i ∈ Finset.univ.erase j, ∑' x, c i x) ^ 2 := by
  classical
  set P := ∏ i ∈ Finset.univ.erase j, ∑' x, c i x with hP_def
  set μ : (Fin m → Fin d → ℤ) → ℝ := fun p ↦ ∏ i ∈ Finset.univ.erase j, c i (p i) with hμ_def
  have hμ0 : ∀ p, 0 ≤ μ p := fun p ↦ Finset.prod_nonneg fun i _ ↦ hc0 i _
  have hprod : ∀ p : Fin m → Fin d → ℤ, ∏ i, c i (p i) = c j (p j) * μ p := fun p ↦
    (Finset.mul_prod_erase Finset.univ (fun i ↦ c i (p i)) (Finset.mem_univ j)).symm
  -- the global function `c_j(p_j)² μ(p)` and its sum `(∑ c_j²) P`
  set c2 : Fin m → (Fin d → ℤ) → ℝ := fun i x ↦ if i = j then c j x ^ 2 else c i x with hc2_def
  have hc20 : ∀ i x, 0 ≤ c2 i x := by
    intro i x
    simp only [hc2_def]
    split_ifs
    · exact sq_nonneg _
    · exact hc0 i x
  have hc2s : ∀ i, Summable (c2 i) := by
    intro i
    by_cases hi : i = j
    · simp only [hc2_def, hi, ite_true]
      exact hcj
    · simp only [hc2_def, hi, ite_false]
      exact hc i hi
  have hF2 := hasSum_prod_pi_of_nonneg m c2 hc20 hc2s
  have hF2eq : ∀ p : Fin m → Fin d → ℤ, ∏ i, c2 i (p i) = c j (p j) ^ 2 * μ p := by
    intro p
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [hc2_def, ite_true, hμ_def]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp [Finset.ne_of_mem_erase hi]
  have hF2val : ∏ i, ∑' x, c2 i x = (∑' k, c j k ^ 2) * P := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [hc2_def, ite_true, hP_def]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp [Finset.ne_of_mem_erase hi]
  rw [hF2val] at hF2
  have hF2' : HasSum (fun p : Fin m → Fin d → ℤ ↦ c j (p j) ^ 2 * μ p)
      ((∑' k, c j k ^ 2) * P) := by
    convert hF2 using 1
    funext p
    exact (hF2eq p).symm
  have hfib := hF2'.tsum_fiberwise (fun p : Fin m → Fin d → ℤ ↦ ∑ i, p i)
  -- per-fibre Cauchy–Schwarz
  have hcount := fun k ↦ summable_and_tsum_fiber_prod_erase_le j c hc0 hc k
  have hCS : ∀ k : Fin d → ℤ,
      (Summable fun p : {p : Fin m → Fin d → ℤ // ∑ i, p i = k} ↦ c j (p.1 j) * μ p.1) ∧
        (∑' p : {p : Fin m → Fin d → ℤ // ∑ i, p i = k}, c j (p.1 j) * μ p.1) ^ 2 ≤
          (∑' p : {p : Fin m → Fin d → ℤ // ∑ i, p i = k}, c j (p.1 j) ^ 2 * μ p.1) *
            ∑' p : {p : Fin m → Fin d → ℤ // ∑ i, p i = k}, μ p.1 := fun k ↦
    summable_and_sq_tsum_mul_le (fun p ↦ hc0 j _) (fun p ↦ hμ0 _)
      (hF2'.summable.subtype _) (hcount k).1
  have hBeq : ∀ k, (∑' p : {p : Fin m → Fin d → ℤ // ∑ i, p i = k}, ∏ i, c i (p.1 i)) =
      ∑' p : {p : Fin m → Fin d → ℤ // ∑ i, p i = k}, c j (p.1 j) * μ p.1 :=
    fun k ↦ tsum_congr fun p ↦ hprod p.1
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun i _ ↦ tsum_nonneg fun x ↦ hc0 i x
  have hpt : ∀ k, (∑' p : {p : Fin m → Fin d → ℤ // ∑ i, p i = k}, ∏ i, c i (p.1 i)) ^ 2 ≤
      P * ∑' p : {p : Fin m → Fin d → ℤ // ∑ i, p i = k}, c j (p.1 j) ^ 2 * μ p.1 := by
    intro k
    rw [hBeq]
    refine (hCS k).2.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hcount k).2
      (tsum_nonneg fun p ↦ mul_nonneg (sq_nonneg _) (hμ0 _))
  have hsumm : Summable fun k ↦
      (∑' p : {p : Fin m → Fin d → ℤ // ∑ i, p i = k}, ∏ i, c i (p.1 i)) ^ 2 :=
    Summable.of_nonneg_of_le (fun k ↦ sq_nonneg _) hpt (hfib.summable.mul_left P)
  refine ⟨fun k ↦ ((hCS k).1).congr fun p ↦ (hprod p.1).symm, hsumm, ?_⟩
  calc ∑' k, (∑' p : {p : Fin m → Fin d → ℤ // ∑ i, p i = k}, ∏ i, c i (p.1 i)) ^ 2
      ≤ ∑' k, P * ∑' p : {p : Fin m → Fin d → ℤ // ∑ i, p i = k}, c j (p.1 j) ^ 2 * μ p.1 :=
        hsumm.tsum_le_tsum hpt (hfib.summable.mul_left P)
    _ = P * ((∑' k, c j k ^ 2) * P) := by
        rw [tsum_mul_left]
        congr 1
        exact hfib.tsum_eq
    _ = (∑' k, c j k ^ 2) * P ^ 2 := by ring

/-- **Weighted Young inequality**, the analytic core of the bound (3.42): for nonnegative `a_i` on
`ℤ^d` (`i < 5`) and `s > d/2`,
`∑_k ⟨k⟩^{2s} (∑_{k₁+⋯+k₅=k} ∏_i a_i(k_i))² ≤ (5^{s+1} S²)² ∏_i ∑_k ⟨k⟩^{2s} a_i(k)²`,
`S = ∑_k ⟨k⟩^{-2s}`. The steps are (i) `⟨k₁+⋯+k₅⟩^s ≤ 5^s ∑_j ⟨k_j⟩^s`, (ii) Young's inequality
`ℓ² * ℓ¹ * ⋯ * ℓ¹ ⊆ ℓ²`, and (iii) `‖a_i‖_{ℓ¹} ≤ S^{1/2} (∑_k ⟨k⟩^{2s} a_i(k)²)^{1/2}`. -/
theorem summable_and_tsum_weighted_conv_sq_le {L : ℝ} (hL : 0 < L) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) (a : Fin 5 → (Fin d → ℤ) → ℝ) (ha : ∀ i k, 0 ≤ a i k)
    (hsum : ∀ i, Summable fun k ↦ (1 + sqNorm (freq L k)) ^ s * a i k ^ 2) :
    (Summable fun k : Fin d → ℤ ↦ (1 + sqNorm (freq L k)) ^ s *
        (∑' p : {p : Fin 5 → Fin d → ℤ // ∑ i, p i = k}, ∏ i, a i (p.1 i)) ^ 2) ∧
      ∑' k : Fin d → ℤ, (1 + sqNorm (freq L k)) ^ s *
          (∑' p : {p : Fin 5 → Fin d → ℤ // ∑ i, p i = k}, ∏ i, a i (p.1 i)) ^ 2 ≤
        (5 ^ (s + 1) * (∑' n : Fin d → ℤ, (1 + sqNorm (freq L n)) ^ (-s)) ^ 2) ^ 2 *
          ∏ i, ∑' k, (1 + sqNorm (freq L k)) ^ s * a i k ^ 2 := by
  classical
  have hs0 : 0 ≤ s := le_trans (by positivity) hs.le
  have hw0 : ∀ k : Fin d → ℤ, 0 ≤ (1 + sqNorm (freq L k)) ^ s :=
    fun k ↦ (Real.rpow_pos_of_pos (one_add_sqNorm_pos _) _).le
  set ω : (Fin d → ℤ) → ℝ := fun k ↦ (1 + sqNorm (freq L k)) ^ (s / 2) with hω_def
  have hω0 : ∀ k, 0 ≤ ω k := fun k ↦ (Real.rpow_pos_of_pos (one_add_sqNorm_pos _) _).le
  have hω2 : ∀ k, ω k ^ 2 = (1 + sqNorm (freq L k)) ^ s :=
    fun k ↦ one_add_sqNorm_rpow_half_sq _ s
  set S := ∑' n : Fin d → ℤ, (1 + sqNorm (freq L n)) ^ (-s) with hS_def
  have hS0 : 0 ≤ S := tsum_nonneg fun n ↦ (Real.rpow_pos_of_pos (one_add_sqNorm_pos _) _).le
  set T : Fin 5 → ℝ := fun i ↦ ∑' k, (1 + sqNorm (freq L k)) ^ s * a i k ^ 2 with hT_def
  have hT0 : ∀ i, 0 ≤ T i := fun i ↦ tsum_nonneg fun k ↦ mul_nonneg (hw0 k) (sq_nonneg _)
  -- step (iii): `ℓ¹` bounds `∑_k a_i(k) ≤ S^{1/2} T_i^{1/2}` (Cauchy–Schwarz)
  have hA : ∀ i, Summable (a i) ∧ ∑' k, a i k ≤ Real.sqrt S * Real.sqrt (T i) := by
    intro i
    have hn : ∀ k, ‖((a i k : ℝ) : ℂ)‖ = a i k := fun k ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (ha i k)]
    have h := summable_norm_and_tsum_norm_le hL hs (c := fun k ↦ ((a i k : ℝ) : ℂ))
      (by simpa only [hn] using hsum i)
    simp only [hn] at h
    exact h
  -- the weighted fibre sums `B_j(k) = ∑_{k₁+⋯+k₅=k} ⟨k_j⟩^s ∏_i a_i(k_i)`
  set cj : Fin 5 → Fin 5 → (Fin d → ℤ) → ℝ := fun j i k ↦
    if i = j then ω k * a i k else a i k with hcj_def
  have hcj0 : ∀ j i k, 0 ≤ cj j i k := by
    intro j i k
    simp only [hcj_def]
    split_ifs
    · exact mul_nonneg (hω0 k) (ha i k)
    · exact ha i k
  have hY := fun j : Fin 5 ↦ fiber_young j (cj j) (hcj0 j)
    ((hsum j).congr fun k ↦ by
      simp only [hcj_def, ite_true]
      rw [mul_pow, hω2])
    (fun i hi ↦ by
      simp only [hcj_def, hi, ite_false]
      exact (hA i).1)
  set B : (Fin d → ℤ) → ℝ := fun k ↦
    ∑' p : {p : Fin 5 → Fin d → ℤ // ∑ i, p i = k}, ∏ i, a i (p.1 i) with hB_def
  set Bj : Fin 5 → (Fin d → ℤ) → ℝ := fun j k ↦
    ∑' p : {p : Fin 5 → Fin d → ℤ // ∑ i, p i = k}, ∏ i, cj j i (p.1 i) with hBj_def
  -- step (ii)–(iii): `‖B_j‖²_{ℓ²} ≤ T_j (∏_{i≠j} ‖a_i‖_{ℓ¹})² ≤ S⁴ ∏_i T_i`
  have hBj : ∀ j, ∑' k, Bj j k ^ 2 ≤ S ^ 4 * ∏ i, T i := by
    intro j
    have h := (hY j).2.2
    have e1 : ∑' k, cj j j k ^ 2 = T j := tsum_congr fun k ↦ by
      simp only [hcj_def, ite_true]
      rw [mul_pow, hω2]
    have e2 : ∏ i ∈ Finset.univ.erase j, ∑' x, cj j i x =
        ∏ i ∈ Finset.univ.erase j, ∑' x, a i x :=
      Finset.prod_congr rfl fun i hi ↦ by simp only [hcj_def, Finset.ne_of_mem_erase hi, ite_false]
    rw [e1, e2] at h
    refine h.trans ?_
    have hle : (∏ i ∈ Finset.univ.erase j, ∑' x, a i x) ^ 2 ≤
        ∏ i ∈ Finset.univ.erase j, (S * T i) := by
      rw [← Finset.prod_pow]
      refine Finset.prod_le_prod₀ (fun i _ ↦ sq_nonneg _) fun i _ ↦ ?_
      calc (∑' x, a i x) ^ 2 ≤ (Real.sqrt S * Real.sqrt (T i)) ^ 2 :=
            pow_le_pow_left₀ (tsum_nonneg (ha i)) (hA i).2 2
        _ = S * T i := by rw [mul_pow, Real.sq_sqrt hS0, Real.sq_sqrt (hT0 i)]
    calc T j * (∏ i ∈ Finset.univ.erase j, ∑' x, a i x) ^ 2
        ≤ T j * ∏ i ∈ Finset.univ.erase j, (S * T i) := mul_le_mul_of_nonneg_left hle (hT0 j)
      _ = S ^ 4 * ∏ i, T i := by
          rw [Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
            ← Finset.mul_prod_erase Finset.univ T (Finset.mem_univ j)]
          norm_num
          ring
  -- step (i): `⟨k⟩^s B(k) ≤ 5^s ∑_j B_j(k)`
  have hBsum : ∀ k, Summable fun p : {p : Fin 5 → Fin d → ℤ // ∑ i, p i = k} ↦
      ∏ i, a i (p.1 i) :=
    fun k ↦ (summable_prod_pi_of_nonneg 5 a ha fun i ↦ (hA i).1).subtype _
  have hcjprod : ∀ j (p : Fin 5 → Fin d → ℤ), ∏ i, cj j i (p i) = ω (p j) * ∏ i, a i (p i) := by
    intro j p
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ cj j i (p i)) (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ a i (p i)) (Finset.mem_univ j)]
    simp only [hcj_def, ite_true]
    rw [mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp only [Finset.ne_of_mem_erase hi, ite_false]
  have hpt : ∀ k, ω k * B k ≤ 5 ^ s * ∑ j, Bj j k := by
    intro k
    have hsj : ∀ j ∈ (Finset.univ : Finset (Fin 5)),
        Summable fun p : {p : Fin 5 → Fin d → ℤ // ∑ i, p i = k} ↦ ∏ i, cj j i (p.1 i) :=
      fun j _ ↦ (hY j).1 k
    have e : ∑ j, Bj j k =
        ∑' p : {p : Fin 5 → Fin d → ℤ // ∑ i, p i = k}, ∑ j, ∏ i, cj j i (p.1 i) :=
      (Summable.tsum_finsetSum hsj).symm
    rw [e, hB_def, ← tsum_mul_left, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun p ↦ ?_) ((hBsum k).mul_left _)
      ((summable_sum hsj).mul_left _)
    have hP := one_add_sqNorm_sum_rpow_le L (m := 5) (by norm_num) hs0 p.1
    rw [p.2] at hP
    simp only [Nat.cast_ofNat] at hP
    simp only [hcjprod, ← Finset.sum_mul]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hP (Finset.prod_nonneg fun i _ ↦ ha i _)
  -- conclusion: `∑_k ⟨k⟩^{2s} B(k)² ≤ 25^s · 5 ∑_j ‖B_j‖² ≤ (5^{s+1} S²)² ∏ T_i`
  have hE : ∀ k, (1 + sqNorm (freq L k)) ^ s * B k ^ 2 ≤
      (5 ^ s) ^ 2 * (5 * ∑ j, Bj j k ^ 2) := by
    intro k
    have hBk0 : 0 ≤ B k := tsum_nonneg fun p ↦ Finset.prod_nonneg fun i _ ↦ ha i _
    have h1 : (ω k * B k) ^ 2 ≤ (5 ^ s * ∑ j, Bj j k) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (hω0 k) hBk0) (hpt k) 2
    have h2 : (∑ j, Bj j k) ^ 2 ≤ 5 * ∑ j, Bj j k ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 5)))
        (f := fun j ↦ Bj j k)
      simpa using this
    calc (1 + sqNorm (freq L k)) ^ s * B k ^ 2 = (ω k * B k) ^ 2 := by rw [mul_pow, hω2]
      _ ≤ (5 ^ s * ∑ j, Bj j k) ^ 2 := h1
      _ = (5 ^ s) ^ 2 * (∑ j, Bj j k) ^ 2 := by ring
      _ ≤ (5 ^ s) ^ 2 * (5 * ∑ j, Bj j k ^ 2) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  have hEs : Summable fun k ↦ (5 ^ s) ^ 2 * (5 * ∑ j, Bj j k ^ 2) :=
    ((summable_sum fun j _ ↦ (hY j).2.1).mul_left 5).mul_left _
  have hsumm : Summable fun k ↦ (1 + sqNorm (freq L k)) ^ s * B k ^ 2 :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hw0 k) (sq_nonneg _)) hE hEs
  refine ⟨hsumm, ?_⟩
  calc ∑' k, (1 + sqNorm (freq L k)) ^ s * B k ^ 2
      ≤ ∑' k, (5 ^ s) ^ 2 * (5 * ∑ j, Bj j k ^ 2) := hsumm.tsum_le_tsum hE hEs
    _ = (5 ^ s) ^ 2 * (5 * ∑ j, ∑' k, Bj j k ^ 2) := by
        rw [tsum_mul_left, tsum_mul_left, Summable.tsum_finsetSum fun j _ ↦ (hY j).2.1]
    _ ≤ (5 ^ s) ^ 2 * (5 * ∑ _j : Fin 5, S ^ 4 * ∏ i, T i) := by
        gcongr with j _
        exact hBj j
    _ = (5 ^ (s + 1) * S ^ 2) ^ 2 * ∏ i, T i := by
        rw [Real.rpow_add_one (by norm_num : (5 : ℝ) ≠ 0)]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

section WienerLevel

variable {L : ℝ} [hL : Fact (0 < L)]

/-- The pointwise fibre bound for the operator of Definition 2.1, uniform in `t`:
`|Ĉ^{η,ι}(t,f)(k)| ≤ |ε| L^{-2d} ‖Q^η‖_∞ ∑_{k₁+⋯+k₅=k} ∏_i |f̂_i(k_i)|`. -/
theorem norm_fourierHat_signedOperator_le (ε : ℝ) (Q : Fin 2 → Multiplier d) (η : Fin 2)
    (ι : ℤˣ) (t : ℝ) (f : Fin 5 → WienerAlgebra d L) (k : Fin d → ℤ) :
    ‖fourierHat (signedOperator ε Q η ι t f) k‖ ≤
      |ε| / L ^ (2 * d) * ‖Q η‖ *
        ∑' p : {p : Fin 5 → Fin d → ℤ // ∑ i, p i = k}, ∏ i, ‖fourierHat (f i) (p.1 i)‖ := by
  have hprod : Summable fun p : Fin 5 → Fin d → ℤ ↦ ∏ i, ‖fourierHat (f i) (p i)‖ :=
    summable_prod_pi_of_nonneg 5 (fun i k ↦ ‖fourierHat (f i) k‖) (fun _ _ ↦ norm_nonneg _)
      fun i ↦ (WienerAlgebra.summable_fourierHat (f i)).norm
  have hfib : Summable fun p : {p : Fin 5 → Fin d → ℤ // ∑ i, p i = k} ↦
      ∏ i, ‖fourierHat (f i) (p.1 i)‖ := hprod.subtype _
  have hnorm : Summable fun p : {p : Fin 5 → Fin d → ℤ // ∑ i, p i = k} ↦
      ‖signedOperatorSummand Q η ι t f k p.1‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun p ↦ norm_signedOperatorSummand_le Q η ι t f k p.1) (hfib.mul_left ‖Q η‖)
  rw [fourierHat_signedOperator, signedOperatorCoeff, norm_mul,
    show ‖-(Complex.I * ((ι : ℤ) : ℂ) * ε) / (L : ℂ) ^ (2 * d)‖ = |ε| / L ^ (2 * d) from
      norm_signedOperatorPrefactor ε ι, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by have hL0 : 0 < L := hL.out; positivity)
  calc ‖∑' p : {p : Fin 5 → Fin d → ℤ // ∑ i, p i = k}, signedOperatorSummand Q η ι t f k p.1‖
      ≤ ∑' p : {p : Fin 5 → Fin d → ℤ // ∑ i, p i = k},
          ‖signedOperatorSummand Q η ι t f k p.1‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' p : {p : Fin 5 → Fin d → ℤ // ∑ i, p i = k}, ‖Q η‖ * ∏ i, ‖fourierHat (f i) (p.1 i)‖ :=
        hnorm.tsum_le_tsum (fun p ↦ norm_signedOperatorSummand_le Q η ι t f k p.1)
          (hfib.mul_left _)
    _ = ‖Q η‖ * ∑' p : {p : Fin 5 → Fin d → ℤ // ∑ i, p i = k},
          ∏ i, ‖fourierHat (f i) (p.1 i)‖ := tsum_mul_left

/-- **The weighted quintic bound on the Wiener algebra**: if `∑_k ⟨k⟩^{2s}|f̂_i(k)|² < ∞` for
every `i`, then the same holds for `C^{η,ι}(t,f)`, and
`∑_k ⟨k⟩^{2s}|Ĉ(k)|² ≤ K² ∏_i ∑_k ⟨k⟩^{2s}|f̂_i(k)|²` with
`K = 5^{s+1} (∑_k ⟨k⟩^{-2s})² L^{-2d} |ε| ‖Q^η‖_∞`. -/
theorem summable_and_tsum_signedOperator_le {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (ε : ℝ) (Q : Fin 2 → Multiplier d) (η : Fin 2) (ι : ℤˣ) (t : ℝ)
    (f : Fin 5 → WienerAlgebra d L)
    (hf : ∀ i, Summable fun n ↦ (1 + sqNorm (freq L n)) ^ s * ‖fourierHat (f i) n‖ ^ 2) :
    (Summable fun n ↦
        (1 + sqNorm (freq L n)) ^ s * ‖fourierHat (signedOperator ε Q η ι t f) n‖ ^ 2) ∧
      ∑' n, (1 + sqNorm (freq L n)) ^ s * ‖fourierHat (signedOperator ε Q η ι t f) n‖ ^ 2 ≤
        (5 ^ (s + 1) * (∑' n : Fin d → ℤ, (1 + sqNorm (freq L n)) ^ (-s)) ^ 2 / L ^ (2 * d) *
          |ε| * ‖Q η‖) ^ 2 *
          ∏ i, ∑' n, (1 + sqNorm (freq L n)) ^ s * ‖fourierHat (f i) n‖ ^ 2 := by
  have hL0 : 0 < L := hL.out
  set S := ∑' n : Fin d → ℤ, (1 + sqNorm (freq L n)) ^ (-s) with hS_def
  set a : Fin 5 → (Fin d → ℤ) → ℝ := fun i k ↦ ‖fourierHat (f i) k‖ with ha_def
  obtain ⟨hconvS, hconv⟩ := summable_and_tsum_weighted_conv_sq_le hL0 hs a
    (fun _ _ ↦ norm_nonneg _) hf
  set B : (Fin d → ℤ) → ℝ := fun k ↦
    ∑' p : {p : Fin 5 → Fin d → ℤ // ∑ i, p i = k}, ∏ i, a i (p.1 i) with hB_def
  set c := |ε| / L ^ (2 * d) * ‖Q η‖ with hc_def
  have hw0 : ∀ k : Fin d → ℤ, 0 ≤ (1 + sqNorm (freq L k)) ^ s :=
    fun k ↦ (Real.rpow_pos_of_pos (one_add_sqNorm_pos _) _).le
  have hpt : ∀ k, (1 + sqNorm (freq L k)) ^ s *
      ‖fourierHat (signedOperator ε Q η ι t f) k‖ ^ 2 ≤
        c ^ 2 * ((1 + sqNorm (freq L k)) ^ s * B k ^ 2) := by
    intro k
    have h2 : ‖fourierHat (signedOperator ε Q η ι t f) k‖ ^ 2 ≤ (c * B k) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_fourierHat_signedOperator_le ε Q η ι t f k) 2
    calc (1 + sqNorm (freq L k)) ^ s * ‖fourierHat (signedOperator ε Q η ι t f) k‖ ^ 2
        ≤ (1 + sqNorm (freq L k)) ^ s * (c * B k) ^ 2 := mul_le_mul_of_nonneg_left h2 (hw0 k)
      _ = c ^ 2 * ((1 + sqNorm (freq L k)) ^ s * B k ^ 2) := by ring
  have hsumm : Summable fun n ↦
      (1 + sqNorm (freq L n)) ^ s * ‖fourierHat (signedOperator ε Q η ι t f) n‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hw0 k) (sq_nonneg _)) hpt
      (hconvS.mul_left _)
  refine ⟨hsumm, ?_⟩
  calc ∑' n, (1 + sqNorm (freq L n)) ^ s * ‖fourierHat (signedOperator ε Q η ι t f) n‖ ^ 2
      ≤ ∑' k, c ^ 2 * ((1 + sqNorm (freq L k)) ^ s * B k ^ 2) :=
        hsumm.tsum_le_tsum hpt (hconvS.mul_left _)
    _ = c ^ 2 * ∑' k, (1 + sqNorm (freq L k)) ^ s * B k ^ 2 := tsum_mul_left
    _ ≤ c ^ 2 * ((5 ^ (s + 1) * S ^ 2) ^ 2 *
          ∏ i, ∑' k, (1 + sqNorm (freq L k)) ^ s * a i k ^ 2) :=
        mul_le_mul_of_nonneg_left hconv (sq_nonneg _)
    _ = (5 ^ (s + 1) * S ^ 2 / L ^ (2 * d) * |ε| * ‖Q η‖) ^ 2 *
          ∏ i, ∑' n, (1 + sqNorm (freq L n)) ^ s * ‖fourierHat (f i) n‖ ^ 2 := by
        rw [hc_def]
        ring

/-- **Trigonometric polynomials**: a trigonometric polynomial (finitely many nonzero modes)
has `∑_k ⟨k⟩^{2s}|f̂(k)|² < ∞`, for every real `s`. -/
theorem summable_weighted_sq_of_finite_support (s : ℝ) (f : WienerAlgebra d L)
    (S : Finset (Fin d → ℤ)) (hS : ∀ n ∉ S, fourierHat f n = 0) :
    Summable fun n ↦ (1 + sqNorm (freq L n)) ^ s * ‖fourierHat f n‖ ^ 2 :=
  summable_of_ne_finset_zero (s := S) fun n hn ↦ by simp [hS n hn]

end WienerLevel

/-! ### The space -/

/-- **The Sobolev space `H^s(𝕋_L^d)` for `s > d/2`.**

An element is a continuous function `f` on `𝕋_L^d = (ℝ/2πLℤ)^d` with summable Fourier
transform (an element of the Wiener algebra `A(𝕋_L^d)`) such that
`‖f‖²_{H^s} = ∑_{k ∈ ℤ_L^d} ⟨k⟩^{2s} |f̂(k)|² < ∞`, where `⟨k⟩^{2s} = (1 + |k|²)^s`,
`k = freq L n = n/L` and `f̂(k) = L^{-d/2} ∫ f(x) e^{ik·x} dx` (`Torus.fourierHat`).

For `s > d/2` every `H^s` class has exactly one continuous representative and it lies in `A`
(by Cauchy–Schwarz the Fourier coefficients are summable), so the carrier is all of
`H^s(𝕋_L^d)`. The proof `hs` of `s > d/2` is a
parameter of the type: for `d ≥ 1` and `0 ≤ s ≤ d/2` the same set would be the proper subset
`A ∩ H^s` of `H^s`. The `L²` classes are taken for the Haar probability measure; they coincide with
the classes for `dx = torusMeasure d L = L^d • haarTorus d L`. -/
structure Sobolev (d : ℕ) (L s : ℝ) [Fact (0 < L)] (hs : (d : ℝ) / 2 < s) where
  /-- The function, as an element of the Wiener algebra `A(𝕋_L^d)`. -/
  toWiener : WienerAlgebra d L
  /-- `∑_{k ∈ ℤ_L^d} ⟨k⟩^{2s} |f̂(k)|² < ∞` (the summand of `hsNormSq`). -/
  summable_weighted_sq :
    Summable fun n : Fin d → ℤ ↦ (1 + sqNorm (freq L n)) ^ s * ‖fourierHat toWiener n‖ ^ 2

namespace Sobolev

variable {L : ℝ} [hL : Fact (0 < L)] {s : ℝ} {hs : (d : ℝ) / 2 < s}

instance : FunLike (Sobolev d L s hs) (Torus d L) ℂ where
  coe u := u.toWiener
  coe_injective u v h := by
    cases u; cases v
    congr
    exact DFunLike.coe_injective h

/-- Elements of `H^s(𝕋_L^d)`, `s > d/2`, are continuous functions; in particular the paper's
Fourier transform `Torus.fourierHat` applies to them directly. -/
instance : ContinuousMapClass (Sobolev d L s hs) (Torus d L) ℂ where
  map_continuous u := u.toWiener.continuous

@[simp]
theorem coe_toWiener (u : Sobolev d L s hs) : ⇑u.toWiener = ⇑u := rfl

@[simp]
theorem fourierHat_toWiener (u : Sobolev d L s hs) : fourierHat u.toWiener = fourierHat u := rfl

theorem toWiener_injective :
    Function.Injective (toWiener : Sobolev d L s hs → WienerAlgebra d L) := by
  intro u v h
  cases u; cases v
  congr

@[ext]
theorem ext {u v : Sobolev d L s hs} (h : ∀ x, u x = v x) : u = v :=
  DFunLike.ext _ _ h

theorem ext_fourierHat {u v : Sobolev d L s hs} (h : fourierHat u = fourierHat v) : u = v :=
  toWiener_injective (WienerAlgebra.ext_fourierHat h)

/-! #### Linear structure (pointwise, as in `A`) -/

omit hL in
private theorem norm_weight (n : Fin d → ℤ) (r : ℝ) :
    ‖(((1 + sqNorm (freq L n)) ^ r : ℝ) : ℂ)‖ = (1 + sqNorm (freq L n)) ^ r := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos (one_add_sqNorm_pos _) _).le]

omit hL in
private theorem norm_weighted_sq (a : (Fin d → ℤ) → ℂ) (n : Fin d → ℤ) :
    ‖(((1 + sqNorm (freq L n)) ^ (s / 2) : ℝ) : ℂ) * a n‖ ^ 2 =
      (1 + sqNorm (freq L n)) ^ s * ‖a n‖ ^ 2 := by
  rw [norm_mul, mul_pow, norm_weight, one_add_sqNorm_rpow_half_sq]

omit hL in
theorem memℓp_weighted_iff (a : (Fin d → ℤ) → ℂ) :
    Memℓp (fun n ↦ (((1 + sqNorm (freq L n)) ^ (s / 2) : ℝ) : ℂ) * a n) 2 ↔
      Summable fun n ↦ (1 + sqNorm (freq L n)) ^ s * ‖a n‖ ^ 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_weighted_sq]

theorem memℓp_weighted (u : Sobolev d L s hs) :
    Memℓp (fun n ↦ (((1 + sqNorm (freq L n)) ^ (s / 2) : ℝ) : ℂ) * fourierHat u n) 2 :=
  (memℓp_weighted_iff _).2 u.summable_weighted_sq

private theorem fourierHat_wiener_zero : fourierHat (0 : WienerAlgebra d L) = 0 :=
  funext fun n ↦ (WienerAlgebra.fourierHatLM n).map_zero

private theorem fourierHat_wiener_neg (f : WienerAlgebra d L) : fourierHat (-f) = -fourierHat f :=
  funext fun n ↦ (WienerAlgebra.fourierHatLM n).map_neg f

instance : Zero (Sobolev d L s hs) where
  zero := ⟨0, by simp [fourierHat_wiener_zero]⟩

instance : Add (Sobolev d L s hs) where
  add u v := ⟨u.toWiener + v.toWiener, (memℓp_weighted_iff _).1 (by
    convert u.memℓp_weighted.add v.memℓp_weighted using 1
    funext n
    simp [WienerAlgebra.fourierHat_add, mul_add])⟩

instance : Neg (Sobolev d L s hs) where
  neg u := ⟨-u.toWiener, (memℓp_weighted_iff _).1 (by
    convert u.memℓp_weighted.neg using 1
    funext n
    simp [fourierHat_wiener_neg])⟩

instance : Sub (Sobolev d L s hs) where
  sub u v := ⟨u.toWiener - v.toWiener, (memℓp_weighted_iff _).1 (by
    convert u.memℓp_weighted.sub v.memℓp_weighted using 1
    funext n
    simp [WienerAlgebra.fourierHat_sub, mul_sub])⟩

instance : SMul ℂ (Sobolev d L s hs) where
  smul c u := ⟨c • u.toWiener, (memℓp_weighted_iff _).1 (by
    convert u.memℓp_weighted.const_smul c using 1
    funext n
    simp only [WienerAlgebra.fourierHat_smul, Pi.smul_apply, smul_eq_mul, fourierHat_toWiener]
    ring)⟩

instance : SMul ℕ (Sobolev d L s hs) where
  smul k u := ⟨k • u.toWiener, (memℓp_weighted_iff _).1 (by
    convert u.memℓp_weighted.const_smul (k : ℂ) using 1
    funext n
    rw [← Nat.cast_smul_eq_nsmul ℂ]
    simp only [WienerAlgebra.fourierHat_smul, Pi.smul_apply, smul_eq_mul, fourierHat_toWiener]
    ring)⟩

instance : SMul ℤ (Sobolev d L s hs) where
  smul k u := ⟨k • u.toWiener, (memℓp_weighted_iff _).1 (by
    convert u.memℓp_weighted.const_smul (k : ℂ) using 1
    funext n
    rw [← Int.cast_smul_eq_zsmul ℂ]
    simp only [WienerAlgebra.fourierHat_smul, Pi.smul_apply, smul_eq_mul, fourierHat_toWiener]
    ring)⟩

@[simp] theorem toWiener_zero : (0 : Sobolev d L s hs).toWiener = 0 := rfl
@[simp] theorem toWiener_add (u v : Sobolev d L s hs) :
    (u + v).toWiener = u.toWiener + v.toWiener := rfl
@[simp] theorem toWiener_neg (u : Sobolev d L s hs) : (-u).toWiener = -u.toWiener := rfl
@[simp] theorem toWiener_sub (u v : Sobolev d L s hs) :
    (u - v).toWiener = u.toWiener - v.toWiener := rfl
@[simp] theorem toWiener_smul (c : ℂ) (u : Sobolev d L s hs) :
    (c • u).toWiener = c • u.toWiener := rfl

instance : AddCommGroup (Sobolev d L s hs) :=
  toWiener_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℂ (Sobolev d L s hs) :=
  toWiener_injective.module ℂ (AddMonoidHom.mk' toWiener fun _ _ ↦ rfl) fun _ _ ↦ rfl

/-- The inclusion `H^s ⊆ A(𝕋_L^d)` as a linear map. -/
def toWienerₗ : Sobolev d L s hs →ₗ[ℂ] WienerAlgebra d L where
  toFun := toWiener
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem fourierHat_add (u v : Sobolev d L s hs) :
    fourierHat (u + v) = fourierHat u + fourierHat v :=
  WienerAlgebra.fourierHat_add u.toWiener v.toWiener

theorem fourierHat_smul (c : ℂ) (u : Sobolev d L s hs) :
    fourierHat (c • u) = c • fourierHat u :=
  WienerAlgebra.fourierHat_smul c u.toWiener

theorem fourierHat_sub (u v : Sobolev d L s hs) :
    fourierHat (u - v) = fourierHat u - fourierHat v :=
  WienerAlgebra.fourierHat_sub u.toWiener v.toWiener

/-! #### The norm: `H^s ≅ ℓ²(ℤ^d)`, `u ↦ (⟨k⟩^s û(k))_k` -/

/-- The weighted Fourier coefficients `u ↦ (⟨k⟩^s û(k))_{k ∈ ℤ_L^d} ∈ ℓ²(ℤ^d)`,
`⟨k⟩^s = (1 + |k|²)^{s/2}`; the norm and inner product of `H^s` are induced by it. -/
def toEll2ₗ : Sobolev d L s hs →ₗ[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2 where
  toFun u := ⟨fun n ↦ (((1 + sqNorm (freq L n)) ^ (s / 2) : ℝ) : ℂ) * fourierHat u n,
    u.memℓp_weighted⟩
  map_add' u v := lp.ext (funext fun n ↦ by
    simp only [fourierHat_add, Pi.add_apply, mul_add]
    rfl)
  map_smul' c u := lp.ext (funext fun n ↦ by
    simp only [fourierHat_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    change _ = c * ((((1 + sqNorm (freq L n)) ^ (s / 2) : ℝ) : ℂ) * fourierHat u n)
    ring)

@[simp]
theorem toEll2ₗ_apply (u : Sobolev d L s hs) (n : Fin d → ℤ) :
    toEll2ₗ u n = (((1 + sqNorm (freq L n)) ^ (s / 2) : ℝ) : ℂ) * fourierHat u n := rfl

theorem toEll2ₗ_injective : Function.Injective (toEll2ₗ : Sobolev d L s hs →ₗ[ℂ] _) := by
  intro u v h
  refine ext_fourierHat (funext fun n ↦ ?_)
  have h' := congrArg (fun c : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 ↦ c n) h
  simp only [toEll2ₗ_apply] at h'
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr
    (Real.rpow_pos_of_pos (one_add_sqNorm_pos _) _).ne') h'

/-- **The `H^s` norm** `‖u‖_{H^s} = (∑_{k ∈ ℤ_L^d} ⟨k⟩^{2s} |û(k)|²)^{1/2}` (`norm_sq_eq_tsum`). -/
instance : NormedAddCommGroup (Sobolev d L s hs) :=
  NormedAddCommGroup.induced (Sobolev d L s hs) (lp (fun _ : Fin d → ℤ ↦ ℂ) 2) toEll2ₗ
    toEll2ₗ_injective

/-- **The `H^s` inner product** `⟪u, v⟫ = ∑_k ⟨k⟩^{2s} \overline{û(k)} v̂(k)`; it also provides
the `NormedSpace ℂ` structure (one instance path). -/
instance : InnerProductSpace ℂ (Sobolev d L s hs) :=
  InnerProductSpace.induced (toEll2ₗ (d := d) (L := L) (s := s) (hs := hs))

theorem norm_toEll2ₗ (u : Sobolev d L s hs) : ‖toEll2ₗ u‖ = ‖u‖ := rfl

/-- **The squared norm**: `‖u‖²_{H^s} = ∑_{k ∈ ℤ_L^d} ⟨k⟩^{2s} |û(k)|²`. -/
theorem norm_sq_eq_tsum (u : Sobolev d L s hs) :
    ‖u‖ ^ 2 = ∑' n, (1 + sqNorm (freq L n)) ^ s * ‖fourierHat u n‖ ^ 2 := by
  rw [← norm_toEll2ₗ]
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (toEll2ₗ u)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  rw [h]
  exact tsum_congr fun n ↦ norm_weighted_sq _ n

/-- `|û(k)| ≤ ‖u‖_{H^s}` (uses `⟨k⟩ ≥ 1` and `s ≥ 0`; the paper uses the weighted form
`⟨k⟩^s |û(k)| ≤ ‖u‖_{H^s}` in Section 5.4). -/
theorem norm_fourierHat_le (u : Sobolev d L s hs) (n : Fin d → ℤ) :
    ‖fourierHat u n‖ ≤ ‖u‖ := by
  have hs0 : 0 ≤ s := le_trans (by positivity) hs.le
  calc ‖fourierHat u n‖ ≤ ‖toEll2ₗ u n‖ := by
        rw [toEll2ₗ_apply, norm_mul, norm_weight]
        refine le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow ?_ (by positivity))
        linarith [sqNorm_nonneg (freq L n)]
    _ ≤ ‖u‖ := lp.norm_apply_le_norm (by norm_num) _ n

/-- `u ↦ û(k)` as a continuous linear functional on `H^s`. -/
def fourierHatCLM (n : Fin d → ℤ) : Sobolev d L s hs →L[ℂ] ℂ :=
  ((WienerAlgebra.fourierHatLM n).comp toWienerₗ).mkContinuous 1 fun u ↦ by
    rw [one_mul]
    exact norm_fourierHat_le u n

@[simp]
theorem fourierHatCLM_apply (n : Fin d → ℤ) (u : Sobolev d L s hs) :
    fourierHatCLM n u = fourierHat u n := rfl

/-! #### The embedding `H^s ↪ A(𝕋_L^d)` -/

/-- **The `ℓ¹` bound** (the first inequality of eq. (3.41)):
`∑_{k ∈ ℤ_L^d} |û(k)| ≤ (∑_{k ∈ ℤ_L^d} ⟨k⟩^{-2s})^{1/2} ‖u‖_{H^s}`. -/
theorem tsum_norm_fourierHat_le (u : Sobolev d L s hs) :
    ∑' n, ‖fourierHat u n‖ ≤
      Real.sqrt (∑' n : Fin d → ℤ, (1 + sqNorm (freq L n)) ^ (-s)) * ‖u‖ := by
  have h := (summable_norm_and_tsum_norm_le (c := fourierHat u) hL.out hs
    u.summable_weighted_sq).2
  rwa [← norm_sq_eq_tsum, Real.sqrt_sq (norm_nonneg _)] at h

/-- The Wiener norm `‖f‖_A = L^{-d/2} ∑_k |f̂(k)|` is controlled by the `H^s` norm. -/
theorem norm_toWiener_le (u : Sobolev d L s hs) :
    ‖u.toWiener‖ ≤ (halfPow d L)⁻¹ *
      Real.sqrt (∑' n : Fin d → ℤ, (1 + sqNorm (freq L n)) ^ (-s)) * ‖u‖ := by
  rw [WienerAlgebra.norm_eq_tsum_fourierHat, mul_assoc]
  exact mul_le_mul_of_nonneg_left (tsum_norm_fourierHat_le u) (inv_nonneg.mpr halfPow_pos.le)

/-- The continuous linear inclusion `H^s(𝕋_L^d) ↪ A(𝕋_L^d)`, `s > d/2`. -/
def toWienerCLM : Sobolev d L s hs →L[ℂ] WienerAlgebra d L :=
  toWienerₗ.mkContinuous _ norm_toWiener_le

@[simp]
theorem toWienerCLM_apply (u : Sobolev d L s hs) : toWienerCLM u = u.toWiener := rfl

theorem continuous_toWiener : Continuous (toWiener : Sobolev d L s hs → WienerAlgebra d L) :=
  toWienerCLM.continuous

end Sobolev

/-- **Eq. (3.41)**, for every box size `L ≥ 1` of the paper, i.e. `1 ≤ 2πL` at the library's box
`L`: `∑_k |û(k)| ≤ C L^{d/2} ‖u‖_{H^s}` with `C = C(d, s)`. -/
theorem Sobolev.exists_tsum_norm_fourierHat_le {s : ℝ} (hs : (d : ℝ) / 2 < s) :
    ∃ C > (0 : ℝ), ∀ (L : ℝ) [Fact (0 < L)], 1 ≤ 2 * Real.pi * L → ∀ u : Sobolev d L s hs,
      ∑' n, ‖fourierHat u n‖ ≤ C * L ^ ((d : ℝ) / 2) * ‖u‖ := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_tsum_one_add_sqNorm_rpow_neg_le (d := d) hs (L₀ := 1 / (2 * Real.pi)) (by positivity)
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC0, fun L _ hL1 u ↦ ?_⟩
  refine (Sobolev.tsum_norm_fourierHat_le u).trans ?_
  have hLL : 1 / (2 * Real.pi) ≤ L := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hLL
  have h1 : Real.sqrt (∑' n : Fin d → ℤ, (1 + sqNorm (freq L n)) ^ (-s)) ≤
      Real.sqrt C * L ^ ((d : ℝ) / 2) := by
    calc _ ≤ Real.sqrt (C * L ^ d) := Real.sqrt_le_sqrt (hC L hLL)
      _ = Real.sqrt C * L ^ ((d : ℝ) / 2) := by
        rw [Real.sqrt_mul hC0.le, Real.sqrt_eq_rpow (L ^ d), ← Real.rpow_natCast,
          ← Real.rpow_mul hL0.le]
        ring_nf
  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

namespace Sobolev

variable {L : ℝ} [hL : Fact (0 < L)] {s : ℝ} {hs : (d : ℝ) / 2 < s}

/-! #### Construction from Fourier coefficients; completeness -/

/-- The element of `H^s(𝕋_L^d)` whose Fourier transform is `c`, for any `c` with
`∑_k ⟨k⟩^{2s} |c(k)|² < ∞` (`WienerAlgebra.existsUnique_fourierHat_eq`). -/
def ofCoeff (c : (Fin d → ℤ) → ℂ)
    (hc : Summable fun n ↦ (1 + sqNorm (freq L n)) ^ s * ‖c n‖ ^ 2) : Sobolev d L s hs where
  toWiener := (WienerAlgebra.existsUnique_fourierHat_eq
    (summable_norm_and_tsum_norm_le hL.out hs hc).1.of_norm).exists.choose
  summable_weighted_sq := by
    rw [(WienerAlgebra.existsUnique_fourierHat_eq
      (summable_norm_and_tsum_norm_le hL.out hs hc).1.of_norm).exists.choose_spec]
    exact hc

@[simp]
theorem fourierHat_ofCoeff (c : (Fin d → ℤ) → ℂ)
    (hc : Summable fun n ↦ (1 + sqNorm (freq L n)) ^ s * ‖c n‖ ^ 2) :
    fourierHat (ofCoeff (hs := hs) c hc) = c :=
  (WienerAlgebra.existsUnique_fourierHat_eq
    (summable_norm_and_tsum_norm_le hL.out hs hc).1.of_norm).exists.choose_spec

omit hL in
theorem summable_ofEll2 (c : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) :
    Summable fun n ↦ (1 + sqNorm (freq L n)) ^ s *
      ‖(((1 + sqNorm (freq L n)) ^ (-s / 2) : ℝ) : ℂ) * c n‖ ^ 2 := by
  have hc : Summable fun n ↦ ‖c n‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp c).summable (by norm_num)
  refine hc.congr fun n ↦ ?_
  have hw := one_add_sqNorm_pos (freq L n)
  rw [norm_mul, mul_pow, norm_weight, one_add_sqNorm_rpow_half_sq, ← mul_assoc,
    ← Real.rpow_add hw, add_neg_cancel, Real.rpow_zero, one_mul]

theorem toEll2ₗ_ofCoeff (c : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) :
    toEll2ₗ (ofCoeff (L := L) (hs := hs) _ (summable_ofEll2 (L := L) (s := s) c)) = c := by
  refine lp.ext (funext fun n ↦ ?_)
  change (((1 + sqNorm (freq L n)) ^ (s / 2) : ℝ) : ℂ) * fourierHat (ofCoeff _ _) n = c n
  rw [fourierHat_ofCoeff, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.rpow_add (one_add_sqNorm_pos _)]
  ring_nf
  simp

/-- `H^s(𝕋_L^d) ≃ₗᵢ ℓ²(ℤ^d)`, `u ↦ (⟨k⟩^s û(k))_k`. -/
def toEll2ₗᵢ : Sobolev d L s hs ≃ₗᵢ[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2 where
  __ := toEll2ₗ
  invFun c := ofCoeff _ (summable_ofEll2 c)
  left_inv _ := toEll2ₗ_injective (toEll2ₗ_ofCoeff _)
  right_inv := toEll2ₗ_ofCoeff
  norm_map' _ := rfl

@[simp]
theorem toEll2ₗᵢ_apply (u : Sobolev d L s hs) : toEll2ₗᵢ u = toEll2ₗ u := rfl

/-- `H^s(𝕋_L^d)` is complete (a Hilbert space). -/
instance : CompleteSpace (Sobolev d L s hs) :=
  (toEll2ₗᵢ (d := d) (L := L) (s := s) (hs := hs)).toIsometryEquiv.completeSpace

/-- Time integrals commute with the embedding into `A`. -/
theorem toWiener_intervalIntegral {F : ℝ → Sobolev d L s hs} {a b : ℝ}
    (hF : IntervalIntegrable F volume a b) :
    (∫ τ in a..b, F τ).toWiener = ∫ τ in a..b, (F τ).toWiener :=
  (toWienerCLM.intervalIntegral_comp_comm hF).symm

/-- Time integrals commute with each Fourier mode. -/
theorem fourierHat_intervalIntegral {F : ℝ → Sobolev d L s hs} {a b : ℝ}
    (hF : IntervalIntegrable F volume a b) (n : Fin d → ℤ) :
    fourierHat (∫ τ in a..b, F τ) n = ∫ τ in a..b, fourierHat (F τ) n :=
  ((fourierHatCLM n).intervalIntegral_comp_comm hF).symm

/-- The space `𝒳² = 𝒞([0,T], H^s)²` of Section 3.5 (there `T = δε^{-1}`) is a real Banach
space. -/
example (T : ℝ) : CompleteSpace (Fin 2 → C(Set.Icc (0 : ℝ) T, Sobolev d L s hs)) :=
  inferInstance

example (T : ℝ) : NormedSpace ℝ (Fin 2 → C(Set.Icc (0 : ℝ) T, Sobolev d L s hs)) :=
  inferInstance

/-- Closed balls of `𝒳²` are complete (the ball `𝒵` of Proposition 3.26 is one). -/
example (T r : ℝ) (v : Fin 2 → C(Set.Icc (0 : ℝ) T, Sobolev d L s hs)) :
    CompleteSpace (Metric.closedBall v r) :=
  Metric.isClosed_closedBall.completeSpace_coe

/-! #### Conjugation -/

/-- Complex conjugation on `H^s`: `\widehat{\bar u}(k) = \overline{û(-k)}`. -/
def conjugate (u : Sobolev d L s hs) : Sobolev d L s hs where
  toWiener := WienerAlgebra.conjugate u.toWiener
  summable_weighted_sq := by
    refine ((Equiv.neg (Fin d → ℤ)).summable_iff.mpr u.summable_weighted_sq).congr fun n ↦ ?_
    simp [WienerAlgebra.fourierHat_conj, freq_neg]

@[simp]
theorem toWiener_conjugate (u : Sobolev d L s hs) :
    (conjugate u).toWiener = WienerAlgebra.conjugate u.toWiener := rfl

theorem fourierHat_conjugate (u : Sobolev d L s hs) (n : Fin d → ℤ) :
    fourierHat (conjugate u) n = conj (fourierHat u (-n)) :=
  WienerAlgebra.fourierHat_conj u.toWiener n

theorem norm_conjugate (u : Sobolev d L s hs) : ‖conjugate u‖ = ‖u‖ := by
  have h : ‖conjugate u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_sq_eq_tsum, norm_sq_eq_tsum, ← (Equiv.neg (Fin d → ℤ)).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    simp [fourierHat_conjugate, freq_neg]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

/-- Complex conjugation as a real-linear isometric involution of `H^s`. -/
def conjₗᵢ : Sobolev d L s hs ≃ₗᵢ[ℝ] Sobolev d L s hs where
  toFun := conjugate
  invFun := conjugate
  map_add' u v := toWiener_injective (WienerAlgebra.conjₗᵢ.map_add u.toWiener v.toWiener)
  map_smul' r u := toWiener_injective (WienerAlgebra.conjₗᵢ.map_smul r u.toWiener)
  left_inv u := toWiener_injective (WienerAlgebra.conjugate_conjugate u.toWiener)
  right_inv u := toWiener_injective (WienerAlgebra.conjugate_conjugate u.toWiener)
  norm_map' := norm_conjugate

/-! #### The quintic operator `C^{η,ι}` on `H^s` -/

section Quintic

variable (ε : ℝ) (Q : Fin 2 → Multiplier d) (η : Fin 2) (ι : ℤˣ) (t : ℝ)

/-- The quintic operator `C^{η,ι}(t, u₁,…,u₅)` of Definition 2.1 (the paper's `C_η^ι`) on
`H^s(𝕋_L^d)`, `s > d/2`: the Wiener-algebra operator `signedOperator` applied to the `u_i`
(`toWiener_signedOperatorHs` is `rfl`). -/
def signedOperatorHs (f : Fin 5 → Sobolev d L s hs) : Sobolev d L s hs where
  toWiener := signedOperator ε Q η ι t fun i ↦ (f i).toWiener
  summable_weighted_sq := (summable_and_tsum_signedOperator_le hs ε Q η ι t _
    fun i ↦ (f i).summable_weighted_sq).1

/-- **Agreement**: on `H^s`, `C^{η,ι}` is the Wiener-algebra operator. -/
@[simp]
theorem toWiener_signedOperatorHs (f : Fin 5 → Sobolev d L s hs) :
    (signedOperatorHs ε Q η ι t f).toWiener = signedOperator ε Q η ι t fun i ↦ (f i).toWiener :=
  rfl

/-- The Fourier coefficients of `C^{η,ι}` on `H^s`, as prescribed in Definition 2.1. -/
theorem fourierHat_signedOperatorHs (f : Fin 5 → Sobolev d L s hs) :
    fourierHat (signedOperatorHs ε Q η ι t f) =
      signedOperatorCoeff ε Q η ι t fun i ↦ (f i).toWiener :=
  fourierHat_signedOperator Q η ι t _ ε

/-- **Quintic bound with explicit `L`-dependence** (the estimate behind eq. (3.42)):
`‖C^{η,ι}(t,u)‖_{H^s} ≤ 5^{s+1} (∑_k ⟨k⟩^{-2s})² L^{-2d} |ε| ‖Q^η‖_∞ ∏_i ‖u_i‖_{H^s}`. -/
theorem norm_signedOperatorHs_le (f : Fin 5 → Sobolev d L s hs) :
    ‖signedOperatorHs ε Q η ι t f‖ ≤
      5 ^ (s + 1) * (∑' n : Fin d → ℤ, (1 + sqNorm (freq L n)) ^ (-s)) ^ 2 / L ^ (2 * d) *
        |ε| * ‖Q η‖ * ∏ i, ‖f i‖ := by
  set K := 5 ^ (s + 1) * (∑' n : Fin d → ℤ, (1 + sqNorm (freq L n)) ^ (-s)) ^ 2 /
    L ^ (2 * d) * |ε| * ‖Q η‖ with hK
  have hK0 : 0 ≤ K := by
    have hL0 : 0 < L := hL.out
    have : 0 ≤ ∑' n : Fin d → ℤ, (1 + sqNorm (freq L n)) ^ (-s) :=
      tsum_nonneg fun n ↦ (Real.rpow_pos_of_pos (one_add_sqNorm_pos _) _).le
    positivity
  have h := (summable_and_tsum_signedOperator_le hs ε Q η ι t (fun i ↦ (f i).toWiener)
    fun i ↦ (f i).summable_weighted_sq).2
  change ∑' n, (1 + sqNorm (freq L n)) ^ s *
      ‖fourierHat (signedOperatorHs ε Q η ι t f) n‖ ^ 2 ≤
    K ^ 2 * ∏ i, ∑' n, (1 + sqNorm (freq L n)) ^ s * ‖fourierHat (f i) n‖ ^ 2 at h
  rw [← norm_sq_eq_tsum] at h
  simp only [← norm_sq_eq_tsum] at h
  rw [Finset.prod_pow, ← mul_pow] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h

theorem signedOperatorHs_update_add [DecidableEq (Fin 5)] (f : Fin 5 → Sobolev d L s hs)
    (j : Fin 5) (g h : Sobolev d L s hs) :
    signedOperatorHs ε Q η ι t (Function.update f j (g + h)) =
      signedOperatorHs ε Q η ι t (Function.update f j g) +
        signedOperatorHs ε Q η ι t (Function.update f j h) := by
  refine toWiener_injective ?_
  simp only [toWiener_signedOperatorHs, toWiener_add]
  have key : ∀ x : Sobolev d L s hs, (fun i ↦ (Function.update f j x i).toWiener) =
      Function.update (fun i ↦ (f i).toWiener) j x.toWiener := fun x ↦
    funext fun i ↦ Function.apply_update (fun _ ↦ toWiener) f j x i
  rw [key, key, key, toWiener_add]
  exact signedOperator_update_add ε Q η ι t _ j _ _

theorem signedOperatorHs_update_smul [DecidableEq (Fin 5)] (f : Fin 5 → Sobolev d L s hs)
    (j : Fin 5) (c : ℂ) (g : Sobolev d L s hs) :
    signedOperatorHs ε Q η ι t (Function.update f j (c • g)) =
      c • signedOperatorHs ε Q η ι t (Function.update f j g) := by
  refine toWiener_injective ?_
  simp only [toWiener_signedOperatorHs, toWiener_smul]
  have key : ∀ x : Sobolev d L s hs, (fun i ↦ (Function.update f j x i).toWiener) =
      Function.update (fun i ↦ (f i).toWiener) j x.toWiener := fun x ↦
    funext fun i ↦ Function.apply_update (fun _ ↦ toWiener) f j x i
  rw [key, key, toWiener_smul]
  exact signedOperator_update_smul ε Q η ι t _ j _ _

/-- `C^{η,ι}(t, ·)` as a continuous `ℂ`-multilinear map on `H^s`, with the explicit
bound `5^{s+1} (∑_k ⟨k⟩^{-2s})² L^{-2d} |ε| ‖Q^η‖_∞`. -/
def signedOperatorHsCML :
    ContinuousMultilinearMap ℂ (fun _ : Fin 5 ↦ Sobolev d L s hs) (Sobolev d L s hs) :=
  MultilinearMap.mkContinuous
    { toFun := signedOperatorHs ε Q η ι t
      map_update_add' := fun f j g h ↦ signedOperatorHs_update_add ε Q η ι t f j g h
      map_update_smul' := fun f j c g ↦ signedOperatorHs_update_smul ε Q η ι t f j c g }
    (5 ^ (s + 1) * (∑' n : Fin d → ℤ, (1 + sqNorm (freq L n)) ^ (-s)) ^ 2 / L ^ (2 * d) *
      |ε| * ‖Q η‖)
    (norm_signedOperatorHs_le ε Q η ι t)

@[simp]
theorem signedOperatorHsCML_apply (f : Fin 5 → Sobolev d L s hs) :
    signedOperatorHsCML ε Q η ι t f = signedOperatorHs ε Q η ι t f := rfl

end Quintic

/-! #### Continuity criteria -/

/-- **Continuity, finite support**: a family in `H^s` whose Fourier transforms vanish outside a
fixed finite set `S` and whose modes in `S` are continuous is continuous into `H^s`. -/
theorem continuous_of_finite_support {X : Type*} [TopologicalSpace X] {u : X → Sobolev d L s hs}
    (S : Finset (Fin d → ℤ)) (hS : ∀ x, ∀ n ∉ S, fourierHat (u x) n = 0)
    (hc : ∀ n ∈ S, Continuous fun x ↦ fourierHat (u x) n) : Continuous u := by
  have hG : ∀ x, toEll2ₗᵢ (u x) = ∑ n ∈ S,
      lp.single 2 n ((((1 + sqNorm (freq L n)) ^ (s / 2) : ℝ) : ℂ) * fourierHat (u x) n) := by
    intro x
    ext m
    rw [toEll2ₗᵢ_apply, toEll2ₗ_apply, lp.coeFn_sum, Finset.sum_apply]
    simp only [lp.single_apply, Pi.single_apply, Finset.sum_ite_eq]
    split_ifs with hm
    · rfl
    · rw [hS x m hm, mul_zero]
  have hcont : Continuous fun x ↦ toEll2ₗᵢ (u x) := by
    simp only [hG]
    refine continuous_finsetSum _ fun n hn ↦ ?_
    exact (lp.isometry_single (E := fun _ : Fin d → ℤ ↦ ℂ) (p := 2) n).continuous.comp
      (continuous_const.mul (hc n hn))
  exact (toEll2ₗᵢ (d := d) (L := L) (s := s) (hs := hs)).isometry.isUniformInducing.isInducing
    |>.continuous_iff.mpr hcont

/-- **Continuity, dominated form** (Tannery): continuous modes whose weighted squares are dominated,
uniformly in `x`, by a summable sequence give a continuous family in `H^s`. -/
theorem continuous_of_dominated {X : Type*} [TopologicalSpace X] {u : X → Sobolev d L s hs}
    (hc : ∀ n, Continuous fun x ↦ fourierHat (u x) n) {B : (Fin d → ℤ) → ℝ} (hB : Summable B)
    (hdom : ∀ x n, (1 + sqNorm (freq L n)) ^ s * ‖fourierHat (u x) n‖ ^ 2 ≤ B n) :
    Continuous u := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hw : ∀ n : Fin d → ℤ, 0 ≤ (1 + sqNorm (freq L n)) ^ s :=
    fun n ↦ (Real.rpow_pos_of_pos (one_add_sqNorm_pos _) _).le
  have hsq : Tendsto (fun x ↦ ‖u x - u x₀‖ ^ 2) (𝓝 x₀) (𝓝 0) := by
    have key : ∀ x, ‖u x - u x₀‖ ^ 2 = ∑' n, (1 + sqNorm (freq L n)) ^ s *
        ‖fourierHat (u x) n - fourierHat (u x₀) n‖ ^ 2 := fun x ↦ by
      rw [norm_sq_eq_tsum, fourierHat_sub]
      rfl
    simp_rw [key]
    have h := tendsto_tsum_of_dominated_convergence
      (f := fun x n ↦ (1 + sqNorm (freq L n)) ^ s *
        ‖fourierHat (u x) n - fourierHat (u x₀) n‖ ^ 2)
      (g := fun _ ↦ (0 : ℝ)) (𝓕 := 𝓝 x₀) (bound := fun n ↦ 4 * B n) (hB.mul_left 4)
      (fun n ↦ by
        have h1 : Continuous fun x ↦ (1 + sqNorm (freq L n)) ^ s *
            ‖fourierHat (u x) n - fourierHat (u x₀) n‖ ^ 2 := by
          have := hc n
          fun_prop
        simpa using h1.tendsto x₀)
      (Eventually.of_forall fun x n ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hw n) (sq_nonneg _))]
        have h2 : ‖fourierHat (u x) n - fourierHat (u x₀) n‖ ^ 2 ≤
            2 * ‖fourierHat (u x) n‖ ^ 2 + 2 * ‖fourierHat (u x₀) n‖ ^ 2 := by
          have := norm_sub_le (fourierHat (u x) n) (fourierHat (u x₀) n)
          nlinarith [norm_nonneg (fourierHat (u x) n - fourierHat (u x₀) n),
            norm_nonneg (fourierHat (u x) n), norm_nonneg (fourierHat (u x₀) n),
            sq_nonneg (‖fourierHat (u x) n‖ - ‖fourierHat (u x₀) n‖)]
        calc (1 + sqNorm (freq L n)) ^ s * ‖fourierHat (u x) n - fourierHat (u x₀) n‖ ^ 2
            ≤ (1 + sqNorm (freq L n)) ^ s *
                (2 * ‖fourierHat (u x) n‖ ^ 2 + 2 * ‖fourierHat (u x₀) n‖ ^ 2) :=
              mul_le_mul_of_nonneg_left h2 (hw n)
          _ = 2 * ((1 + sqNorm (freq L n)) ^ s * ‖fourierHat (u x) n‖ ^ 2) +
                2 * ((1 + sqNorm (freq L n)) ^ s * ‖fourierHat (u x₀) n‖ ^ 2) := by ring
          _ ≤ 2 * B n + 2 * B n := by gcongr <;> exact hdom _ n
          _ = 4 * B n := by ring)
    simpa using h
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  simp only [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun x ↦ ?_
  simp [Real.sqrt_sq (norm_nonneg _)]

/-- **Joint continuity**: `(t, u) ↦ C^{η,ι}(t, u)` is jointly continuous on `ℝ × (H^s)^5`. -/
theorem continuous_signedOperatorHs (ε : ℝ) (Q : Fin 2 → Multiplier d) (η : Fin 2) (ι : ℤˣ) :
    Continuous fun x : ℝ × (Fin 5 → Sobolev d L s hs) ↦ signedOperatorHs ε Q η ι x.1 x.2 := by
  have hL0 : 0 < L := hL.out
  -- each Fourier mode is a continuous functional on `A`
  have hmode : ∀ n, Continuous fun g : WienerAlgebra d L ↦ fourierHat g n := fun n ↦
    ((WienerAlgebra.fourierHatLM n).mkContinuous (halfPow d L) fun g ↦ by
      rw [WienerAlgebra.fourierHatLM_apply, ← WienerAlgebra.tsum_norm_fourierHat]
      exact (WienerAlgebra.summable_fourierHat g).norm.le_tsum n
        (fun m _ ↦ norm_nonneg _)).continuous
  -- continuity in time for fixed inputs (Tannery, with the `t`-independent majorant)
  have htime : ∀ f₀ : Fin 5 → Sobolev d L s hs,
      Continuous fun t ↦ signedOperatorHs ε Q η ι t f₀ := by
    intro f₀
    obtain ⟨hconvS, -⟩ := summable_and_tsum_weighted_conv_sq_le hL0 hs
      (fun i k ↦ ‖fourierHat (f₀ i) k‖) (fun _ _ ↦ norm_nonneg _)
      fun i ↦ (f₀ i).summable_weighted_sq
    refine continuous_of_dominated (fun n ↦ ?_) (hconvS.mul_left ((|ε| / L ^ (2 * d) * ‖Q η‖) ^ 2))
      fun t n ↦ ?_
    · exact (hmode n).comp (continuous_signedOperator_time ε Q η ι _)
    · have hw0 : 0 ≤ (1 + sqNorm (freq L n)) ^ s :=
        (Real.rpow_pos_of_pos (one_add_sqNorm_pos _) _).le
      have h2 := pow_le_pow_left₀ (norm_nonneg _)
        (norm_fourierHat_signedOperator_le ε Q η ι t (fun i ↦ (f₀ i).toWiener) n) 2
      change (1 + sqNorm (freq L n)) ^ s *
          ‖fourierHat (signedOperator ε Q η ι t fun i ↦ (f₀ i).toWiener) n‖ ^ 2 ≤ _
      calc (1 + sqNorm (freq L n)) ^ s *
            ‖fourierHat (signedOperator ε Q η ι t fun i ↦ (f₀ i).toWiener) n‖ ^ 2
          ≤ (1 + sqNorm (freq L n)) ^ s * (|ε| / L ^ (2 * d) * ‖Q η‖ *
              ∑' p : {p : Fin 5 → Fin d → ℤ // ∑ i, p i = n},
                ∏ i, ‖fourierHat (f₀ i).toWiener (p.1 i)‖) ^ 2 :=
            mul_le_mul_of_nonneg_left h2 hw0
        _ = _ := by
            simp only [fourierHat_toWiener]
            ring
  -- joint continuity: the multilinear bound is uniform in `t`
  set K := 5 ^ (s + 1) * (∑' n : Fin d → ℤ, (1 + sqNorm (freq L n)) ^ (-s)) ^ 2 /
    L ^ (2 * d) * |ε| * ‖Q η‖ with hK
  have hK0 : 0 ≤ K := by
    have : 0 ≤ ∑' n : Fin d → ℤ, (1 + sqNorm (freq L n)) ^ (-s) :=
      tsum_nonneg fun n ↦ (Real.rpow_pos_of_pos (one_add_sqNorm_pos _) _).le
    positivity
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, f₀⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have key : ∀ x : ℝ × (Fin 5 → Sobolev d L s hs),
      ‖signedOperatorHs ε Q η ι x.1 x.2 - signedOperatorHs ε Q η ι t₀ f₀‖ ≤
        K * 5 * max ‖x.2‖ ‖f₀‖ ^ 4 * ‖x.2 - f₀‖ +
          ‖signedOperatorHs ε Q η ι x.1 f₀ - signedOperatorHs ε Q η ι t₀ f₀‖ := by
    intro x
    have h := (signedOperatorHsCML ε Q η ι x.1).norm_image_sub_le x.2 f₀
    simp only [signedOperatorHsCML_apply, Fintype.card_fin, Nat.cast_ofNat] at h
    have hC : ‖signedOperatorHsCML (hs := hs) ε Q η ι x.1‖ ≤ K :=
      MultilinearMap.mkContinuous_norm_le _ hK0 _
    calc ‖signedOperatorHs ε Q η ι x.1 x.2 - signedOperatorHs ε Q η ι t₀ f₀‖
        = ‖(signedOperatorHs ε Q η ι x.1 x.2 - signedOperatorHs ε Q η ι x.1 f₀) +
            (signedOperatorHs ε Q η ι x.1 f₀ - signedOperatorHs ε Q η ι t₀ f₀)‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ ‖signedOperatorHs ε Q η ι x.1 x.2 - signedOperatorHs ε Q η ι x.1 f₀‖ +
            ‖signedOperatorHs ε Q η ι x.1 f₀ - signedOperatorHs ε Q η ι t₀ f₀‖ :=
          norm_add_le _ _
      _ ≤ _ := by
          gcongr
          exact h.trans (by gcongr)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) key ?_
  have h₁ : Tendsto (fun x : ℝ × (Fin 5 → Sobolev d L s hs) ↦
      K * 5 * max ‖x.2‖ ‖f₀‖ ^ 4 * ‖x.2 - f₀‖) (𝓝 (t₀, f₀)) (𝓝 0) := by
    have hc : Continuous fun x : ℝ × (Fin 5 → Sobolev d L s hs) ↦
        K * 5 * max ‖x.2‖ ‖f₀‖ ^ 4 * ‖x.2 - f₀‖ := by fun_prop
    simpa using hc.tendsto (t₀, f₀)
  have h₂ : Tendsto (fun x : ℝ × (Fin 5 → Sobolev d L s hs) ↦
      ‖signedOperatorHs ε Q η ι x.1 f₀ - signedOperatorHs ε Q η ι t₀ f₀‖) (𝓝 (t₀, f₀))
        (𝓝 0) := by
    have h := ((htime f₀).comp continuous_fst).tendsto (t₀, f₀)
    rw [tendsto_iff_norm_sub_tendsto_zero] at h
    exact h
  simpa using h₁.add h₂

/-! #### Trigonometric polynomials -/

/-- The trigonometric polynomial `x ↦ L^{-d/2} ∑_{k ∈ supp c} c(k) e^{-ik·x}` as an element of
`H^s`; its Fourier transform is `c` (`fourierHat_ofFinsupp`). -/
def ofFinsupp (c : (Fin d → ℤ) →₀ ℂ) : Sobolev d L s hs :=
  ofCoeff c (summable_of_ne_finset_zero (s := c.support) fun n hn ↦ by
    rw [Finsupp.notMem_support_iff.mp hn]
    simp)

@[simp]
theorem fourierHat_ofFinsupp (c : (Fin d → ℤ) →₀ ℂ) :
    fourierHat (ofFinsupp (hs := hs) (L := L) c) = ⇑c :=
  fourierHat_ofCoeff _ _

end Sobolev

/-- **The bound behind eq. (3.42)**, for every box size `L ≥ 1` of the paper, i.e. `1 ≤ 2πL` at
the library's box `L`, uniformly in `t`:
`‖C^{η,ι}(t, u₁,…,u₅)‖_{H^s} ≤ C |ε| ‖Q^η‖_∞ ∏_i ‖u_i‖_{H^s}` with `C = C(d, s)`. -/
theorem Sobolev.exists_norm_signedOperatorHs_le {s : ℝ} (hs : (d : ℝ) / 2 < s) :
    ∃ C > (0 : ℝ), ∀ (L : ℝ) [Fact (0 < L)], 1 ≤ 2 * Real.pi * L →
      ∀ (ε : ℝ) (Q : Fin 2 → Multiplier d) (η : Fin 2) (ι : ℤˣ) (t : ℝ)
        (f : Fin 5 → Sobolev d L s hs),
        ‖signedOperatorHs ε Q η ι t f‖ ≤ C * |ε| * ‖Q η‖ * ∏ i, ‖f i‖ := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_tsum_one_add_sqNorm_rpow_neg_le (d := d) hs (L₀ := 1 / (2 * Real.pi)) (by positivity)
  refine ⟨5 ^ (s + 1) * C ^ 2, by positivity, fun L _ hL1 ε Q η ι t f ↦ ?_⟩
  refine (Sobolev.norm_signedOperatorHs_le ε Q η ι t f).trans ?_
  have hLL : 1 / (2 * Real.pi) ≤ L := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hLL
  set S := ∑' n : Fin d → ℤ, (1 + sqNorm (freq L n)) ^ (-s) with hS_def
  have hS0 : 0 ≤ S :=
    tsum_nonneg fun n ↦ (Real.rpow_pos_of_pos (one_add_sqNorm_pos _) _).le
  have hSL : S ^ 2 / L ^ (2 * d) ≤ C ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    calc S ^ 2 ≤ (C * L ^ d) ^ 2 := pow_le_pow_left₀ hS0 (hC L hLL) 2
      _ = C ^ 2 * L ^ (2 * d) := by ring
  have hP : 0 ≤ |ε| * ‖Q η‖ * ∏ i, ‖f i‖ := by positivity
  calc 5 ^ (s + 1) * S ^ 2 / L ^ (2 * d) * |ε| * ‖Q η‖ * ∏ i, ‖f i‖
      = 5 ^ (s + 1) * (S ^ 2 / L ^ (2 * d)) * (|ε| * ‖Q η‖ * ∏ i, ‖f i‖) := by ring
    _ ≤ 5 ^ (s + 1) * C ^ 2 * (|ε| * ‖Q η‖ * ∏ i, ‖f i‖) := by gcongr
    _ = 5 ^ (s + 1) * C ^ 2 * |ε| * ‖Q η‖ * ∏ i, ‖f i‖ := by ring

end WaveTurbulence
