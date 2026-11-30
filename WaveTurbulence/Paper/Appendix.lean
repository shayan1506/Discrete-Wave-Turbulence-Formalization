/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.SignedIsserlis
public import WaveTurbulence.HyperChaos
public import WaveTurbulence.LipschitzQuadrature
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

/-!
# Appendix A: Lemmas A.1–A.4

The preliminary lemmas of Appendix A of the paper. The lattice is the paper's, `ℤ_L = (2π/L)ℤ`:
its points are `freq (L / (2 * π)) n = (2π/L) n` for `n ∈ ℤ^q`, the library's frequencies at the
box size `L / (2π)`.

* **Lemma A.1 (Isserlis' theorem)**, eq. (A.1), is `IsGaussianInitialData.isserlis_signed` at the
  box size `L / (2π)`: the premise `IsGaussianInitialData P (L / (2 * π)) μ M` is the paper's random
  data, as in the premise of `mainTheorem`, and the pair weights evaluate `M` at
  `ι_j k_j = freq (L / (2π)) (ι_j n_j)`. The last clause, "with the sum equal to zero if `n` is
  odd", is `isserlis_odd` (an odd set has no pairing: `pairings_univ_eq_empty_of_odd`).
* **Lemma A.2 (Gaussian hypercontractivity)**, eqs. (A.2)–(A.3): `gaussian_hypercontractivity`.
* **Lemma A.3 (uniform coordinate-slice sampling)**, eq. (A.4): `uniform_coordinate_slice_sampling`.
* **Lemma A.4 (large-box quadrature)**, eq. (A.5): `large_box_quadrature`.

## How the statements read the paper

* A.2. `E(|X|²)^{p/2}` is `(E|X|²)^{p/2}`: `E(·)` is the paper's expectation (as in eq. (1.6)),
  and the other parse, `E[(|X|²)^{p/2}] = E|X|^p`, would make the lemma trivial.
  "The polynomial" `X` has finitely many terms: the coefficients are a finitely supported
  `a : (Fin n → κ) →₀ ℂ`, the modes `k` range over any type `κ`. "Jointly centred complex Gaussian"
  is `IsGaussianProcess g P` (every finite subfamily `(g_k)_{k ∈ s}` has a Gaussian law on
  `ℂ^s ≅ ℝ^{2|s|}`) together with `E g_k = 0`; the proof does not use the centring. The
  conclusion includes the integrability of `|X|^p`, so that the inequality between Bochner
  integrals carries `E|X|^p < ∞`.
* A.3 and A.4. `W^{1,∞}` is read through the Lipschitz representative, with Euclidean norms:
  `‖∇F‖_∞ ≤ N` is `|F(x) - F(y)| ≤ N |x - y|`, `|x - y| = (∑_j (x_j - y_j)²)^{1/2}`.
* A.3. `N` is any number with `‖F‖_∞ ≤ N` and `‖∇F‖_∞ ≤ N`, so the bound with `N^{P-1}` is the
  bound with `max(‖F‖_∞, ‖∇F‖_∞)^{P-1}`, and it implies the bound for the sum `‖F‖_∞ + ‖∇F‖_∞`.
  Since `P` is unbounded, the Euclidean norm matters here: a sup-norm Lipschitz constant can be
  `√D` times larger. The point `(z, w) ∈ ℝ^D` has `z` in its first `q` coordinates (`slicePoint`).
  `P` is real (`F^P` is `Real.rpow`), and `‖F‖₁ = ∫ F` since `F ≥ 0`. The conclusion includes the
  summability of the lattice sum. The proof gives `C = 2 D^D`: on the box
  `∏_{j<q} [z_j ± r/L] × ∏_{j≥q} [w_j ± r]`, `r = F(z,w)/(2ND)`, `F ≥ F(z,w)/2`, and the slabs
  `{|y_j - z_j| ≤ 1/(2L), j < q}` over distinct lattice points `z` are disjoint (the paper's sets
  `C_z`, with boxes in place of balls).
* A.4. `supp f ⊆ B_R(0)^i` is read as `f = 0` outside the product of the closed balls (a weaker
  hypothesis, read as for the support of `M` in `mainTheorem`); `f` is complex-valued and
  `‖∇f‖_∞ ≤ K` with `K ≥ 0`. The conclusion includes the summability of the lattice sum. The
  proof applies the library's `norm_tsum_sub_integral_le_of_lipschitz` (cells of side `1/L`, sup
  norm) to `x ↦ f(2πx)`, which is `2π √(id) K`-Lipschitz for the sup norm and vanishes outside
  `Q_{0,R/(2π)}^i`, and uses `∫ f(2πx) dx = (2π)^{-id} ∫ f`; this gives
  `Λ = π √(id) (R/π + 5)^{id}`.
-/

@[expose] public section

noncomputable section

open scoped NNReal Real
open MeasureTheory Set Finset ProbabilityTheory

set_option autoImplicit false

namespace WaveTurbulence

open Torus

/-! ### Lemma A.1: the clause for odd `n` -/

/-- A pairing of `s` covers `s` by disjoint pairs, so `s` has even cardinality. -/
theorem even_card_of_isPairing {ι : Type*} {s : Finset ι} {pa : Finset (Sym2 ι)}
    (hpa : IsPairing s pa) : Even s.card := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, s.card = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing s pa with
  | _ n ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    · have hb := partner_mem hpa ha
      have h1 : (s.erase a).card = s.card - 1 := card_erase_of_mem ha
      have h2 : ((s.erase a).erase (partner hpa ha)).card = (s.erase a).card - 1 :=
        card_erase_of_mem hb
      have h3 : 0 < (s.erase a).card := card_pos.mpr ⟨_, hb⟩
      have h4 := ih _ (by omega) (isPairing_erase hpa ha) rfl
      have h5 : s.card = ((s.erase a).erase (partner hpa ha)).card + 2 := by omega
      rw [h5]
      exact h4.add even_two

/-- There is no pairing of `{1,…,n}` for odd `n`. -/
theorem pairings_univ_eq_empty_of_odd {n : ℕ} (hn : Odd n) :
    pairings (univ : Finset (Fin n)) = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun pa hpa ↦ ?_
  have h := even_card_of_isPairing (mem_pairings.mp hpa)
  rw [card_univ, Fintype.card_fin] at h
  exact Nat.not_even_iff_odd.mpr hn h

/-- **Lemma A.1 (Isserlis' theorem), last clause**: for odd `n` the sum over the pairings `𝒫` of
`{1,…,n}` in eq. (A.1) is zero (there is no pairing), so `E[∏_{j=1}^n μ_{k_j}^{η_j,ι_j}] = 0`. The
identity (A.1) itself is `IsGaussianInitialData.isserlis_signed`; in the paper's convention the box
parameter is `L / (2 * π)`. -/
theorem isserlis_odd {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ} {L : ℝ}
    {μ : (Fin d → ℤ) → Fin 2 → Ω → ℂ} {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ}
    (h : IsGaussianInitialData P L μ M) {n : ℕ} (hn : Odd n) (k : Fin n → Fin d → ℤ)
    (η : Fin n → Fin 2) (ι : Fin n → ℤˣ) :
    ∫ ω, ∏ j, signedMode μ (η j) (ι j) (k j) ω ∂P = 0 := by
  rw [h.isserlis_signed k η ι, pairings_univ_eq_empty_of_odd hn, sum_empty]

/-! ### Lemma A.2: Gaussian hypercontractivity -/

/-- **Lemma A.2 (Gaussian hypercontractivity)**, eqs. (A.2)–(A.3). Let `{g_k}` be jointly centred
complex Gaussian random variables, `ι_j ∈ {±}`, and let `X` be the polynomial
`X(ω) = ∑_{k_1,…,k_n} a_{k_1,…,k_n} ∏_{j=1}^n g_{k_j}^{ι_j}(ω)` (`Hyper.chaos g ι a`, finitely
supported coefficients `a`). Then for every real `p ≥ 2`, `E|X|^p < ∞` and
`E|X|^p ≤ (p-1)^{np/2} (E|X|²)^{p/2}`. -/
theorem gaussian_hypercontractivity {κ Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {g : κ → Ω → ℂ} (hg : IsGaussianProcess g P) (_hcent : ∀ k, ∫ ω, g k ω ∂P = 0) {n : ℕ}
    (ι : Fin n → ℤˣ) (a : (Fin n → κ) →₀ ℂ) {p : ℝ} (hp : 2 ≤ p) :
    Integrable (fun ω ↦ ‖Hyper.chaos g ι a ω‖ ^ p) P ∧
      ∫ ω, ‖Hyper.chaos g ι a ω‖ ^ p ∂P ≤
        (p - 1) ^ ((n : ℝ) * p / 2) * (∫ ω, ‖Hyper.chaos g ι a ω‖ ^ 2 ∂P) ^ (p / 2) :=
  ⟨Hyper.integrable_chaos_rpow (fun s ↦ hg.hasGaussianLaw s) ι a (by linarith),
    Hyper.hyper_chaos_gaussian (fun s ↦ hg.hasGaussianLaw s) ι a hp⟩

/-! ### Lemma A.3: uniform coordinate-slice sampling -/

/-- The point `(z, w) ∈ ℝ^D` of Lemma A.3, for `z ∈ ℝ^q` and `w ∈ ℝ^{D-q}`: its first `q`
coordinates are those of `z`, its last `D - q` coordinates those of `w`. -/
def slicePoint {D q : ℕ} (z : Fin q → ℝ) (w : Fin (D - q) → ℝ) : Fin D → ℝ :=
  fun j ↦ if h : (j : ℕ) < q then z ⟨j, h⟩ else w ⟨j - q, by have := j.isLt; omega⟩

theorem slicePoint_castLE {D q : ℕ} (hqD : q ≤ D) (z : Fin q → ℝ) (w : Fin (D - q) → ℝ)
    (j : Fin q) : slicePoint z w (Fin.castLE hqD j) = z j := by
  simp [slicePoint]

/-- The slab of the points of `ℝ^D` whose first `q` coordinates lie in the cube of side `1/L`
centred at `z ∈ ℝ^q`. -/
def sliceSlab {D q : ℕ} (hqD : q ≤ D) (L : ℝ) (z : Fin q → ℝ) : Set (Fin D → ℝ) :=
  {y | ∀ j : Fin q, |y (Fin.castLE hqD j) - z j| ≤ (2 * L)⁻¹}

theorem measurableSet_sliceSlab {D q : ℕ} (hqD : q ≤ D) (L : ℝ) (z : Fin q → ℝ) :
    MeasurableSet (sliceSlab hqD L z) := by
  have : IsClosed (sliceSlab hqD L z) := by
    simp only [sliceSlab, Set.ofPred_forall]
    exact isClosed_iInter fun j ↦ isClosed_le (by fun_prop) continuous_const
  exact this.measurableSet

/-- The slabs over distinct points of `ℤ_L^q = (2π/L) ℤ^q` are disjoint. -/
theorem pairwise_disjoint_sliceSlab {D q : ℕ} (hqD : q ≤ D) {L : ℝ} (hL : 0 < L) :
    Pairwise (Function.onFun Disjoint fun n : Fin q → ℤ ↦
      sliceSlab hqD L (freq (L / (2 * π)) n)) := by
  intro n n' hnn'
  rw [Function.onFun, Set.disjoint_left]
  intro y hy hy'
  obtain ⟨j, hj⟩ : ∃ j, n j ≠ n' j := Function.ne_iff.mp hnn'
  have h1 := hy j
  have h2 := hy' j
  have hfreq : freq (L / (2 * π)) n j - freq (L / (2 * π)) n' j =
      2 * π / L * ((n j - n' j : ℤ) : ℝ) := by
    simp only [freq]
    push_cast
    field_simp
  have h3 : |freq (L / (2 * π)) n j - freq (L / (2 * π)) n' j| ≤ L⁻¹ := by
    calc |freq (L / (2 * π)) n j - freq (L / (2 * π)) n' j|
        = |(y (Fin.castLE hqD j) - freq (L / (2 * π)) n' j) -
            (y (Fin.castLE hqD j) - freq (L / (2 * π)) n j)| := by ring_nf
      _ ≤ |y (Fin.castLE hqD j) - freq (L / (2 * π)) n' j| +
            |y (Fin.castLE hqD j) - freq (L / (2 * π)) n j| := abs_sub _ _
      _ ≤ (2 * L)⁻¹ + (2 * L)⁻¹ := add_le_add h2 h1
      _ = L⁻¹ := by field_simp; ring
  have h4 : (1 : ℝ) ≤ |((n j - n' j : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hj)
  rw [hfreq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π / L)] at h3
  have h5 : 2 * π / L ≤ L⁻¹ := le_trans (le_mul_of_one_le_right (by positivity) h4) h3
  rw [div_le_iff₀ hL, inv_mul_cancel₀ hL.ne'] at h5
  linarith [Real.two_le_pi]

/-- The slab integrals over finitely many lattice points add up to at most `∫ F`. -/
theorem sum_setIntegral_sliceSlab_le {D q : ℕ} (hqD : q ≤ D) {L : ℝ} (hL : 0 < L)
    {F : (Fin D → ℝ) → ℝ} (hF0 : ∀ x, 0 ≤ F x) (hF : Integrable F) (S : Finset (Fin q → ℤ)) :
    ∑ n ∈ S, ∫ y in sliceSlab hqD L (freq (L / (2 * π)) n), F y ≤ ∫ y, F y := by
  rw [← integral_biUnion_finset S (fun n _ ↦ measurableSet_sliceSlab hqD L _)
    ((pairwise_disjoint_sliceSlab hqD hL).set_pairwise _) (fun n _ ↦ hF.integrableOn)]
  exact setIntegral_le_integral hF (ae_of_all _ hF0)

/-- `|t| ≤ D r` for `t ∈ ℝ^D` with `|t_j| ≤ r`, `|t|` the Euclidean norm. -/
theorem sqrt_sum_sq_le_mul {D : ℕ} {t : Fin D → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (ht : ∀ j, |t j| ≤ r) : √(∑ j, t j ^ 2) ≤ D * r := by
  have hD : (D : ℝ) ≤ (D : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos D with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ D := by exact_mod_cast h
      nlinarith
  have h1 : ∑ j, t j ^ 2 ≤ ((D : ℝ) * r) ^ 2 := by
    calc ∑ j, t j ^ 2 ≤ ∑ _j : Fin D, r ^ 2 := sum_le_sum fun j _ ↦ by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (ht j) 2
      _ = D * r ^ 2 := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ((D : ℝ) * r) ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right hD (sq_nonneg r)
  calc √(∑ j, t j ^ 2) ≤ √(((D : ℝ) * r) ^ 2) := Real.sqrt_le_sqrt h1
    _ = D * r := Real.sqrt_sq (by positivity)

/-- `∏_{j < D} (x if j < q, y otherwise) = x^q y^{D-q}` for `q ≤ D`. -/
theorem prod_fin_ite_lt {D q : ℕ} (hqD : q ≤ D) (x y : ℝ) :
    ∏ j : Fin D, (if (j : ℕ) < q then x else y) = x ^ q * y ^ (D - q) := by
  rw [Fin.prod_univ_eq_prod_range (fun j ↦ if j < q then x else y) D]
  obtain ⟨m, rfl⟩ : ∃ m, D = q + m := ⟨D - q, by omega⟩
  rw [prod_range_add, Nat.add_sub_cancel_left]
  congr 1
  · rw [prod_congr rfl fun j hj ↦ ite_eq_left (mem_range.mp hj), prod_const, card_range]
  · rw [prod_congr rfl fun j _ ↦ ite_eq_right (by omega), prod_const, card_range]

/-- The half-widths of the boxes of Lemma A.3: `r / L` in the first `q` coordinates, `r` in the
others. -/
def sliceRad {D : ℕ} (q : ℕ) (r L : ℝ) : Fin D → ℝ := fun j ↦ if (j : ℕ) < q then r / L else r

/-- The box `∏_j [c_j - ρ_j, c_j + ρ_j]` with the half-widths `sliceRad q r L` has volume
`(2r)^D / L^q`. -/
theorem volume_real_sliceBox {D q : ℕ} (hqD : q ≤ D) (c : Fin D → ℝ) {r L : ℝ} (hr : 0 ≤ r)
    (hL : 0 < L) :
    volume.real (Set.Icc (c - sliceRad q r L) (c + sliceRad q r L)) = (2 * r) ^ D / L ^ q := by
  have hρ : ∀ j, 0 ≤ sliceRad (D := D) q r L j := fun j ↦ by
    unfold sliceRad
    split_ifs <;> positivity
  have hle : c - sliceRad q r L ≤ c + sliceRad q r L := fun j ↦ by
    simp only [Pi.sub_apply, Pi.add_apply]
    linarith [hρ j]
  have hj : ∀ j : Fin D, (c + sliceRad q r L : Fin D → ℝ) j - (c - sliceRad q r L : Fin D → ℝ) j =
      if (j : ℕ) < q then 2 * r / L else 2 * r := fun j ↦ by
    simp only [Pi.add_apply, Pi.sub_apply, sliceRad]
    split_ifs <;> ring
  rw [measureReal_def, Real.volume_Icc_pi_toReal hle, prod_congr rfl fun j _ ↦ hj j,
    prod_fin_ite_lt hqD, div_pow, div_mul_eq_mul_div, ← pow_add, Nat.add_sub_of_le hqD]

/-- The box lower bound of Lemma A.3: with `a = F(c) > 0` and `r = a / (2ND)`,
`F ≥ a/2` on the box with half-widths `sliceRad q r L`, so `a^{D+1} ≤ 2 D^D N^D L^q ∫_box F`. -/
theorem pow_le_setIntegral_sliceBox {D q : ℕ} (hqD : q ≤ D) (hD : 1 ≤ D)
    {F : (Fin D → ℝ) → ℝ} (hF : Integrable F) {N : ℝ} (hN : 0 < N)
    (hFlip : ∀ x y, |F x - F y| ≤ N * √(∑ j, (x j - y j) ^ 2)) {L : ℝ} (hL : 1 ≤ L)
    (c : Fin D → ℝ) (ha : 0 < F c) :
    F c ^ (D + 1) ≤ 2 * (D : ℝ) ^ D * N ^ D * L ^ q *
      ∫ y in Set.Icc (c - sliceRad q (F c / (2 * N * D)) L) (c + sliceRad q (F c / (2 * N * D)) L),
        F y := by
  set a := F c with ha_def
  set r := a / (2 * N * D) with hr
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hL0 : 0 < L := by linarith
  have hr0 : 0 < r := by positivity
  have hρle : ∀ j, sliceRad (D := D) q r L j ≤ r := fun j ↦ by
    unfold sliceRad
    split_ifs
    · exact div_le_self hr0.le hL
    · exact le_rfl
  have hDr : (D : ℝ) * r = a / (2 * N) := by
    rw [hr]
    field_simp
  have hbox : ∀ y ∈ Set.Icc (c - sliceRad q r L) (c + sliceRad q r L), a / 2 ≤ F y := by
    intro y hy
    have hyj : ∀ j, |y j - c j| ≤ r := fun j ↦ by
      have h1 := hy.1 j
      have h2 := hy.2 j
      simp only [Pi.sub_apply, Pi.add_apply] at h1 h2
      rw [abs_le]
      constructor <;> linarith [hρle j]
    have hs := sqrt_sum_sq_le_mul hr0.le hyj
    have h3 : N * √(∑ j, (y j - c j) ^ 2) ≤ a / 2 := by
      calc N * √(∑ j, (y j - c j) ^ 2) ≤ N * (D * r) := mul_le_mul_of_nonneg_left hs hN.le
        _ = a / 2 := by
          rw [hDr]
          field_simp
    have h4 := (abs_le.mp ((hFlip y c).trans h3)).1
    linarith
  have hint := setIntegral_ge_of_const_le_real measurableSet_Icc
    (isCompact_Icc.measure_lt_top).ne hbox hF.integrableOn
  rw [volume_real_sliceBox hqD c hr0.le hL0] at hint
  have h2r : 2 * r = a / (N * D) := by
    rw [hr]
    field_simp
  rw [h2r, div_pow, mul_pow] at hint
  calc a ^ (D + 1)
        = 2 * (D : ℝ) ^ D * N ^ D * L ^ q * (a / 2 * (a ^ D / (N ^ D * D ^ D) / L ^ q)) := by
        field_simp
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hint (by positivity)

/-- One sample of Lemma A.3: `F(z,w)^P ≤ 2 D^D N^{P-1} L^q ∫_{slab(z)} F` for every
`w ∈ ℝ^{D-q}`. -/
theorem rpow_slicePoint_le {D q : ℕ} (hq : 1 ≤ q) (hqD : q ≤ D) {L : ℝ} (hL : 1 ≤ L)
    {F : (Fin D → ℝ) → ℝ} (hF0 : ∀ x, 0 ≤ F x) (hF : Integrable F) {N : ℝ}
    (hFN : ∀ x, F x ≤ N) (hFlip : ∀ x y, |F x - F y| ≤ N * √(∑ j, (x j - y j) ^ 2)) {P : ℝ}
    (hP : (D : ℝ) + 1 ≤ P) (z : Fin q → ℝ) (w : Fin (D - q) → ℝ) :
    F (slicePoint z w) ^ P ≤
      2 * (D : ℝ) ^ D * N ^ (P - 1) * L ^ q * ∫ y in sliceSlab hqD L z, F y := by
  set c := slicePoint z w with hc
  have hD : 1 ≤ D := hq.trans hqD
  have hP0 : 0 < P := by
    have : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    linarith
  have hL0 : 0 < L := by linarith
  have hN0 : 0 ≤ N := (hF0 c).trans (hFN c)
  have hslab0 : 0 ≤ ∫ y in sliceSlab hqD L z, F y :=
    setIntegral_nonneg (measurableSet_sliceSlab hqD L z) fun y _ ↦ hF0 y
  rcases (hF0 c).eq_or_lt with ha | ha
  · rw [← ha, Real.zero_rpow hP0.ne']
    positivity
  have hN : 0 < N := ha.trans_le (hFN c)
  set a := F c with ha_def
  set r := a / (2 * N * D) with hr
  have hbox := pow_le_setIntegral_sliceBox hqD hD hF hN hFlip hL c ha
  have hsub : Set.Icc (c - sliceRad q r L) (c + sliceRad q r L) ⊆ sliceSlab hqD L z := by
    intro y hy j
    have h1 := hy.1 (Fin.castLE hqD j)
    have h2 := hy.2 (Fin.castLE hqD j)
    have hjq : ((Fin.castLE hqD j : Fin D) : ℕ) < q := by simp
    simp only [Pi.sub_apply, Pi.add_apply, sliceRad, hjq, ite_true] at h1 h2
    have hcz : c (Fin.castLE hqD j) = z j := slicePoint_castLE hqD z w j
    rw [hcz] at h1 h2
    have hrL : r / L ≤ (2 * L)⁻¹ := by
      have haN : a ≤ N := hFN c
      have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
      rw [hr, div_div, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hD1) hN.le) hL0.le,
        mul_nonneg (sub_nonneg.mpr haN) hL0.le]
    rw [abs_le]
    constructor <;> linarith
  have hmono : ∫ y in Set.Icc (c - sliceRad q r L) (c + sliceRad q r L), F y ≤
      ∫ y in sliceSlab hqD L z, F y :=
    setIntegral_mono_set hF.integrableOn (ae_of_all _ fun y ↦ hF0 y)
      (Filter.Eventually.of_forall hsub)
  have hsplit : a ^ P = a ^ (P - (D + 1)) * a ^ (D + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ha]
    congr 1
    push_cast
    ring
  have hpow : a ^ (P - (D + 1)) ≤ N ^ (P - (D + 1)) :=
    Real.rpow_le_rpow ha.le (hFN c) (by linarith)
  have hNsplit : N ^ (P - 1) = N ^ (P - (D + 1)) * N ^ D := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hN]
    congr 1
    ring
  calc a ^ P = a ^ (P - (D + 1)) * a ^ (D + 1) := hsplit
    _ ≤ N ^ (P - (D + 1)) * (2 * (D : ℝ) ^ D * N ^ D * L ^ q * ∫ y in sliceSlab hqD L z, F y) :=
        mul_le_mul hpow (hbox.trans (mul_le_mul_of_nonneg_left hmono (by positivity)))
          (by positivity) (by positivity)
    _ = 2 * (D : ℝ) ^ D * N ^ (P - 1) * L ^ q * ∫ y in sliceSlab hqD L z, F y := by
        rw [hNsplit]
        ring

/-- **Lemma A.3 (uniform coordinate-slice sampling)**, eq. (A.4). Let `D, q ∈ ℕ` with
`1 ≤ q ≤ D`. There is `C = C(D,q) < ∞` such that for every `L ≥ 1`, nonnegative
`F ∈ L¹(ℝ^D) ∩ W^{1,∞}(ℝ^D)` and `P ≥ D + 1`,
`L^{-q} ∑_{z ∈ ℤ_L^q} sup_{w ∈ ℝ^{D-q}} F(z,w)^P ≤ C ‖F‖_{W^{1,∞}}^{P-1} ‖F‖₁`.
Here `ℤ_L^q = (2π/L)ℤ^q` (`z = freq (L / (2π)) n`), `‖F‖_{W^{1,∞}}` is any `N` bounding `F` and its
Euclidean Lipschitz constant, and the sum converges. -/
theorem uniform_coordinate_slice_sampling {D q : ℕ} (hq : 1 ≤ q) (hqD : q ≤ D) :
    ∃ C : ℝ, ∀ L : ℝ, 1 ≤ L → ∀ F : (Fin D → ℝ) → ℝ, (∀ x, 0 ≤ F x) → Integrable F →
      ∀ N : ℝ, (∀ x, F x ≤ N) → (∀ x y, |F x - F y| ≤ N * √(∑ j, (x j - y j) ^ 2)) →
      ∀ P : ℝ, (D : ℝ) + 1 ≤ P →
        Summable (fun n : Fin q → ℤ ↦
          ⨆ w : Fin (D - q) → ℝ, F (slicePoint (freq (L / (2 * π)) n) w) ^ P) ∧
        L ^ (-(q : ℤ)) * ∑' n : Fin q → ℤ,
            ⨆ w : Fin (D - q) → ℝ, F (slicePoint (freq (L / (2 * π)) n) w) ^ P ≤
          C * N ^ (P - 1) * ∫ x, F x := by
  refine ⟨2 * (D : ℝ) ^ D, fun L hL F hF0 hF N hFN hFlip P hP ↦ ?_⟩
  have hL0 : 0 < L := by linarith
  have hN0 : 0 ≤ N := (hF0 0).trans (hFN 0)
  set B : ℝ := 2 * (D : ℝ) ^ D * N ^ (P - 1) * L ^ q with hB
  have hB0 : 0 ≤ B := by positivity
  set g : (Fin q → ℤ) → ℝ := fun n ↦
    ⨆ w : Fin (D - q) → ℝ, F (slicePoint (freq (L / (2 * π)) n) w) ^ P with hg
  have hg0 : 0 ≤ g := fun n ↦ Real.iSup_nonneg fun w ↦ Real.rpow_nonneg (hF0 _) _
  have hgle : ∀ n, g n ≤ B * ∫ y in sliceSlab hqD L (freq (L / (2 * π)) n), F y := fun n ↦
    ciSup_le fun w ↦ rpow_slicePoint_le hq hqD hL hF0 hF hFN hFlip hP _ w
  have hsum : ∀ S : Finset (Fin q → ℤ), ∑ n ∈ S, g n ≤ B * ∫ y, F y := fun S ↦
    calc ∑ n ∈ S, g n
        ≤ ∑ n ∈ S, B * ∫ y in sliceSlab hqD L (freq (L / (2 * π)) n), F y :=
          sum_le_sum fun n _ ↦ hgle n
      _ = B * ∑ n ∈ S, ∫ y in sliceSlab hqD L (freq (L / (2 * π)) n), F y :=
          (mul_sum _ _ _).symm
      _ ≤ B * ∫ y, F y :=
          mul_le_mul_of_nonneg_left (sum_setIntegral_sliceSlab_le hqD hL0 hF0 hF S) hB0
  refine ⟨summable_of_sum_le hg0 hsum, ?_⟩
  have htsum : ∑' n, g n ≤ B * ∫ y, F y := Real.tsum_le_of_sum_le hg0 hsum
  calc L ^ (-(q : ℤ)) * ∑' n, g n ≤ L ^ (-(q : ℤ)) * (B * ∫ y, F y) :=
        mul_le_mul_of_nonneg_left htsum (by positivity)
    _ = 2 * (D : ℝ) ^ D * N ^ (P - 1) * ∫ x, F x := by
        rw [hB, zpow_neg, zpow_natCast]
        field_simp

/-! ### Lemma A.4: the large-box quadrature -/

/-- `|u| ≤ √(id) r` for `u ∈ (ℝ^d)^i` with `|u_{a,j}| ≤ r`, `|u|` the Euclidean norm. -/
theorem sqrt_sum_sum_sq_le {i d : ℕ} {u : Fin i → Fin d → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hu : ∀ a j, |u a j| ≤ r) : √(∑ a, ∑ j, u a j ^ 2) ≤ √((i : ℝ) * d) * r := by
  have h1 : ∑ a, ∑ j, u a j ^ 2 ≤ (i : ℝ) * d * r ^ 2 := by
    calc ∑ a, ∑ j, u a j ^ 2 ≤ ∑ _a : Fin i, ∑ _j : Fin d, r ^ 2 :=
          sum_le_sum fun a _ ↦ sum_le_sum fun j _ ↦ by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hu a j) 2
      _ = (i : ℝ) * d * r ^ 2 := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  calc √(∑ a, ∑ j, u a j ^ 2) ≤ √((i : ℝ) * d * r ^ 2) := Real.sqrt_le_sqrt h1
    _ = √((i : ℝ) * d) * r := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hr]

/-- **Lemma A.4 (large-box quadrature)**, eq. (A.5). Let `i ≥ 1`, `R > 0`, and
`f ∈ W^{1,∞}((ℝ^d)^i)` with `supp f ⊆ B_R(0)^i`. Then, for every `L ≥ 1`,
`|L^{-id} ∑_{k ∈ (ℤ_L^d)^i} f(k) - (2π)^{-id} ∫_{(ℝ^d)^i} f(x) dx| ≤ (Λ/L) ‖∇f‖_∞`, where `Λ`
depends only on `d, i, R`. Here `k = (freq (L / (2π)) n_a)_a` for `n ∈ (ℤ^d)^i`, `‖∇f‖_∞ ≤ K` is the
Euclidean Lipschitz bound, `f` vanishes outside the closed balls, and the sum converges. -/
theorem large_box_quadrature {d i : ℕ} (_hi : 1 ≤ i) {R : ℝ} (hR : 0 < R) :
    ∃ Λ : ℝ, ∀ (f : (Fin i → Fin d → ℝ) → ℂ) (K : ℝ≥0),
      (∀ x y, ‖f x - f y‖ ≤ (K : ℝ) * √(∑ a, ∑ j, (x a j - y a j) ^ 2)) →
      (∀ x, (∃ a, R < √(∑ j, x a j ^ 2)) → f x = 0) →
      ∀ L : ℝ, 1 ≤ L →
        Summable (fun n : Fin i → Fin d → ℤ ↦ f fun a ↦ freq (L / (2 * π)) (n a)) ∧
        ‖(L ^ (i * d))⁻¹ • ∑' n : Fin i → Fin d → ℤ, f (fun a ↦ freq (L / (2 * π)) (n a)) -
            ((2 * π) ^ (i * d))⁻¹ • ∫ x, f x‖ ≤ Λ / L * K := by
  refine ⟨(2 * (R / (2 * π)) + 5) ^ (i * d) * (2 * π * √((i : ℝ) * d)) / 2,
    fun f K hflip hsupp L hL ↦ ?_⟩
  have hL0 : 0 < L := by linarith
  set g : (Fin i → Fin d → ℝ) → ℂ := fun x ↦ f ((2 * π) • x) with hg
  set K' : ℝ≥0 := ⟨2 * π * √((i : ℝ) * d) * K, by positivity⟩ with hK'
  have hK'v : (K' : ℝ) = 2 * π * √((i : ℝ) * d) * K := rfl
  have hgLip : LipschitzWith K' g := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm]
    calc ‖g x - g y‖ ≤ (K : ℝ) * √(∑ a, ∑ j, (((2 * π) • x) a j - ((2 * π) • y) a j) ^ 2) :=
          hflip _ _
      _ ≤ (K : ℝ) * (√((i : ℝ) * d) * (2 * π * dist x y)) := by
          gcongr
          refine sqrt_sum_sum_sq_le (by positivity) fun a j ↦ ?_
          simp only [Pi.smul_apply, smul_eq_mul]
          rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
          gcongr
          rw [← Real.dist_eq]
          exact (dist_le_pi_dist (x a) (y a) j).trans (dist_le_pi_dist x y a)
      _ = K' * dist x y := by
          rw [hK'v]
          ring
  have hgsupp : ∀ X, X ∉ cubeSet (R / (2 * π)) → g X = 0 := by
    intro X hX
    simp only [cubeSet, Set.mem_ofPred_eq, not_forall, not_le] at hX
    obtain ⟨a, j, haj⟩ := hX
    refine hsupp _ ⟨a, ?_⟩
    have h1 : |((2 * π) • X) a j| ≤ √(∑ j, ((2 * π) • X) a j ^ 2) :=
      Real.abs_le_sqrt (single_le_sum (f := fun j ↦ ((2 * π) • X) a j ^ 2)
        (fun j _ ↦ sq_nonneg _) (mem_univ j))
    have h2 : R < |((2 * π) • X) a j| := by
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      rw [div_lt_iff₀ (by positivity)] at haj
      linarith
    linarith
  obtain ⟨hsum, hbound⟩ :=
    norm_tsum_sub_integral_le_of_lipschitz hL hgLip (by positivity) hgsupp
  have hpt : ∀ n : Fin i → Fin d → ℤ,
      g (latticePt L n) = f (fun a ↦ freq (L / (2 * π)) (n a)) := by
    intro n
    simp only [hg]
    congr 1
    funext a j
    simp only [Pi.smul_apply, smul_eq_mul, latticePt, freq]
    field_simp
  have hint : ∫ x, g x = ((2 * π) ^ (i * d))⁻¹ • ∫ x, f x := by
    rw [hg, Measure.integral_comp_smul_of_nonneg volume f (2 * π) (hR := by positivity)]
    congr 3
    simp [Module.finrank_pi_fintype, mul_comm]
  simp only [hpt] at hsum hbound
  rw [hint] at hbound
  refine ⟨hsum, hbound.trans_eq ?_⟩
  rw [hK'v]
  field_simp

end WaveTurbulence
