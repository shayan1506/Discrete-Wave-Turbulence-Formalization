/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.Paper.Bridge
public import WaveTurbulence.Paper.Support

/-!
# Example 1.2 (nonstationary effective dynamics)

Example 1.2 of the paper (Section 1.2.3, after Theorem 1.1): "Let `m ∈ C_c^∞(B_R(0))` be even and
nonnegative with `‖m‖_{L¹} = (2π)^d`, and let `χ ∈ C_c^∞(ℝ^d)` be even with `χ = 1` on `B_R(0)`.
Taking `Q⁰ = -Q¹ = ∏_{j=1}^5 χ(k_j)` and `M = m(1,1,e^{-iσπ/4})` for `σ ∈ {±1}`, we obtain by (1.9)
`𝓑(M,M,M) = 12σM`. Hence, the solution to (MS) is given by `ρ(t) = M/√(1-24σt)`. Thus, depending
on the phase of the initial cross-correlation `M^{0,1}`, the macroscopic solution either blows up in
finite time or decays to zero as `t → ∞`."

Stated with the paper's own definitions (`WaveTurbulence.Paper.Statement`: `EffTriple`, `effB`,
`effBx`, `IsMSSolution`):

* the data: `IsExampleData R m χ` (the hypotheses on `m` and `χ`, read literally, with `m`
  real-valued and `χ` complex-valued; see its docstring), `Q` given by `Q⁰(k) = ∏_j χ(k_j)` and
  `Q¹(k) = -∏_j χ(k_j)` (hypotheses `hQ0`, `hQ1`),
  `σ = 1 ∨ σ = -1`, `M = exampleTriple m σ` and its full covariance matrix `exampleCov m σ`, the
  solution `exampleSolution m σ t = M/√(1 - 24σt)`;
* (a) `example_effB`, `example_effBx`, `example_effBTriple`: `𝓑(M,M,M) = 12σM`;
* (b) `example_solution`: for every `δ` with `24σδ < 1`, `M/√(1 - 24σt)` solves (MS) on `[0,δ]`
  and is the unique solution there (uniqueness for every `δ`: `IsMSSolution.unique`, from the
  library's Gronwall argument through the rescaling of `WaveTurbulence.Paper.Bridge`);
* (c) `σ = 1`: `example_not_isMSSolution_one` (no solution on `[0,δ]` for `δ ≥ 1/24`) and
  `tendsto_exampleSolution_one` (blow-up as `t ↑ 1/24`); `σ = -1`: `example_solution_neg_one`
  (the solution exists on every `[0,δ]`), `example_decay_neg_one` (every solution of (MS) is
  uniformly `≤ ε` on `[T,δ]`), and for the explicit solution `example_tendstoUniformly_neg_one`
  (decay to `0` uniformly in `ξ`).

The computation behind (a) is `effB_rankOneTriple`, `effBx_rankOneTriple`: for `T = f(1,1,c)` with
`f` integrable and supported in `B_R(0)`, `|c| = 1`, `\overline{c}² = iσ`, every slice argument
`±ξ₁, ±ξ₂, ξ` of a non-zero term lies in `B_R(0)`, where `Q⁰ = 1` and `Q¹ = -1`; then
`𝓑^η(T,T,T) = 12σ (∫f)²(2π)^{-2d} f` and `𝓑^×(T,T,T) = 12σ (∫f)²(2π)^{-2d} f c`. Of `χ`, the
computation uses only `χ = 1` on `B_R(0)`. The evenness of `m` and `χ` is not used anywhere; the
nonnegativity of `m` is used to pick `ξ` with `m(ξ) > 0` in the blow-up argument and, in
`WaveTurbulence.Paper.ExampleWitness`, for the positive semidefiniteness of `M(ξ)` and the Gaussian
model.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate Real
open MeasureTheory Filter Topology Set

set_option autoImplicit false

namespace WaveTurbulence

variable {d : ℕ}

/-! ### The data -/

/-- The phase `e^{-iσπ/4}` of the initial cross-correlation `M^{0,1}`. -/
def examplePhase (σ : ℝ) : ℂ := Complex.exp (-Complex.I * σ * π / 4)

/-- The triple `f · (1, 1, c) = (f, f, f c)`. -/
def rankOneTriple (f : (Fin d → ℝ) → ℝ) (c : ℂ) : EffTriple d :=
  ⟨fun _ ↦ f, fun ξ ↦ (f ξ : ℂ) * c⟩

/-! ### The cubic map on rank-one triples -/

section Computation

variable {R : ℝ} {χ : (Fin d → ℝ) → ℂ} {Q : Fin 2 → Multiplier d}

/-- `c` or `\overline{c}`, as `crossOrient η` acts on the constant `c`. -/
def orientConst (η : Fin 2) (c : ℂ) : ℂ := if η = 0 then c else conj c

theorem crossOrient_rankOneTriple (η : Fin 2) (f : (Fin d → ℝ) → ℝ) (c : ℂ) (x : Fin d → ℝ) :
    crossOrient η (rankOneTriple f c).cross x = (f x : ℂ) * orientConst η c := by
  by_cases h : η = 0 <;> simp [crossOrient, rankOneTriple, orientConst, h]

/-- Every entry of a resonant slice is `±ξ₁`, `±ξ₂` or `ξ`; if these lie in `B_R(0)`, the product
`∏_j χ(k_j)` over the slice is `1`. -/
theorem prod_msSlice_eq_one (hχ : ∀ x, sqNorm x < R ^ 2 → χ x = 1) {ξ₁ ξ₂ ξ : Fin d → ℝ}
    (h₁ : sqNorm ξ₁ < R ^ 2) (h₂ : sqNorm ξ₂ < R ^ 2) (h : sqNorm ξ < R ^ 2) (l : Fin 6) :
    ∏ j, χ (msSlice l ξ₁ ξ₂ ξ j) = 1 := by
  have hn₁ : χ (-ξ₁) = 1 := hχ _ (by rwa [sqNorm_neg])
  have hn₂ : χ (-ξ₂) = 1 := hχ _ (by rwa [sqNorm_neg])
  fin_cases l <;> simp [msSlice, Fin.prod_univ_five, hχ _ h₁, hχ _ h₂, hχ _ h, hn₁, hn₂]

/-- On the slices with entries in `B_R(0)`, `Q⁰ = 1` and `Q¹ = -1`. -/
theorem Q_msSlice (hχ : ∀ x, sqNorm x < R ^ 2 → χ x = 1)
    (hQ0 : ∀ p, Q 0 p = ∏ j, χ (p j)) (hQ1 : ∀ p, Q 1 p = -∏ j, χ (p j))
    {ξ₁ ξ₂ ξ : Fin d → ℝ} (h₁ : sqNorm ξ₁ < R ^ 2) (h₂ : sqNorm ξ₂ < R ^ 2)
    (h : sqNorm ξ < R ^ 2) (η : Fin 2) (l : Fin 6) :
    Q η (msSlice l ξ₁ ξ₂ ξ) = if η = 0 then 1 else -1 := by
  have hp : ∏ j, χ (msSlice l ξ₁ ξ₂ ξ j) = 1 := prod_msSlice_eq_one hχ h₁ h₂ h l
  fin_cases η
  · simp [hQ0, hp]
  · simp [hQ1, hp]

/-- If `A ≠ 0` forces `z = w`, then `A Im z = A Im w`. -/
theorem mul_im_eq_of_ne_zero {A : ℝ} {z w : ℂ} (h : A ≠ 0 → z = w) : A * z.im = A * w.im := by
  by_cases hA : A = 0
  · simp [hA]
  · rw [h hA]

/-- If `A ≠ 0` forces `z = w`, then `A z = A w`. -/
theorem ofReal_mul_eq_of_ne_zero {A : ℝ} {z w : ℂ} (h : A ≠ 0 → z = w) :
    (A : ℂ) * z = (A : ℂ) * w := by
  by_cases hA : A = 0
  · simp [hA]
  · rw [h hA]

/-- The two products of three values of `f` that occur in the integrands, and the ball. -/
theorem sqNorm_lt_of_mul_ne_zero {f : (Fin d → ℝ) → ℝ} (hfR : ∀ x, f x ≠ 0 → sqNorm x < R ^ 2)
    {x y z : Fin d → ℝ} (h : f x * f y * f z ≠ 0) :
    sqNorm x < R ^ 2 ∧ sqNorm y < R ^ 2 ∧ sqNorm z < R ^ 2 := by
  refine ⟨hfR _ ?_, hfR _ ?_, hfR _ ?_⟩ <;> intro h0 <;> apply h <;> simp [h0]

/-- `(orient_{1-η} c)² · (±1) = iσ` for both colours, when `|c| = 1` and `\overline{c}² = iσ`. -/
theorem orientConst_sq_mul_sign {σ : ℝ} {c : ℂ} (hc2 : conj c ^ 2 = Complex.I * σ) (η : Fin 2) :
    orientConst (1 - η) c ^ 2 * (if η = 0 then 1 else -1) = Complex.I * σ := by
  have hc2' : c ^ 2 = -(Complex.I * σ) := by
    have h := congrArg conj hc2
    simp only [map_pow, Complex.conj_conj, map_mul, Complex.conj_I, Complex.conj_ofReal] at h
    rw [h]
    ring
  fin_cases η
  · simp [orientConst, hc2]
  · simp [orientConst, hc2']

/-- The integrand of `𝓑^η(T,T,T)(ξ)` for the rank-one triple `T = f (1, 1, c)`. -/
theorem effB_integrand_rankOneTriple (hχ : ∀ x, sqNorm x < R ^ 2 → χ x = 1)
    (hQ0 : ∀ p, Q 0 p = ∏ j, χ (p j)) (hQ1 : ∀ p, Q 1 p = -∏ j, χ (p j))
    {f : (Fin d → ℝ) → ℝ} (hfR : ∀ x, f x ≠ 0 → sqNorm x < R ^ 2) {σ : ℝ} {c : ℂ}
    (hc2 : conj c ^ 2 = Complex.I * σ) (η : Fin 2) (ξ : Fin d → ℝ)
    (p : (Fin d → ℝ) × (Fin d → ℝ)) :
    (rankOneTriple f c).diag η ξ *
        (crossOrient (1 - η) (rankOneTriple f c).cross (-p.1) *
            crossOrient (1 - η) (rankOneTriple f c).cross (-p.2) *
          ∑ l ∈ ({0, 1} : Finset (Fin 6)), Q η (msSlice l p.1 p.2 ξ)).im +
      (rankOneTriple f c).diag η p.1 *
        (crossOrient (1 - η) (rankOneTriple f c).cross ξ *
            crossOrient (1 - η) (rankOneTriple f c).cross (-p.2) *
          ∑ l ∈ ({2, 3, 4, 5} : Finset (Fin 6)), Q η (msSlice l p.1 p.2 ξ)).im =
      f ξ * (2 * σ * f (-p.1) + 4 * σ * f p.1) * f (-p.2) := by
  set c' := orientConst (1 - η) c
  set s : ℂ := if η = 0 then 1 else -1
  simp only [crossOrient_rankOneTriple, sum_fin6_01, sum_fin6_2345]
  change f ξ * _ + f p.1 * _ = _
  have e1 : f ξ * (((f (-p.1) : ℂ) * c' * ((f (-p.2) : ℂ) * c') *
        (Q η (msSlice 0 p.1 p.2 ξ) + Q η (msSlice 1 p.1 p.2 ξ))).im) =
      (f ξ * f (-p.1) * f (-p.2)) *
        (c' ^ 2 * (Q η (msSlice 0 p.1 p.2 ξ) + Q η (msSlice 1 p.1 p.2 ξ))).im := by
    rw [show ((f (-p.1) : ℂ) * c' * ((f (-p.2) : ℂ) * c') *
        (Q η (msSlice 0 p.1 p.2 ξ) + Q η (msSlice 1 p.1 p.2 ξ))) =
        ((f (-p.1) * f (-p.2) : ℝ) : ℂ) *
          (c' ^ 2 * (Q η (msSlice 0 p.1 p.2 ξ) + Q η (msSlice 1 p.1 p.2 ξ))) by
      push_cast; ring, Complex.im_ofReal_mul]
    ring
  have e2 : f p.1 * (((f ξ : ℂ) * c' * ((f (-p.2) : ℂ) * c') *
        (Q η (msSlice 2 p.1 p.2 ξ) + Q η (msSlice 3 p.1 p.2 ξ) + Q η (msSlice 4 p.1 p.2 ξ) +
          Q η (msSlice 5 p.1 p.2 ξ))).im) =
      (f p.1 * f ξ * f (-p.2)) *
        (c' ^ 2 * (Q η (msSlice 2 p.1 p.2 ξ) + Q η (msSlice 3 p.1 p.2 ξ) +
          Q η (msSlice 4 p.1 p.2 ξ) + Q η (msSlice 5 p.1 p.2 ξ))).im := by
    rw [show ((f ξ : ℂ) * c' * ((f (-p.2) : ℂ) * c') *
        (Q η (msSlice 2 p.1 p.2 ξ) + Q η (msSlice 3 p.1 p.2 ξ) + Q η (msSlice 4 p.1 p.2 ξ) +
          Q η (msSlice 5 p.1 p.2 ξ))) =
        ((f ξ * f (-p.2) : ℝ) : ℂ) *
          (c' ^ 2 * (Q η (msSlice 2 p.1 p.2 ξ) + Q η (msSlice 3 p.1 p.2 ξ) +
            Q η (msSlice 4 p.1 p.2 ξ) + Q η (msSlice 5 p.1 p.2 ξ))) by
      push_cast; ring, Complex.im_ofReal_mul]
    ring
  have e1' : (f ξ * f (-p.1) * f (-p.2)) *
        (c' ^ 2 * (Q η (msSlice 0 p.1 p.2 ξ) + Q η (msSlice 1 p.1 p.2 ξ))).im =
      (f ξ * f (-p.1) * f (-p.2)) * (c' ^ 2 * (2 * s)).im := by
    refine mul_im_eq_of_ne_zero fun hA ↦ ?_
    obtain ⟨hξ, h1, h2⟩ := sqNorm_lt_of_mul_ne_zero hfR hA
    rw [sqNorm_neg] at h1 h2
    rw [Q_msSlice hχ hQ0 hQ1 h1 h2 hξ, Q_msSlice hχ hQ0 hQ1 h1 h2 hξ]
    ring
  have e2' : (f p.1 * f ξ * f (-p.2)) *
        (c' ^ 2 * (Q η (msSlice 2 p.1 p.2 ξ) + Q η (msSlice 3 p.1 p.2 ξ) +
          Q η (msSlice 4 p.1 p.2 ξ) + Q η (msSlice 5 p.1 p.2 ξ))).im =
      (f p.1 * f ξ * f (-p.2)) * (c' ^ 2 * (4 * s)).im := by
    refine mul_im_eq_of_ne_zero fun hB ↦ ?_
    obtain ⟨h1, hξ, h2⟩ := sqNorm_lt_of_mul_ne_zero hfR hB
    rw [sqNorm_neg] at h2
    rw [Q_msSlice hχ hQ0 hQ1 h1 h2 hξ, Q_msSlice hχ hQ0 hQ1 h1 h2 hξ,
      Q_msSlice hχ hQ0 hQ1 h1 h2 hξ, Q_msSlice hχ hQ0 hQ1 h1 h2 hξ]
    ring
  have hs : c' ^ 2 * s = Complex.I * σ := orientConst_sq_mul_sign hc2 η
  have i2 : (c' ^ 2 * (2 * s)).im = 2 * σ := by
    rw [show c' ^ 2 * (2 * s) = 2 * (c' ^ 2 * s) by ring, hs]
    simp
  have i4 : (c' ^ 2 * (4 * s)).im = 4 * σ := by
    rw [show c' ^ 2 * (4 * s) = 4 * (c' ^ 2 * s) by ring, hs]
    simp
  rw [e1, e2, e1', e2', i2, i4]
  ring

/-- The integrand of `𝓑^×(T,T,T)(ξ)` for the rank-one triple `T = f (1, 1, c)`, `|c| = 1`. -/
theorem effBx_integrand_rankOneTriple (hχ : ∀ x, sqNorm x < R ^ 2 → χ x = 1)
    (hQ0 : ∀ p, Q 0 p = ∏ j, χ (p j)) (hQ1 : ∀ p, Q 1 p = -∏ j, χ (p j))
    {f : (Fin d → ℝ) → ℝ} (hfR : ∀ x, f x ≠ 0 → sqNorm x < R ^ 2) {c : ℂ}
    (hc1 : conj c * c = 1) (ξ : Fin d → ℝ) (p : (Fin d → ℝ) × (Fin d → ℝ)) :
    conj ((rankOneTriple f c).cross (-p.2)) *
        ((rankOneTriple f c).cross ξ * conj ((rankOneTriple f c).cross (-p.1)) *
            ∑ l ∈ ({0, 1} : Finset (Fin 6)),
              (Q 0 (msSlice l p.1 p.2 ξ) - conj (Q 1 (msSlice l p.1 p.2 ξ))) +
          ((rankOneTriple f c).diag 1 ξ : ℂ) * ((rankOneTriple f c).diag 0 p.1 : ℂ) *
            ∑ l ∈ ({2, 3, 4, 5} : Finset (Fin 6)), Q 0 (msSlice l p.1 p.2 ξ) -
          ((rankOneTriple f c).diag 0 ξ : ℂ) * ((rankOneTriple f c).diag 1 p.1 : ℂ) *
            ∑ l ∈ ({2, 3, 4, 5} : Finset (Fin 6)), conj (Q 1 (msSlice l p.1 p.2 ξ))) =
      conj c * ((f ξ * (4 * f (-p.1) + 8 * f p.1) * f (-p.2) : ℝ) : ℂ) := by
  simp only [sum_fin6_01, sum_fin6_2345, rankOneTriple]
  set X := Q 0 (msSlice 0 p.1 p.2 ξ) - conj (Q 1 (msSlice 0 p.1 p.2 ξ)) +
    (Q 0 (msSlice 1 p.1 p.2 ξ) - conj (Q 1 (msSlice 1 p.1 p.2 ξ)))
  set Y := Q 0 (msSlice 2 p.1 p.2 ξ) + Q 0 (msSlice 3 p.1 p.2 ξ) + Q 0 (msSlice 4 p.1 p.2 ξ) +
    Q 0 (msSlice 5 p.1 p.2 ξ)
  set Z := conj (Q 1 (msSlice 2 p.1 p.2 ξ)) + conj (Q 1 (msSlice 3 p.1 p.2 ξ)) +
    conj (Q 1 (msSlice 4 p.1 p.2 ξ)) + conj (Q 1 (msSlice 5 p.1 p.2 ξ))
  have e : conj ((f (-p.2) : ℂ) * c) * ((f ξ : ℂ) * c * conj ((f (-p.1) : ℂ) * c) * X +
        (f ξ : ℂ) * (f p.1 : ℂ) * Y - (f ξ : ℂ) * (f p.1 : ℂ) * Z) =
      conj c * (((f ξ * f (-p.1) * f (-p.2) : ℝ) : ℂ) * ((conj c * c) * X) +
        ((f p.1 * f ξ * f (-p.2) : ℝ) : ℂ) * (Y - Z)) := by
    simp only [map_mul, Complex.conj_ofReal]
    push_cast
    ring
  have eX : ((f ξ * f (-p.1) * f (-p.2) : ℝ) : ℂ) * ((conj c * c) * X) =
      ((f ξ * f (-p.1) * f (-p.2) : ℝ) : ℂ) * 4 := by
    refine ofReal_mul_eq_of_ne_zero fun hA ↦ ?_
    obtain ⟨hξ, h1, h2⟩ := sqNorm_lt_of_mul_ne_zero hfR hA
    rw [sqNorm_neg] at h1 h2
    simp only [X, hc1, Q_msSlice hχ hQ0 hQ1 h1 h2 hξ]
    norm_num
  have eY : ((f p.1 * f ξ * f (-p.2) : ℝ) : ℂ) * (Y - Z) =
      ((f p.1 * f ξ * f (-p.2) : ℝ) : ℂ) * 8 := by
    refine ofReal_mul_eq_of_ne_zero fun hB ↦ ?_
    obtain ⟨h1, hξ, h2⟩ := sqNorm_lt_of_mul_ne_zero hfR hB
    rw [sqNorm_neg] at h2
    simp only [Y, Z, Q_msSlice hχ hQ0 hQ1 h1 h2 hξ]
    norm_num
  rw [e, eX, eY]
  push_cast
  ring

/-- **The cubic map on a rank-one triple, diagonal components.** For `T = f (1, 1, c)` with
`f` integrable and supported in `B_R(0)`, `\overline{c}² = iσ`, and `Q⁰ = -Q¹ = ∏_j χ(k_j)` with
`χ = 1` on `B_R(0)`: `𝓑^η(T,T,T)(ξ) = 12σ (∫ f)² (2π)^{-2d} f(ξ)`. -/
theorem effB_rankOneTriple (hχ : ∀ x, sqNorm x < R ^ 2 → χ x = 1)
    (hQ0 : ∀ p, Q 0 p = ∏ j, χ (p j)) (hQ1 : ∀ p, Q 1 p = -∏ j, χ (p j))
    {f : (Fin d → ℝ) → ℝ} (hf : Integrable f) (hfR : ∀ x, f x ≠ 0 → sqNorm x < R ^ 2)
    {σ : ℝ} {c : ℂ} (hc2 : conj c ^ 2 = Complex.I * σ) (η : Fin 2) (ξ : Fin d → ℝ) :
    effB Q η (rankOneTriple f c) (rankOneTriple f c) (rankOneTriple f c) ξ =
      12 * σ * ((∫ x, f x) ^ 2 / (2 * π) ^ (2 * d)) * f ξ := by
  have hprod : ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
      f ξ * (2 * σ * f (-p.1) + 4 * σ * f p.1) * f (-p.2) =
      (∫ x, f ξ * (2 * σ * f (-x) + 4 * σ * f x)) * ∫ y, f (-y) :=
    integral_prod_mul (fun x ↦ f ξ * (2 * σ * f (-x) + 4 * σ * f x)) (fun y ↦ f (-y))
  have hI : ∫ x, f ξ * (2 * σ * f (-x) + 4 * σ * f x) = f ξ * (6 * σ * ∫ x, f x) := by
    rw [integral_const_mul, integral_add (hf.comp_neg.const_mul _) (hf.const_mul _),
      integral_const_mul, integral_const_mul, integral_neg_eq_self]
    ring
  simp only [effB, effB_integrand_rankOneTriple hχ hQ0 hQ1 hfR hc2 η ξ]
  rw [hprod, hI, integral_neg_eq_self]
  ring

/-- **The cubic map on a rank-one triple, cross component** (hypotheses of `effB_rankOneTriple`,
and `|c| = 1`): `𝓑^×(T,T,T)(ξ) = 12σ (∫ f)² (2π)^{-2d} f(ξ) c`. -/
theorem effBx_rankOneTriple (hχ : ∀ x, sqNorm x < R ^ 2 → χ x = 1)
    (hQ0 : ∀ p, Q 0 p = ∏ j, χ (p j)) (hQ1 : ∀ p, Q 1 p = -∏ j, χ (p j))
    {f : (Fin d → ℝ) → ℝ} (hf : Integrable f) (hfR : ∀ x, f x ≠ 0 → sqNorm x < R ^ 2)
    {σ : ℝ} {c : ℂ} (hc1 : conj c * c = 1) (hc2 : conj c ^ 2 = Complex.I * σ)
    (ξ : Fin d → ℝ) :
    effBx Q (rankOneTriple f c) (rankOneTriple f c) (rankOneTriple f c) ξ =
      ((12 * σ * ((∫ x, f x) ^ 2 / (2 * π) ^ (2 * d)) * f ξ : ℝ) : ℂ) * c := by
  have hprod : ∫ p : (Fin d → ℝ) × (Fin d → ℝ), f ξ * (4 * f (-p.1) + 8 * f p.1) * f (-p.2) =
      (∫ x, f ξ * (4 * f (-x) + 8 * f x)) * ∫ y, f (-y) :=
    integral_prod_mul (fun x ↦ f ξ * (4 * f (-x) + 8 * f x)) (fun y ↦ f (-y))
  have hI : ∫ x, f ξ * (4 * f (-x) + 8 * f x) = f ξ * (12 * ∫ x, f x) := by
    rw [integral_const_mul, integral_add (hf.comp_neg.const_mul _) (hf.const_mul _),
      integral_const_mul, integral_const_mul, integral_neg_eq_self]
    ring
  have hJ : ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
      conj c * ((f ξ * (4 * f (-p.1) + 8 * f p.1) * f (-p.2) : ℝ) : ℂ) =
      conj c * ((12 * f ξ * (∫ x, f x) ^ 2 : ℝ) : ℂ) := by
    rw [integral_const_mul, integral_complex_ofReal, hprod, hI, integral_neg_eq_self]
    congr 2
    ring
  have hIc : -Complex.I * conj c = σ * c := by
    have hcne : conj c ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hc1
      exact zero_ne_one hc1
    refine mul_right_cancel₀ hcne ?_
    linear_combination (-Complex.I) * hc2 - (σ : ℂ) * hc1 - (σ : ℂ) * Complex.I_sq
  simp only [effBx, effBx_integrand_rankOneTriple hχ hQ0 hQ1 hfR hc1 ξ]
  rw [hJ, show -Complex.I / (((2 * π) ^ (2 * d) : ℝ) : ℂ) *
      (conj c * ((12 * f ξ * (∫ x, f x) ^ 2 : ℝ) : ℂ)) =
      (-Complex.I * conj c) * (((12 * f ξ * (∫ x, f x) ^ 2 : ℝ) : ℂ) /
        (((2 * π) ^ (2 * d) : ℝ) : ℂ)) by ring, hIc]
  push_cast
  ring

end Computation

/-! ### The phase `e^{-iσπ/4}` -/

/-- `|e^{-iσπ/4}| = 1`. -/
theorem conj_examplePhase_mul (σ : ℝ) : conj (examplePhase σ) * examplePhase σ = 1 := by
  rw [examplePhase, ← Complex.exp_conj, ← Complex.exp_add]
  convert Complex.exp_zero using 2
  simp only [map_div₀, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  norm_num
  ring

/-- `\overline{e^{-iσπ/4}}² = e^{iσπ/2} = iσ` for `σ = ±1`. -/
theorem conj_examplePhase_sq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    conj (examplePhase σ) ^ 2 = Complex.I * σ := by
  rw [examplePhase, ← Complex.exp_conj, ← Complex.exp_nat_mul]
  rcases hσ with rfl | rfl
  · convert Complex.exp_pi_div_two_mul_I using 2
    · simp only [map_div₀, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
      push_cast
      ring
    · simp
  · convert Complex.exp_neg_pi_div_two_mul_I using 2
    · simp only [map_div₀, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
      push_cast
      ring
    · simp

/-! ### The Example's data -/

/-- **The data of Example 1.2**: `m ∈ C_c^∞(B_R(0))` even and nonnegative with
`‖m‖_{L¹} = (2π)^d`, and `χ ∈ C_c^∞(ℝ^d)` even with `χ = 1` on `B_R(0)`.

The hypotheses are read as follows. `B_R(0) = {ξ | |ξ|² < R²}` is the open Euclidean ball
(`sqNorm`; `Metric.ball` on `Fin d → ℝ` would be a sup-norm ball); "smooth" is `C^∞`
(`ContDiff ℝ ∞`, written `((⊤ : ℕ∞) : WithTop ℕ∞)`; `⊤ : WithTop ℕ∞` would be analytic, which no
non-zero compactly supported function is); `m ∈ C_c^∞(B_R(0))` is: `m` smooth with support
(`tsupport`, closed) in `B_R(0)`, which makes it compactly supported
(`IsExampleData.hasCompactSupport_m`); `‖m‖_{L¹}` is `∫ ‖m‖`. `m` is real-valued ("nonnegative");
the codomain of `χ ∈ C_c^∞(ℝ^d)` is not stated, so `χ` is complex-valued, the general case (the
coefficients `Q^η` are complex-valued, and the paper writes function spaces of complex-valued
functions without a codomain); real cut-offs are the special case `χ = (b : ℂ)`. The computation
of `𝓑(M,M,M)` uses only `χ = 1` on `B_R(0)`; the smoothness and compact support of `χ` give
`Q^η ∈ L¹ ∩ W^{1,∞}` (`IsExampleData.integrable_Q`, `IsExampleData.lipschitz_Q`). -/
structure IsExampleData (R : ℝ) (m : (Fin d → ℝ) → ℝ) (χ : (Fin d → ℝ) → ℂ) : Prop where
  contDiff_m : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) m
  tsupport_m_subset : tsupport m ⊆ {ξ | sqNorm ξ < R ^ 2}
  even_m : ∀ ξ, m (-ξ) = m ξ
  nonneg_m : ∀ ξ, 0 ≤ m ξ
  integral_norm_m : ∫ ξ, ‖m ξ‖ = (2 * π) ^ d
  contDiff_χ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ
  hasCompactSupport_χ : HasCompactSupport χ
  even_χ : ∀ ξ, χ (-ξ) = χ ξ
  χ_eq_one : ∀ ξ, sqNorm ξ < R ^ 2 → χ ξ = 1

/-- The Example's initial datum `M = m (1, 1, e^{-iσπ/4}) = (M^{0,0}, M^{1,1}, M^{0,1}) ∈ X_eff`. -/
def exampleTriple (m : (Fin d → ℝ) → ℝ) (σ : ℝ) : EffTriple d :=
  rankOneTriple m (examplePhase σ)

/-- The Example's covariance matrix `(M^{η,η'})_{η,η' ∈ {0,1}}`: `M^{0,0} = M^{1,1} = m`,
`M^{0,1} = m e^{-iσπ/4}` and `M^{1,0} = \overline{M^{0,1}} = m e^{iσπ/4}` (the last entry is
implicit in the Example; it is forced by `\overline{M^{η,η'}} = M^{η',η}`, Section 1.2.1). -/
def exampleCov (m : (Fin d → ℝ) → ℝ) (σ : ℝ) : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ :=
  fun η η' ξ ↦ (m ξ : ℂ) * ![![1, examplePhase σ], ![conj (examplePhase σ), 1]] η η'

/-- The Example's solution `ρ(t) = M / √(1 - 24σt)`, the triple
`(1 - 24σt)^{-1/2} m · (1, 1, e^{-iσπ/4})`. -/
def exampleSolution (m : (Fin d → ℝ) → ℝ) (σ : ℝ) (t : ℝ) : EffTriple d :=
  rankOneTriple (fun ξ ↦ (√(1 - 24 * σ * t))⁻¹ * m ξ) (examplePhase σ)

/-- The real multiple `a u = (a u⁰, a u¹, a u^×)` of a triple. -/
def EffTriple.smul (a : ℝ) (u : EffTriple d) : EffTriple d :=
  ⟨fun η ξ ↦ a * u.diag η ξ, fun ξ ↦ a * u.cross ξ⟩

/-- The open Euclidean ball `B_R(0)` lies in the closed sup-norm ball of radius `|R|`. -/
theorem setOf_sqNorm_lt_subset_closedBall (R : ℝ) :
    {ξ : Fin d → ℝ | sqNorm ξ < R ^ 2} ⊆ Metric.closedBall 0 |R| := by
  intro ξ hξ
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (abs_nonneg R)]
  intro j
  have hj : ξ j ^ 2 ≤ sqNorm ξ :=
    Finset.single_le_sum (f := fun j ↦ ξ j ^ 2) (fun i _ ↦ sq_nonneg (ξ i)) (Finset.mem_univ j)
  rw [Real.norm_eq_abs]
  exact (sq_lt_sq.1 (lt_of_le_of_lt hj hξ)).le

namespace IsExampleData

variable {R : ℝ} {m : (Fin d → ℝ) → ℝ} {χ : (Fin d → ℝ) → ℂ}

theorem integral_m (h : IsExampleData R m χ) : ∫ ξ, m ξ = (2 * π) ^ d := by
  rw [← h.integral_norm_m]
  exact integral_congr_ae (Eventually.of_forall fun ξ ↦ (Real.norm_of_nonneg (h.nonneg_m ξ)).symm)

theorem sqNorm_lt_of_ne_zero (h : IsExampleData R m χ) {ξ : Fin d → ℝ} (hξ : m ξ ≠ 0) :
    sqNorm ξ < R ^ 2 :=
  h.tsupport_m_subset (subset_tsupport m hξ)

theorem eq_zero_of_le (h : IsExampleData R m χ) {ξ : Fin d → ℝ} (hξ : R ^ 2 ≤ sqNorm ξ) :
    m ξ = 0 := by
  by_contra hne
  exact absurd (h.sqNorm_lt_of_ne_zero hne) (not_lt.2 hξ)

/-- `m` has compact support (`m ∈ C_c^∞(B_R(0))`). -/
theorem hasCompactSupport_m (h : IsExampleData R m χ) : HasCompactSupport m :=
  (isCompact_closedBall 0 |R|).of_isClosed_subset (isClosed_tsupport m)
    (h.tsupport_m_subset.trans (setOf_sqNorm_lt_subset_closedBall R))

theorem continuous_m (h : IsExampleData R m χ) : Continuous m := h.contDiff_m.continuous

theorem integrable_m (h : IsExampleData R m χ) : Integrable m :=
  h.continuous_m.integrable_of_hasCompactSupport h.hasCompactSupport_m

/-- `m ≢ 0`: there is `ξ` with `m(ξ) > 0` (from `∫ m = (2π)^d ≠ 0` and `m ≥ 0`). -/
theorem exists_pos (h : IsExampleData R m χ) : ∃ ξ, 0 < m ξ := by
  by_contra hne
  simp only [not_exists, not_lt] at hne
  have h0 : m = fun _ ↦ 0 := funext fun ξ ↦ le_antisymm (hne ξ) (h.nonneg_m ξ)
  have h1 := h.integral_m
  rw [h0, integral_zero] at h1
  exact (pow_pos (by positivity : (0 : ℝ) < 2 * π) d).ne' h1.symm

end IsExampleData

/-! ### The coefficient `Q⁰ = -Q¹ = ∏_j χ(k_j)` -/

section Coefficient

variable {R : ℝ} {m : (Fin d → ℝ) → ℝ} {χ : (Fin d → ℝ) → ℂ} {Q : Fin 2 → Multiplier d}

theorem contDiff_prod_comp (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : Fin 5 → Fin d → ℝ ↦ ∏ j, χ (p j)) :=
  contDiff_prod fun j _ ↦ hχ.comp (contDiff_apply ℝ (fun _ : Fin 5 ↦ Fin d → ℝ) j)

theorem hasCompactSupport_prod_comp (hχ : HasCompactSupport χ) :
    HasCompactSupport (fun p : Fin 5 → Fin d → ℝ ↦ ∏ j, χ (p j)) := by
  refine HasCompactSupport.intro (K := Set.pi univ fun _ ↦ tsupport χ)
    (isCompact_univ_pi fun _ ↦ hχ) fun p hp ↦ ?_
  simp only [Set.mem_pi, mem_univ, true_implies, not_forall] at hp
  obtain ⟨j, hj⟩ := hp
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [image_eq_zero_of_notMem_tsupport hj])

/-- `Q^η ∈ L¹`. -/
theorem IsExampleData.integrable_Q (hdata : IsExampleData R m χ)
    (hQ0 : ∀ p, Q 0 p = ∏ j, χ (p j)) (hQ1 : ∀ p, Q 1 p = -∏ j, χ (p j))
    (η : Fin 2) : Integrable fun p ↦ Q η p := by
  have hF : Integrable (fun p : Fin 5 → Fin d → ℝ ↦ ∏ j, χ (p j)) :=
    (contDiff_prod_comp hdata.contDiff_χ).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_prod_comp hdata.hasCompactSupport_χ)
  have h0 : Integrable fun p ↦ Q 0 p := by
    simp only [hQ0]
    exact hF
  have h1 : Integrable fun p ↦ Q 1 p := by
    simp only [hQ1]
    exact hF.neg
  fin_cases η
  exacts [h0, h1]

/-- `Q^η` is Lipschitz (smooth with compact support). -/
theorem IsExampleData.lipschitz_Q (hdata : IsExampleData R m χ)
    (hQ0 : ∀ p, Q 0 p = ∏ j, χ (p j)) (hQ1 : ∀ p, Q 1 p = -∏ j, χ (p j))
    (η : Fin 2) : ∃ K, LipschitzWith K fun p ↦ Q η p := by
  have hd := (contDiff_prod_comp hdata.contDiff_χ).of_le
    (show (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) by exact_mod_cast le_top)
  have hc := hasCompactSupport_prod_comp hdata.hasCompactSupport_χ
  have h0 : ∃ K, LipschitzWith K fun p ↦ Q 0 p := by
    obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hd one_ne_zero
    refine ⟨K, ?_⟩
    simp only [hQ0]
    exact hK
  have h1 : ∃ K, LipschitzWith K fun p ↦ Q 1 p := by
    obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc.neg hd.neg one_ne_zero
    refine ⟨K, ?_⟩
    simp only [hQ1]
    exact hK
  fin_cases η
  exacts [h0, h1]

end Coefficient

/-! ### (a) `𝓑(M, M, M) = 12σM` -/

section PartA

variable {R : ℝ} {m : (Fin d → ℝ) → ℝ} {χ : (Fin d → ℝ) → ℂ} {Q : Fin 2 → Multiplier d} {σ : ℝ}

/-- The cubic map on `f · M` for a real multiple `f = a m`: `𝓑^η = 12σ a³ m`. -/
theorem effB_smul_exampleTriple (hdata : IsExampleData R m χ) (hσ : σ = 1 ∨ σ = -1)
    (hQ0 : ∀ p, Q 0 p = ∏ j, χ (p j)) (hQ1 : ∀ p, Q 1 p = -∏ j, χ (p j))
    (a : ℝ) (η : Fin 2) (ξ : Fin d → ℝ) :
    effB Q η (rankOneTriple (fun x ↦ a * m x) (examplePhase σ))
        (rankOneTriple (fun x ↦ a * m x) (examplePhase σ))
        (rankOneTriple (fun x ↦ a * m x) (examplePhase σ)) ξ =
      12 * σ * a ^ 3 * m ξ := by
  have hfR : ∀ x, a * m x ≠ 0 → sqNorm x < R ^ 2 := fun x hx ↦
    hdata.sqNorm_lt_of_ne_zero (right_ne_zero_of_mul hx)
  rw [effB_rankOneTriple hdata.χ_eq_one hQ0 hQ1 (hdata.integrable_m.const_mul a) hfR
    (conj_examplePhase_sq hσ) η ξ, integral_const_mul, hdata.integral_m]
  have h2π : ((2 * π) ^ (2 * d) : ℝ) ≠ 0 := by positivity
  rw [mul_pow, ← pow_mul, mul_comm d 2]
  field_simp

/-- The cross component of the cubic map on `a M`: `𝓑^× = 12σ a³ m e^{-iσπ/4}`. -/
theorem effBx_smul_exampleTriple (hdata : IsExampleData R m χ) (hσ : σ = 1 ∨ σ = -1)
    (hQ0 : ∀ p, Q 0 p = ∏ j, χ (p j)) (hQ1 : ∀ p, Q 1 p = -∏ j, χ (p j))
    (a : ℝ) (ξ : Fin d → ℝ) :
    effBx Q (rankOneTriple (fun x ↦ a * m x) (examplePhase σ))
        (rankOneTriple (fun x ↦ a * m x) (examplePhase σ))
        (rankOneTriple (fun x ↦ a * m x) (examplePhase σ)) ξ =
      ((12 * σ * a ^ 3 * m ξ : ℝ) : ℂ) * examplePhase σ := by
  have hfR : ∀ x, a * m x ≠ 0 → sqNorm x < R ^ 2 := fun x hx ↦
    hdata.sqNorm_lt_of_ne_zero (right_ne_zero_of_mul hx)
  rw [effBx_rankOneTriple hdata.χ_eq_one hQ0 hQ1 (hdata.integrable_m.const_mul a) hfR
    (conj_examplePhase_mul σ) (conj_examplePhase_sq hσ) ξ, integral_const_mul, hdata.integral_m]
  congr 2
  have h2π : ((2 * π) ^ (2 * d) : ℝ) ≠ 0 := by positivity
  rw [mul_pow, ← pow_mul, mul_comm d 2]
  field_simp

/-- **Example 1.2, `𝓑(M,M,M) = 12σM`, diagonal components**: for the Example's data,
`Q⁰ = -Q¹ = ∏_{j=1}^5 χ(k_j)`, `σ ∈ {±1}` and `M = m (1, 1, e^{-iσπ/4})`,
`𝓑^η(M,M,M)(ξ) = 12σ m(ξ)` for `η = 0, 1` and every `ξ`. -/
theorem example_effB (hdata : IsExampleData R m χ) (hσ : σ = 1 ∨ σ = -1)
    (hQ0 : ∀ p, Q 0 p = ∏ j, χ (p j)) (hQ1 : ∀ p, Q 1 p = -∏ j, χ (p j))
    (η : Fin 2) (ξ : Fin d → ℝ) :
    effB Q η (exampleTriple m σ) (exampleTriple m σ) (exampleTriple m σ) ξ = 12 * σ * m ξ := by
  have h := effB_smul_exampleTriple hdata hσ hQ0 hQ1 1 η ξ
  simp only [one_mul, one_pow, mul_one] at h
  exact h

/-- **Example 1.2, `𝓑(M,M,M) = 12σM`, cross component**: `𝓑^×(M,M,M)(ξ) = 12σ M^×(ξ)` for
every `ξ`. -/
theorem example_effBx (hdata : IsExampleData R m χ) (hσ : σ = 1 ∨ σ = -1)
    (hQ0 : ∀ p, Q 0 p = ∏ j, χ (p j)) (hQ1 : ∀ p, Q 1 p = -∏ j, χ (p j))
    (ξ : Fin d → ℝ) :
    effBx Q (exampleTriple m σ) (exampleTriple m σ) (exampleTriple m σ) ξ =
      12 * σ * (exampleTriple m σ).cross ξ := by
  have h := effBx_smul_exampleTriple hdata hσ hQ0 hQ1 1 ξ
  simp only [one_mul, one_pow, mul_one] at h
  rw [exampleTriple, h, rankOneTriple]
  push_cast
  ring

/-- **Example 1.2: `𝓑(M,M,M) = 12σM`**, as an identity of triples (`effBTriple` is the triple
`(𝓑⁰, 𝓑¹, 𝓑^×)`). -/
theorem example_effBTriple (hdata : IsExampleData R m χ) (hσ : σ = 1 ∨ σ = -1)
    (hQ0 : ∀ p, Q 0 p = ∏ j, χ (p j)) (hQ1 : ∀ p, Q 1 p = -∏ j, χ (p j)) :
    effBTriple Q (exampleTriple m σ) (exampleTriple m σ) (exampleTriple m σ) =
      (exampleTriple m σ).smul (12 * σ) := by
  refine EffTriple.ext (funext fun η ↦ funext fun ξ ↦ ?_) (funext fun ξ ↦ ?_)
  · exact example_effB hdata hσ hQ0 hQ1 η ξ
  · change effBx Q _ _ _ ξ = ((12 * σ : ℝ) : ℂ) * (exampleTriple m σ).cross ξ
    rw [example_effBx hdata hσ hQ0 hQ1 ξ]
    push_cast
    ring

end PartA

/-! ### General facts on solutions of (MS) -/

section MSFacts

variable {Q : Fin 2 → Multiplier d} {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ}

/-- A `C([0,δ], B)` path restricts to a `C([0,δ'], B)` path for `δ' ≤ δ`. -/
theorem IsContinuousW1InfW11Path.mono {δ δ' : ℝ} {ρ : ℝ → (Fin d → ℝ) → ℂ}
    (h : IsContinuousW1InfW11Path δ ρ) (hδ : δ' ≤ δ) : IsContinuousW1InfW11Path δ' ρ := by
  obtain ⟨g, hg, hc⟩ := h
  have hsub : Icc 0 δ' ⊆ Icc 0 δ := Icc_subset_Icc le_rfl hδ
  exact ⟨g, fun t ht ↦ hg t (hsub ht), fun t₀ ht₀ ↦
    (hc t₀ (hsub ht₀)).mono_left (nhdsWithin_mono _ hsub)⟩

/-- A solution of (MS) on `[0,δ]` restricts to a solution on `[0,δ']` for `δ' ≤ δ`. -/
theorem IsMSSolution.mono {δ δ' : ℝ} {ρ : ℝ → EffTriple d} (h : IsMSSolution Q M δ ρ)
    (hδ : δ' ≤ δ) : IsMSSolution Q M δ' ρ := by
  have hsub : Icc 0 δ' ⊆ Icc 0 δ := Icc_subset_Icc le_rfl hδ
  exact ⟨fun η ↦ IsContinuousW1InfW11Path.mono (h.continuous_diag η) hδ,
    IsContinuousW1InfW11Path.mono h.continuous_cross hδ, h.initial_diag, h.initial_cross,
    fun η ξ t ht ↦ (h.hasDerivWithinAt_diag η ξ t (hsub ht)).mono hsub,
    fun ξ t ht ↦ (h.hasDerivWithinAt_cross ξ t (hsub ht)).mono hsub⟩

/-- **Uniqueness for (MS) on every `[0,δ]`** (for Lipschitz `Q`): through the rescaling
`isMSSolutionLib_of_isMSSolution` (with `a = c = 1`, `b = (2π)^d`), from the library's uniqueness
`IsMSSolutionLib.unique` (Gronwall on `[0,δ]`, no smallness of `δ`). -/
theorem IsMSSolution.unique (hQ : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p) {δ : ℝ}
    {ρ ρ' : ℝ → EffTriple d} (h : IsMSSolution Q M δ ρ) (h' : IsMSSolution Q M δ ρ') :
    ∀ t ∈ Icc 0 δ, ρ' t = ρ t := by
  intro t ht
  have hb : ((2 * π) ^ d : ℝ) ≠ 0 := by positivity
  have hb2 : ((2 * π) ^ d : ℝ) ^ 2 = (2 * π) ^ (2 * d) := by rw [← pow_mul, mul_comm d 2]
  have H := isMSSolutionLib_of_isMSSolution (a := 1) (c := 1) one_pos (one_mul 1) hb2 h
  have H' := isMSSolutionLib_of_isMSSolution (a := 1) (c := 1) one_pos (one_mul 1) hb2 h'
  have hQ' : ∀ η, ∃ K, LipschitzWith K fun p ↦ ((1 : ℝ) • Q η) p := by
    simpa only [one_smul] using hQ
  rw [one_mul] at H H'
  obtain ⟨hd, hx⟩ := IsMSSolutionLib.unique hQ' H H' t ht
  simp only [one_mul] at hd hx
  refine EffTriple.ext (funext fun η ↦ funext fun ξ ↦ ?_) ?_
  · have h1 := congrFun (hd η) ξ
    simp only [Pi.smul_apply, Complex.real_smul] at h1
    exact_mod_cast mul_left_cancel₀ (by exact_mod_cast inv_ne_zero hb) h1
  · exact smul_right_injective _ (inv_ne_zero hb) hx

/-- A `C([0,δ], B)` path `t ↦ a(t) u` for `u ∈ B` and `a` continuous on `[0,δ]`. -/
theorem isContinuousW1InfW11Path_smul {δ : ℝ} {a : ℝ → ℝ} (ha : ContinuousOn a (Icc 0 δ))
    {u : (Fin d → ℝ) → ℂ} (hu : MemW1InfW11 u) :
    IsContinuousW1InfW11Path δ (fun t ↦ a t • u) := by
  have h := BSpace.isContinuousW1InfW11Path_of_continuousOn
    (u := fun t ↦ a t • BSpace.mk u hu) (ha.smul continuousOn_const)
  simpa only [BSpace.coe_smul, BSpace.coe_mk] using h

end MSFacts

/-! ### (b) The explicit solution and its uniqueness -/

section PartB

variable {R : ℝ} {m : (Fin d → ℝ) → ℝ} {χ : (Fin d → ℝ) → ℂ} {Q : Fin 2 → Multiplier d} {σ : ℝ}

/-- `1 - 24σt > 0` on `[0,δ]` when `24σδ < 1`. -/
theorem one_sub_pos_of_mem_Icc {δ t : ℝ} (hδ : 24 * σ * δ < 1) (ht : t ∈ Icc 0 δ) :
    0 < 1 - 24 * σ * t := by
  rcases le_or_gt 0 σ with hσ | hσ
  · nlinarith [ht.2, mul_le_mul_of_nonneg_left ht.2 hσ]
  · nlinarith [ht.1, mul_le_mul_of_nonpos_left ht.1 hσ.le]

/-- The amplitude `a(t) = (1 - 24σt)^{-1/2}` solves `a' = 12σ a³`. -/
theorem hasDerivAt_exampleAmp {t : ℝ} (ht : 0 < 1 - 24 * σ * t) :
    HasDerivAt (fun τ ↦ (√(1 - 24 * σ * τ))⁻¹) (12 * σ * ((√(1 - 24 * σ * t))⁻¹) ^ 3) t := by
  have h1 : HasDerivAt (fun τ ↦ 1 - 24 * σ * τ) (-(24 * σ)) t := by
    simpa using ((hasDerivAt_id t).const_mul (24 * σ)).const_sub 1
  have hs : 0 < √(1 - 24 * σ * t) := Real.sqrt_pos.2 ht
  have h3 := (h1.sqrt ht.ne').inv hs.ne'
  convert h3 using 1
  field_simp
  ring

theorem continuousOn_exampleAmp {δ : ℝ} (hδ : 24 * σ * δ < 1) :
    ContinuousOn (fun τ ↦ (√(1 - 24 * σ * τ))⁻¹) (Icc 0 δ) := fun _ ht ↦
  (hasDerivAt_exampleAmp (one_sub_pos_of_mem_Icc hδ ht)).continuousAt.continuousWithinAt

/-- Smooth compactly supported functions lie in `B = W^{1,∞} ∩ W^{1,1}`. -/
theorem memW1InfW11_of_contDiff {u : (Fin d → ℝ) → ℂ} (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) : MemW1InfW11 u := by
  rw [memW1InfW11_iff]
  exact ⟨hc.exists_bound_of_continuous hu.continuous,
    ContDiff.lipschitzWith_of_hasCompactSupport hc hu one_ne_zero,
    hu.continuous.integrable_of_hasCompactSupport hc,
    (hu.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hc.fderiv ℝ)⟩

/-- `m c ∈ B` for every constant `c`. -/
theorem IsExampleData.memW1InfW11_mul (hdata : IsExampleData R m χ) (c : ℂ) :
    MemW1InfW11 fun ξ ↦ (m ξ : ℂ) * c := by
  refine memW1InfW11_of_contDiff
    (((Complex.ofRealCLM.contDiff.comp hdata.contDiff_m).mul contDiff_const).of_le
      (by exact_mod_cast le_top)) ?_
  exact hdata.hasCompactSupport_m.mono fun ξ hξ h0 ↦ hξ (by simp [h0])

/-- **Example 1.2, existence**: for every `δ` with `24σδ < 1`, `ρ(t) = M / √(1 - 24σt)` solves
(MS) on `[0,δ]`. -/
theorem example_isMSSolution (hdata : IsExampleData R m χ) (hσ : σ = 1 ∨ σ = -1)
    (hQ0 : ∀ p, Q 0 p = ∏ j, χ (p j)) (hQ1 : ∀ p, Q 1 p = -∏ j, χ (p j))
    {δ : ℝ} (hδ : 24 * σ * δ < 1) :
    IsMSSolution Q (exampleCov m σ) δ (exampleSolution m σ) := by
  have hu := hdata.memW1InfW11_mul 1
  have hux := hdata.memW1InfW11_mul (examplePhase σ)
  simp only [mul_one] at hu
  have hpath : ∀ c : ℂ, (fun t ξ ↦ (((√(1 - 24 * σ * t))⁻¹ * m ξ : ℝ) : ℂ) * c) =
      fun t ↦ (√(1 - 24 * σ * t))⁻¹ • fun ξ ↦ (m ξ : ℂ) * c := by
    intro c
    funext t ξ
    simp only [Pi.smul_apply, Complex.real_smul]
    push_cast
    ring
  refine ⟨fun η ↦ ?_, ?_, fun η ξ ↦ ?_, ?_, fun η ξ t ht ↦ ?_, fun ξ t ht ↦ ?_⟩
  · have h1 := hpath 1
    simp only [mul_one] at h1
    have h := isContinuousW1InfW11Path_smul (continuousOn_exampleAmp hδ) hu
    rw [← h1] at h
    exact h
  · have h := isContinuousW1InfW11Path_smul (continuousOn_exampleAmp hδ) hux
    rw [← hpath] at h
    exact h
  · fin_cases η <;> simp [exampleSolution, rankOneTriple, exampleCov]
  · funext ξ
    simp [exampleSolution, rankOneTriple, exampleCov]
  · have hD := ((hasDerivAt_exampleAmp (one_sub_pos_of_mem_Icc hδ ht)).mul_const
      (m ξ)).hasDerivWithinAt (s := Icc 0 δ)
    rw [exampleSolution, effB_smul_exampleTriple hdata hσ hQ0 hQ1]
    exact hD
  · have hD := (((hasDerivAt_exampleAmp (one_sub_pos_of_mem_Icc hδ ht)).mul_const
      (m ξ)).ofReal_comp.mul_const (examplePhase σ)).hasDerivWithinAt (s := Icc 0 δ)
    rw [exampleSolution, effBx_smul_exampleTriple hdata hσ hQ0 hQ1]
    exact hD

/-- **Example 1.2, the solution** ("Hence, the solution to (MS) is given by
`ρ(t) = M/√(1 - 24σt)`"): for every `δ` with `24σδ < 1`, `ρ(t) = M / √(1 - 24σt)` solves (MS) on
`[0,δ]`, and every solution of (MS) on `[0,δ]` equals it on `[0,δ]`. (The `δ > 0` of (MS) is not
needed.) -/
theorem example_solution (hdata : IsExampleData R m χ) (hσ : σ = 1 ∨ σ = -1)
    (hQ0 : ∀ p, Q 0 p = ∏ j, χ (p j)) (hQ1 : ∀ p, Q 1 p = -∏ j, χ (p j))
    {δ : ℝ} (hδ : 24 * σ * δ < 1) :
    IsMSSolution Q (exampleCov m σ) δ (exampleSolution m σ) ∧
      ∀ ρ, IsMSSolution Q (exampleCov m σ) δ ρ → ∀ t ∈ Icc 0 δ, ρ t = exampleSolution m σ t :=
  ⟨example_isMSSolution hdata hσ hQ0 hQ1 hδ, fun _ hρ ↦
    IsMSSolution.unique (hdata.lipschitz_Q hQ0 hQ1)
      (example_isMSSolution hdata hσ hQ0 hQ1 hδ) hρ⟩

end PartB

/-! ### (c) Blow-up for `σ = 1`, decay for `σ = -1` -/

section PartC

variable {R : ℝ} {m : (Fin d → ℝ) → ℝ} {χ : (Fin d → ℝ) → ℂ} {Q : Fin 2 → Multiplier d}

/-- For `σ = 1`, the amplitude `(1 - 24t)^{-1/2}` tends to `+∞` as `t ↑ 1/24`. -/
theorem tendsto_exampleAmp_one :
    Tendsto (fun t : ℝ ↦ (√(1 - 24 * 1 * t))⁻¹) (𝓝[<] (1 / 24)) atTop := by
  have hc : Continuous (fun t : ℝ ↦ √(1 - 24 * 1 * t)) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).sqrt
  have h1 : √(1 - 24 * 1 * (1 / 24 : ℝ)) = 0 := by norm_num
  have h0 : Tendsto (fun t : ℝ ↦ √(1 - 24 * 1 * t)) (𝓝[<] (1 / 24)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h2 := hc.tendsto (1 / 24)
      rw [h1] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Real.sqrt_pos.2 (by linarith [show t < 1 / 24 from ht])
  exact tendsto_inv_nhdsGT_zero.comp h0

/-- **Blow-up of the solution for `σ = 1`**: at every `ξ` with `m(ξ) > 0` (such `ξ` exist,
`IsExampleData.exists_pos`), `ρ^η(t,ξ) → +∞` as `t ↑ 1/24`. -/
theorem tendsto_exampleSolution_one {ξ : Fin d → ℝ} (hξ : 0 < m ξ) (η : Fin 2) :
    Tendsto (fun t ↦ (exampleSolution m 1 t).diag η ξ) (𝓝[<] (1 / 24)) atTop :=
  tendsto_exampleAmp_one.atTop_mul_const hξ

/-- **Example 1.2, `σ = 1`: blow-up in finite time.** There is no solution of (MS) on `[0,δ]` for
any `δ ≥ 1/24`: on `[0,1/24)` a solution equals `M/√(1 - 24t)` (`example_solution`), which is
unbounded near `t = 1/24` at every `ξ` with `m(ξ) > 0`, whereas a solution on `[0,δ] ∋ 1/24` is
continuous at `1/24`. -/
theorem example_not_isMSSolution_one (hdata : IsExampleData R m χ)
    (hQ0 : ∀ p, Q 0 p = ∏ j, χ (p j)) (hQ1 : ∀ p, Q 1 p = -∏ j, χ (p j))
    {δ : ℝ} (hδ : 1 / 24 ≤ δ) (ρ : ℝ → EffTriple d) :
    ¬ IsMSSolution Q (exampleCov m 1) δ ρ := by
  intro h
  obtain ⟨ξ₀, hξ₀⟩ := hdata.exists_pos
  have h24 : (0 : ℝ) < 1 / 24 := by norm_num
  have heq : ∀ t ∈ Ico (0 : ℝ) (1 / 24),
      (ρ t).diag 0 ξ₀ = (exampleSolution m 1 t).diag 0 ξ₀ := by
    intro t ht
    have ht24 : 24 * 1 * t < 1 := by linarith [ht.2]
    rw [(example_solution hdata (Or.inl rfl) hQ0 hQ1 ht24).2 ρ (h.mono (ht.2.le.trans hδ)) t
      ⟨ht.1, le_rfl⟩]
  have hsub : Ico (0 : ℝ) (1 / 24) ⊆ Icc 0 δ := fun t ht ↦ ⟨ht.1, ht.2.le.trans hδ⟩
  have hcont : ContinuousWithinAt (fun τ ↦ (ρ τ).diag 0 ξ₀) (Ico 0 (1 / 24)) (1 / 24) :=
    ((h.hasDerivWithinAt_diag 0 ξ₀ (1 / 24) ⟨h24.le, hδ⟩).continuousWithinAt).mono hsub
  rw [ContinuousWithinAt, nhdsWithin_Ico_eq_nhdsLT h24] at hcont
  have hinf : Tendsto (fun τ ↦ (ρ τ).diag 0 ξ₀) (𝓝[<] (1 / 24)) atTop := by
    refine (tendsto_exampleSolution_one hξ₀ 0).congr' ?_
    rw [← nhdsWithin_Ico_eq_nhdsLT h24]
    filter_upwards [self_mem_nhdsWithin] with t ht using (heq t ht).symm
  exact not_tendsto_nhds_of_tendsto_atTop hinf _ hcont

/-- **Example 1.2, `σ = -1`: global existence.** For every `δ ≥ 0`, `ρ(t) = M/√(1 + 24t)` is the
unique solution of (MS) on `[0,δ]`. -/
theorem example_solution_neg_one (hdata : IsExampleData R m χ)
    (hQ0 : ∀ p, Q 0 p = ∏ j, χ (p j)) (hQ1 : ∀ p, Q 1 p = -∏ j, χ (p j))
    {δ : ℝ} (hδ : 0 ≤ δ) :
    IsMSSolution Q (exampleCov m (-1)) δ (exampleSolution m (-1)) ∧
      ∀ ρ, IsMSSolution Q (exampleCov m (-1)) δ ρ →
        ∀ t ∈ Icc 0 δ, ρ t = exampleSolution m (-1) t :=
  example_solution hdata (Or.inr rfl) hQ0 hQ1 (by linarith)

/-- For `σ = -1`, the amplitude `(1 + 24t)^{-1/2}` tends to `0` as `t → ∞`. -/
theorem tendsto_exampleAmp_neg_one :
    Tendsto (fun t : ℝ ↦ (√(1 - 24 * (-1) * t))⁻¹) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ 1 - 24 * (-1) * t) atTop atTop := by
    have h2 : (fun t : ℝ ↦ 1 - 24 * (-1) * t) = fun t ↦ 1 + 24 * t := by
      funext t
      ring
    rw [h2]
    exact tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop (by norm_num))
  exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h1)

/-- `a(t) u → 0` uniformly when `a(t) → 0` and `u` is bounded. -/
theorem tendstoUniformly_smul_of_bounded {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ → ℝ} (ha : Tendsto a atTop (𝓝 0)) {u : X → E} {B : ℝ} (hB : ∀ x, ‖u x‖ ≤ B) :
    TendstoUniformly (fun t x ↦ a t • u x) (fun _ ↦ 0) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hB1 : 0 < |B| + 1 := by positivity
  filter_upwards [ha (Metric.ball_mem_nhds 0 (div_pos hε hB1))] with t ht x
  rw [mem_preimage, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
  rw [dist_zero_left, norm_smul, Real.norm_eq_abs]
  calc |a t| * ‖u x‖ ≤ |a t| * (|B| + 1) := by
        gcongr
        linarith [hB x, le_abs_self B]
    _ < ε / (|B| + 1) * (|B| + 1) := by gcongr
    _ = ε := by field_simp

/-- **Example 1.2, `σ = -1`: decay.** The solution `ρ(t) = M/√(1 + 24t)` tends to `0` uniformly
in `ξ` as `t → ∞`, in each component. -/
theorem example_tendstoUniformly_neg_one (hdata : IsExampleData R m χ) :
    (∀ η, TendstoUniformly (fun t ξ ↦ (exampleSolution m (-1) t).diag η ξ) (fun _ ↦ 0) atTop) ∧
      TendstoUniformly (fun t ξ ↦ (exampleSolution m (-1) t).cross ξ) (fun _ ↦ 0) atTop := by
  obtain ⟨C, hC⟩ := hdata.hasCompactSupport_m.exists_bound_of_continuous hdata.continuous_m
  refine ⟨fun η ↦ ?_, ?_⟩
  · have h := tendstoUniformly_smul_of_bounded tendsto_exampleAmp_neg_one hC
    simp only [smul_eq_mul] at h
    exact h
  · have hC' : ∀ ξ, ‖(m ξ : ℂ) * examplePhase (-1)‖ ≤ C * ‖examplePhase (-1)‖ := fun ξ ↦ by
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (hC ξ) (norm_nonneg _)
    have h := tendstoUniformly_smul_of_bounded tendsto_exampleAmp_neg_one hC'
    have hfun : (fun t ξ ↦ (exampleSolution m (-1) t).cross ξ) =
        fun t ξ ↦ (√(1 - 24 * (-1) * t))⁻¹ • ((m ξ : ℂ) * examplePhase (-1)) := by
      funext t ξ
      simp only [exampleSolution, rankOneTriple, Complex.real_smul]
      push_cast
      ring
    rw [hfun]
    exact h

/-- **Example 1.2, `σ = -1`: the macroscopic solution decays to zero as `t → ∞`**, uniformly
in `ξ`, stated for every solution of (MS): for every `ε > 0` there is `T ≥ 0` such that every
solution `ρ` of (MS) on any `[0,δ]` satisfies `|ρ^η(t,ξ)| ≤ ε` and `|ρ^×(t,ξ)| ≤ ε` for all
`t ∈ [T,δ]`, `ξ ∈ ℝ^d` and `η`. -/
theorem example_decay_neg_one (hdata : IsExampleData R m χ)
    (hQ0 : ∀ p, Q 0 p = ∏ j, χ (p j)) (hQ1 : ∀ p, Q 1 p = -∏ j, χ (p j))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T ≥ (0 : ℝ), ∀ (δ : ℝ) (ρ : ℝ → EffTriple d), IsMSSolution Q (exampleCov m (-1)) δ ρ →
      ∀ t ∈ Icc T δ, ∀ ξ, (∀ η, |(ρ t).diag η ξ| ≤ ε) ∧ ‖(ρ t).cross ξ‖ ≤ ε := by
  obtain ⟨hdiag, hcross⟩ := example_tendstoUniformly_neg_one hdata
  have h0 := Metric.tendstoUniformly_iff.1 (hdiag 0) ε hε
  have h1 := Metric.tendstoUniformly_iff.1 (hdiag 1) ε hε
  have hx := Metric.tendstoUniformly_iff.1 hcross ε hε
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 ((h0.and h1).and hx)
  refine ⟨max T₀ 0, le_max_right _ _, fun δ ρ hρ t ht ξ ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_right _ _).trans ht.1
  have hδ : 0 ≤ δ := ht0.trans ht.2
  rw [(example_solution_neg_one hdata hQ0 hQ1 hδ).2 ρ hρ t ⟨ht0, ht.2⟩]
  obtain ⟨⟨hd0, hd1⟩, hdx⟩ := hT₀ t ((le_max_left _ _).trans ht.1)
  refine ⟨fun η ↦ ?_, ?_⟩
  · fin_cases η
    · have h := hd0 ξ
      rw [dist_zero_left, Real.norm_eq_abs] at h
      exact h.le
    · have h := hd1 ξ
      rw [dist_zero_left, Real.norm_eq_abs] at h
      exact h.le
  · have h := hdx ξ
    rw [dist_zero_left] at h
    exact h.le

end PartC

end WaveTurbulence
