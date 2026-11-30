/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.HyperRpowFamily

/-!
# Gaussian hypercontractivity (Lemma A.2): the chaos form, every real `p ≥ 2`

Lemma A.2 (Gaussian hypercontractivity) of the paper: let `{g_k}` be jointly centred complex
Gaussian random variables, `ι_j ∈ {±}` and
`X(ω) := ∑_{k_1,…,k_n} a_{k_1…k_n} ∏_{j=1}^n g_{k_j}^{ι_j}(ω)` (eq. (A.2)). Then for `p ≥ 2`,
`E|X|^p ≤ (p-1)^{np/2} (E|X|²)^{p/2}` (eq. (A.3)).

Notes on the formal statement.
* `g^{+} = g`, `g^{-} = ḡ` (`signPow`), with signs in `ℤˣ` as elsewhere in the library; the
  code calls the signs `ζ`.
* The sum is over `(k_1,…,k_n)`; the paper leaves its range implicit. We make the finiteness
  assumption explicit: the coefficients `a : (Fin n → κ) →₀ ℂ` have finite support, the modes
  `k` range over an arbitrary type `κ`.
* `E(|X|²)^{p/2}` is `(E|X|²)^{p/2}`.

This file proves the inequality for every real `p ≥ 2` with the exact constant.

* `chaos g ζ a ω`: the random variable `X(ω)`;
* `hyper_chaos_gaussian`: the inequality for any family `g` whose finite subfamilies are jointly
  Gaussian (any mean, any covariance), which contains the families of Lemma A.2;
* `integrable_chaos_rpow`: `|X|^p` is integrable.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence.Hyper

open MeasureTheory ProbabilityTheory Finset

/-- `z^{ζ}` for a sign `ζ ∈ {±}`: `z^{+} = z` and `z^{-} = z̄`. -/
def signPow (ζ : ℤˣ) (z : ℂ) : ℂ := if ζ = 1 then z else starRingEnd ℂ z

/-- The random variable `X(ω) = ∑_{k_1,…,k_n} a_{k_1…k_n} ∏_{j=1}^n g_{k_j}^{ζ_j}(ω)` of
eq. (A.2), with finitely supported coefficients `a`. -/
def chaos {κ Ω : Type*} {n : ℕ} (g : κ → Ω → ℂ) (ζ : Fin n → ℤˣ) (a : (Fin n → κ) →₀ ℂ)
    (ω : Ω) : ℂ :=
  a.sum fun k c ↦ c * ∏ j, signPow (ζ j) (g (k j) ω)

section RealCoordinates

variable {κ : Type*} [DecidableEq κ] (s : Finset κ)

/-- The complex coordinate `x_{(k,re)} + i x_{(k,im)}` of a point of `ℝ^{s × {re,im}}`. -/
def coordC (x : s × Bool → ℝ) (k : κ) : ℂ :=
  if hk : k ∈ s then (x (⟨k, hk⟩, true) : ℂ) + (x (⟨k, hk⟩, false) : ℂ) * Complex.I else 0

theorem coordC_mem (k : κ) : (fun x ↦ coordC s x k) ∈ polyFns (s × Bool → ℝ) 1 := by
  by_cases hk : k ∈ s
  · have e : (fun x ↦ coordC s x k) =
        (fun x ↦ (LinearMap.proj (R := ℝ) (φ := fun _ : s × Bool ↦ ℝ) (⟨k, hk⟩, true) x : ℂ)) +
        Complex.I • fun x ↦
          (LinearMap.proj (R := ℝ) (φ := fun _ : s × Bool ↦ ℝ) (⟨k, hk⟩, false) x : ℂ) := by
      funext x
      simp only [coordC, hk, dite_true, Pi.add_apply, Pi.smul_apply, LinearMap.proj_apply,
        smul_eq_mul]
      ring
    rw [e]
    exact add_mem (linear_mem_polyFns le_rfl _)
      (Submodule.smul_mem _ _ (linear_mem_polyFns le_rfl _))
  · have e : (fun x ↦ coordC s x k) = 0 := by
      funext x
      simp [coordC, hk]
    rw [e]
    exact Submodule.zero_mem _

theorem signPow_mem {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ} {f : E → ℂ}
    (hf : f ∈ polyFns E m) (ζ : ℤˣ) : (fun x ↦ signPow ζ (f x)) ∈ polyFns E m := by
  by_cases hζ : ζ = 1
  · simpa [signPow, hζ] using hf
  · simpa [signPow, hζ] using conj_mem_polyFns hf

/-- The chaos as a function of the real coordinates. -/
def chaosPoly {n : ℕ} (ζ : Fin n → ℤˣ) (a : (Fin n → κ) →₀ ℂ) (x : s × Bool → ℝ) : ℂ :=
  a.sum fun k c ↦ c * ∏ j, signPow (ζ j) (coordC s x (k j))

/-- The chaos of degree `n` is a polynomial function of degree `≤ n` of the real coordinates. -/
theorem chaosPoly_mem {n : ℕ} (ζ : Fin n → ℤˣ) (a : (Fin n → κ) →₀ ℂ) :
    chaosPoly s ζ a ∈ polyFns (s × Bool → ℝ) n := by
  have e : chaosPoly s ζ a =
      ∑ k ∈ a.support, a k • fun x ↦ ∏ j, signPow (ζ j) (coordC s x (k j)) := by
    funext x
    simp only [chaosPoly, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [e]
  refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
  exact prod_fin_mem_polyFns _ fun j ↦ signPow_mem (coordC_mem s (k j)) (ζ j)

variable {Ω : Type*}

/-- The real coordinates `(Re g_k, Im g_k)_{k ∈ s}`. -/
def realCoords (g : κ → Ω → ℂ) (ω : Ω) : s × Bool → ℝ :=
  fun p ↦ if p.2 then (g p.1 ω).re else (g p.1 ω).im

theorem coordC_realCoords (g : κ → Ω → ℂ) (ω : Ω) {k : κ} (hk : k ∈ s) :
    coordC s (realCoords s g ω) k = g k ω := by
  simp only [coordC, hk, dite_true, realCoords, ite_true, Bool.false_eq_true, ite_false]
  exact Complex.re_add_im (g k ω)

theorem chaosPoly_realCoords {n : ℕ} (g : κ → Ω → ℂ) (ζ : Fin n → ℤˣ) (a : (Fin n → κ) →₀ ℂ)
    (hs : ∀ k ∈ a.support, ∀ j, k j ∈ s) (ω : Ω) :
    chaosPoly s ζ a (realCoords s g ω) = chaos g ζ a ω := by
  simp only [chaosPoly, chaos, Finsupp.sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have h : ∀ j, coordC s (realCoords s g ω) (k j) = g (k j) ω := fun j ↦
    coordC_realCoords s g ω (hs k hk j)
  simp only [h]

/-- The continuous linear map `z ↦ (Re z_k, Im z_k)_k`. -/
def reImCLM : (s → ℂ) →L[ℝ] (s × Bool → ℝ) :=
  ContinuousLinearMap.pi fun p ↦
    (if p.2 then Complex.reCLM else Complex.imCLM).comp (ContinuousLinearMap.proj p.1)

omit [DecidableEq κ] in
theorem hasGaussianLaw_realCoords {mΩ : MeasurableSpace Ω} {P : Measure Ω} {g : κ → Ω → ℂ}
    (h : HasGaussianLaw (fun ω (k : s) ↦ g k ω) P) :
    HasGaussianLaw (fun ω ↦ realCoords s g ω) P := by
  have e : (fun ω ↦ realCoords s g ω) = fun ω ↦ reImCLM s (fun k : s ↦ g k ω) := by
    funext ω p
    rcases p with ⟨k, b⟩
    cases b <;> rfl
  rw [e]
  exact h.map_fun (reImCLM s)

/-- The modes appearing in the support of `a`. -/
def modesOf {n : ℕ} (a : (Fin n → κ) →₀ ℂ) : Finset κ :=
  a.support.biUnion fun k ↦ univ.image k

theorem mem_modesOf {n : ℕ} (a : (Fin n → κ) →₀ ℂ) :
    ∀ k ∈ a.support, ∀ j, k j ∈ modesOf a := fun k hk j ↦
  mem_biUnion.mpr ⟨k, hk, mem_image.mpr ⟨j, mem_univ _, rfl⟩⟩

end RealCoordinates

variable {κ Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- `|X|^p` is integrable for a jointly Gaussian family and `p ≥ 0`. -/
theorem integrable_chaos_rpow {g : κ → Ω → ℂ}
    (hg : ∀ s : Finset κ, HasGaussianLaw (fun ω (k : s) ↦ g k ω) P) {n : ℕ} (ζ : Fin n → ℤˣ)
    (a : (Fin n → κ) →₀ ℂ) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun ω ↦ ‖chaos g ζ a ω‖ ^ p) P := by
  classical
  set s := modesOf a
  have h := integrable_norm_rpow_vec (hasGaussianLaw_realCoords s (hg s)) (chaosPoly_mem s ζ a) hp
  simpa only [chaosPoly_realCoords s g ζ a (mem_modesOf a)] using h

/-- **Gaussian hypercontractivity, chaos form, every real `p ≥ 2`** (Lemma A.2, eq. (A.3)),
for any family `g` of complex random variables whose finite subfamilies are jointly Gaussian
(any mean, any covariance; this contains the jointly centred complex Gaussian families of
Lemma A.2): `E|X|^p ≤ (p-1)^{np/2} (E|X|²)^{p/2}`. -/
theorem hyper_chaos_gaussian {g : κ → Ω → ℂ}
    (hg : ∀ s : Finset κ, HasGaussianLaw (fun ω (k : s) ↦ g k ω) P) {n : ℕ} (ζ : Fin n → ℤˣ)
    (a : (Fin n → κ) →₀ ℂ) {p : ℝ} (hp : 2 ≤ p) :
    ∫ ω, ‖chaos g ζ a ω‖ ^ p ∂P ≤
      (p - 1) ^ ((n : ℝ) * p / 2) * (∫ ω, ‖chaos g ζ a ω‖ ^ 2 ∂P) ^ (p / 2) := by
  classical
  set s := modesOf a
  have h := hyper_gaussian_finite_rpow (hasGaussianLaw_realCoords s (hg s)) hp
    (chaosPoly_mem s ζ a)
  simp only [chaosPoly_realCoords s g ζ a (mem_modesOf a)] at h
  have hp1 : (0 : ℝ) ≤ p - 1 := by linarith
  have hI : 0 ≤ ∫ ω, ‖chaos g ζ a ω‖ ^ 2 ∂P := integral_nonneg fun ω ↦ by positivity
  rw [Real.mul_rpow (pow_nonneg hp1 n) hI, ← Real.rpow_natCast, ← Real.rpow_mul hp1] at h
  convert h using 3
  ring

end WaveTurbulence.Hyper
