/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.HyperCube

/-!
# Polynomial functions of bounded degree

A step in the proof of Gaussian hypercontractivity (Lemma A.2 of the paper), which passes from the
discrete cube to the Gaussian measure by a central limit argument.

For a real vector space `E`, `polyFns E m` is the complex span of the functions
`x ↦ ∏_{i<k} L_i(x)` with `k ≤ m` and real linear functionals `L_i` (complex-valued polynomial
functions of degree `≤ m`).

* closure: `mul_mem_polyFns` (degrees add), `comp_mem_polyFns` (linear substitution),
  `conj_mem_polyFns`, `normSq_mem_polyFns`;
* `walshDeg_of_mem`: the restriction of `f ∈ polyFns (Fin n → ℝ) m` to the cube `{±1}^n` has
  Walsh degree `≤ m`;
* `hyper_cube_poly`: hence `avg |f|^{2p} ≤ ((2p-1)^m avg |f|²)^p` on the cube.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence.Hyper

open Finset

section Poly

variable (E : Type*) [AddCommGroup E] [Module ℝ E]

/-- Products of at most `m` real linear functionals. -/
def monos (m : ℕ) : Set (E → ℂ) :=
  {f | ∃ k ≤ m, ∃ L : Fin k → (E →ₗ[ℝ] ℝ), f = fun x ↦ ∏ i, (L i x : ℂ)}

/-- Complex-valued polynomial functions of degree `≤ m`. -/
def polyFns (m : ℕ) : Submodule ℂ (E → ℂ) := Submodule.span ℂ (monos E m)

variable {E}

theorem polyFns_mono {m m' : ℕ} (h : m ≤ m') : polyFns E m ≤ polyFns E m' :=
  Submodule.span_mono fun _ ⟨k, hk, L, hL⟩ ↦ ⟨k, hk.trans h, L, hL⟩

theorem one_mem_polyFns (m : ℕ) : (fun _ : E ↦ (1 : ℂ)) ∈ polyFns E m :=
  Submodule.subset_span ⟨0, Nat.zero_le _, Fin.elim0, by simp⟩

theorem linear_mem_polyFns {m : ℕ} (hm : 1 ≤ m) (L : E →ₗ[ℝ] ℝ) :
    (fun x ↦ (L x : ℂ)) ∈ polyFns E m :=
  Submodule.subset_span ⟨1, hm, fun _ ↦ L, by simp⟩

theorem mul_mem_monos {a b : ℕ} {f g : E → ℂ} (hf : f ∈ monos E a) (hg : g ∈ monos E b) :
    f * g ∈ monos E (a + b) := by
  obtain ⟨k, hk, L, rfl⟩ := hf
  obtain ⟨k', hk', L', rfl⟩ := hg
  refine ⟨k + k', by omega, Fin.append L L', ?_⟩
  funext x
  simp only [Pi.mul_apply, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

theorem mul_mem_polyFns {a b : ℕ} {f g : E → ℂ} (hf : f ∈ polyFns E a) (hg : g ∈ polyFns E b) :
    f * g ∈ polyFns E (a + b) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    induction hg using Submodule.span_induction with
    | mem g hg => exact Submodule.subset_span (mul_mem_monos hf hg)
    | zero => simp
    | add g g' _ _ h h' => rw [mul_add]; exact add_mem h h'
    | smul c g _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
  | zero => simp
  | add f f' _ _ h h' => rw [add_mul]; exact add_mem h h'
  | smul c f _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h

theorem pow_mem_polyFns {m : ℕ} {f : E → ℂ} (hf : f ∈ polyFns E m) (p : ℕ) :
    f ^ p ∈ polyFns E (m * p) := by
  induction p with
  | zero =>
    simp only [pow_zero, mul_zero]
    exact one_mem_polyFns 0
  | succ p ih =>
    rw [pow_succ, show m * (p + 1) = m * p + m by ring]
    exact mul_mem_polyFns ih hf

theorem comp_mem_polyFns {E' : Type*} [AddCommGroup E'] [Module ℝ E'] (A : E' →ₗ[ℝ] E) {m : ℕ}
    {f : E → ℂ} (hf : f ∈ polyFns E m) : (fun x ↦ f (A x)) ∈ polyFns E' m := by
  have h : polyFns E m ≤ (polyFns E' m).comap (LinearMap.funLeft ℂ ℂ A) := by
    refine Submodule.span_le.mpr fun f ⟨k, hk, L, hL⟩ ↦ ?_
    subst hL
    exact Submodule.subset_span ⟨k, hk, fun i ↦ (L i).comp A, rfl⟩
  exact h hf

theorem conj_mem_polyFns {m : ℕ} {f : E → ℂ} (hf : f ∈ polyFns E m) :
    (fun x ↦ starRingEnd ℂ (f x)) ∈ polyFns E m := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, hk, L, rfl⟩ := hf
    refine Submodule.subset_span ⟨k, hk, L, ?_⟩
    funext x
    simp only [map_prod, Complex.conj_ofReal]
  | zero =>
    convert Submodule.zero_mem (polyFns E m) using 1
    funext x
    simp
  | add f f' _ _ h h' =>
    simp only [Pi.add_apply, map_add]
    exact add_mem h h'
  | smul c f _ h =>
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    exact Submodule.smul_mem _ (starRingEnd ℂ c) h

theorem normSq_mem_polyFns {m : ℕ} {f : E → ℂ} (hf : f ∈ polyFns E m) :
    (fun x ↦ ((‖f x‖ ^ 2 : ℝ) : ℂ)) ∈ polyFns E (m + m) := by
  have h := mul_mem_polyFns hf (conj_mem_polyFns hf)
  convert h using 1
  funext x
  simp only [Pi.mul_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem normPow_mem_polyFns {m : ℕ} {f : E → ℂ} (hf : f ∈ polyFns E m) (p : ℕ) :
    (fun x ↦ ((‖f x‖ ^ (2 * p) : ℝ) : ℂ)) ∈ polyFns E ((m + m) * p) := by
  have h := pow_mem_polyFns (normSq_mem_polyFns hf) p
  convert h using 1
  funext x
  simp only [Pi.pow_apply, pow_mul, Complex.ofReal_pow]

end Poly

/-! ### Walsh degree of restrictions to the cube -/

variable {n : ℕ}

/-- Walsh degree `≤ m`. -/
def WalshDeg (m : ℕ) (g : (Fin n → Bool) → ℂ) : Prop :=
  ∀ S : Finset (Fin n), m < S.card → coeff g S = 0

/-- The Walsh coefficient as a linear functional. -/
def coeffL (S : Finset (Fin n)) : ((Fin n → Bool) → ℂ) →ₗ[ℂ] ℂ where
  toFun f := coeff f S
  map_add' f g := by
    unfold coeff
    simp only [Pi.add_apply, add_mul, sum_add_distrib, mul_add]
  map_smul' c f := by
    unfold coeff
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun x _ ↦ by ring

theorem coeff_chi (U V : Finset (Fin n)) : coeff (chi U) V = if U = V then 1 else 0 := by
  have h := coeff_sum (fun S ↦ if S = U then (1 : ℂ) else 0) V
  have e : (fun x ↦ ∑ S, (if S = U then (1 : ℂ) else 0) * chi S x) = chi U := by
    funext x
    simp
  rw [e] at h
  rw [h]
  by_cases hUV : U = V
  · simp [hUV]
  · simp [hUV, Ne.symm hUV]

theorem chi_mul_chi (S T : Finset (Fin n)) (x : Fin n → Bool) :
    chi S x * chi T x = chi (symmDiff S T) x := by
  have h : ∀ U : Finset (Fin n), chi U x = ∏ i, (if i ∈ U then (sgn (x i) : ℂ) else 1) := by
    intro U
    rw [prod_ite_mem, univ_inter]
    rfl
  rw [h, h, h, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;>
    simp [hS, hT, Finset.mem_symmDiff, sgn_mul_self_complex]

theorem walshDeg_mul {a b : ℕ} {f g : (Fin n → Bool) → ℂ} (hf : WalshDeg a f)
    (hg : WalshDeg b g) : WalshDeg (a + b) (f * g) := by
  intro V hV
  have hfg : f * g = fun x ↦ ∑ S, ∑ T, (coeff f S * coeff g T) * chi (symmDiff S T) x := by
    funext x
    rw [Pi.mul_apply, eq_sum_coeff f x, eq_sum_coeff g x, sum_mul_sum]
    refine sum_congr rfl fun S _ ↦ sum_congr rfl fun T _ ↦ ?_
    rw [← chi_mul_chi]
    ring
  have hlin : coeff (fun x ↦ ∑ S, ∑ T, (coeff f S * coeff g T) * chi (symmDiff S T) x) V =
      ∑ S, ∑ T, (coeff f S * coeff g T) * coeff (chi (symmDiff S T)) V := by
    have e : (fun x ↦ ∑ S, ∑ T, (coeff f S * coeff g T) * chi (symmDiff S T) x) =
        ∑ S, ∑ T, (coeff f S * coeff g T) • chi (symmDiff S T) := by
      funext x
      simp [Finset.sum_apply]
    rw [e]
    change coeffL V _ = _
    simp only [map_sum, map_smul, smul_eq_mul]
    rfl
  rw [hfg, hlin]
  refine sum_eq_zero fun S _ ↦ sum_eq_zero fun T _ ↦ ?_
  rcases le_or_gt S.card a with hS | hS
  · rcases le_or_gt T.card b with hT | hT
    · have hne : symmDiff S T ≠ V := by
        intro h
        have : (symmDiff S T).card ≤ S.card + T.card :=
          (card_le_card symmDiff_le_sup).trans (card_union_le S T)
        rw [h] at this
        omega
      rw [coeff_chi, ite_eq_right hne, mul_zero]
    · rw [hg T hT, mul_zero, zero_mul]
  · rw [hf S hS, zero_mul, zero_mul]

theorem walshDeg_add {m : ℕ} {f g : (Fin n → Bool) → ℂ} (hf : WalshDeg m f)
    (hg : WalshDeg m g) : WalshDeg m (f + g) := fun S hS ↦ by
  change coeffL S (f + g) = 0
  rw [map_add]
  exact (congrArg₂ (· + ·) (hf S hS) (hg S hS)).trans (add_zero 0)

theorem walshDeg_smul {m : ℕ} (c : ℂ) {f : (Fin n → Bool) → ℂ} (hf : WalshDeg m f) :
    WalshDeg m (c • f) := fun S hS ↦ by
  change coeffL S (c • f) = 0
  rw [map_smul]
  change c * coeff f S = 0
  rw [hf S hS, mul_zero]

theorem walshDeg_zero (m : ℕ) : WalshDeg m (0 : (Fin n → Bool) → ℂ) := fun S _ ↦ by
  change coeffL S 0 = 0
  exact map_zero _

theorem walshDeg_mono {m m' : ℕ} (h : m ≤ m') {f : (Fin n → Bool) → ℂ} (hf : WalshDeg m f) :
    WalshDeg m' f := fun S hS ↦ hf S (lt_of_le_of_lt h hS)

theorem walshDeg_chi {m : ℕ} {U : Finset (Fin n)} (hU : U.card ≤ m) : WalshDeg m (chi U) :=
  fun S hS ↦ by
    rw [coeff_chi, ite_eq_right]
    rintro rfl
    omega

/-- The embedding of the cube into `ℝ^n`. -/
def cubePt (x : Fin n → Bool) : Fin n → ℝ := fun i ↦ sgn (x i)

theorem walshDeg_linear (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) :
    WalshDeg 1 (fun x ↦ (L (cubePt x) : ℂ)) := by
  have e : (fun x ↦ (L (cubePt x) : ℂ)) =
      ∑ i, (L (Pi.single i 1) : ℂ) • chi {i} := by
    funext x
    have hx : cubePt x = ∑ i, cubePt x i • (Pi.single i 1 : Fin n → ℝ) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hx, map_sum]
    simp only [map_smul, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_apply,
      Pi.smul_apply, chi, prod_singleton, cubePt]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [e]
  refine Finset.sum_induction _ (WalshDeg 1) (fun f g hf hg ↦ walshDeg_add hf hg)
    (walshDeg_zero 1) fun i _ ↦ walshDeg_smul _ (walshDeg_chi (by simp))

theorem walshDeg_prod_linear :
    ∀ (k : ℕ) (L : Fin k → (Fin n → ℝ) →ₗ[ℝ] ℝ),
      WalshDeg k (fun x ↦ ∏ i, (L i (cubePt x) : ℂ))
  | 0, L => by
    have e : (fun x ↦ ∏ i : Fin 0, (L i (cubePt x) : ℂ)) = chi ∅ := by
      funext x
      simp [chi]
    rw [e]
    exact walshDeg_chi (by simp)
  | k + 1, L => by
    have e : (fun x ↦ ∏ i : Fin (k + 1), (L i (cubePt x) : ℂ)) =
        (fun x ↦ (L 0 (cubePt x) : ℂ)) * fun x ↦ ∏ i : Fin k, (L i.succ (cubePt x) : ℂ) := by
      funext x
      simp [Fin.prod_univ_succ]
    rw [e]
    have h := walshDeg_mul (walshDeg_linear (L 0)) (walshDeg_prod_linear k fun i ↦ L i.succ)
    rwa [add_comm] at h

theorem walshDeg_of_mem {m : ℕ} {f : (Fin n → ℝ) → ℂ} (hf : f ∈ polyFns (Fin n → ℝ) m) :
    WalshDeg m (fun x ↦ f (cubePt x)) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, hk, L, rfl⟩ := hf
    exact walshDeg_mono hk (walshDeg_prod_linear k L)
  | zero => exact walshDeg_zero m
  | add f g _ _ hf hg => exact walshDeg_add hf hg
  | smul c f _ hf => exact walshDeg_smul c hf

/-- **Hypercontractivity on the cube for polynomial functions of degree `≤ m`.** -/
theorem hyper_cube_poly {p : ℕ} (hp : 1 ≤ p) {m : ℕ} {f : (Fin n → ℝ) → ℂ}
    (hf : f ∈ polyFns (Fin n → ℝ) m) :
    (avg fun x ↦ ‖f (cubePt x)‖ ^ (2 * p)) ≤
      ((2 * p - 1 : ℝ) ^ m * avg fun x ↦ ‖f (cubePt x)‖ ^ 2) ^ p := by
  have hp1 : (1 : ℝ) ≤ 2 * p - 1 := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  set ρ : ℝ := (Real.sqrt (2 * p - 1))⁻¹ with hρ
  have hs : Real.sqrt (2 * p - 1) ^ 2 = 2 * p - 1 := Real.sq_sqrt (by linarith)
  have hρ0 : 0 < ρ := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hρ2 : ρ ^ 2 = (2 * p - 1 : ℝ)⁻¹ := by rw [hρ, inv_pow, hs]
  have h := hyper_walsh_deg hp hρ0 (by rw [hρ2, inv_mul_cancel₀ (by linarith)])
    (fun x ↦ f (cubePt x)) (walshDeg_of_mem hf)
  rwa [hρ2, inv_inv] at h

end WaveTurbulence.Hyper
