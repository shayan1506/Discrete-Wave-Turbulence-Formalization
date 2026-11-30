/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.TreeExpansion
public import WaveTurbulence.TreeFinset
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The Dyson coefficients `F_n^η` and their tree representation (Lemma 2.5)

The paper defines `F_n^η(t)` through its Fourier transform, eq. (2.1):
`\widehat{F_0^η}(t,k) = μ_k^η = \widehat{f_ini^η}(k)` and
`\widehat{F_{n+1}^η}(t,k) = -(iε/L^{2d}) ∫_0^t ∑_{∑n_i = n, ∑k_i = k} e^{iτΩ} Q^η(k₁,…,k₅)
  \widehat{F_{n₁}^η}(τ,k₁) \widehat{\overline{F_{n₂}^η}}(τ,k₂) \widehat{\overline{F_{n₃}^η}}(τ,k₃)
  \widehat{F_{n₄}^{\bar η}}(τ,k₄) \widehat{F_{n₅}^{\bar η}}(τ,k₅) dτ`.

`IsDysonSeries F` is this specification for a family `F : ℕ → Fin 2 → ℝ → A(𝕋_L^d)`.
We prove `existsUnique_isDysonSeries` (existence via the recursion in physical space, uniqueness
by strong induction), define `dysonCoeff` from it, and prove its characterisation
(`isDysonSeries_dysonCoeff`, `eq_dysonCoeff_iff`), the recursion in physical space
`F_{n+1}^η(t) = ∫_0^t ∑_{∑n_i=n} C_η^+(τ, F_{n₁}^η, \bar F_{n₂}^η, \bar F_{n₃}^η, F_{n₄}^{\bar η},
F_{n₅}^{\bar η}) dτ` (`dysonCoeff_succ`; the first step of the proof of Lemma 2.5), and Lemma 2.5
(`signedDysonCoeff_eq_sum_treeTerm`). The signed coefficients are `F_n^{η,ι} = (F_n^η)^ι`, with
the convention `h^{η,+} = h^η`, `h^{η,-} = \overline{h^η}` of Section 2.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Finset

namespace WaveTurbulence

open Torus LabelledTree

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]

namespace WienerAlgebra

theorem norm_fourierHat_le (f : WienerAlgebra d L) (n : Fin d → ℤ) :
    ‖fourierHat f n‖ ≤ halfPow d L * ‖f‖ := by
  rw [← tsum_norm_fourierHat]
  exact (summable_fourierHat f).norm.le_tsum n fun j _ ↦ norm_nonneg _

/-- `f ↦ f̂(k)` as a continuous linear functional on `A(𝕋_L^d)`. -/
def fourierHatCLM (n : Fin d → ℤ) : WienerAlgebra d L →L[ℂ] ℂ :=
  (fourierHatLM n).mkContinuous (halfPow d L) fun f ↦ norm_fourierHat_le f n

@[simp]
theorem fourierHatCLM_apply (n : Fin d → ℤ) (f : WienerAlgebra d L) :
    fourierHatCLM n f = fourierHat f n := rfl

/-- The Fourier transform commutes with time integrals of integrable `A(𝕋_L^d)`-valued maps. -/
theorem fourierHat_intervalIntegral {F : ℝ → WienerAlgebra d L} {a b : ℝ}
    (hF : IntervalIntegrable F volume a b) (n : Fin d → ℤ) :
    fourierHat (∫ τ in a..b, F τ) n = ∫ τ in a..b, fourierHat (F τ) n :=
  ((fourierHatCLM n).intervalIntegral_comp_comm hF).symm

theorem fourierHat_sum {ι : Type*} (s : Finset ι) (F : ι → WienerAlgebra d L) (n : Fin d → ℤ) :
    fourierHat (∑ i ∈ s, F i) n = ∑ i ∈ s, fourierHat (F i) n :=
  map_sum (fourierHatLM n) F s

theorem continuous_conjugate : Continuous (conjugate : WienerAlgebra d L → WienerAlgebra d L) :=
  (conjₗᵢ (d := d) (L := L)).continuous

theorem continuous_signConjugate (ι : ℤˣ) :
    Continuous (signConjugate ι : WienerAlgebra d L → WienerAlgebra d L) := by
  unfold signConjugate
  split_ifs
  · exact continuous_id
  · exact continuous_conjugate

theorem conjugate_sum {ι : Type*} (s : Finset ι) (F : ι → WienerAlgebra d L) :
    conjugate (∑ i ∈ s, F i) = ∑ i ∈ s, conjugate (F i) :=
  map_sum (conjₗᵢ (d := d) (L := L)) F s

end WienerAlgebra

open WienerAlgebra

variable (ε : ℝ) (Q : Fin 2 → Multiplier d) (fIni : Fin 2 → WienerAlgebra d L)

/-- The right-hand side of (2.1) at order `n + 1`, computed from a family `F` (only the
`F m` with `m ≤ n` enter). -/
def dysonSpecRHS (F : ℕ → Fin 2 → ℝ → WienerAlgebra d L) (n : ℕ) (η : Fin 2) (t : ℝ)
    (k : Fin d → ℤ) : ℂ :=
  -(Complex.I * ε) / (L : ℂ) ^ (2 * d) *
    ∫ τ in (0 : ℝ)..t, ∑ m ∈ Nat.antidiagonalTuple 5 n,
      ∑' p : {p : Fin 5 → Fin d → ℤ // ∑ i, p i = k},
        Complex.exp (Complex.I * τ * resonanceFactor (freq L k) (fun i ↦ freq L (p.1 i))) *
          Q η (fun i ↦ freq L (p.1 i)) *
          fourierHat (F (m 0) η τ) (p.1 0) * fourierHat (conjugate (F (m 1) η τ)) (p.1 1) *
          fourierHat (conjugate (F (m 2) η τ)) (p.1 2) * fourierHat (F (m 3) (1 - η) τ) (p.1 3) *
          fourierHat (F (m 4) (1 - η) τ) (p.1 4)

/-- The specification (2.1) of the Dyson coefficients: `\widehat{F_0^η}(t,k) = μ_k^η` and the
recursion for `\widehat{F_{n+1}^η}(t,k)`. -/
def IsDysonSeries (F : ℕ → Fin 2 → ℝ → WienerAlgebra d L) : Prop :=
  (∀ η t k, fourierHat (F 0 η t) k = fourierHat (fIni η) k) ∧
    ∀ n η t k, fourierHat (F (n + 1) η t) k = dysonSpecRHS ε Q F n η t k

/-! ### Uniqueness -/

theorem dysonSpecRHS_congr {F G : ℕ → Fin 2 → ℝ → WienerAlgebra d L} (n : ℕ)
    (h : ∀ m ≤ n, F m = G m) (η : Fin 2) (t : ℝ) (k : Fin d → ℤ) :
    dysonSpecRHS ε Q F n η t k = dysonSpecRHS ε Q G n η t k := by
  unfold dysonSpecRHS
  congr 1
  refine intervalIntegral.integral_congr fun τ _ ↦ Finset.sum_congr rfl fun m hm ↦ ?_
  have hle := le_of_mem_antidiagonalTuple hm
  rw [h _ (hle 0), h _ (hle 1), h _ (hle 2), h _ (hle 3), h _ (hle 4)]

theorem isDysonSeries_unique {F G : ℕ → Fin 2 → ℝ → WienerAlgebra d L}
    (hF : IsDysonSeries ε Q fIni F) (hG : IsDysonSeries ε Q fIni G) : F = G := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  funext η t
  refine ext_fourierHat (funext fun k ↦ ?_)
  cases n with
  | zero => rw [hF.1, hG.1]
  | succ n =>
    rw [hF.2, hG.2]
    exact dysonSpecRHS_congr ε Q n (fun m hm ↦ ih m (Nat.lt_succ_of_le hm)) η t k

/-! ### Existence: the recursion in physical space -/

/-- The recursion in physical space: `F_{n+1}^η(t) = ∫_0^t ∑_{∑n_i=n} C_η^+(τ, F_{n₁}^η,
\bar F_{n₂}^η, \bar F_{n₃}^η, F_{n₄}^{\bar η}, F_{n₅}^{\bar η}) dτ`, written with
`F^{η,ι} = (F^η)^ι`. -/
def dysonPhys : ℕ → Fin 2 → ℝ → WienerAlgebra d L
  | 0, η, _ => fIni η
  | n + 1, η, t => ∫ τ in (0 : ℝ)..t, ∑ m ∈ (Nat.antidiagonalTuple 5 n).attach,
      signedOperator ε Q η 1 τ fun i ↦
        signConjugate (childSign 1 i) (dysonPhys (m.1 i) (childColour η i) τ)
decreasing_by exact Nat.lt_succ_of_le (le_of_mem_antidiagonalTuple m.2 i)

/-- The integrand of `dysonPhys` at order `n + 1`. -/
def dysonIntegrand (n : ℕ) (η : Fin 2) (τ : ℝ) : WienerAlgebra d L :=
  ∑ m ∈ Nat.antidiagonalTuple 5 n,
    signedOperator ε Q η 1 τ fun i ↦
      signConjugate (childSign 1 i) (dysonPhys ε Q fIni (m i) (childColour η i) τ)

theorem dysonPhys_zero (η : Fin 2) (t : ℝ) : dysonPhys ε Q fIni 0 η t = fIni η := by
  rw [dysonPhys]

theorem dysonPhys_succ (n : ℕ) (η : Fin 2) (t : ℝ) :
    dysonPhys ε Q fIni (n + 1) η t = ∫ τ in (0 : ℝ)..t, dysonIntegrand ε Q fIni n η τ := by
  rw [dysonPhys]
  unfold dysonIntegrand
  congr 1
  funext τ
  exact Finset.sum_attach (Nat.antidiagonalTuple 5 n) fun m ↦
    signedOperator ε Q η 1 τ fun i ↦
      signConjugate (childSign 1 i) (dysonPhys ε Q fIni (m i) (childColour η i) τ)

theorem continuous_dysonPhys (n : ℕ) : ∀ η, Continuous (dysonPhys ε Q fIni n η) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro η
  cases n with
  | zero =>
    have : dysonPhys ε Q fIni 0 η = fun _ ↦ fIni η := funext (dysonPhys_zero ε Q fIni η)
    rw [this]
    exact continuous_const
  | succ n =>
    have hF : Continuous (dysonIntegrand ε Q fIni n η) := by
      unfold dysonIntegrand
      refine continuous_finsetSum _ fun m hm ↦ ?_
      have hle := le_of_mem_antidiagonalTuple hm
      exact Continuous.signedOperator ε Q η 1 continuous_id (continuous_pi fun i ↦
        (continuous_signConjugate _).comp (ih (m i) (Nat.lt_succ_of_le (hle i)) _))
    have : dysonPhys ε Q fIni (n + 1) η =
        fun t ↦ ∫ τ in (0 : ℝ)..t, dysonIntegrand ε Q fIni n η τ :=
      funext (dysonPhys_succ ε Q fIni n η)
    rw [this]
    exact continuous_iff_continuousAt.mpr fun t ↦
      (hF.integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt

theorem continuous_dysonIntegrand (n : ℕ) (η : Fin 2) :
    Continuous (dysonIntegrand ε Q fIni n η) := by
  unfold dysonIntegrand
  refine continuous_finsetSum _ fun m _ ↦ ?_
  exact Continuous.signedOperator ε Q η 1 continuous_id (continuous_pi fun i ↦
    (continuous_signConjugate _).comp (continuous_dysonPhys ε Q fIni (m i) _))

theorem isDysonSeries_dysonPhys : IsDysonSeries ε Q fIni (dysonPhys ε Q fIni) := by
  refine ⟨fun η t k ↦ by rw [dysonPhys_zero], fun n η t k ↦ ?_⟩
  rw [dysonPhys_succ, fourierHat_intervalIntegral
    ((continuous_dysonIntegrand ε Q fIni n η).intervalIntegrable 0 t), dysonSpecRHS,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  simp only [dysonIntegrand, fourierHat_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [fourierHat_signedOperator, signedOperatorCoeff]
  congr 1
  · simp
  · refine tsum_congr fun p ↦ ?_
    simp [signedOperatorSummand, signedMultiplier, Fin.prod_univ_five, childSign, childColour,
      mul_assoc]

/-- **Well-definedness of the Dyson coefficients (2.1).** There is exactly one family
`F : ℕ → Fin 2 → ℝ → A(𝕋_L^d)` satisfying (2.1). -/
theorem existsUnique_isDysonSeries :
    ∃! F : ℕ → Fin 2 → ℝ → WienerAlgebra d L, IsDysonSeries ε Q fIni F :=
  ⟨dysonPhys ε Q fIni, isDysonSeries_dysonPhys ε Q fIni,
    fun _ hG ↦ isDysonSeries_unique ε Q fIni hG (isDysonSeries_dysonPhys ε Q fIni)⟩

/-- The Dyson coefficients `F_n^η(t)` of eq. (2.1). -/
def dysonCoeff : ℕ → Fin 2 → ℝ → WienerAlgebra d L :=
  (existsUnique_isDysonSeries ε Q fIni).exists.choose

/-- **Characterisation of the Dyson coefficients**: `dysonCoeff` satisfies (2.1). -/
theorem isDysonSeries_dysonCoeff : IsDysonSeries ε Q fIni (dysonCoeff ε Q fIni) :=
  (existsUnique_isDysonSeries ε Q fIni).exists.choose_spec

/-- **Uniqueness in the characterisation**: a family equals `dysonCoeff` iff it satisfies (2.1). -/
theorem eq_dysonCoeff_iff (F : ℕ → Fin 2 → ℝ → WienerAlgebra d L) :
    F = dysonCoeff ε Q fIni ↔ IsDysonSeries ε Q fIni F :=
  ⟨fun h ↦ h ▸ isDysonSeries_dysonCoeff ε Q fIni,
    fun h ↦ isDysonSeries_unique ε Q fIni h (isDysonSeries_dysonCoeff ε Q fIni)⟩

theorem dysonCoeff_eq_dysonPhys : dysonCoeff ε Q fIni = dysonPhys ε Q fIni :=
  ((eq_dysonCoeff_iff ε Q fIni _).mpr (isDysonSeries_dysonPhys ε Q fIni)).symm

theorem dysonCoeff_zero (η : Fin 2) (t : ℝ) : dysonCoeff ε Q fIni 0 η t = fIni η := by
  rw [dysonCoeff_eq_dysonPhys, dysonPhys_zero]

/-- **The recursion in physical space** (the first step of the proof of Lemma 2.5, for `ι = +`):
`F_{n+1}^η(t) = ∫_0^t ∑_{∑n_i = n} C_η^+(τ, F_{n₁}^η(τ), \bar F_{n₂}^η(τ), \bar F_{n₃}^η(τ),
F_{n₄}^{\bar η}(τ), F_{n₅}^{\bar η}(τ)) dτ`. -/
theorem dysonCoeff_succ (n : ℕ) (η : Fin 2) (t : ℝ) :
    dysonCoeff ε Q fIni (n + 1) η t =
      ∫ τ in (0 : ℝ)..t, ∑ m ∈ Nat.antidiagonalTuple 5 n,
        signedOperator ε Q η 1 τ
          ![dysonCoeff ε Q fIni (m 0) η τ, conjugate (dysonCoeff ε Q fIni (m 1) η τ),
            conjugate (dysonCoeff ε Q fIni (m 2) η τ), dysonCoeff ε Q fIni (m 3) (1 - η) τ,
            dysonCoeff ε Q fIni (m 4) (1 - η) τ] := by
  rw [dysonCoeff_eq_dysonPhys, dysonPhys_succ]
  unfold dysonIntegrand
  congr 1

/-- The signed Dyson coefficients `F_n^{η,ι} = (F_n^η)^ι`: `F_n^{η,+} = F_n^η` and
`F_n^{η,-} = \overline{F_n^η}`. -/
def signedDysonCoeff (n : ℕ) (η : Fin 2) (ι : ℤˣ) (t : ℝ) : WienerAlgebra d L :=
  signConjugate ι (dysonCoeff ε Q fIni n η t)

/-! ### Lemma 2.5 -/

theorem treeTermAux_nodeOf (ι : ℤˣ) (η : Fin 2) (T : Fin 5 → LabelledTree) (t : ℝ) :
    treeTermAux ε Q fIni (nodeOf ι η T) t =
      ∫ τ in (0 : ℝ)..t, signedOperator ε Q η ι τ fun i ↦ treeTermAux ε Q fIni (T i) τ := by
  rw [nodeOf, treeTermAux]
  congr 1

theorem continuous_nodeIntegrand (ι : ℤˣ) (η : Fin 2) (T : Fin 5 → LabelledTree) :
    Continuous fun τ ↦ signedOperator ε Q η ι τ fun i ↦ treeTermAux ε Q fIni (T i) τ :=
  Continuous.signedOperator ε Q η ι continuous_id
    (continuous_pi fun i ↦ continuous_treeTermAux ε Q fIni (T i))

/-- The `ι = +` case of Lemma 2.5 at order `n + 1`, given the lemma at all lower orders. -/
theorem dysonPhys_succ_eq_sum (n : ℕ) (η : Fin 2) (t : ℝ)
    (ih : ∀ m ≤ n, ∀ η ι τ, signConjugate ι (dysonPhys ε Q fIni m η τ) =
      ∑ T ∈ treesFinset m ι η, treeTermAux ε Q fIni T τ) :
    dysonPhys ε Q fIni (n + 1) η t = ∑ T ∈ treesFinset (n + 1) 1 η, treeTermAux ε Q fIni T t := by
  classical
  rw [sum_treesFinset_succ, dysonPhys_succ]
  unfold dysonIntegrand
  have hexpand : ∀ τ, (∑ m ∈ Nat.antidiagonalTuple 5 n,
      signedOperator ε Q η 1 τ fun i ↦
        signConjugate (childSign 1 i) (dysonPhys ε Q fIni (m i) (childColour η i) τ)) =
      ∑ m ∈ Nat.antidiagonalTuple 5 n,
        ∑ T ∈ Fintype.piFinset
            (fun i : Fin 5 ↦ treesFinset (m i) (childSign 1 i) (childColour η i)),
          signedOperator ε Q η 1 τ fun i ↦ treeTermAux ε Q fIni (T i) τ := by
    intro τ
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hle := le_of_mem_antidiagonalTuple hm
    have h : (fun i ↦ signConjugate (childSign 1 i) (dysonPhys ε Q fIni (m i) (childColour η i) τ))
        = fun i ↦ ∑ T ∈ treesFinset (m i) (childSign 1 i) (childColour η i),
            treeTermAux ε Q fIni T τ :=
      funext fun i ↦ ih (m i) (hle i) _ _ τ
    rw [h]
    exact (signedOperatorML ε Q η 1 τ).map_sum_finset
      (fun i T ↦ treeTermAux ε Q fIni T τ) _
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finsetSum fun m _ ↦
    (continuous_finsetSum _ fun T _ ↦ continuous_nodeIntegrand ε Q fIni 1 η T).intervalIntegrable
      0 t]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun T _ ↦
    (continuous_nodeIntegrand ε Q fIni 1 η T).intervalIntegrable 0 t]
  exact Finset.sum_congr rfl fun T _ ↦ (treeTermAux_nodeOf ε Q fIni 1 η T t).symm

theorem signConjugate_dysonPhys_eq_sum (n : ℕ) :
    ∀ η ι t, signConjugate ι (dysonPhys ε Q fIni n η t) =
      ∑ T ∈ treesFinset n ι η, treeTermAux ε Q fIni T t := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro η ι t
  cases n with
  | zero =>
    rw [treesFinset_zero, Finset.sum_singleton, dysonPhys_zero]
    rfl
  | succ n =>
    have ih' : ∀ m ≤ n, ∀ η ι τ, signConjugate ι (dysonPhys ε Q fIni m η τ) =
        ∑ T ∈ treesFinset m ι η, treeTermAux ε Q fIni T τ :=
      fun m hm ↦ ih m (Nat.lt_succ_of_le hm)
    have hplus := dysonPhys_succ_eq_sum ε Q fIni n η t ih'
    rcases Int.units_eq_one_or ι with rfl | rfl
    · rw [signConjugate_one, hplus]
    · rw [signConjugate_neg_one, hplus, conjugate_sum, ← sum_treesFinset_neg (n + 1) 1 η]
      exact Finset.sum_congr rfl fun T _ ↦ conjugate_treeTermAux ε Q fIni T t

instance (n : ℕ) (ι : ℤˣ) (η : Fin 2) : Fintype (trees n ι η) :=
  Fintype.ofFinset (treesFinset n ι η) fun _ ↦ mem_treesFinset

/-- **Lemma 2.5** (Dyson tree representation), eq. (2.6). For every `n ∈ ℕ`, `η ∈ {0,1}` and
`ι ∈ {±}`, `F_n^{η,ι} = ∑_{T ∈ 𝒯_n^{ι,η}} J_T`. -/
theorem signedDysonCoeff_eq_sum_treeTerm (n : ℕ) (η : Fin 2) (ι : ℤˣ) :
    signedDysonCoeff ε Q fIni n η ι = fun t ↦ ∑ T : trees n ι η, treeTerm ε Q fIni T t := by
  funext t
  rw [signedDysonCoeff, dysonCoeff_eq_dysonPhys, signConjugate_dysonPhys_eq_sum,
    Finset.sum_subtype (treesFinset n ι η) (fun _ ↦ mem_treesFinset)]
  rfl

end WaveTurbulence
