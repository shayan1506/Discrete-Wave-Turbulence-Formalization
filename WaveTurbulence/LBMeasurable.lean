/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.ResonantDefs
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial

/-!
# A measurable choice of the solution on the event of Proposition 3.26

`lb_measurable_solution_weighted`: on the event `E` where the microscopic contraction of
Proposition 3.26 holds (`MicroGood`, from `ResonantDefs`), the solution `f` of (qNLS) and the modes
`G` of its interaction-picture form can be chosen so that `𝟙_E G` is a.e.-strongly measurable, with
the weighted remainder bound `⟨k⟩^s |G - \hat F_{≤N}| ≤ L^{-α}` on `E` (`microGood_weighted`, from
`Sobolev.weight_mul_norm_fourierHat_le`: `⟨k⟩^s |û(k)| ≤ ‖u‖_{H^s}`). This gives the measurability
needed for the correlations restricted to the event in Theorem 1.1. Route:

* On the event, the data are a finite trigonometric sum: `fIni ω = dataOfModes R (ballModes R
  (fIni ω))` (`dataOfModes_ballModes`), and `ω ↦ ballModes R (fIni ω)` is a.e.-measurable
  (`HasGaussianLaw.aemeasurable`, `aemeasurable_ballModes`).
* `(fIni, t) ↦ F_n^η(t)` is jointly continuous (`continuous_dysonPhys_data`), hence the modes
  `y ↦ F_{≤N}, F_0 ∈ 𝒳²` are continuous (`continuous_dysonPartialSumX_modes`).
* `Ψ` is totalized with `Ring.inverse` (`psiTot`); `F ↦ 𝓛_F` is continuous in operator norm
  (`continuous_flowerLinearX`, via `fderiv` of the quintic polynomial map), so the Banach iterates
  `Ψ^n(0)` are continuous on the open set where `Id - 𝓛` is a unit (`continuousOn_psiIter`).
* On the event the iterates converge to the fixed point `v` (`tendsto_iterate_of_lipschitzOnWith`,
  `microGood_spec`); the modes of `F_{≤N} + v` are the a.e. limit of measurable functions
  (`aestronglyMeasurable_of_tendsto_ae`, `aestronglyMeasurable_indicator_ipMode`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal ComplexConjugate
open MeasureTheory Filter Topology Set

set_option autoImplicit false

namespace WaveTurbulence

open Torus Sobolev

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]

/-- Joint continuity of the Dyson coefficients in the data and the time. -/
theorem continuous_dysonPhys_data (ε : ℝ) (Q : Fin 2 → Multiplier d) (n : ℕ) :
    ∀ η, Continuous fun p : (Fin 2 → WienerAlgebra d L) × ℝ ↦ dysonPhys ε Q p.1 n η p.2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro η
  cases n with
  | zero =>
    simp only [dysonPhys_zero]
    exact (continuous_apply η).comp continuous_fst
  | succ n =>
    simp only [dysonPhys_succ]
    have hF : Continuous fun q : (Fin 2 → WienerAlgebra d L) × ℝ ↦
        dysonIntegrand ε Q q.1 n η q.2 := by
      unfold dysonIntegrand
      refine continuous_finsetSum _ fun m hm ↦ ?_
      have hle := le_of_mem_antidiagonalTuple hm
      exact Continuous.signedOperator ε Q η 1 continuous_snd (continuous_pi fun i ↦
        (WienerAlgebra.continuous_signConjugate _).comp
          (ih (m i) (Nat.lt_succ_of_le (hle i)) _))
    exact intervalIntegral.continuous_parametric_primitive_of_continuous
      (f := fun fI τ ↦ dysonIntegrand ε Q fI n η τ) hF

/-- The single mode `e_k`, `\hat e_k = δ_k`. -/
def waveBasis (k : Fin d → ℤ) : WienerAlgebra d L :=
  (WienerAlgebra.existsUnique_fourierHat_eq (L := L) (c := Pi.single k 1)
    (summable_of_ne_finset_zero (s := {k}) fun n hn ↦ by
      rw [Finset.mem_singleton] at hn
      exact Pi.single_eq_of_ne hn _)).exists.choose

theorem fourierHat_waveBasis (k : Fin d → ℤ) :
    fourierHat (waveBasis (L := L) k) = Pi.single k 1 :=
  (WienerAlgebra.existsUnique_fourierHat_eq (L := L) (c := Pi.single k 1)
    (summable_of_ne_finset_zero (s := {k}) fun n hn ↦ by
      rw [Finset.mem_singleton] at hn
      exact Pi.single_eq_of_ne hn _)).exists.choose_spec

/-- The data with prescribed modes `x` in the ball and no modes outside. -/
def dataOfModes (R : ℝ) (x : Fin 2 → ballFinset L R d → ℂ) : Fin 2 → WienerAlgebra d L :=
  fun η ↦ ∑ k : ballFinset L R d, x η k • waveBasis k.1

theorem fourierHat_dataOfModes (R : ℝ) (x : Fin 2 → ballFinset L R d → ℂ) (η : Fin 2)
    (n : Fin d → ℤ) :
    fourierHat (dataOfModes R x η) n =
      if h : n ∈ ballFinset L R d then x η ⟨n, h⟩ else 0 := by
  have e : fourierHat (dataOfModes R x η) n =
      ∑ k : ballFinset L R d, x η k * Pi.single (M := fun _ ↦ ℂ) k.1 1 n := by
    rw [← WienerAlgebra.fourierHatCLM_apply, dataOfModes, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, WienerAlgebra.fourierHatCLM_apply, fourierHat_waveBasis, smul_eq_mul]
  rw [e]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp
    · intro k _ hk
      have : n ≠ k.1 := fun hn ↦ hk (Subtype.ext hn.symm)
      simp [Pi.single_eq_of_ne this]
    · simp
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    have : n ≠ k.1 := fun hn ↦ h (hn ▸ k.2)
    simp [Pi.single_eq_of_ne this]

theorem continuous_dataOfModes (R : ℝ) :
    Continuous (dataOfModes (d := d) (L := L) R) :=
  continuous_pi fun η ↦ continuous_finsetSum _ fun k _ ↦
    (by fun_prop : Continuous fun x : Fin 2 → ballFinset L R d → ℂ ↦ x η k).smul
      continuous_const

theorem dataOfModes_hzero {R : ℝ} (hR : 0 ≤ R) (x : Fin 2 → ballFinset L R d → ℂ) :
    ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode (dataOfModes R x) η ι k = 0 := by
  intro η ι k hk
  have hk' : -k ∉ ballFinset L R d := by rwa [neg_mem_ballFinset_iff hL.out hR]
  unfold initialMode
  split_ifs
  · rw [fourierHat_dataOfModes]; simp [hk]
  · rw [fourierHat_dataOfModes]; simp [hk']

section Paths

variable {s : ℝ} (hs : (d : ℝ) / 2 < s) (ε : ℝ) (Q : Fin 2 → Multiplier d) {R : ℝ}
  (hR : 0 ≤ R)

theorem continuous_dysonPath_modes (n : ℕ) (η : Fin 2) (T : ℝ) :
    Continuous fun x : Fin 2 → ballFinset L R d → ℂ ↦
      Sobolev.dysonPath hs ε Q (dataOfModes R x) (dataOfModes_hzero hR x) n η T := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  refine Sobolev.continuous_of_finite_support (boxF ⌈R * L⌉ n) (fun p q hq ↦ ?_)
    fun q _ ↦ ?_
  · change fourierHat (dysonCoeff ε Q (dataOfModes R p.1) n η p.2) q = 0
    have := fourierHat_signedDysonCoeff_eq_zero ε Q (dataOfModes R p.1)
      (dataOfModes_hzero hR p.1) n η 1 p.2.2.1 hq
    simpa [signedDysonCoeff] using this
  · change Continuous fun p : (Fin 2 → ballFinset L R d → ℂ) × Icc (0 : ℝ) T ↦
      fourierHat (dysonCoeff ε Q (dataOfModes R p.1) n η p.2) q
    simp only [dysonCoeff_eq_dysonPhys]
    exact (WienerAlgebra.fourierHatCLM q).continuous.comp
      ((continuous_dysonPhys_data ε Q n η).comp
        (((continuous_dataOfModes R).comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)))

theorem continuous_dysonPartialSumX_modes (N : ℕ) (T : ℝ) :
    Continuous fun x : Fin 2 → ballFinset L R d → ℂ ↦
      dysonPartialSumX hs ε Q (dataOfModes R x) (dataOfModes_hzero hR x) N T :=
  continuous_pi fun η ↦ by
    unfold dysonPartialSumX Sobolev.dysonPartialSumPath
    exact continuous_finsetSum _ fun n _ ↦ continuous_dysonPath_modes hs ε Q hR n η T

theorem continuous_dysonX_modes (n : ℕ) (T : ℝ) :
    Continuous fun x : Fin 2 → ballFinset L R d → ℂ ↦
      dysonX hs ε Q (dataOfModes R x) (dataOfModes_hzero hR x) n T :=
  continuous_pi fun η ↦ continuous_dysonPath_modes hs ε Q hR n η T

end Paths

/-! ### The totalized map `Ψ` and its iterates -/

section Psi

variable {s : ℝ} {hs : (d : ℝ) / 2 < s} (ε : ℝ) (Q : Fin 2 → Multiplier d) {T : ℝ}

/-- The polynomial map `F ↦ \tilde C(F, …, F)` on `𝒳²`. -/
def tildeDiag (T : ℝ) (F : PathPair d L s hs T) : PathPair d L s hs T :=
  tildeCX ε Q T fun _ ↦ F

theorem hasFDerivAt_tildeDiag (F : PathPair d L s hs T) :
    HasFDerivAt (tildeDiag ε Q T)
      (((tildeCX ε Q T).linearDeriv fun _ ↦ F).comp
        (ContinuousLinearMap.pi fun _ : Fin 5 ↦ ContinuousLinearMap.id ℝ _)) F :=
  ((tildeCX ε Q T).hasFDerivAt fun _ ↦ F).comp F (hasFDerivAt_pi.2 fun _ ↦ hasFDerivAt_id F)

theorem flowerLinearX_eq_fderiv (F : PathPair d L s hs T) :
    flowerLinearX ε Q F = (duhamelX T).comp (fderiv ℝ (tildeDiag ε Q T) F) := by
  rw [(hasFDerivAt_tildeDiag ε Q F).fderiv, flowerLinearX]
  congr 1

theorem continuous_flowerLinearX :
    Continuous fun F : PathPair d L s hs T ↦ flowerLinearX ε Q F := by
  have hD : ContDiff ℝ 1 (tildeDiag (L := L) (hs := hs) ε Q T) :=
    (tildeCX ε Q T).contDiff.comp (contDiff_pi.2 fun _ ↦ contDiff_id)
  simp only [flowerLinearX_eq_fderiv]
  exact continuous_const.clm_comp (hD.continuous_fderiv one_ne_zero)

theorem continuous_tildeCX_apply {X : Type*} [TopologicalSpace X]
    {g : X → Fin 5 → PathPair d L s hs T} (hg : ∀ l, Continuous fun x ↦ g x l) :
    Continuous fun x ↦ tildeCX ε Q T (g x) :=
  (tildeCX ε Q T).cont.comp (continuous_pi hg)

theorem continuous_flowerForcingX :
    Continuous fun p : PathPair d L s hs T × PathPair d L s hs T ↦
      flowerForcingX ε Q p.1 p.2 := by
  unfold flowerForcingX
  exact (continuous_fst.neg.add continuous_snd).add ((duhamelX T).continuous.comp
    (continuous_tildeCX_apply ε Q fun _ ↦ continuous_fst))

theorem continuous_flowerRemainderX :
    Continuous fun p : PathPair d L s hs T × PathPair d L s hs T ↦
      flowerRemainderX ε Q p.1 p.2 := by
  unfold flowerRemainderX flowerRemainder1X flowerRemainder2X flowerRemainder3X
    flowerRemainder4X
  refine (((?_ : Continuous _).add ?_).add ?_).add ?_
  · exact (duhamelX T).continuous.comp (continuous_finsetSum _ fun i _ ↦
      continuous_finsetSum _ fun j _ ↦ continuous_tildeCX_apply ε Q fun l ↦
        Continuous.if_const _ continuous_snd continuous_fst)
  · exact (duhamelX T).continuous.comp (continuous_finsetSum _ fun i _ ↦
      continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun k _ ↦
        continuous_tildeCX_apply ε Q fun l ↦
          Continuous.if_const _ continuous_snd continuous_fst)
  · refine (duhamelX T).continuous.comp (continuous_finsetSum _ fun i _ ↦
      continuous_tildeCX_apply ε Q fun l ↦ ?_)
    simp only [Function.update_apply]
    exact Continuous.if_const _ continuous_fst continuous_snd
  · exact (duhamelX T).continuous.comp (continuous_tildeCX_apply ε Q fun _ ↦ continuous_snd)

/-- **The totalized `Ψ`**: `Ψ(v) = (Id - 𝓛)^{-1}(𝒲 + 𝓡(v))` with `Ring.inverse` (zero off the
units). -/
def psiTot (F F₀ w : PathPair d L s hs T) : PathPair d L s hs T :=
  Ring.inverse (1 - flowerLinearX ε Q F) (flowerForcingX ε Q F F₀ + flowerRemainderX ε Q F w)

theorem microPsi_eq_psiTot (F F₀ : PathPair d L s hs T) (hU : IsUnit (1 - flowerLinearX ε Q F))
    (w : PathPair d L s hs T) : microPsi ε Q F F₀ hU w = psiTot ε Q F F₀ w := by
  rw [microPsi, psiTot, Ring.inverse_of_isUnit hU]

/-- The Banach iterates `Ψ^n(0)` of the totalized map. -/
def psiIter (F F₀ : PathPair d L s hs T) (n : ℕ) : PathPair d L s hs T :=
  (psiTot ε Q F F₀)^[n] 0

theorem isOpen_isUnit_one_sub {X : Type*} [TopologicalSpace X] {𝔉 : X → PathPair d L s hs T}
    (h𝔉 : Continuous 𝔉) : IsOpen {x | IsUnit (1 - flowerLinearX ε Q (𝔉 x))} :=
  have hc : Continuous fun x ↦ 1 - flowerLinearX ε Q (𝔉 x) :=
    continuous_const.sub ((continuous_flowerLinearX ε Q).comp h𝔉)
  hc.isOpen_preimage _ (Units.isOpen (R := PathPair d L s hs T →L[ℝ] PathPair d L s hs T))

theorem continuousOn_psiIter {X : Type*} [TopologicalSpace X] {𝔉 𝔉₀ : X → PathPair d L s hs T}
    (h𝔉 : Continuous 𝔉) (h𝔉₀ : Continuous 𝔉₀) (n : ℕ) :
    ContinuousOn (fun x ↦ psiIter ε Q (𝔉 x) (𝔉₀ x) n)
      {x | IsUnit (1 - flowerLinearX ε Q (𝔉 x))} := by
  have hc : Continuous fun x ↦ 1 - flowerLinearX ε Q (𝔉 x) :=
    continuous_const.sub ((continuous_flowerLinearX ε Q).comp h𝔉)
  have hinv : ContinuousOn (fun x ↦ Ring.inverse (1 - flowerLinearX ε Q (𝔉 x)))
      {x | IsUnit (1 - flowerLinearX ε Q (𝔉 x))} := by
    intro x hx
    have h1 : ContinuousAt Ring.inverse (1 - flowerLinearX ε Q (𝔉 x)) := by
      have := NormedRing.inverse_continuousAt
        (R := PathPair d L s hs T →L[ℝ] PathPair d L s hs T) hx.unit
      rwa [hx.unit_spec] at this
    exact ContinuousAt.comp_continuousWithinAt (f := fun y ↦ 1 - flowerLinearX ε Q (𝔉 y)) h1
      hc.continuousWithinAt
  induction n with
  | zero => exact continuousOn_const
  | succ n ih =>
    have e : (fun x ↦ psiIter ε Q (𝔉 x) (𝔉₀ x) (n + 1)) = fun x ↦
        Ring.inverse (1 - flowerLinearX ε Q (𝔉 x)) (flowerForcingX ε Q (𝔉 x) (𝔉₀ x) +
          flowerRemainderX ε Q (𝔉 x) (psiIter ε Q (𝔉 x) (𝔉₀ x) n)) := by
      funext x
      rw [psiIter, Function.iterate_succ_apply']
      rfl
    rw [e]
    have h1 : Continuous fun x ↦ flowerForcingX ε Q (𝔉 x) (𝔉₀ x) := by
      have h1' := (continuous_flowerForcingX (L := L) (hs := hs) (T := T) ε Q).comp
        (h𝔉.prodMk h𝔉₀)
      simpa only [Function.comp_def] using h1'
    have h2 : ContinuousOn (fun x ↦ flowerRemainderX ε Q (𝔉 x) (psiIter ε Q (𝔉 x) (𝔉₀ x) n))
        {x | IsUnit (1 - flowerLinearX ε Q (𝔉 x))} :=
      by
        have h2' := (continuous_flowerRemainderX (L := L) (hs := hs) (T := T) ε Q).comp_continuousOn
          (h𝔉.continuousOn.prodMk ih)
        simpa only [Function.comp_def] using h2'
    exact hinv.clm_apply (h1.continuousOn.add h2)

end Psi

/-! ### Banach iterates converge to the fixed point -/

theorem tendsto_iterate_of_lipschitzOnWith {X : Type*} [PseudoMetricSpace X] {Ψ : X → X}
    {Z : Set X} {a v : X} (ha : a ∈ Z) (hmaps : MapsTo Ψ Z Z) {K : ℝ≥0} (hK : K < 1)
    (hLip : LipschitzOnWith K Ψ Z) (hv : v ∈ Z) (hfix : Ψ v = v) :
    Tendsto (fun n ↦ Ψ^[n] a) atTop (𝓝 v) := by
  have hmem : ∀ n, Ψ^[n] a ∈ Z := fun n ↦ hmaps.iterate n ha
  have hle : ∀ n : ℕ, dist (Ψ^[n] a) v ≤ (K : ℝ) ^ n * dist a v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ, mul_comm ((K : ℝ) ^ n), mul_assoc]
      calc dist (Ψ (Ψ^[n] a)) v = dist (Ψ (Ψ^[n] a)) (Ψ v) := by rw [hfix]
        _ ≤ K * dist (Ψ^[n] a) v := hLip.dist_le_mul _ (hmem n) _ hv
        _ ≤ K * ((K : ℝ) ^ n * dist a v) := by gcongr
  rw [tendsto_iff_dist_tendsto_zero]
  have h0 : Tendsto (fun n : ℕ ↦ (K : ℝ) ^ n * dist a v) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one K.2 (by exact_mod_cast hK)).mul_const
      (dist a v)
  exact squeeze_zero (fun n ↦ dist_nonneg) hle h0

/-! ### The data on the event through their modes in the ball -/

/-- The modes of the data in the ball `B_R`. -/
def ballModes (R : ℝ) (f : Fin 2 → WienerAlgebra d L) : Fin 2 → ballFinset L R d → ℂ :=
  fun η k ↦ fourierHat (f η) k.1

theorem dataOfModes_ballModes {R : ℝ} {f : Fin 2 → WienerAlgebra d L}
    (hz : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode f η ι k = 0) :
    dataOfModes R (ballModes R f) = f := by
  funext η
  refine WienerAlgebra.ext_fourierHat (funext fun n ↦ ?_)
  rw [fourierHat_dataOfModes]
  split_ifs with h
  · rfl
  · have := hz η 1 n h
    simp only [initialMode, ite_true] at this
    exact this.symm

theorem aemeasurable_ballModes {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {fIni : Ω → Fin 2 → WienerAlgebra d L} {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ}
    (hG : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M) (R : ℝ) :
    AEMeasurable (fun ω ↦ ballModes R (fIni ω)) P :=
  AEMeasurable.of_eval fun η ↦ AEMeasurable.of_eval fun k ↦
    (hG.hasGaussianLaw k.1).aemeasurable.eval η

/-- The weighted Fourier coefficient bound `⟨k⟩^s |û(k)| ≤ ‖u‖_{H^s}`,
`⟨k⟩^s = (1 + |k|²)^{s/2}`. -/
theorem Sobolev.weight_mul_norm_fourierHat_le {s : ℝ} {hs : (d : ℝ) / 2 < s}
    (u : Sobolev d L s hs) (n : Fin d → ℤ) :
    (1 + sqNorm (freq L n)) ^ (s / 2) * ‖fourierHat u n‖ ≤ ‖u‖ := by
  have h := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (Sobolev.toEll2ₗ u) n
  rw [Sobolev.toEll2ₗ_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (one_add_sqNorm_pos _).le _)] at h
  exact h.trans_eq (Sobolev.norm_toEll2ₗ u)

section Assembly

variable {s : ℝ} (hs : (d : ℝ) / 2 < s) (ε : ℝ) (Q : Fin 2 → Multiplier d)

theorem dysonPartialSumX_congr {R : ℝ} {a b : Fin 2 → WienerAlgebra d L} (h : a = b)
    (ha : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode a η ι k = 0)
    (hb : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode b η ι k = 0) (N : ℕ) (T : ℝ) :
    dysonPartialSumX hs ε Q a ha N T = dysonPartialSumX hs ε Q b hb N T := by
  subst h
  rfl

theorem dysonX_congr {R : ℝ} {a b : Fin 2 → WienerAlgebra d L} (h : a = b)
    (ha : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode a η ι k = 0)
    (hb : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode b η ι k = 0) (n : ℕ) (T : ℝ) :
    dysonX hs ε Q a ha n T = dysonX hs ε Q b hb n T := by
  subst h
  rfl

/-- `F_{≤N}` as a function of the modes in the ball. -/
def modesF {R : ℝ} (hR : 0 ≤ R) (N : ℕ) (T : ℝ) (y : Fin 2 → ballFinset L R d → ℂ) :
    PathPair d L s hs T :=
  dysonPartialSumX hs ε Q (dataOfModes R y) (dataOfModes_hzero hR y) N T

/-- `F_0` as a function of the modes in the ball. -/
def modesF₀ {R : ℝ} (hR : 0 ≤ R) (T : ℝ) (y : Fin 2 → ballFinset L R d → ℂ) :
    PathPair d L s hs T :=
  dysonX hs ε Q (dataOfModes R y) (dataOfModes_hzero hR y) 0 T

theorem fourierHat_dysonPartialSumX {R : ℝ} (fI : Fin 2 → WienerAlgebra d L)
    (hz : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode fI η ι k = 0) (N : ℕ) {T : ℝ} (η : Fin 2) (t : Icc (0 : ℝ) T)
    (k : Fin d → ℤ) :
    fourierHat (dysonPartialSumX hs ε Q fI hz N T η t) k = dysonTrunc ε Q fI N η t k := by
  rw [← Sobolev.fourierHat_toWiener]
  change fourierHat (Sobolev.dysonPartialSumPath hs ε Q fI hz N η T t).toWiener k = _
  rw [Sobolev.toWiener_dysonPartialSumPath, WienerAlgebra.fourierHat_sum]
  rfl

theorem continuous_modeEval {T : ℝ} (η : Fin 2) (t : Icc (0 : ℝ) T) (k : Fin d → ℤ) :
    Continuous fun w : PathPair d L s hs T ↦ fourierHat (w η t) k :=
  (Sobolev.fourierHatCLM k).continuous.comp
    ((continuous_eval_const t).comp (continuous_apply η))

open Classical in
/-- The interaction-picture solution in `𝒳²` when it exists and is unique (junk `0` otherwise). -/
def ipSol (T : ℝ) (fI : Fin 2 → WienerAlgebra d L) : PathPair d L s hs T :=
  if h : ∃ S : PathPair d L s hs T, ∀ G, IsIPSolutionX ε Q fI G ↔ G = S then h.choose else 0

theorem ipSol_eq {T : ℝ} {fI : Fin 2 → WienerAlgebra d L} {S : PathPair d L s hs T}
    (hS : ∀ G, IsIPSolutionX ε Q fI G ↔ G = S) : ipSol hs ε Q T fI = S := by
  have hex : ∃ S : PathPair d L s hs T, ∀ G, IsIPSolutionX ε Q fI G ↔ G = S := ⟨S, hS⟩
  rw [ipSol, dite_eq_left hex]
  exact (hS _).1 ((hex.choose_spec _).2 rfl)

open Classical in
/-- The (qNLS) solution `e^{itΔ}` of `ipSol`, with the uniqueness clause (junk `0` otherwise). -/
def qnlsSol (T : ℝ) (fI : Fin 2 → WienerAlgebra d L) : Fin 2 → ℝ → Sobolev d L s hs :=
  if h : ∃ f : Fin 2 → ℝ → Sobolev d L s hs,
      (∀ (η : Fin 2) (t : Icc (0 : ℝ) T),
        f η t = Sobolev.expILaplacian t (ipSol hs ε Q T fI η t)) ∧
      IsQNLSSolution ε Q T fI f ∧
      ∀ g, IsQNLSSolution ε Q T fI g → ∀ η, EqOn (g η) (f η) (Icc 0 T)
  then h.choose else fun _ _ ↦ 0

/-- The modes of `ipSol` (zero outside `[0,T]`). -/
def ipMode (T : ℝ) (fI : Fin 2 → WienerAlgebra d L) (η : Fin 2) (τ : ℝ) (k : Fin d → ℤ) : ℂ :=
  if hτ : τ ∈ Icc (0 : ℝ) T then fourierHat (ipSol hs ε Q T fI η ⟨τ, hτ⟩) k else 0

theorem mul_conj_phase (r : ℝ) (a b : ℂ) :
    Complex.exp (r * Complex.I) * a * conj (Complex.exp (r * Complex.I) * b) = a * conj b := by
  have h : Complex.exp (r * Complex.I) * conj (Complex.exp (r * Complex.I)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    simp
  rw [map_mul]
  calc Complex.exp (r * Complex.I) * a * (conj (Complex.exp (r * Complex.I)) * conj b) =
      a * conj b * (Complex.exp (r * Complex.I) * conj (Complex.exp (r * Complex.I))) := by ring
    _ = a * conj b := by rw [h, mul_one]

/-- **Per-`ω` consequences of `MicroGood`**: the Banach iterates of the totalized `Ψ` (in the ball
modes) converge to the fixed point `v`; `ipSol = F + v`; the (qNLS) solution, its modes and the
bound `|G - \hat F_{≤N}| ≤ L^{-α}`. -/
theorem microGood_spec {R : ℝ} (hR : 0 ≤ R) {fI : Fin 2 → WienerAlgebra d L} {N : ℕ}
    {T α : ℝ} (h : MicroGood hs ε Q fI R N T α) :
    ∃ v : PathPair d L s hs T,
      IsUnit (1 - flowerLinearX ε Q (modesF hs ε Q hR N T (ballModes R fI))) ∧
      Tendsto (fun n ↦ psiIter ε Q (modesF hs ε Q hR N T (ballModes R fI))
        (modesF₀ hs ε Q hR T (ballModes R fI)) n) atTop (𝓝 v) ∧
      ipSol hs ε Q T fI = modesF hs ε Q hR N T (ballModes R fI) + v ∧
      (IsQNLSSolution ε Q T fI (qnlsSol hs ε Q T fI) ∧
        ∀ g, IsQNLSSolution ε Q T fI g → ∀ η, EqOn (g η) (qnlsSol hs ε Q T fI η) (Icc 0 T)) ∧
      (∀ η η' : Fin 2, ∀ τ ∈ Icc 0 T, ∀ k : Fin d → ℤ,
        fourierHat (qnlsSol hs ε Q T fI η τ) k * conj (fourierHat (qnlsSol hs ε Q T fI η' τ) k) =
          ipMode hs ε Q T fI η τ k * conj (ipMode hs ε Q T fI η' τ k)) ∧
      ∀ η : Fin 2, ∀ τ ∈ Icc 0 T, ∀ k : Fin d → ℤ,
        ‖ipMode hs ε Q T fI η τ k - dysonTrunc ε Q fI N η τ k‖ ≤ L ^ (-α) := by
  obtain ⟨hz, hU, hmaps, ⟨K, hK, hLip⟩, v, hvZ, hvfix, -, -, hIP, f, hf, hsol, huniq⟩ := h
  have hx : dataOfModes R (ballModes R fI) = fI := dataOfModes_ballModes hz
  have hF : modesF hs ε Q hR N T (ballModes R fI) = dysonPartialSumX hs ε Q fI hz N T :=
    dysonPartialSumX_congr hs ε Q hx _ _ N T
  have hF₀ : modesF₀ hs ε Q hR T (ballModes R fI) = dysonX hs ε Q fI hz 0 T :=
    dysonX_congr hs ε Q hx _ _ 0 T
  rw [hF, hF₀]
  have hS : ipSol hs ε Q T fI = dysonPartialSumX hs ε Q fI hz N T + v := ipSol_eq hs ε Q hIP
  have hfex : ∃ f : Fin 2 → ℝ → Sobolev d L s hs,
      (∀ (η : Fin 2) (t : Icc (0 : ℝ) T),
        f η t = Sobolev.expILaplacian t (ipSol hs ε Q T fI η t)) ∧
      IsQNLSSolution ε Q T fI f ∧
      ∀ g, IsQNLSSolution ε Q T fI g → ∀ η, EqOn (g η) (f η) (Icc 0 T) :=
    ⟨f, by rw [hS]; exact hf, hsol, huniq⟩
  have hq : qnlsSol hs ε Q T fI = hfex.choose := by rw [qnlsSol, dite_eq_left hfex]
  obtain ⟨hq1, hq2, hq3⟩ := hfex.choose_spec
  rw [← hq] at hq1 hq2 hq3
  refine ⟨v, hU, ?_, hS, ⟨hq2, hq3⟩, ?_, ?_⟩
  · have e : psiTot ε Q (dysonPartialSumX hs ε Q fI hz N T) (dysonX hs ε Q fI hz 0 T) =
        microPsi ε Q (dysonPartialSumX hs ε Q fI hz N T) (dysonX hs ε Q fI hz 0 T) hU :=
      funext fun w ↦ (microPsi_eq_psiTot ε Q _ _ hU w).symm
    have h0 : (0 : PathPair d L s hs T) ∈ {v : PathPair d L s hs T | ‖v‖ ≤ L ^ (-α)} := by
      simp only [mem_ofPred_eq, norm_zero]
      exact Real.rpow_nonneg hL.out.le _
    simp only [psiIter, e]
    exact tendsto_iterate_of_lipschitzOnWith h0 hmaps hK hLip hvZ hvfix
  · intro η η' τ hτ k
    rw [hq1 η ⟨τ, hτ⟩, hq1 η' ⟨τ, hτ⟩, Sobolev.fourierHat_expILaplacian,
      Sobolev.fourierHat_expILaplacian, mul_conj_phase, ipMode, ipMode, dite_eq_left hτ,
      dite_eq_left hτ]
  · intro η τ hτ k
    rw [ipMode, dite_eq_left hτ, hS]
    have e1 : fourierHat ((dysonPartialSumX hs ε Q fI hz N T + v) η ⟨τ, hτ⟩) k =
        fourierHat (dysonPartialSumX hs ε Q fI hz N T η ⟨τ, hτ⟩) k +
          fourierHat (v η ⟨τ, hτ⟩) k := by
      rw [Pi.add_apply, ContinuousMap.add_apply, Sobolev.fourierHat_add]
      rfl
    rw [e1, fourierHat_dysonPartialSumX hs ε Q fI hz N η ⟨τ, hτ⟩ k, add_sub_cancel_left]
    calc ‖fourierHat (v η ⟨τ, hτ⟩) k‖ ≤ ‖v η ⟨τ, hτ⟩‖ := Sobolev.norm_fourierHat_le _ _
      _ ≤ ‖v η‖ := (v η).norm_coe_le_norm _
      _ ≤ ‖v‖ := norm_le_pi_norm v η
      _ ≤ L ^ (-α) := hvZ

/-- **The weighted remainder bound on the event of Proposition 3.26**:
`⟨k⟩^s |G - \hat F_{≤N}| ≤ L^{-α}` (from `‖v‖ ≤ L^{-α}` in `𝒳²`,
`Sobolev.weight_mul_norm_fourierHat_le`). -/
theorem microGood_weighted {R : ℝ} {fI : Fin 2 → WienerAlgebra d L} {N : ℕ} {T α : ℝ}
    (h : MicroGood hs ε Q fI R N T α) :
    ∀ η : Fin 2, ∀ τ ∈ Icc 0 T, ∀ k : Fin d → ℤ,
      (1 + sqNorm (freq L k)) ^ (s / 2) *
        ‖ipMode hs ε Q T fI η τ k - dysonTrunc ε Q fI N η τ k‖ ≤ L ^ (-α) := by
  obtain ⟨hz, -, -, -, v, hvZ, -, -, -, hIP, -⟩ := h
  have hS : ipSol hs ε Q T fI = dysonPartialSumX hs ε Q fI hz N T + v := ipSol_eq hs ε Q hIP
  intro η τ hτ k
  rw [ipMode, dite_eq_left hτ, hS]
  have e1 : fourierHat ((dysonPartialSumX hs ε Q fI hz N T + v) η ⟨τ, hτ⟩) k =
      fourierHat (dysonPartialSumX hs ε Q fI hz N T η ⟨τ, hτ⟩) k +
        fourierHat (v η ⟨τ, hτ⟩) k := by
    rw [Pi.add_apply, ContinuousMap.add_apply, Sobolev.fourierHat_add]
    rfl
  rw [e1, fourierHat_dysonPartialSumX hs ε Q fI hz N η ⟨τ, hτ⟩ k, add_sub_cancel_left]
  calc (1 + sqNorm (freq L k)) ^ (s / 2) * ‖fourierHat (v η ⟨τ, hτ⟩) k‖ ≤ ‖v η ⟨τ, hτ⟩‖ :=
        Sobolev.weight_mul_norm_fourierHat_le _ _
    _ ≤ ‖v η‖ := (v η).norm_coe_le_norm _
    _ ≤ ‖v‖ := norm_le_pi_norm v η
    _ ≤ L ^ (-α) := hvZ

/-- **The modes of the interaction-picture solution are a.e.-strongly measurable on the event**
(Banach iterates / parametric fixed point): `𝟙_E G` with `G = ipMode`. -/
theorem aestronglyMeasurable_indicator_ipMode {R : ℝ} (hR : 0 < R)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {fIni : Ω → Fin 2 → WienerAlgebra d L}
    (hG : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M) {E : Set Ω}
    (hE : MeasurableSet E) {N : ℕ} {T α : ℝ}
    (hEω : ∀ ω ∈ E, MicroGood hs ε Q (fIni ω) R N T α) (η : Fin 2) (τ : ℝ) (k : Fin d → ℤ) :
    AEStronglyMeasurable (E.indicator fun ω ↦ ipMode hs ε Q T (fIni ω) η τ k) P := by
  classical
  by_cases hτ : τ ∈ Icc (0 : ℝ) T
  swap
  · have h0 : (E.indicator fun ω ↦ ipMode hs ε Q T (fIni ω) η τ k) = 0 := by
      funext ω
      simp [ipMode, hτ]
    rw [h0]
    exact aestronglyMeasurable_const
  let t : Icc (0 : ℝ) T := ⟨τ, hτ⟩
  have h𝔉 : Continuous (modesF hs ε Q hR.le N T) :=
    continuous_dysonPartialSumX_modes (L := L) hs ε Q hR.le N T
  have h𝔉₀ : Continuous (modesF₀ hs ε Q hR.le T) :=
    continuous_dysonX_modes (L := L) hs ε Q hR.le 0 T
  let U : Set (Fin 2 → ballFinset L R d → ℂ) :=
    {y | IsUnit (1 - flowerLinearX ε Q (modesF hs ε Q hR.le N T y))}
  have hUo : IsOpen U := isOpen_isUnit_one_sub ε Q h𝔉
  let g : ℕ → (Fin 2 → ballFinset L R d → ℂ) → ℂ := fun n ↦ U.piecewise
    (fun y ↦ fourierHat ((modesF hs ε Q hR.le N T y +
      psiIter ε Q (modesF hs ε Q hR.le N T y) (modesF₀ hs ε Q hR.le T y) n) η t) k) 0
  have hgm : ∀ n, Measurable (g n) := fun n ↦
    ContinuousOn.measurable_piecewise
      ((continuous_modeEval hs η t k).comp_continuousOn
        (h𝔉.continuousOn.add (continuousOn_psiIter ε Q h𝔉 h𝔉₀ n)))
      continuousOn_const hUo.measurableSet
  have hx := aemeasurable_ballModes hG R
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n ω ↦ E.indicator (fun ω ↦ g n (ballModes R (fIni ω))) ω)
    (fun n ↦ ((hgm n).comp_aemeasurable hx).aestronglyMeasurable.indicator hE)
    (ae_of_all _ fun ω ↦ ?_)
  by_cases hω : ω ∈ E
  · simp only [Set.indicator_of_mem hω]
    obtain ⟨v, hUω, htend, hS, -⟩ := microGood_spec hs ε Q hR.le (hEω ω hω)
    have e1 : ∀ n, g n (ballModes R (fIni ω)) = fourierHat ((modesF hs ε Q hR.le N T
        (ballModes R (fIni ω)) + psiIter ε Q (modesF hs ε Q hR.le N T (ballModes R (fIni ω)))
          (modesF₀ hs ε Q hR.le T (ballModes R (fIni ω))) n) η t) k := fun n ↦
      Set.piecewise_eq_of_mem _ _ _ hUω
    have e2 : ipMode hs ε Q T (fIni ω) η τ k =
        fourierHat ((modesF hs ε Q hR.le N T (ballModes R (fIni ω)) + v) η t) k := by
      rw [ipMode, dite_eq_left hτ, hS]
    simp only [e1, e2]
    exact ((continuous_modeEval hs η t k).tendsto _).comp (tendsto_const_nhds.add htend)
  · simp only [Set.indicator_of_notMem hω]
    exact tendsto_const_nhds

end Assembly

/-- **Measurable solution on the event, with the weighted remainder bound**: the solution `f` of
(qNLS) on `E` and its interaction-picture modes `G`, with `𝟙_E G` a.e.-strongly measurable and
`⟨k⟩^s |G - \hat F_{≤N}| ≤ L^{-α}` on `E` (`microGood_weighted`), `⟨k⟩^s = (1 + |k|²)^{s/2}`. -/
theorem lb_measurable_solution_weighted {d : ℕ} {L : ℝ} [Fact (0 < L)] {s : ℝ}
    (hs : (d : ℝ) / 2 < s) (ε : ℝ) (Q : Fin 2 → Multiplier d) {R : ℝ} (hR : 0 < R)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {fIni : Ω → Fin 2 → WienerAlgebra d L}
    (hG : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M) {E : Set Ω}
    (hE : MeasurableSet E) {N : ℕ} {T α : ℝ}
    (hEω : ∀ ω ∈ E, MicroGood hs ε Q (fIni ω) R N T α) :
    ∃ (f : Ω → Fin 2 → ℝ → Sobolev d L s hs) (G : Ω → Fin 2 → ℝ → (Fin d → ℤ) → ℂ),
      (∀ ω ∈ E, IsQNLSSolution ε Q T (fIni ω) (f ω) ∧
        ∀ g, IsQNLSSolution ε Q T (fIni ω) g → ∀ η, EqOn (g η) (f ω η) (Icc 0 T)) ∧
      (∀ ω ∈ E, ∀ η η' : Fin 2, ∀ τ ∈ Icc 0 T, ∀ k : Fin d → ℤ,
        fourierHat (f ω η τ) k * conj (fourierHat (f ω η' τ) k) =
          G ω η τ k * conj (G ω η' τ k)) ∧
      (∀ ω ∈ E, ∀ η : Fin 2, ∀ τ ∈ Icc 0 T, ∀ k : Fin d → ℤ,
        (1 + sqNorm (freq L k)) ^ (s / 2) *
          ‖G ω η τ k - dysonTrunc ε Q (fIni ω) N η τ k‖ ≤ L ^ (-α)) ∧
      ∀ (η : Fin 2) (τ : ℝ) (k : Fin d → ℤ),
        AEStronglyMeasurable (E.indicator fun ω ↦ G ω η τ k) P :=
  ⟨fun ω ↦ qnlsSol hs ε Q T (fIni ω), fun ω ↦ ipMode hs ε Q T (fIni ω),
    fun ω hω ↦ (microGood_spec hs ε Q hR.le (hEω ω hω)).choose_spec.2.2.2.1,
    fun ω hω ↦ (microGood_spec hs ε Q hR.le (hEω ω hω)).choose_spec.2.2.2.2.1,
    fun ω hω ↦ microGood_weighted hs ε Q (hEω ω hω),
    aestronglyMeasurable_indicator_ipMode hs ε Q hR M hG hE hEω⟩

end WaveTurbulence
