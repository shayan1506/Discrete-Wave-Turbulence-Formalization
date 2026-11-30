/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.Paper.Section2
public import WaveTurbulence.Paper.Section5Quadrature
public import WaveTurbulence.Paper.Section5Resonant
public import WaveTurbulence.LBAnalysis

/-!
# Proposition 5.5: order-by-order convergence

Proposition 5.5 of the paper, in the library's convention (the torus `(ℝ/2πLℤ)^d`, frequencies
`n/L`, spatial measure `(2π)^{-d}` times Lebesgue measure): `ρ_{L,n}` is `resTriple` (eq. (5.7)),
`ρ_n` is `effCoeff` (eq. (4.3), with the library's `𝓑 = effTri`), `c_n` is `ternCatalan`,
`ε = L^{-1/β}`, `⟨k⟩^{2s} = (1 + |k|²)^s` with the momentum `freq L k` of the lattice point, and
`\widehat{F_n^η}` is `fourierHat ∘ dysonCoeff`.

* `order_by_order_resonant_aux`: the induction behind eq. (5.12), for every `L ≥ 1` and `t ≥ 0`:
  `sup_k |ρ_{L,n}(t,k) - ρ_n(t,k)| ≤ (A/L)(Gt)ⁿ c_n`, from
  `resonant_discrete_cubic_recursion_core` (the recursion of Proposition 5.4 with its cubic and
  Catalan bounds), `effCoeffAux_main` and the trilinear quadrature error (`effTri_quadrature_aux`).
* `order_by_order_convergence`: both displays (5.12) and (5.13) of the proposition. The second is
  assembled as in the paper's proof: Proposition 2.12 (`couple_expectation_identity`) per pair of
  orders, the split into fully resonant and non-resonant couples (`sum_coupleFinset_split`), the
  non-resonant bound (3.31) of Proposition 3.16 (`summedOrdinaryCoupleEstimateExp`, exponent
  `summedCoupleExponent d β`), eq. (5.12), the almost sure support of the Dyson iterates
  (Remark 2.8, `elementary_properties_of_dyson_iterates`) and `⟨k⟩^{2s} ≤ Λ^{n+1}` on
  `B_{(4n+1)R}(0)`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Topology Set

set_option autoImplicit false

namespace WaveTurbulence

open LabelledTree Torus WienerAlgebra

variable {d : ℕ}

/-! ### The weight on `B_{(4n+1)R}(0)` -/

/-- The weight constant `W = max(1, (1 + R²)^s, 25^s)`: `⟨k⟩^{2s} ≤ W^{n+1}` on `B_{(4n+1)R}(0)`. -/
def weightConst (s R : ℝ) : ℝ := max (max 1 ((1 + R ^ 2) ^ s)) (max 1 ((25 : ℝ) ^ s))

theorem one_le_weightConst (s R : ℝ) : 1 ≤ weightConst s R :=
  (le_max_left _ _).trans (le_max_left _ _)

/-- `(1 + x)^s ≤ W^{n+1}` for `0 ≤ x ≤ ((4n+1)R)²`. -/
theorem rpow_le_weightConst {s R x : ℝ} (n : ℕ) (hx0 : 0 ≤ x) (hx : x ≤ ((4 * n + 1) * R) ^ 2) :
    (1 + x) ^ s ≤ weightConst s R ^ (n + 1) := by
  have hW1 := one_le_weightConst s R
  have hWn : 1 ≤ weightConst s R ^ n := one_le_pow₀ hW1
  rcases le_or_gt 0 s with hs | hs
  · have h5 : (4 * (n : ℝ) + 1) ≤ 5 ^ n := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 4 by norm_num) n
      norm_num at this ⊢
      linarith
    have h25 : (1 : ℝ) ≤ 25 ^ n := one_le_pow₀ (by norm_num)
    have hR2 : ((4 * n + 1) * R) ^ 2 ≤ 25 ^ n * R ^ 2 := by
      rw [mul_pow, show (25 : ℝ) ^ n = (5 ^ n) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      gcongr
    have hbase : 1 + x ≤ 25 ^ n * (1 + R ^ 2) := by nlinarith [sq_nonneg R]
    calc (1 + x) ^ s ≤ (25 ^ n * (1 + R ^ 2)) ^ s := Real.rpow_le_rpow (by linarith) hbase hs
      _ = ((25 : ℝ) ^ s) ^ n * (1 + R ^ 2) ^ s := by
          have e : ((25 : ℝ) ^ n) ^ s = ((25 : ℝ) ^ s) ^ n := by
            rw [← Real.rpow_natCast (25 : ℝ) n, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast ((25 : ℝ) ^ s) n, ← Real.rpow_mul (by norm_num), mul_comm]
          rw [Real.mul_rpow (by positivity) (by positivity), e]
      _ ≤ weightConst s R ^ n * weightConst s R := by
          gcongr
          · exact (le_max_right _ _).trans (le_max_right _ _)
          · exact (le_max_right _ _).trans (le_max_left _ _)
      _ = weightConst s R ^ (n + 1) := (pow_succ _ _).symm
  · calc (1 + x) ^ s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hs.le
      _ ≤ weightConst s R ^ (n + 1) := one_le_pow₀ hW1

/-! ### Lattice restrictions -/

theorem latBound_effRestrict (L : ℝ) (u : EffSpace d) : LatBound (effRestrict L u) ‖u‖ :=
  ⟨fun η _ ↦ (BSpace.norm_apply_le _ _).trans (effAux_norm_fst_le u η),
    fun _ ↦ (BSpace.norm_apply_le _ _).trans (norm_snd_le u)⟩

theorem latSupported_effRestrict {L R : ℝ} {u : EffSpace d}
    (hu : ∀ ξ, R ^ 2 < sqNorm ξ → (∀ η, u.1 η ξ = 0) ∧ u.2 ξ = 0) :
    LatSupported L R (effRestrict L u) := fun k hk ↦ hu (freq L k) hk

/-- The quadrature error componentwise, through `latComp` and `effComp`. -/
theorem effTri_quadrature_comp (Q : Fin 2 → Multiplier d)
    (hQ : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p) {R : ℝ} (hR : 0 ≤ R) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ L : ℝ, 1 ≤ L → ∀ u v w : EffSpace d,
      (∀ ξ, R ^ 2 < sqNorm ξ → (∀ η, u.1 η ξ = 0) ∧ u.2 ξ = 0) →
      (∀ ξ, R ^ 2 < sqNorm ξ → (∀ η, v.1 η ξ = 0) ∧ v.2 ξ = 0) →
      ∀ o k, ‖latComp (latTri L Q (effRestrict L u) (effRestrict L v) (effRestrict L w)) o k -
          effComp (effTri Q hQ u v w) o (freq L k)‖ ≤ Λ / L * (‖u‖ * ‖v‖ * ‖w‖) := by
  obtain ⟨Λ, hΛ, h⟩ := effTri_quadrature_aux Q hQ hR
  refine ⟨Λ, hΛ, fun L hL u v w hu hv o k ↦ ?_⟩
  rcases o with _ | η
  · exact (h L hL u v w hu hv k).2
  · exact (h L hL u v w hu hv k).1 η

/-- Evaluation of a triple at a component is a continuous linear map. -/
def effCompCLM (o : Option (Fin 2)) (ξ : Fin d → ℝ) : EffSpace d →L[ℝ] ℂ :=
  match o with
  | none => (BSpace.evalCLM ξ).comp (ContinuousLinearMap.snd ℝ (Fin 2 → BSpace d) (BSpace d))
  | some η => (BSpace.evalCLM ξ).comp ((ContinuousLinearMap.proj η).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → BSpace d) (BSpace d)))

theorem effCompCLM_apply (o : Option (Fin 2)) (ξ : Fin d → ℝ) (u : EffSpace d) :
    effCompCLM o ξ u = effComp u o ξ := by
  rcases o with _ | η <;> rfl

/-! ### The first display (5.12) by induction -/

/-- **Eq. (5.12) of Proposition 5.5, by induction**: for every `L ≥ 1` at which `M` is Hermitian
on the lattice, every `ε`, `n ≥ 0` and
`t ≥ 0`, `sup_k |ρ_{L,n}(t,k) - ρ_n(t,k)| ≤ (A/L)(Gt)ⁿ c_n` (componentwise). The constants
`A, G ≥ 0` depend only on `Q`, `M`, `R`, `d`. -/
theorem order_by_order_resonant_aux (hd : 0 < d) (Q : Fin 2 → Multiplier d)
    (hQ : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p) (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ)
    (hMd : ∀ η, MemW1InfW11 (M η η)) (hMx : MemW1InfW11 (M 0 1)) {R BM : ℝ} (hR : 0 < R)
    (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) :
    ∃ A G : ℝ, 0 ≤ A ∧ 0 ≤ G ∧ ∀ L : ℝ, 1 ≤ L → ∀ ε : ℝ,
      (∀ (η η' : Fin 2) (k : Fin d → ℤ), M η' η (freq L k) = conj (M η η' (freq L k))) →
      ∀ (n : ℕ) (t : ℝ), 0 ≤ t →
        LatBound (resTriple d ε L Q M n t - effRestrict L (effCoeff Q hQ (effInit M hMd hMx) n t))
          (A / L * (G * t) ^ n * ternCatalan n) := by
  obtain ⟨ΛR, hΛR, HR⟩ := WaveTurbulence.resonant_discrete_cubic_recursion_core hd Q hR
  obtain ⟨K, hK1, hK⟩ := exists_norm_effTri_le Q hQ
  obtain ⟨Λq, hΛq, hquad⟩ := effTri_quadrature_comp Q hQ hR.le
  have hΛR0 : 0 ≤ ΛR := zero_le_one.trans hΛR
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  set M₀ := effInit M hMd hMx with hM₀
  set Ms := max 1 (max ‖M₀‖ BM) with hMs
  have hMs1 : 1 ≤ Ms := le_max_left _ _
  have hMs0 : 0 ≤ Ms := zero_le_one.trans hMs1
  have hM₀Ms : ‖M₀‖ ≤ Ms := (le_max_left _ _).trans (le_max_right _ _)
  have hBMs : BM ≤ Ms := (le_max_right _ _).trans (le_max_right _ _)
  have hMd' : ∀ η ξ, ‖M η η ξ‖ ≤ Ms := fun η ξ ↦ (hMb η η ξ).trans hBMs
  have hMx' : ∀ ξ, ‖M 0 1 ξ‖ ≤ Ms := fun ξ ↦ (hMb 0 1 ξ).trans hBMs
  set A := max 1 (Λq * Ms) with hA
  set G := (3 * ΛR + 1 + K) * Ms ^ 2 with hG
  have hA1 : 1 ≤ A := le_max_left _ _
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  have hAq : Λq * Ms ≤ A := le_max_right _ _
  have hG0 : 0 ≤ G := by positivity
  have hRG : ΛR * Ms ^ 2 ≤ G := by
    rw [hG]
    have : ΛR ≤ 3 * ΛR + 1 + K := by linarith
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  have hKG : K * Ms ^ 2 ≤ G := by
    rw [hG]
    have : K ≤ 3 * ΛR + 1 + K := by linarith
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  refine ⟨A, G, hA0, hG0, fun L hL ε hherm ↦ ?_⟩
  have hLpos : 0 < L := lt_of_lt_of_le one_pos hL
  obtain ⟨h0, hrec, hsupp, hbig⟩ := HR L hLpos ε M hherm hM
  obtain ⟨hcub, hcat⟩ := hbig hL
  -- `effCoeffAux_main` at every time scale
  have hmain := fun (j : ℕ) (s : ℝ) (hs : 0 ≤ s) ↦ effCoeffAux_main Q hQ M₀ (Ms := Ms)
    (Z := {ξ | R ^ 2 < sqNorm ξ}) hM₀Ms hK0 hK hs
    (fun ξ hξ ↦ ⟨fun η ↦ hM η η ξ hξ, hM 0 1 ξ hξ⟩) j
  have hcatG : ∀ (j : ℕ) (s : ℝ), 0 ≤ s → Ms * (ΛR * Ms ^ 2 * s) ^ j * ternCatalan j ≤
      Ms * (G * s) ^ j * ternCatalan j := by
    intro j s hs
    have h1 : ΛR * Ms ^ 2 * s ≤ G * s := mul_le_mul_of_nonneg_right hRG hs
    have h2 : 0 ≤ ΛR * Ms ^ 2 * s := by positivity
    gcongr
  have hKcat : ∀ (j : ℕ) (s : ℝ), 0 ≤ s → Ms * (K * Ms ^ 2 * s) ^ j * ternCatalan j ≤
      Ms * (G * s) ^ j * ternCatalan j := by
    intro j s hs
    have h1 : K * Ms ^ 2 * s ≤ G * s := mul_le_mul_of_nonneg_right hKG hs
    have h2 : 0 ≤ K * Ms ^ 2 * s := by positivity
    gcongr
  -- bounds, supports and continuity of the two families
  have hLb : ∀ (j : ℕ) (s : ℝ), 0 ≤ s →
      LatBound (resTriple d ε L Q M j s) (Ms * (G * s) ^ j * ternCatalan j) := fun j s hs ↦
    latBound_mono ((hcat Ms hMs1 hMd' hMx' s hs j s ⟨hs, le_rfl⟩).1) (hcatG j s hs)
  have hρb : ∀ (j : ℕ) (s : ℝ), 0 ≤ s → ‖effCoeff Q hQ M₀ j s‖ ≤ Ms * (G * s) ^ j * ternCatalan j :=
    fun j s hs ↦ (((hmain j s hs).2 s ⟨hs, le_rfl⟩).2).trans (hKcat j s hs)
  have hρs : ∀ (j : ℕ) (s : ℝ), 0 ≤ s → ∀ ξ, R ^ 2 < sqNorm ξ →
      (∀ η, (effCoeff Q hQ M₀ j s).1 η ξ = 0) ∧ (effCoeff Q hQ M₀ j s).2 ξ = 0 :=
    fun j s hs ξ hξ ↦ ((hmain j s hs).2 s ⟨hs, le_rfl⟩).1 ξ hξ
  have hrecL : LatCubicRec L Q (fun n t ↦ resTriple d ε L Q M n t) := by
    intro n t ht o k
    rcases o with _ | η
    · exact (hrec n t ht k).2
    · exact (hrec n t ht k).1 η
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro t ht
  rcases n with _ | n
  · -- `n = 0`: `ρ_{L,0} = M|_{ℤ_L^d} = ρ_0|_{ℤ_L^d}`
    rw [h0, effCoeffAux_zero]
    have hb : 0 ≤ A / L * (G * t) ^ 0 * (ternCatalan 0 : ℝ) := by positivity
    refine ⟨fun η k ↦ ?_, fun k ↦ ?_⟩
    · change ‖M η η (freq L k) - M η η (freq L k)‖ ≤ _
      rw [sub_self, norm_zero]
      exact hb
    · change ‖M 0 1 (freq L k) - M 0 1 (freq L k)‖ ≤ _
      rw [sub_self, norm_zero]
      exact hb
  · -- `n + 1`
    rw [dcAux_latBound_iff]
    intro o k
    rw [dcAux_latComp_sub, latComp_effRestrict]
    set ξ := freq L k with hξ
    set F : (Fin 3 → ℕ) → ℝ → ℂ := fun p s ↦ latComp (latTri L Q (resTriple d ε L Q M (p 0) s)
      (resTriple d ε L Q M (p 1) s) (resTriple d ε L Q M (p 2) s)) o k with hFdef
    set E : (Fin 3 → ℕ) → ℝ → EffSpace d := fun p s ↦ effTri Q hQ (effCoeff Q hQ M₀ (p 0) s)
      (effCoeff Q hQ M₀ (p 1) s) (effCoeff Q hQ M₀ (p 2) s) with hEdef
    have hLc := dcAux_continuousOn_family hLpos hR.le Q h0 hrecL hsupp ht
    have hFc : ∀ p, ContinuousOn (F p) (Icc 0 t) := fun p ↦
      dcAux_continuousOn_latTri hLpos hR.le Q (fun s ↦ hsupp _ s) (fun s ↦ hsupp _ s)
        (hLc _) (hLc _) (hLc _) o k
    have hEc : ∀ p, ContinuousOn (E p) (Icc 0 t) := fun p ↦
      effCoeffAux_continuousOn_effTri Q hQ (hmain _ t ht).1 (hmain _ t ht).1 (hmain _ t ht).1
    have hEi : ∀ p, IntervalIntegrable (E p) volume 0 t := fun p ↦
      (hEc p).intervalIntegrable_of_Icc ht
    have hFi : ∀ p, IntervalIntegrable (F p) volume 0 t := fun p ↦
      (hFc p).intervalIntegrable_of_Icc ht
    have hEci : ∀ p, IntervalIntegrable (fun s ↦ effComp (E p s) o ξ) volume 0 t := by
      intro p
      have hc : ContinuousOn (fun s ↦ effCompCLM o ξ (E p s)) (Icc 0 t) :=
        (effCompCLM o ξ).continuous.comp_continuousOn (hEc p)
      simp only [effCompCLM_apply] at hc
      exact hc.intervalIntegrable_of_Icc ht
    -- the two recursions
    have hL1 : latComp (resTriple d ε L Q M (n + 1) t) o k =
        ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n, ∫ s in (0 : ℝ)..t, F p s := hrecL n t ht o k
    have hE1 : effComp (effCoeff Q hQ M₀ (n + 1) t) o ξ =
        ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n, ∫ s in (0 : ℝ)..t, effComp (E p s) o ξ := by
      rw [effCoeffAux_succ]
      obtain ⟨h1, h2⟩ := effCoeffAux_eval_sum_integral _ E (fun p _ ↦ hEi p) ξ
      rcases o with _ | η
      · exact h2
      · exact h1 η
    rw [hL1, hE1, ← Finset.sum_sub_distrib]
    set Bc : ℝ := 3 * ΛR * A * Ms ^ 2 + Λq * Ms ^ 3 with hBc
    -- the pointwise bound of the integrands
    have hpt : ∀ p ∈ Finset.Nat.antidiagonalTuple 3 n, ∀ s ∈ Icc 0 t,
        ‖F p s - effComp (E p s) o ξ‖ ≤ Bc / L * (G * t) ^ n *
          (ternCatalan (p 0) * ternCatalan (p 1) * ternCatalan (p 2)) := by
      intro p hp s hs
      have hsum := effCoeffAux_sum_eq hp
      have hp0 : p 0 < n + 1 := by omega
      have hp1 : p 1 < n + 1 := by omega
      have hp2 : p 2 < n + 1 := by omega
      set r : Fin 3 → LatFun d := fun i ↦ effRestrict L (effCoeff Q hQ M₀ (p i) s) with hr
      set x : Fin 3 → LatFun d := fun i ↦ resTriple d ε L Q M (p i) s with hx
      have hrs : ∀ i, LatSupported L R (r i) := fun i ↦ latSupported_effRestrict (hρs _ s hs.1)
      have hxs : ∀ i, LatSupported L R (x i) := fun i ↦ hsupp _ s
      have hes : ∀ i, LatSupported L R (x i - r i) := fun i ↦
        dcAux_latSupported_sub (hxs i) (hrs i)
      -- the bounds `D_i`, `S_i`
      set S : Fin 3 → ℝ := fun i ↦ Ms * (G * s) ^ (p i) * ternCatalan (p i) with hS
      set D : Fin 3 → ℝ := fun i ↦ A / L * (G * s) ^ (p i) * ternCatalan (p i) with hD
      have hxb : ∀ i, LatBound (x i) (S i) := fun i ↦ hLb _ s hs.1
      have hrb : ∀ i, LatBound (r i) (S i) := fun i ↦
        latBound_mono (latBound_effRestrict L _) (hρb _ s hs.1)
      have heb : ∀ i, LatBound (x i - r i) (D i) := fun i ↦ by
        fin_cases i
        · exact ih (p 0) hp0 s hs.1
        · exact ih (p 1) hp1 s hs.1
        · exact ih (p 2) hp2 s hs.1
      -- the trilinear difference
      have hdiff : ‖F p s - latComp (latTri L Q (r 0) (r 1) (r 2)) o k‖ ≤
          ΛR * D 0 * S 1 * S 2 + ΛR * S 0 * D 1 * S 2 + ΛR * S 0 * S 1 * D 2 := by
        change ‖latComp (latTri L Q (x 0) (x 1) (x 2)) o k -
          latComp (latTri L Q (r 0) (r 1) (r 2)) o k‖ ≤ _
        rw [dcAux_latComp_latTri hLpos hR.le Q (hxs 0) (hxs 1),
          dcAux_latComp_latTri hLpos hR.le Q (hrs 0) (hrs 1), latTriFin_sub3,
          ← dcAux_latComp_latTri hLpos hR.le Q (hes 0) (hxs 1),
          ← dcAux_latComp_latTri hLpos hR.le Q (hrs 0) (hes 1),
          ← dcAux_latComp_latTri hLpos hR.le Q (hrs 0) (hrs 1)]
        have h1 := (dcAux_latBound_iff _ _).1
          (hcub _ _ _ _ _ _ (hes 0) (hxs 1) (heb 0) (hxb 1) (hxb 2)) o k
        have h2 := (dcAux_latBound_iff _ _).1
          (hcub _ _ _ _ _ _ (hrs 0) (hes 1) (hrb 0) (heb 1) (hxb 2)) o k
        have h3 := (dcAux_latBound_iff _ _).1
          (hcub _ _ _ _ _ _ (hrs 0) (hrs 1) (hrb 0) (hrb 1) (heb 2)) o k
        exact norm_add₃_le.trans (add_le_add (add_le_add h1 h2) h3)
      -- the quadrature error
      have hq : ‖latComp (latTri L Q (r 0) (r 1) (r 2)) o k - effComp (E p s) o ξ‖ ≤
          Λq / L * (S 0 * S 1 * S 2) := by
        refine (hquad L hL _ _ _ (hρs _ s hs.1) (hρs _ s hs.1) o k).trans ?_
        have hn1 := norm_nonneg (effCoeff Q hQ M₀ (p 1) s)
        have hn2 := norm_nonneg (effCoeff Q hQ M₀ (p 2) s)
        have hΛL : 0 ≤ Λq / L := div_nonneg hΛq hLpos.le
        have hS0 : ∀ i, 0 ≤ S i := fun i ↦
          mul_nonneg (mul_nonneg hMs0 (pow_nonneg (mul_nonneg hG0 hs.1) _)) (Nat.cast_nonneg _)
        have h01 : ‖effCoeff Q hQ M₀ (p 0) s‖ * ‖effCoeff Q hQ M₀ (p 1) s‖ ≤ S 0 * S 1 :=
          mul_le_mul (hρb _ s hs.1) (hρb _ s hs.1) hn1 (hS0 0)
        have h012 : ‖effCoeff Q hQ M₀ (p 0) s‖ * ‖effCoeff Q hQ M₀ (p 1) s‖ *
            ‖effCoeff Q hQ M₀ (p 2) s‖ ≤ S 0 * S 1 * S 2 :=
          mul_le_mul h01 (hρb _ s hs.1) hn2 (mul_nonneg (hS0 0) (hS0 1))
        exact mul_le_mul_of_nonneg_left h012 hΛL
      -- the algebra
      have hpow : (G * s) ^ (p 0) * (G * s) ^ (p 1) * (G * s) ^ (p 2) = (G * s) ^ n := by
        rw [← pow_add, ← pow_add, hsum]
      have hGs : (G * s) ^ n ≤ (G * t) ^ n :=
        pow_le_pow_left₀ (mul_nonneg hG0 hs.1) (mul_le_mul_of_nonneg_left hs.2 hG0) n
      have hc0 : 0 ≤ (ternCatalan (p 0) * ternCatalan (p 1) * ternCatalan (p 2) : ℝ) := by
        positivity
      have hBc0 : 0 ≤ Bc / L := div_nonneg (by positivity) hLpos.le
      have halg : ΛR * D 0 * S 1 * S 2 + ΛR * S 0 * D 1 * S 2 + ΛR * S 0 * S 1 * D 2 +
          Λq / L * (S 0 * S 1 * S 2) = Bc / L * (G * s) ^ n *
            (ternCatalan (p 0) * ternCatalan (p 1) * ternCatalan (p 2)) := by
        rw [← hpow, hBc]
        simp only [hS, hD]
        ring
      calc ‖F p s - effComp (E p s) o ξ‖
          ≤ ‖F p s - latComp (latTri L Q (r 0) (r 1) (r 2)) o k‖ +
            ‖latComp (latTri L Q (r 0) (r 1) (r 2)) o k - effComp (E p s) o ξ‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ ΛR * D 0 * S 1 * S 2 + ΛR * S 0 * D 1 * S 2 + ΛR * S 0 * S 1 * D 2 +
            Λq / L * (S 0 * S 1 * S 2) := add_le_add hdiff hq
        _ = Bc / L * (G * s) ^ n *
            (ternCatalan (p 0) * ternCatalan (p 1) * ternCatalan (p 2)) := halg
        _ ≤ Bc / L * (G * t) ^ n *
            (ternCatalan (p 0) * ternCatalan (p 1) * ternCatalan (p 2)) := by gcongr
    -- integrate and sum
    have hterm : ∀ p ∈ Finset.Nat.antidiagonalTuple 3 n,
        ‖(∫ s in (0 : ℝ)..t, F p s) - ∫ s in (0 : ℝ)..t, effComp (E p s) o ξ‖ ≤
          Bc / L * (G * t) ^ n *
            (ternCatalan (p 0) * ternCatalan (p 1) * ternCatalan (p 2)) * t := by
      intro p hp
      rw [← intervalIntegral.integral_sub (hFi p) (hEci p)]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
        (C := Bc / L * (G * t) ^ n *
          (ternCatalan (p 0) * ternCatalan (p 1) * ternCatalan (p 2)))
        (f := fun s ↦ F p s - effComp (E p s) o ξ) fun s hs ↦ by
          rw [Set.uIoc_of_le ht] at hs
          exact hpt p hp s ⟨hs.1.le, hs.2⟩
      rw [sub_zero, abs_of_nonneg ht] at hb
      exact hb
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    have hcat_succ : (ternCatalan (n + 1) : ℝ) = ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n,
        (ternCatalan (p 0) * ternCatalan (p 1) * ternCatalan (p 2) : ℝ) := by
      rw [ternCatalan_succ]
      push_cast
      rfl
    have e : ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n, Bc / L * (G * t) ^ n *
        (ternCatalan (p 0) * ternCatalan (p 1) * ternCatalan (p 2) : ℝ) * t =
        Bc / L * (G * t) ^ n * t * ternCatalan (n + 1) := by
      rw [hcat_succ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      ring
    rw [e]
    have hBcA : Bc ≤ A * G := by
      rw [hBc, hG]
      have h1 : Λq * Ms ^ 3 ≤ A * Ms ^ 2 := by
        have : Λq * Ms ^ 3 = (Λq * Ms) * Ms ^ 2 := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right hAq (sq_nonneg _)
      have h2 : 0 ≤ A * K * Ms ^ 2 := by positivity
      nlinarith
    have hc0 : (0 : ℝ) ≤ ternCatalan (n + 1) := Nat.cast_nonneg _
    have hGt : 0 ≤ (G * t) ^ n := pow_nonneg (mul_nonneg hG0 ht) n
    calc Bc / L * (G * t) ^ n * t * ternCatalan (n + 1)
        ≤ A * G / L * (G * t) ^ n * t * ternCatalan (n + 1) := by gcongr
      _ = A / L * (G * t) ^ (n + 1) * ternCatalan (n + 1) := by
          rw [pow_succ]
          ring

/-! ### The second display (5.13) -/

section Covariance

variable {L : ℝ} [hL : Fact (0 < L)] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Per order, the correlations of the Dyson iterates are the fully resonant part plus the
non-resonant couples** (Proposition 2.12 for each pair of orders `n₁ + n₂ = n`, and the split of
`⊔_{n₁+n₂=n} 𝒞_{n₁,n₂}^{η,η',+,-}` into `ℛ_n(+,η,η')` and the rest). -/
theorem sum_integral_dyson_eq {ε : ℝ} (hε : 0 < ε) (Q : Fin 2 → Multiplier d)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {R : ℝ} (hR : 0 < R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M) (n : ℕ)
    (η η' : Fin 2) {t : ℝ} (ht : 0 ≤ t) (k : Fin d → ℤ) :
    ∑ n₁ ∈ Finset.range (n + 1), ∫ ω, fourierHat (dysonCoeff ε Q (fIni ω) n₁ η (ε⁻¹ * t)) k *
        conj (fourierHat (dysonCoeff ε Q (fIni ω) (n - n₁) η' (ε⁻¹ * t)) k) ∂P =
      resonantCoeff d ε L Q M n 1 η η' t k +
        ∑ n₁ ∈ Finset.range (n + 1), ∑ C ∈ (coupleFinset n₁ (n - n₁) η η' 1 (-1)).filter
          (fun C ↦ C.resCount d ≠ n), C.coupleTerm ε L Q M t k := by
  have hpair : ∀ a b, ∫ ω, fourierHat (dysonCoeff ε Q (fIni ω) a η (ε⁻¹ * t)) k *
      conj (fourierHat (dysonCoeff ε Q (fIni ω) b η' (ε⁻¹ * t)) k) ∂P =
      ∑ C ∈ coupleFinset a b η η' 1 (-1), C.coupleTerm ε L Q M t k := by
    intro a b
    rw [← couple_expectation_identity hε Q M hR hM fIni hdata η η' 1 (-1) a b ht k]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp [signedDysonCoeff, WienerAlgebra.signConjugate, WienerAlgebra.fourierHat_conj]
  simp_rw [hpair]
  exact sum_coupleFinset_split d n η η' 1 _

/-- **Far from the origin the correlations vanish**: for `|k| > (4n+1)R`, almost surely
`\widehat{F_{n₁}^η}(t,k) = 0` for every `n₁ ≤ n` (Remark 2.8), so
`∑_{n₁+n₂=n} E[\widehat{F_{n₁}^η} \overline{\widehat{F_{n₂}^{η'}}}](t,k) = 0`. -/
theorem sum_integral_dyson_eq_zero_of_lt (ε : ℝ) (Q : Fin 2 → Multiplier d)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {R : ℝ} (hR : 0 < R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) (fIni : Ω → Fin 2 → WienerAlgebra d L)
    (hdata : IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M) (n : ℕ)
    (η η' : Fin 2) {s : ℝ} (hs : 0 ≤ s) {k : Fin d → ℤ}
    (hk : ((4 * n + 1) * R) ^ 2 < sqNorm (freq L k)) :
    ∑ n₁ ∈ Finset.range (n + 1), ∫ ω, fourierHat (dysonCoeff ε Q (fIni ω) n₁ η s) k *
      conj (fourierHat (dysonCoeff ε Q (fIni ω) (n - n₁) η' s) k) ∂P = 0 := by
  have hae := (elementary_properties_of_dyson_iterates ε Q M hR hM fIni hdata).1
  refine Finset.sum_eq_zero fun n₁ hn₁ ↦ ?_
  have hle : n₁ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn₁)
  have hk₁ : ((4 * n₁ + 1) * R) ^ 2 < sqNorm (freq L k) := by
    refine lt_of_le_of_lt ?_ hk
    have h1 : (4 * (n₁ : ℝ) + 1) * R ≤ (4 * n + 1) * R := by
      have : (n₁ : ℝ) ≤ n := by exact_mod_cast hle
      exact mul_le_mul_of_nonneg_right (by linarith) hR.le
    exact pow_le_pow_left₀ (by positivity) h1 2
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hae] with ω hω
  have h0 := hω.2 n₁ η 1 s hs k hk₁
  rw [signedDysonCoeff, signConjugate_one] at h0
  simp [h0]

end Covariance

/-- The arithmetic of the last step of the proof: with `ε = L^{-1/β} ∈ (0,1]`, `L^{-1} = ε^β`,
`c_n ≤ 8ⁿ`, `t ≤ δ` and `ν = min(β, ν₁)`,
`W^{n+1}(Λ_E(Λ_Eδ)ⁿε^{ν₁} + (A/L)(Gt)ⁿc_n) ≤ Λ(Λδ)ⁿε^ν` for `Λ = 2W(Λ_E + A + 8G)`. -/
theorem order_by_order_final_le {β ν₁ W ΛE A G δ t L c : ℝ} (n : ℕ) (hβ : 0 < β)
    (hW : 1 ≤ W) (hΛE : 0 ≤ ΛE) (hA : 0 ≤ A) (hG : 0 ≤ G) (ht : 0 ≤ t) (htδ : t ≤ δ)
    (hL : 1 ≤ L) (hc0 : 0 ≤ c) (hc : c ≤ 8 ^ n) :
    W ^ (n + 1) * (ΛE * (ΛE * δ) ^ n * (L ^ (-1 / β)) ^ ν₁ + A / L * (G * t) ^ n * c) ≤
      2 * W * (ΛE + A + 8 * G) * (2 * W * (ΛE + A + 8 * G) * δ) ^ n *
        (L ^ (-1 / β)) ^ min β ν₁ := by
  have hLpos : 0 < L := lt_of_lt_of_le one_pos hL
  set ε := L ^ (-1 / β) with hε
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hLpos _
  have hε1 : ε ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hL (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  set ν := min β ν₁ with hν
  have hδ : 0 ≤ δ := ht.trans htδ
  have hεν₁ : ε ^ ν₁ ≤ ε ^ ν := Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (min_le_right _ _)
  have hL1 : 1 / L = ε ^ β := by
    rw [hε, ← Real.rpow_mul hLpos.le, show -1 / β * β = -1 by field_simp, Real.rpow_neg_one,
      one_div]
  have hLν : 1 / L ≤ ε ^ ν := by
    rw [hL1]; exact Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (min_le_left _ _)
  have hεν0 : 0 ≤ ε ^ ν := (Real.rpow_pos_of_pos hε0 _).le
  set Λ := 2 * W * (ΛE + A + 8 * G) with hΛ
  have hW0 : 0 ≤ W := zero_le_one.trans hW
  have h1 : W * ΛE ≤ Λ / 2 := by rw [hΛ]; nlinarith
  have h2 : W * A ≤ Λ / 2 := by rw [hΛ]; nlinarith
  have h3 : W * ΛE * δ ≤ Λ * δ := mul_le_mul_of_nonneg_right (by rw [hΛ]; nlinarith) hδ
  have h4 : W * (8 * G * δ) ≤ Λ * δ := by
    have : W * (8 * G) ≤ Λ := by rw [hΛ]; nlinarith
    nlinarith
  -- the two terms
  have hT1 : W ^ (n + 1) * (ΛE * (ΛE * δ) ^ n * ε ^ ν₁) ≤ Λ / 2 * (Λ * δ) ^ n * ε ^ ν := by
    calc W ^ (n + 1) * (ΛE * (ΛE * δ) ^ n * ε ^ ν₁)
        = (W * ΛE) * (W * ΛE * δ) ^ n * ε ^ ν₁ := by rw [pow_succ, mul_pow, mul_pow]; ring
      _ ≤ Λ / 2 * (Λ * δ) ^ n * ε ^ ν := by gcongr
  have hT2 : W ^ (n + 1) * (A / L * (G * t) ^ n * c) ≤ Λ / 2 * (Λ * δ) ^ n * ε ^ ν := by
    have hGt : (G * t) ^ n * c ≤ (8 * G * δ) ^ n := by
      calc (G * t) ^ n * c ≤ (G * δ) ^ n * 8 ^ n := by
            gcongr
          _ = (8 * G * δ) ^ n := by rw [← mul_pow]; ring
    calc W ^ (n + 1) * (A / L * (G * t) ^ n * c)
        = (W * A) * (1 / L) * (W ^ n * ((G * t) ^ n * c)) := by rw [pow_succ]; ring
      _ ≤ (W * A) * ε ^ ν * (W ^ n * (8 * G * δ) ^ n) := by
          gcongr
      _ = (W * A) * (W * (8 * G * δ)) ^ n * ε ^ ν := by rw [mul_pow]; ring
      _ ≤ Λ / 2 * (Λ * δ) ^ n * ε ^ ν := by gcongr
  calc W ^ (n + 1) * (ΛE * (ΛE * δ) ^ n * ε ^ ν₁ + A / L * (G * t) ^ n * c)
      = W ^ (n + 1) * (ΛE * (ΛE * δ) ^ n * ε ^ ν₁) + W ^ (n + 1) * (A / L * (G * t) ^ n * c) := by
        ring
    _ ≤ Λ / 2 * (Λ * δ) ^ n * ε ^ ν + Λ / 2 * (Λ * δ) ^ n * ε ^ ν := add_le_add hT1 hT2
    _ = Λ * (Λ * δ) ^ n * ε ^ ν := by ring

/-- **Proposition 5.5 (order-by-order convergence)**, in the library's convention. Let `d ≥ 1`
and `β > 0`. There is `ν = ν(d,β) > 0` (chosen before all the data; here
`ν = min(β, summedCoupleExponent d β)`) such that for every `s ∈ ℝ`, every `Q^η` integrable and
Lipschitz, and every `M^{η,η'}` bounded and supported in `B_R(0)` (read as `M = 0` outside the
closed ball), with `M^{0,0}, M^{1,1}, M^{0,1} ∈ W^{1,∞} ∩ W^{1,1}`, there is `Λ < ∞` such that for
sufficiently small fixed `δ > 0` (`0 < δ ≤ δ₀`) and sufficiently large `L` (`L ≥ L₀(δ)`), with
`ε = L^{-1/β}`:
* (eq. (5.12)) for every `n ≥ 0`, `t ∈ [0,δ]` and `k ∈ ℤ_L^d`,
  `|ρ_{L,n}(t,k) - ρ_n(t,k)| ≤ (Λ/L)(Λt)ⁿ c_n` for each of the three components; here `M` is
  Hermitian at the lattice points of `ℤ_L^d`, which the paper derives from eq. (1.6) (it is
  needed by the recursion of `ρ_{L,n}`, as in `resonant_discrete_cubic_recursion_core`);
* (eq. (5.13)) for random initial data satisfying eq. (1.6) (`IsGaussianInitialData`), uniformly
  for `1 ≤ n ≤ |ln ε|³`, `t ∈ [0,δ]`, `k ∈ ℤ_L^d` and `(η,η') ∈ {(0,0),(1,1),(0,1)}`:
  `⟨k⟩^{2s} |∑_{n₁+n₂=n} E[\widehat{F_{n₁}^η}(ε^{-1}t,k)
    \overline{\widehat{F_{n₂}^{η'}}(ε^{-1}t,k)}] - ρ_n^{(η,η')}(t,k)| ≤ Λ(Λδ)ⁿ ε^ν`,
  with `ρ_n^{(η,η)} = ρ_n^η` and `ρ_n^{(0,1)} = ρ_n^×` and `⟨k⟩^{2s} = (1 + |k|²)^s`.

`ρ_n` is the library's `effCoeff` with `M = (M^{0,0}, M^{1,1}, M^{0,1})`; it is the paper's `ρ_n`
when `M ∈ X_eff` (real `M^{η,η}`), which the proof does not need. The weight exponent `s` is
arbitrary (the paper's standing assumption `s > d/2` is not needed). -/
theorem order_by_order_convergence (hd : 0 < d) {β : ℝ} (hβ : 0 < β) :
    ∃ ν > (0 : ℝ), ∀ (s : ℝ) (Q : Fin 2 → Multiplier d)
      (hQint : ∀ η, Integrable fun p ↦ Q η p) (hQlip : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p)
      (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) (hMd : ∀ η, MemW1InfW11 (M η η))
      (hMx : MemW1InfW11 (M 0 1)) (R BM : ℝ), 0 < R → (∀ η η' ξ, ‖M η η' ξ‖ ≤ BM) →
      (∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) →
      ∃ Λ : ℝ, ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L →
        ((∀ (η η' : Fin 2) (k : Fin d → ℤ), M η' η (freq L k) = conj (M η η' (freq L k))) →
          ∀ (n : ℕ), ∀ t ∈ Icc 0 δ, ∀ k : Fin d → ℤ,
            (∀ η, ‖(resTriple d (L ^ (-1 / β)) L Q M n t).1 η k -
                (effCoeff Q hQlip (effInit M hMd hMx) n t).1 η (freq L k)‖ ≤
              Λ / L * (Λ * t) ^ n * ternCatalan n) ∧
            ‖(resTriple d (L ^ (-1 / β)) L Q M n t).2 k -
                (effCoeff Q hQlip (effInit M hMd hMx) n t).2 (freq L k)‖ ≤
              Λ / L * (Λ * t) ^ n * ternCatalan n) ∧
        ∀ [Fact (0 < L)] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
          (fIni : Ω → Fin 2 → WienerAlgebra d L),
          IsGaussianInitialData P L (fun k η ω ↦ fourierHat (fIni ω η) k) M →
          ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ |Real.log (L ^ (-1 / β))| ^ 3 →
          ∀ t ∈ Icc 0 δ, ∀ k : Fin d → ℤ,
            (∀ η : Fin 2, (1 + sqNorm (freq L k)) ^ s *
              ‖(∑ n₁ ∈ Finset.range (n + 1), ∫ ω,
                  fourierHat (dysonCoeff (L ^ (-1 / β)) Q (fIni ω) n₁ η
                    ((L ^ (-1 / β))⁻¹ * t)) k *
                  conj (fourierHat (dysonCoeff (L ^ (-1 / β)) Q (fIni ω) (n - n₁) η
                    ((L ^ (-1 / β))⁻¹ * t)) k) ∂P) -
                (effCoeff Q hQlip (effInit M hMd hMx) n t).1 η (freq L k)‖ ≤
              Λ * (Λ * δ) ^ n * (L ^ (-1 / β)) ^ ν) ∧
            (1 + sqNorm (freq L k)) ^ s *
              ‖(∑ n₁ ∈ Finset.range (n + 1), ∫ ω,
                  fourierHat (dysonCoeff (L ^ (-1 / β)) Q (fIni ω) n₁ 0
                    ((L ^ (-1 / β))⁻¹ * t)) k *
                  conj (fourierHat (dysonCoeff (L ^ (-1 / β)) Q (fIni ω) (n - n₁) 1
                    ((L ^ (-1 / β))⁻¹ * t)) k) ∂P) -
                (effCoeff Q hQlip (effInit M hMd hMx) n t).2 (freq L k)‖ ≤
              Λ * (Λ * δ) ^ n * (L ^ (-1 / β)) ^ ν := by
  refine ⟨min β (summedCoupleExponent d β), lt_min hβ (summedCoupleExponent_pos d hβ), ?_⟩
  intro s Q hQint hQlip M hMd hMx R BM hR hMb hM
  obtain ⟨A, G, hA0, hG0, hI⟩ := order_by_order_resonant_aux hd Q hQlip M hMd hMx hR hMb hM
  obtain ⟨ΛE, hΛE, δE, hδE, hE1⟩ :=
    summedOrdinaryCoupleEstimateExp.{0} hd hβ Q hQint hQlip M hR hMb hM
  obtain ⟨K, hK1, hK⟩ := exists_norm_effTri_le Q hQlip
  set M₀ := effInit M hMd hMx with hM₀
  set W := weightConst s R with hW
  have hW1 : 1 ≤ W := one_le_weightConst s R
  set Λ := 2 * W * (ΛE + A + 8 * G) with hΛ
  have hΛA : A ≤ Λ := by rw [hΛ]; nlinarith
  have hΛG : G ≤ Λ := by rw [hΛ]; nlinarith
  refine ⟨Λ, δE, hδE, fun δ hδ ↦ ?_⟩
  obtain ⟨LE, -, hE1L⟩ := hE1 δ hδ.1 hδ.2
  refine ⟨max 1 LE, fun L hL ↦ ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hLE : LE ≤ L := (le_max_right _ _).trans hL
  have hLpos : 0 < L := lt_of_lt_of_le one_pos hL1
  -- the support of `ρ_n`
  have hρs : ∀ (n : ℕ) (t : ℝ), 0 ≤ t → ∀ ξ, R ^ 2 < sqNorm ξ →
      (∀ η, (effCoeff Q hQlip M₀ n t).1 η ξ = 0) ∧ (effCoeff Q hQlip M₀ n t).2 ξ = 0 := by
    intro n t ht ξ hξ
    exact ((effCoeffAux_main Q hQlip M₀ (Ms := max 1 ‖M₀‖) (Z := {ξ | R ^ 2 < sqNorm ξ})
      (le_max_right _ _) (zero_le_one.trans hK1) hK ht
      (fun ξ hξ ↦ ⟨fun η ↦ hM η η ξ hξ, hM 0 1 ξ hξ⟩) n).2 t ⟨ht, le_rfl⟩).1 ξ hξ
  refine ⟨fun hherm n t ht k ↦ ?_, ?_⟩
  · -- the first display
    have hb := hI L hL1 (L ^ (-1 / β)) hherm n t ht.1
    have hmono : A / L * (G * t) ^ n * ternCatalan n ≤ Λ / L * (Λ * t) ^ n * ternCatalan n := by
      have hGt : 0 ≤ G * t := mul_nonneg hG0 ht.1
      have ht0 : 0 ≤ t := ht.1
      gcongr
    exact ⟨fun η ↦ (hb.1 η k).trans hmono, (hb.2 k).trans hmono⟩
  · -- the second display
    intro _ Ω _ P fIni hdata n hn1 hnlog t ht k
    set ε := L ^ (-1 / β) with hε
    have hε0 : 0 < ε := Real.rpow_pos_of_pos hLpos _
    have hherm := hermitian_of_isGaussianInitialData hdata
    have hs0 : 0 ≤ ε⁻¹ * t := mul_nonneg (inv_nonneg.2 hε0.le) ht.1
    have hb := hI L hL1 ε hherm n t ht.1
    have hc := ternCatalan_le n
    have hc0 : (0 : ℝ) ≤ ternCatalan n := Nat.cast_nonneg _
    -- the non-resonant couples, by Proposition 3.16
    have hJle : ∀ {n₁ : ℕ} {η₁ η₂ : Fin 2} {ι₁ ι₂ : ℤˣ} (C : Couple), n₁ ≤ n →
        C ∈ coupleFinset n₁ (n - n₁) η₁ η₂ ι₁ ι₂ →
        ‖C.coupleTerm ε L Q M t k‖ ≤ ∑ e ∈ C.compatibleOrders,
          ‖C.orderedCoupleTerm ε L δ Q M t k e‖ := by
      intro n₁ η₁ η₂ ι₁ ι₂ C hn₁ hC
      have hcard : 1 ≤ Fintype.card C.Node := by
        rw [Couple.card_node_of_mem_coupleFinset hC]
        omega
      rw [Couple.coupleTerm_eq_sum_orderedCoupleTerm C hcard hδ.1 hLpos hR.le _ Q hM ht.1 k]
      exact norm_sum_le _ _
    have hNR : ∀ η η' : Fin 2,
        ‖∑ n₁ ∈ Finset.range (n + 1), ∑ C ∈ (coupleFinset n₁ (n - n₁) η η' 1 (-1)).filter
          (fun C ↦ C.resCount d ≠ n), C.coupleTerm ε L Q M t k‖ ≤
          ΛE * (ΛE * δ) ^ n * ε ^ summedCoupleExponent d β := by
      intro η η'
      have hE := ((hE1L L hLE).1 n hn1 hnlog (fun _ _ ↦ t) (fun _ _ ↦ k) fun _ _ ↦ ht).1
      refine le_trans ?_ hE
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₁ hn₁ ↦ ?_)
      have hn₁' : n₁ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn₁)
      refine (norm_sum_le _ _).trans ?_
      refine le_trans (Finset.sum_le_sum fun C hC ↦
        hJle C hn₁' (Finset.mem_filter.mp hC).1) ?_
      exact lbAux_le_sum4 (fun a b c e ↦ ∑ C ∈ (coupleFinset n₁ (n - n₁) a b c e).filter
          (fun C ↦ C.resCount d ≠ n), ∑ e ∈ C.compatibleOrders,
            ‖C.orderedCoupleTerm ε L δ Q M t k e‖)
        (fun _ _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        η η' 1 (-1)
    -- the weighted bound for a pair `(η, η')`
    have key : ∀ (η η' : Fin 2) (ρn : ℂ),
        ‖resonantCoeff d ε L Q M n 1 η η' t k - ρn‖ ≤ A / L * (G * t) ^ n * ternCatalan n →
        (((4 * n + 1) * R) ^ 2 < sqNorm (freq L k) → ρn = 0) →
        (1 + sqNorm (freq L k)) ^ s *
          ‖(∑ n₁ ∈ Finset.range (n + 1), ∫ ω,
              fourierHat (dysonCoeff ε Q (fIni ω) n₁ η (ε⁻¹ * t)) k *
              conj (fourierHat (dysonCoeff ε Q (fIni ω) (n - n₁) η' (ε⁻¹ * t)) k) ∂P) - ρn‖ ≤
          Λ * (Λ * δ) ^ n * ε ^ min β (summedCoupleExponent d β) := by
      intro η η' ρn hres hfar0
      have hRHS : 0 ≤ Λ * (Λ * δ) ^ n * ε ^ min β (summedCoupleExponent d β) := by
        have hΛ0 : 0 ≤ Λ := hA0.trans hΛA
        have : 0 ≤ Λ * δ := mul_nonneg hΛ0 hδ.1.le
        have : 0 ≤ ε ^ min β (summedCoupleExponent d β) := (Real.rpow_pos_of_pos hε0 _).le
        positivity
      by_cases hfar : ((4 * n + 1) * R) ^ 2 < sqNorm (freq L k)
      · rw [sum_integral_dyson_eq_zero_of_lt ε Q M hR hM fIni hdata n η η' hs0 hfar,
          hfar0 hfar, sub_zero, norm_zero, mul_zero]
        exact hRHS
      · push Not at hfar
        have hsq0 : 0 ≤ sqNorm (freq L k) := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hw := rpow_le_weightConst (s := s) n hsq0 hfar
        rw [sum_integral_dyson_eq hε0 Q M hR hM fIni hdata n η η' ht.1 k]
        set NR := ∑ n₁ ∈ Finset.range (n + 1), ∑ C ∈ (coupleFinset n₁ (n - n₁) η η' 1 (-1)).filter
          (fun C ↦ C.resCount d ≠ n), C.coupleTerm ε L Q M t k with hNRdef
        have hsplit : ‖resonantCoeff d ε L Q M n 1 η η' t k + NR - ρn‖ ≤
            ΛE * (ΛE * δ) ^ n * ε ^ summedCoupleExponent d β + A / L * (G * t) ^ n *
              ternCatalan n := by
          have e : resonantCoeff d ε L Q M n 1 η η' t k + NR - ρn =
              NR + (resonantCoeff d ε L Q M n 1 η η' t k - ρn) := by ring
          rw [e]
          exact (norm_add_le _ _).trans (add_le_add (hNR η η') hres)
        have hw0 : 0 ≤ (1 + sqNorm (freq L k)) ^ s := Real.rpow_nonneg (by linarith) _
        calc (1 + sqNorm (freq L k)) ^ s * ‖resonantCoeff d ε L Q M n 1 η η' t k + NR - ρn‖
            ≤ W ^ (n + 1) * (ΛE * (ΛE * δ) ^ n * ε ^ summedCoupleExponent d β +
                A / L * (G * t) ^ n * ternCatalan n) :=
              mul_le_mul hw hsplit (norm_nonneg _) (pow_nonneg (zero_le_one.trans hW1) _)
          _ ≤ Λ * (Λ * δ) ^ n * ε ^ min β (summedCoupleExponent d β) :=
              order_by_order_final_le n hβ hW1 hΛE.le hA0 hG0 ht.1 ht.2 hL1 hc0 hc
    have hR2 : ((4 * n + 1) * R) ^ 2 < sqNorm (freq L k) → R ^ 2 < sqNorm (freq L k) := by
      intro h
      refine lt_of_le_of_lt ?_ h
      have : R ≤ (4 * (n : ℝ) + 1) * R := by nlinarith [hR.le]
      exact pow_le_pow_left₀ hR.le this 2
    refine ⟨fun η ↦ key η η _ (hb.1 η k) fun h ↦ (hρs n t ht.1 _ (hR2 h)).1 η,
      key 0 1 _ (hb.2 k) fun h ↦ (hρs n t ht.1 _ (hR2 h)).2⟩

end WaveTurbulence
