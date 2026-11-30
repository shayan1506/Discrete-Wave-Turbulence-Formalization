/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.ResonantDiscreteC

/-!
# Proposition 5.4: the root algebra of the discrete resonant recursion

The recursion eq. (5.9) of Proposition 5.4. The signed recursion `signed_resonant_recursion` at
`ι = +` has `2 × 6` root types `(τ, j)`. Using the reflection identities eq. (5.8)
(`resonantCoeff_neg_sign`, `resonantCoeff_swap`, reality of the diagonal coefficients), the
`τ = r` term is the conjugate of a `τ = l` term (`srTerm_true`), as in the decomposition
`ρ_{L,n}^{(η,η'),+} = S^{η,η'} + \overline{S^{η',η}}` of the proof of Proposition 5.4. Each pair
combines into the `2 Im` (diagonal) or the `Q⁰ - \overline{Q¹}` (cross) terms of `ℬ_L`; the
pattern `j = 2` (Lean `1`) matches after exchanging the two pair subcouples, i.e. after reindexing
`p ↦ (p₁, p₀, p₂)`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal ComplexConjugate
open MeasureTheory Filter Topology Set

set_option autoImplicit false

namespace WaveTurbulence

open LabelledTree Torus ResGlue

section RootAlgebra

variable {d : ℕ} (ε L : ℝ) (Q : Fin 2 → Multiplier d) (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ)

/-- The `(τ, j, p)` integrand of the signed recursion at `ι = +`. -/
def srTerm (τ : Bool) (η η' : Fin 2) (j : Fin 6) (p : Fin 3 → ℕ) (k : Fin d → ℤ) (s : ℝ) : ℂ :=
  ∑' q : (Fin d → ℤ) × (Fin d → ℤ),
    signedMultiplier (Q (rootColour τ η η')) (rootSign τ 1)
        (fun i ↦ freq L (resSlots j q.1 q.2 (kStar τ k) i)) *
      resonantCoeff d ε L Q M (p 0) (rootSign τ 1)
        (subColours j (rootColour τ η η') (otherColour τ η η') 0).1
        (subColours j (rootColour τ η η') (otherColour τ η η') 0).2 s (-q.1) *
      resonantCoeff d ε L Q M (p 1) (rootSign τ 1)
        (subColours j (rootColour τ η η') (otherColour τ η η') 1).1
        (subColours j (rootColour τ η η') (otherColour τ η η') 1).2 s (-q.2) *
      resonantCoeff d ε L Q M (p 2) (rootSign τ 1)
        (subColours j (rootColour τ η η') (otherColour τ η η') 2).1
        (subColours j (rootColour τ η η') (otherColour τ η η') 2).2 s (kStar τ k)

theorem slotMomentum_neg (a b c : Fin d → ℤ) (x : Fin 3 × Bool) :
    slotMomentum (-a) (-b) (-c) x = -slotMomentum a b c x := by
  rcases x with ⟨m, β⟩
  fin_cases m <;> cases β <;> simp [slotMomentum]

/-- The `τ = r` integrand is the conjugate of a `τ = l` one (eq. (5.8)). -/
theorem srTerm_true
    (hMherm : ∀ (η η' : Fin 2) (k : Fin d → ℤ), M η' η (freq L k) = conj (M η η' (freq L k)))
    (η η' : Fin 2) (j : Fin 6) (p : Fin 3 → ℕ) (k : Fin d → ℤ) (s : ℝ) :
    srTerm ε L Q M true η η' j p k s = conj (srTerm ε L Q M false η' η j p k s) := by
  unfold srTerm
  rw [Complex.conj_tsum, ← (Equiv.neg ((Fin d → ℤ) × (Fin d → ℤ))).tsum_eq]
  refine tsum_congr fun q ↦ ?_
  have hsm : signedMultiplier (Q η') (-1)
      (fun i ↦ freq L (resSlots j (-q).1 (-q).2 (-k) i)) =
      conj (signedMultiplier (Q η') 1 (fun i ↦ freq L (resSlots j q.1 q.2 k i))) := by
    have hne : (-1 : ℤˣ) ≠ 1 := by decide
    simp only [signedMultiplier, hne, ↓reduceIte]
    congr 2
    funext i
    simp only [resSlots, Pi.neg_apply, Prod.fst_neg, Prod.snd_neg]
    rw [slotMomentum_neg, freq_neg, neg_neg]
  change signedMultiplier (Q η') (-1) (fun i ↦ freq L (resSlots j (-q).1 (-q).2 (-k) i)) *
      resonantCoeff d ε L Q M (p 0) (-1) (subColours j η' η 0).1 (subColours j η' η 0).2 s
        (-(-q).1) *
      resonantCoeff d ε L Q M (p 1) (-1) (subColours j η' η 1).1 (subColours j η' η 1).2 s
        (-(-q).2) *
      resonantCoeff d ε L Q M (p 2) (-1) (subColours j η' η 2).1 (subColours j η' η 2).2 s
        (-k) =
    conj (signedMultiplier (Q η') 1 (fun i ↦ freq L (resSlots j q.1 q.2 k i)) *
      resonantCoeff d ε L Q M (p 0) 1 (subColours j η' η 0).1 (subColours j η' η 0).2 s
        (-q.1) *
      resonantCoeff d ε L Q M (p 1) 1 (subColours j η' η 1).1 (subColours j η' η 1).2 s
        (-q.2) *
      resonantCoeff d ε L Q M (p 2) 1 (subColours j η' η 2).1 (subColours j η' η 2).2 s k)
  rw [hsm, resonantCoeff_neg_sign ε Q M hMherm, resonantCoeff_neg_sign ε Q M hMherm,
    resonantCoeff_neg_sign ε Q M hMherm]
  simp only [Prod.fst_neg, Prod.snd_neg, neg_neg, map_mul]

variable {L}

include M in
theorem continuous_srTerm_expand (τ : Bool) (η η' : Fin 2) (j : Fin 6) (p : Fin 3 → ℕ)
    (k : Fin d → ℤ) :
    Continuous fun s ↦
      ∑ x ∈ subRes d τ 1 η η' j p 0 ×ˢ (subRes d τ 1 η η' j p 1 ×ˢ subRes d τ 1 η η' j p 2),
        ((x.1.volPoly s * x.2.1.volPoly s * x.2.2.volPoly s : ℝ) : ℂ) *
          ∑' q : (Fin d → ℤ) × (Fin d → ℤ),
            signedMultiplier (Q (rootColour τ η η')) (rootSign τ 1)
                (fun i ↦ freq L (resSlots j q.1 q.2 (kStar τ k) i)) *
              x.1.resCoeff L Q M (-q.1) * x.2.1.resCoeff L Q M (-q.2) *
              x.2.2.resCoeff L Q M (kStar τ k) :=
  continuous_finsetSum _ fun x _ ↦ (Complex.continuous_ofReal.comp
    ((x.1.continuous_volPoly.mul x.2.1.continuous_volPoly).mul
      x.2.2.continuous_volPoly)).mul continuous_const

theorem intervalIntegrable_srTerm (hL : 0 < L) {R : ℝ}
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) (τ : Bool) (η η' : Fin 2) (j : Fin 6)
    (p : Fin 3 → ℕ) (k : Fin d → ℤ) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (srTerm ε L Q M τ η η' j p k) volume 0 t := by
  refine ContinuousOn.intervalIntegrable ?_
  refine (continuous_srTerm_expand (L := L) Q M τ η η' j p k).continuousOn.congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le ht] at hs
  exact tsum_triple_expand hL ε Q M hM τ 1 η η' j p k (s := s) hs.1

/-- The signed recursion at `ι = +`, with the two root sides combined under one integral. -/
theorem resonantCoeff_succ_eq (hd : 0 < d) (hL : 0 < L) {R : ℝ}
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) (n : ℕ) (η η' : Fin 2) {t : ℝ}
    (ht : 0 ≤ t) (k : Fin d → ℤ) :
    resonantCoeff d ε L Q M (n + 1) 1 η η' t k =
      ∑ j : Fin 6, ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n, ∫ s in (0 : ℝ)..t,
        (Complex.I * ((L : ℂ) ^ (2 * d))⁻¹ * srTerm ε L Q M true η η' j p k s +
          -Complex.I * ((L : ℂ) ^ (2 * d))⁻¹ * srTerm ε L Q M false η η' j p k s) := by
  rw [signed_resonant_recursion hd hL ε Q M hM n 1 η η' ht k, Fintype.sum_bool,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [intervalIntegral.integral_add
    ((intervalIntegrable_srTerm ε Q M hL hM true η η' j p k ht).const_mul _)
    ((intervalIntegrable_srTerm ε Q M hL hM false η η' j p k ht).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have h1 : -Complex.I * ((rootSign true 1 : ℤ) : ℂ) * ((L : ℂ) ^ (2 * d))⁻¹ =
      Complex.I * ((L : ℂ) ^ (2 * d))⁻¹ := by
    simp [rootSign]
  have h2 : -Complex.I * ((rootSign false 1 : ℤ) : ℂ) * ((L : ℂ) ^ (2 * d))⁻¹ =
      -Complex.I * ((L : ℂ) ^ (2 * d))⁻¹ := by
    simp [rootSign]
  rw [h1, h2]
  rfl

/-! ### Normal forms of the `τ = l` integrands -/

theorem srTerm_false_eq (η η' : Fin 2) (j : Fin 6) (p : Fin 3 → ℕ) (k : Fin d → ℤ) (s : ℝ) :
    srTerm ε L Q M false η η' j p k s = ∑' q : (Fin d → ℤ) × (Fin d → ℤ),
      resLookup L Q η 1 j q.1 q.2 k *
        resonantCoeff d ε L Q M (p 0) 1 (subColours j η η' 0).1 (subColours j η η' 0).2 s
          (-q.1) *
        resonantCoeff d ε L Q M (p 1) 1 (subColours j η η' 1).1 (subColours j η η' 1).2 s
          (-q.2) *
        resonantCoeff d ε L Q M (p 2) 1 (subColours j η η' 2).1 (subColours j η η' 2).2 s k := by
  unfold srTerm
  refine tsum_congr fun q ↦ ?_
  rw [resSlots_lookup]
  rfl

theorem resLookup_zero (η : Fin 2) (a b c : Fin d → ℤ) :
    resLookup L Q η 1 0 a b c = Q η (msSlice 0 (freq L a) (freq L b) (freq L c)) := by
  simp [resLookup, zetaSlice, signedMultiplier]

theorem resLookup_one (η : Fin 2) (a b c : Fin d → ℤ) :
    resLookup L Q η 1 1 a b c = Q η (msSlice 1 (freq L b) (freq L a) (freq L c)) := by
  simp [resLookup, zetaSlice, signedMultiplier]

theorem resLookup_ge_two (η : Fin 2) {j : Fin 6} (hj : 2 ≤ (j : ℕ)) (a b c : Fin d → ℤ) :
    resLookup L Q η 1 j a b c = Q η (msSlice j (freq L (-a)) (freq L b) (freq L c)) := by
  have h0 : j ≠ 0 := fun h ↦ by rw [h] at hj; exact absurd hj (by decide)
  have h1 : j ≠ 1 := fun h ↦ by rw [h] at hj; exact absurd hj (by decide)
  simp [resLookup, zetaSlice, signedMultiplier, h0, h1]

variable {Q M}

theorem rc_cross_conj
    (hMherm : ∀ (η η' : Fin 2) (k : Fin d → ℤ), M η' η (freq L k) = conj (M η η' (freq L k)))
    (η : Fin 2) (m : ℕ) (s : ℝ) (k' : Fin d → ℤ) :
    resonantCoeff d ε L Q M m 1 (1 - η) η s k' =
      conj (latCrossOrient η (resTriple d ε L Q M m s).2 k') := by
  fin_cases η
  · exact (resonant_signed_covariance_symmetries ε Q M hMherm m s k' 0 1 1).2.1
  · change resonantCoeff d ε L Q M m 1 0 1 s k' = conj (conj (resonantCoeff d ε L Q M m 1 0 1 s k'))
    rw [Complex.conj_conj]

theorem conj_resTriple_fst
    (hMherm : ∀ (η η' : Fin 2) (k : Fin d → ℤ), M η' η (freq L k) = conj (M η η' (freq L k)))
    (m : ℕ) (s : ℝ) (η : Fin 2) (k' : Fin d → ℤ) :
    conj ((resTriple d ε L Q M m s).1 η k') = (resTriple d ε L Q M m s).1 η k' :=
  Complex.conj_eq_iff_im.mpr (resonant_signed_covariance_symmetries ε Q M hMherm m s k' η η 1).2.2

/-- The lattice sums of `ℬ_L` have finite support. -/
theorem summable_of_ball {R : ℝ} {f : (Fin d → ℤ) × (Fin d → ℤ) → ℂ}
    (h0 : ∀ q, (q.1 ∉ ballFinset L R d ∨ q.2 ∉ ballFinset L R d) → f q = 0) : Summable f := by
  classical
  refine summable_of_ne_finset_zero (s := ballFinset L R d ×ˢ ballFinset L R d) fun q hq ↦ ?_
  rw [Finset.mem_product, not_and_or] at hq
  exact h0 q hq

theorem resTriple_out {L R : ℝ} (hL : 0 < L) (hR : 0 < R) (ε : ℝ) (Q : Fin 2 → Multiplier d)
    {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ} (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (m : ℕ) (s : ℝ) {x : Fin d → ℤ} (hx : x ∉ ballFinset L R d) :
    (∀ η, (resTriple d ε L Q M m s).1 η x = 0) ∧ (resTriple d ε L Q M m s).2 x = 0 ∧
      (∀ η, (resTriple d ε L Q M m s).1 η (-x) = 0) ∧ (resTriple d ε L Q M m s).2 (-x) = 0 := by
  have hout : ∀ y : Fin d → ℤ, y ∉ ballFinset L R d → R ^ 2 < sqNorm (freq L y) := fun y hy ↦ by
    rw [mem_ballFinset hL hR.le] at hy
    exact lt_of_not_ge hy
  have hn : -x ∉ ballFinset L R d := fun h ↦ hx ((neg_mem_ballFinset_iff hL hR.le).mp h)
  have h1 := latSupported_resTriple ε L Q hM m s x (hout x hx)
  have h2 := latSupported_resTriple ε L Q hM m s (-x) (hout _ hn)
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-! ### The diagonal components -/

/-- Exchange of the two pair subcouples. -/
def swap01 (p : Fin 3 → ℕ) : Fin 3 → ℕ := ![p 1, p 0, p 2]

theorem swap01_swap01 (p : Fin 3 → ℕ) : swap01 (swap01 p) = p := by
  funext i
  fin_cases i <;> rfl

theorem swap01_mem {n : ℕ} {p : Fin 3 → ℕ} (hp : p ∈ Finset.Nat.antidiagonalTuple 3 n) :
    swap01 p ∈ Finset.Nat.antidiagonalTuple 3 n := by
  rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three] at hp ⊢
  change p 1 + p 0 + p 2 = n
  omega

theorem comb_pure (c : ℝ) (X : ℂ) :
    Complex.I * (c : ℂ) * conj X + -Complex.I * (c : ℂ) * X = 2 * ((c * X.im : ℝ) : ℂ) := by
  apply Complex.ext
  · simp
    ring
  · simp

theorem comb_real (c : ℝ) (S w : ℂ) (hw : conj w = w) :
    Complex.I * (c : ℂ) * conj (S * w) + -Complex.I * (c : ℂ) * (S * w) =
      2 * (w * ((c * S.im : ℝ) : ℂ)) := by
  have hwim : w.im = 0 := Complex.conj_eq_iff_im.mp hw
  apply Complex.ext
  · simp [hwim]
    ring
  · simp [hwim]

variable (Q M)

theorem diag_j0
    (hMherm : ∀ (η η' : Fin 2) (k : Fin d → ℤ), M η' η (freq L k) = conj (M η η' (freq L k)))
    (η : Fin 2) (p : Fin 3 → ℕ) (k : Fin d → ℤ) (s : ℝ) :
    srTerm ε L Q M false η η 0 p k s =
      (∑' q : (Fin d → ℤ) × (Fin d → ℤ), Q η (msSlice 0 (freq L q.1) (freq L q.2) (freq L k)) *
        conj (latCrossOrient η (resTriple d ε L Q M (p 0) s).2 (-q.1)) *
        conj (latCrossOrient η (resTriple d ε L Q M (p 1) s).2 (-q.2))) *
      (resTriple d ε L Q M (p 2) s).1 η k := by
  rw [srTerm_false_eq, ← tsum_mul_right]
  refine tsum_congr fun q ↦ ?_
  rw [resLookup_zero]
  change Q η _ * resonantCoeff d ε L Q M (p 0) 1 (1 - η) η s (-q.1) *
    resonantCoeff d ε L Q M (p 1) 1 (1 - η) η s (-q.2) *
    resonantCoeff d ε L Q M (p 2) 1 η η s k = _
  rw [rc_cross_conj ε hMherm, rc_cross_conj ε hMherm]
  rfl

theorem diag_j1
    (hMherm : ∀ (η η' : Fin 2) (k : Fin d → ℤ), M η' η (freq L k) = conj (M η η' (freq L k)))
    (η : Fin 2) (p : Fin 3 → ℕ) (k : Fin d → ℤ) (s : ℝ) :
    srTerm ε L Q M false η η 1 (swap01 p) k s =
      (∑' q : (Fin d → ℤ) × (Fin d → ℤ), Q η (msSlice 1 (freq L q.1) (freq L q.2) (freq L k)) *
        conj (latCrossOrient η (resTriple d ε L Q M (p 0) s).2 (-q.1)) *
        conj (latCrossOrient η (resTriple d ε L Q M (p 1) s).2 (-q.2))) *
      (resTriple d ε L Q M (p 2) s).1 η k := by
  rw [srTerm_false_eq, ← tsum_mul_right, ← (Equiv.prodComm _ _).tsum_eq]
  refine tsum_congr fun q ↦ ?_
  rw [resLookup_one]
  change Q η (msSlice 1 (freq L q.1) (freq L q.2) (freq L k)) *
    resonantCoeff d ε L Q M (p 1) 1 (1 - η) η s (-q.2) *
    resonantCoeff d ε L Q M (p 0) 1 (1 - η) η s (-q.1) *
    resonantCoeff d ε L Q M (p 2) 1 η η s k = _
  rw [rc_cross_conj ε hMherm, rc_cross_conj ε hMherm]
  change _ = Q η (msSlice 1 (freq L q.1) (freq L q.2) (freq L k)) *
    conj (latCrossOrient η (resTriple d ε L Q M (p 0) s).2 (-q.1)) *
    conj (latCrossOrient η (resTriple d ε L Q M (p 1) s).2 (-q.2)) *
    resonantCoeff d ε L Q M (p 2) 1 η η s k
  ring

theorem diag_jge
    (hMherm : ∀ (η η' : Fin 2) (k : Fin d → ℤ), M η' η (freq L k) = conj (M η η' (freq L k)))
    (η : Fin 2) {j : Fin 6} (hj : 2 ≤ (j : ℕ)) (p : Fin 3 → ℕ) (k : Fin d → ℤ) (s : ℝ) :
    srTerm ε L Q M false η η j p k s =
      ∑' q : (Fin d → ℤ) × (Fin d → ℤ),
        conj (latCrossOrient η (resTriple d ε L Q M (p 2) s).2 k) *
          Q η (msSlice j (freq L q.1) (freq L q.2) (freq L k)) *
          (resTriple d ε L Q M (p 0) s).1 η q.1 *
          conj (latCrossOrient η (resTriple d ε L Q M (p 1) s).2 (-q.2)) := by
  have hsc : subColours j η η = ![(η, η), (1 - η, η), (1 - η, η)] := by
    unfold subColours
    rw [ite_eq_right (by omega)]
  rw [srTerm_false_eq, hsc, ← ((Equiv.neg _).prodCongr (Equiv.refl _)).tsum_eq]
  refine tsum_congr fun q ↦ ?_
  rw [resLookup_ge_two Q η hj]
  change Q η (msSlice j (freq L (-(-q.1))) (freq L q.2) (freq L k)) *
    resonantCoeff d ε L Q M (p 0) 1 η η s (-(-q.1)) *
    resonantCoeff d ε L Q M (p 1) 1 (1 - η) η s (-q.2) *
    resonantCoeff d ε L Q M (p 2) 1 (1 - η) η s k = _
  rw [neg_neg, rc_cross_conj ε hMherm, rc_cross_conj ε hMherm]
  change _ = conj (latCrossOrient η (resTriple d ε L Q M (p 2) s).2 k) *
    Q η (msSlice j (freq L q.1) (freq L q.2) (freq L k)) *
    resonantCoeff d ε L Q M (p 0) 1 η η s q.1 *
    conj (latCrossOrient η (resTriple d ε L Q M (p 1) s).2 (-q.2))
  ring

theorem summable_diagA (hL : 0 < L) {R : ℝ} (hR : 0 < R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) (η : Fin 2) (l : Fin 6) (u v : ℕ)
    (k : Fin d → ℤ) (s : ℝ) :
    Summable fun q : (Fin d → ℤ) × (Fin d → ℤ) ↦
      Q η (msSlice l (freq L q.1) (freq L q.2) (freq L k)) *
        conj (latCrossOrient η (resTriple d ε L Q M u s).2 (-q.1)) *
        conj (latCrossOrient η (resTriple d ε L Q M v s).2 (-q.2)) := by
  refine summable_of_ball (L := L) (R := R) fun q hq ↦ ?_
  rcases hq with hq | hq
  · rw [latCrossOrient_eq_zero (resTriple_out hL hR ε Q hM u s hq).2.2.2]
    simp
  · rw [latCrossOrient_eq_zero (resTriple_out hL hR ε Q hM v s hq).2.2.2]
    simp

theorem summable_diagB (hL : 0 < L) {R : ℝ} (hR : 0 < R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) (η : Fin 2) (l : Fin 6) (u v w : ℕ)
    (k : Fin d → ℤ) (s : ℝ) :
    Summable fun q : (Fin d → ℤ) × (Fin d → ℤ) ↦
      conj (latCrossOrient η (resTriple d ε L Q M w s).2 k) *
        Q η (msSlice l (freq L q.1) (freq L q.2) (freq L k)) *
        (resTriple d ε L Q M u s).1 η q.1 *
        conj (latCrossOrient η (resTriple d ε L Q M v s).2 (-q.2)) := by
  refine summable_of_ball (L := L) (R := R) fun q hq ↦ ?_
  rcases hq with hq | hq
  · rw [(resTriple_out hL hR ε Q hM u s hq).1 η]
    simp
  · rw [latCrossOrient_eq_zero (resTriple_out hL hR ε Q hM v s hq).2.2.2]
    simp

/-- **The diagonal root algebra** at fixed `p` and `s` (the pattern `j = 2` with exchanged
pairs). -/
theorem diag_pointwise (hL : 0 < L) {R : ℝ} (hR : 0 < R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (hMherm : ∀ (η η' : Fin 2) (k : Fin d → ℤ), M η' η (freq L k) = conj (M η η' (freq L k)))
    (η : Fin 2) (p : Fin 3 → ℕ) (k : Fin d → ℤ) (s : ℝ) :
    ∑ j : Fin 6, (Complex.I * ((L : ℂ) ^ (2 * d))⁻¹ *
        srTerm ε L Q M true η η j (if j = 1 then swap01 p else p) k s +
      -Complex.I * ((L : ℂ) ^ (2 * d))⁻¹ *
        srTerm ε L Q M false η η j (if j = 1 then swap01 p else p) k s) =
      latDiagTri L Q η (resTriple d ε L Q M (p 0) s) (resTriple d ε L Q M (p 1) s)
        (resTriple d ε L Q M (p 2) s) k := by
  have hlam : ((L : ℂ) ^ (2 * d))⁻¹ = (((L ^ (2 * d))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  simp only [srTerm_true ε L Q M hMherm, hlam]
  rw [Fin.sum_univ_six]
  simp only [show ((0 : Fin 6) = 1) ↔ False by decide, show ((2 : Fin 6) = 1) ↔ False by decide,
    show ((3 : Fin 6) = 1) ↔ False by decide, show ((4 : Fin 6) = 1) ↔ False by decide,
    show ((5 : Fin 6) = 1) ↔ False by decide, ite_false, ite_true]
  have hw := conj_resTriple_fst ε (Q := Q) hMherm (p 2) s η k
  rw [diag_j0 ε Q M hMherm, diag_j1 ε Q M hMherm, comb_real _ _ _ hw, comb_real _ _ _ hw,
    diag_jge ε Q M hMherm η (j := 2) (by decide), diag_jge ε Q M hMherm η (j := 3) (by decide),
    diag_jge ε Q M hMherm η (j := 4) (by decide), diag_jge ε Q M hMherm η (j := 5) (by decide),
    comb_pure, comb_pure, comb_pure, comb_pure]
  unfold latDiagTri
  rw [Finset.sum_pair (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  rw [Complex.im_tsum (summable_diagA ε Q M hL hR hM η 0 _ _ k s),
    Complex.im_tsum (summable_diagA ε Q M hL hR hM η 1 _ _ k s),
    Complex.im_tsum (summable_diagB ε Q M hL hR hM η 2 _ _ _ k s),
    Complex.im_tsum (summable_diagB ε Q M hL hR hM η 3 _ _ _ k s),
    Complex.im_tsum (summable_diagB ε Q M hL hR hM η 4 _ _ _ k s),
    Complex.im_tsum (summable_diagB ε Q M hL hR hM η 5 _ _ _ k s)]
  ring

/-! ### The cross component -/

theorem cross_comb_pair (hL : 0 < L) {R : ℝ} (hR : 0 < R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) (l : Fin 6) (p : Fin 3 → ℕ)
    (k : Fin d → ℤ) (s : ℝ) (c : ℂ) :
    Complex.I * c * conj ((∑' q : (Fin d → ℤ) × (Fin d → ℤ),
        Q 1 (msSlice l (freq L q.1) (freq L q.2) (freq L k)) *
          (resTriple d ε L Q M (p 0) s).2 (-q.1) * (resTriple d ε L Q M (p 1) s).2 (-q.2)) *
        conj ((resTriple d ε L Q M (p 2) s).2 k)) +
      -Complex.I * c * ((∑' q : (Fin d → ℤ) × (Fin d → ℤ),
        Q 0 (msSlice l (freq L q.1) (freq L q.2) (freq L k)) *
          conj ((resTriple d ε L Q M (p 0) s).2 (-q.1)) *
          conj ((resTriple d ε L Q M (p 1) s).2 (-q.2))) * (resTriple d ε L Q M (p 2) s).2 k) =
    -Complex.I * ((resTriple d ε L Q M (p 2) s).2 k * (c * ∑' q : (Fin d → ℤ) × (Fin d → ℤ),
      (Q 0 (msSlice l (freq L q.1) (freq L q.2) (freq L k)) -
          conj (Q 1 (msSlice l (freq L q.1) (freq L q.2) (freq L k)))) *
        conj ((resTriple d ε L Q M (p 0) s).2 (-q.1)) *
        conj ((resTriple d ε L Q M (p 1) s).2 (-q.2)))) := by
  have hA : Summable fun q : (Fin d → ℤ) × (Fin d → ℤ) ↦
      Q 0 (msSlice l (freq L q.1) (freq L q.2) (freq L k)) *
        conj ((resTriple d ε L Q M (p 0) s).2 (-q.1)) *
        conj ((resTriple d ε L Q M (p 1) s).2 (-q.2)) := by
    refine summable_of_ball (L := L) (R := R) fun q hq ↦ ?_
    rcases hq with hq | hq
    · rw [(resTriple_out hL hR ε Q hM (p 0) s hq).2.2.2]
      simp
    · rw [(resTriple_out hL hR ε Q hM (p 1) s hq).2.2.2]
      simp
  have hB : Summable fun q : (Fin d → ℤ) × (Fin d → ℤ) ↦
      conj (Q 1 (msSlice l (freq L q.1) (freq L q.2) (freq L k)) *
        (resTriple d ε L Q M (p 0) s).2 (-q.1) * (resTriple d ε L Q M (p 1) s).2 (-q.2)) := by
    refine summable_of_ball (L := L) (R := R) fun q hq ↦ ?_
    rcases hq with hq | hq
    · rw [(resTriple_out hL hR ε Q hM (p 0) s hq).2.2.2]
      simp
    · rw [(resTriple_out hL hR ε Q hM (p 1) s hq).2.2.2]
      simp
  have hsub := hA.tsum_sub hB
  rw [map_mul, Complex.conj_conj, Complex.conj_tsum]
  have e : ∀ q : (Fin d → ℤ) × (Fin d → ℤ),
      Q 0 (msSlice l (freq L q.1) (freq L q.2) (freq L k)) *
          conj ((resTriple d ε L Q M (p 0) s).2 (-q.1)) *
          conj ((resTriple d ε L Q M (p 1) s).2 (-q.2)) -
        conj (Q 1 (msSlice l (freq L q.1) (freq L q.2) (freq L k)) *
          (resTriple d ε L Q M (p 0) s).2 (-q.1) * (resTriple d ε L Q M (p 1) s).2 (-q.2)) =
      (Q 0 (msSlice l (freq L q.1) (freq L q.2) (freq L k)) -
          conj (Q 1 (msSlice l (freq L q.1) (freq L q.2) (freq L k)))) *
        conj ((resTriple d ε L Q M (p 0) s).2 (-q.1)) *
        conj ((resTriple d ε L Q M (p 1) s).2 (-q.2)) := fun q ↦ by
    simp only [map_mul]
    ring
  simp only [e] at hsub
  rw [hsub]
  ring

theorem cross_comb_ge (hL : 0 < L) {R : ℝ} (hR : 0 < R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (hMherm : ∀ (η η' : Fin 2) (k : Fin d → ℤ), M η' η (freq L k) = conj (M η η' (freq L k)))
    (l : Fin 6) (p : Fin 3 → ℕ) (k : Fin d → ℤ) (s : ℝ) (c : ℂ) :
    Complex.I * c * conj (∑' q : (Fin d → ℤ) × (Fin d → ℤ),
        Q 1 (msSlice l (freq L q.1) (freq L q.2) (freq L k)) *
          (resTriple d ε L Q M (p 0) s).1 1 q.1 * (resTriple d ε L Q M (p 1) s).2 (-q.2) *
          (resTriple d ε L Q M (p 2) s).1 0 k) +
      -Complex.I * c * ∑' q : (Fin d → ℤ) × (Fin d → ℤ),
        Q 0 (msSlice l (freq L q.1) (freq L q.2) (freq L k)) *
          (resTriple d ε L Q M (p 0) s).1 0 q.1 *
          conj ((resTriple d ε L Q M (p 1) s).2 (-q.2)) * (resTriple d ε L Q M (p 2) s).1 1 k =
    -Complex.I * (c * ∑' q : (Fin d → ℤ) × (Fin d → ℤ),
      ((resTriple d ε L Q M (p 2) s).1 1 k * Q 0 (msSlice l (freq L q.1) (freq L q.2) (freq L k)) *
          (resTriple d ε L Q M (p 0) s).1 0 q.1 -
        (resTriple d ε L Q M (p 2) s).1 0 k *
          conj (Q 1 (msSlice l (freq L q.1) (freq L q.2) (freq L k))) *
          (resTriple d ε L Q M (p 0) s).1 1 q.1) *
        conj ((resTriple d ε L Q M (p 1) s).2 (-q.2))) := by
  have hA : Summable fun q : (Fin d → ℤ) × (Fin d → ℤ) ↦
      Q 0 (msSlice l (freq L q.1) (freq L q.2) (freq L k)) *
        (resTriple d ε L Q M (p 0) s).1 0 q.1 *
        conj ((resTriple d ε L Q M (p 1) s).2 (-q.2)) * (resTriple d ε L Q M (p 2) s).1 1 k := by
    refine summable_of_ball (L := L) (R := R) fun q hq ↦ ?_
    rcases hq with hq | hq
    · rw [(resTriple_out hL hR ε Q hM (p 0) s hq).1 0]
      simp
    · rw [(resTriple_out hL hR ε Q hM (p 1) s hq).2.2.2]
      simp
  have hB : Summable fun q : (Fin d → ℤ) × (Fin d → ℤ) ↦
      conj (Q 1 (msSlice l (freq L q.1) (freq L q.2) (freq L k)) *
        (resTriple d ε L Q M (p 0) s).1 1 q.1 * (resTriple d ε L Q M (p 1) s).2 (-q.2) *
        (resTriple d ε L Q M (p 2) s).1 0 k) := by
    refine summable_of_ball (L := L) (R := R) fun q hq ↦ ?_
    rcases hq with hq | hq
    · rw [(resTriple_out hL hR ε Q hM (p 0) s hq).1 1]
      simp
    · rw [(resTriple_out hL hR ε Q hM (p 1) s hq).2.2.2]
      simp
  have hsub := hA.tsum_sub hB
  rw [Complex.conj_tsum]
  have e : ∀ q : (Fin d → ℤ) × (Fin d → ℤ),
      Q 0 (msSlice l (freq L q.1) (freq L q.2) (freq L k)) *
          (resTriple d ε L Q M (p 0) s).1 0 q.1 *
          conj ((resTriple d ε L Q M (p 1) s).2 (-q.2)) * (resTriple d ε L Q M (p 2) s).1 1 k -
        conj (Q 1 (msSlice l (freq L q.1) (freq L q.2) (freq L k)) *
          (resTriple d ε L Q M (p 0) s).1 1 q.1 * (resTriple d ε L Q M (p 1) s).2 (-q.2) *
          (resTriple d ε L Q M (p 2) s).1 0 k) =
      ((resTriple d ε L Q M (p 2) s).1 1 k * Q 0 (msSlice l (freq L q.1) (freq L q.2) (freq L k)) *
          (resTriple d ε L Q M (p 0) s).1 0 q.1 -
        (resTriple d ε L Q M (p 2) s).1 0 k *
          conj (Q 1 (msSlice l (freq L q.1) (freq L q.2) (freq L k))) *
          (resTriple d ε L Q M (p 0) s).1 1 q.1) *
        conj ((resTriple d ε L Q M (p 1) s).2 (-q.2)) := fun q ↦ by
    simp only [map_mul, conj_resTriple_fst ε (Q := Q) hMherm]
    ring
  simp only [e] at hsub
  rw [hsub]
  ring

theorem cross_X_lt
    (hMherm : ∀ (η η' : Fin 2) (k : Fin d → ℤ), M η' η (freq L k) = conj (M η η' (freq L k)))
    (p : Fin 3 → ℕ) (k : Fin d → ℤ) (s : ℝ) :
    srTerm ε L Q M false 0 1 0 p k s =
      (∑' q : (Fin d → ℤ) × (Fin d → ℤ), Q 0 (msSlice 0 (freq L q.1) (freq L q.2) (freq L k)) *
        conj ((resTriple d ε L Q M (p 0) s).2 (-q.1)) *
        conj ((resTriple d ε L Q M (p 1) s).2 (-q.2))) * (resTriple d ε L Q M (p 2) s).2 k ∧
    srTerm ε L Q M false 1 0 0 p k s =
      (∑' q : (Fin d → ℤ) × (Fin d → ℤ), Q 1 (msSlice 0 (freq L q.1) (freq L q.2) (freq L k)) *
        (resTriple d ε L Q M (p 0) s).2 (-q.1) * (resTriple d ε L Q M (p 1) s).2 (-q.2)) *
        conj ((resTriple d ε L Q M (p 2) s).2 k) ∧
    srTerm ε L Q M false 0 1 1 (swap01 p) k s =
      (∑' q : (Fin d → ℤ) × (Fin d → ℤ), Q 0 (msSlice 1 (freq L q.1) (freq L q.2) (freq L k)) *
        conj ((resTriple d ε L Q M (p 0) s).2 (-q.1)) *
        conj ((resTriple d ε L Q M (p 1) s).2 (-q.2))) * (resTriple d ε L Q M (p 2) s).2 k ∧
    srTerm ε L Q M false 1 0 1 (swap01 p) k s =
      (∑' q : (Fin d → ℤ) × (Fin d → ℤ), Q 1 (msSlice 1 (freq L q.1) (freq L q.2) (freq L k)) *
        (resTriple d ε L Q M (p 0) s).2 (-q.1) * (resTriple d ε L Q M (p 1) s).2 (-q.2)) *
        conj ((resTriple d ε L Q M (p 2) s).2 k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [srTerm_false_eq, ← tsum_mul_right]
    refine tsum_congr fun q ↦ ?_
    rw [resLookup_zero]
    change Q 0 _ * resonantCoeff d ε L Q M (p 0) 1 (1 - 0) 0 s (-q.1) *
      resonantCoeff d ε L Q M (p 1) 1 (1 - 0) 0 s (-q.2) *
      resonantCoeff d ε L Q M (p 2) 1 0 1 s k = _
    rw [rc_cross_conj ε hMherm 0, rc_cross_conj ε hMherm 0]
    rfl
  · rw [srTerm_false_eq, ← tsum_mul_right]
    refine tsum_congr fun q ↦ ?_
    rw [resLookup_zero]
    change Q 1 _ * resonantCoeff d ε L Q M (p 0) 1 0 1 s (-q.1) *
      resonantCoeff d ε L Q M (p 1) 1 0 1 s (-q.2) *
      resonantCoeff d ε L Q M (p 2) 1 (1 - 0) 0 s k = _
    rw [rc_cross_conj ε hMherm 0]
    rfl
  · rw [srTerm_false_eq, ← tsum_mul_right, ← (Equiv.prodComm _ _).tsum_eq]
    refine tsum_congr fun q ↦ ?_
    rw [resLookup_one]
    change Q 0 (msSlice 1 (freq L q.1) (freq L q.2) (freq L k)) *
      resonantCoeff d ε L Q M (p 1) 1 (1 - 0) 0 s (-q.2) *
      resonantCoeff d ε L Q M (p 0) 1 (1 - 0) 0 s (-q.1) *
      resonantCoeff d ε L Q M (p 2) 1 0 1 s k = _
    rw [rc_cross_conj ε hMherm 0, rc_cross_conj ε hMherm 0]
    change _ = Q 0 (msSlice 1 (freq L q.1) (freq L q.2) (freq L k)) *
      conj (latCrossOrient 0 (resTriple d ε L Q M (p 0) s).2 (-q.1)) *
      conj (latCrossOrient 0 (resTriple d ε L Q M (p 1) s).2 (-q.2)) *
      resonantCoeff d ε L Q M (p 2) 1 0 1 s k
    ring
  · rw [srTerm_false_eq, ← tsum_mul_right, ← (Equiv.prodComm _ _).tsum_eq]
    refine tsum_congr fun q ↦ ?_
    rw [resLookup_one]
    change Q 1 (msSlice 1 (freq L q.1) (freq L q.2) (freq L k)) *
      resonantCoeff d ε L Q M (p 1) 1 0 1 s (-q.2) *
      resonantCoeff d ε L Q M (p 0) 1 0 1 s (-q.1) *
      resonantCoeff d ε L Q M (p 2) 1 (1 - 0) 0 s k = _
    rw [rc_cross_conj ε hMherm 0]
    change _ = Q 1 (msSlice 1 (freq L q.1) (freq L q.2) (freq L k)) *
      resonantCoeff d ε L Q M (p 0) 1 0 1 s (-q.1) *
      resonantCoeff d ε L Q M (p 1) 1 0 1 s (-q.2) *
      conj (latCrossOrient 0 (resTriple d ε L Q M (p 2) s).2 k)
    ring

theorem cross_X_ge {j : Fin 6} (hj : 2 ≤ (j : ℕ)) (p : Fin 3 → ℕ) (k : Fin d → ℤ) (s : ℝ)
    (hMherm : ∀ (η η' : Fin 2) (k : Fin d → ℤ), M η' η (freq L k) = conj (M η η' (freq L k))) :
    srTerm ε L Q M false 0 1 j p k s =
      ∑' q : (Fin d → ℤ) × (Fin d → ℤ), Q 0 (msSlice j (freq L q.1) (freq L q.2) (freq L k)) *
        (resTriple d ε L Q M (p 0) s).1 0 q.1 * conj ((resTriple d ε L Q M (p 1) s).2 (-q.2)) *
        (resTriple d ε L Q M (p 2) s).1 1 k ∧
    srTerm ε L Q M false 1 0 j p k s =
      ∑' q : (Fin d → ℤ) × (Fin d → ℤ), Q 1 (msSlice j (freq L q.1) (freq L q.2) (freq L k)) *
        (resTriple d ε L Q M (p 0) s).1 1 q.1 * (resTriple d ε L Q M (p 1) s).2 (-q.2) *
        (resTriple d ε L Q M (p 2) s).1 0 k := by
  have hsc : ∀ a b : Fin 2, subColours j a b = ![(a, a), (1 - a, a), (1 - a, b)] := by
    intro a b
    unfold subColours
    rw [ite_eq_right (by omega)]
  refine ⟨?_, ?_⟩
  · rw [srTerm_false_eq, hsc, ← ((Equiv.neg _).prodCongr (Equiv.refl _)).tsum_eq]
    refine tsum_congr fun q ↦ ?_
    rw [resLookup_ge_two Q 0 hj]
    change Q 0 (msSlice j (freq L (-(-q.1))) (freq L q.2) (freq L k)) *
      resonantCoeff d ε L Q M (p 0) 1 0 0 s (-(-q.1)) *
      resonantCoeff d ε L Q M (p 1) 1 (1 - 0) 0 s (-q.2) *
      resonantCoeff d ε L Q M (p 2) 1 (1 - 0) 1 s k = _
    rw [neg_neg, rc_cross_conj ε hMherm 0]
    rfl
  · rw [srTerm_false_eq, hsc, ← ((Equiv.neg _).prodCongr (Equiv.refl _)).tsum_eq]
    refine tsum_congr fun q ↦ ?_
    rw [resLookup_ge_two Q 1 hj]
    change Q 1 (msSlice j (freq L (-(-q.1))) (freq L q.2) (freq L k)) *
      resonantCoeff d ε L Q M (p 0) 1 1 1 s (-(-q.1)) *
      resonantCoeff d ε L Q M (p 1) 1 (1 - 1) 1 s (-q.2) *
      resonantCoeff d ε L Q M (p 2) 1 (1 - 1) 0 s k = _
    rw [neg_neg]
    rfl

/-- **The cross root algebra** at fixed `p` and `s`. -/
theorem cross_pointwise (hL : 0 < L) {R : ℝ} (hR : 0 < R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (hMherm : ∀ (η η' : Fin 2) (k : Fin d → ℤ), M η' η (freq L k) = conj (M η η' (freq L k)))
    (p : Fin 3 → ℕ) (k : Fin d → ℤ) (s : ℝ) :
    ∑ j : Fin 6, (Complex.I * ((L : ℂ) ^ (2 * d))⁻¹ *
        srTerm ε L Q M true 0 1 j (if j = 1 then swap01 p else p) k s +
      -Complex.I * ((L : ℂ) ^ (2 * d))⁻¹ *
        srTerm ε L Q M false 0 1 j (if j = 1 then swap01 p else p) k s) =
      latCrossTri L Q (resTriple d ε L Q M (p 0) s) (resTriple d ε L Q M (p 1) s)
        (resTriple d ε L Q M (p 2) s) k := by
  simp only [srTerm_true ε L Q M hMherm]
  rw [Fin.sum_univ_six]
  simp only [show ((0 : Fin 6) = 1) ↔ False by decide, show ((2 : Fin 6) = 1) ↔ False by decide,
    show ((3 : Fin 6) = 1) ↔ False by decide, show ((4 : Fin 6) = 1) ↔ False by decide,
    show ((5 : Fin 6) = 1) ↔ False by decide, ite_false, ite_true]
  obtain ⟨h0X, h0Y, h1X, h1Y⟩ := cross_X_lt ε Q M hMherm p k s
  obtain ⟨h2X, h2Y⟩ := cross_X_ge ε Q M (j := 2) (by decide) p k s hMherm
  obtain ⟨h3X, h3Y⟩ := cross_X_ge ε Q M (j := 3) (by decide) p k s hMherm
  obtain ⟨h4X, h4Y⟩ := cross_X_ge ε Q M (j := 4) (by decide) p k s hMherm
  obtain ⟨h5X, h5Y⟩ := cross_X_ge ε Q M (j := 5) (by decide) p k s hMherm
  rw [h0X, h0Y, h1X, h1Y, h2X, h2Y, h3X, h3Y, h4X, h4Y, h5X, h5Y,
    cross_comb_pair ε Q M hL hR hM 0, cross_comb_pair ε Q M hL hR hM 1,
    cross_comb_ge ε Q M hL hR hM hMherm 2, cross_comb_ge ε Q M hL hR hM hMherm 3,
    cross_comb_ge ε Q M hL hR hM hMherm 4, cross_comb_ge ε Q M hL hR hM hMherm 5]
  unfold latCrossTri
  rw [Finset.sum_pair (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  ring

end RootAlgebra


/-! ### The recursion -/

/-- The combined `(j, p)` integrand. -/
def srComb {d : ℕ} (ε L : ℝ) (Q : Fin 2 → Multiplier d) (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ)
    (η η' : Fin 2) (j : Fin 6) (p : Fin 3 → ℕ) (k : Fin d → ℤ) (s : ℝ) : ℂ :=
  Complex.I * ((L : ℂ) ^ (2 * d))⁻¹ * srTerm ε L Q M true η η' j p k s +
    -Complex.I * ((L : ℂ) ^ (2 * d))⁻¹ * srTerm ε L Q M false η η' j p k s

theorem sum_swap01 (n : ℕ) (F : (Fin 3 → ℕ) → ℂ) :
    ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n, F p =
      ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n, F (swap01 p) :=
  Finset.sum_nbij' swap01 swap01 (fun _ hp ↦ swap01_mem hp) (fun _ hp ↦ swap01_mem hp)
    (fun p _ ↦ swap01_swap01 p) (fun p _ ↦ swap01_swap01 p) fun p _ ↦ by rw [swap01_swap01]

/-- One component of the recursion, from the pointwise root algebra. -/
theorem resonantCoeff_succ_of_pointwise {d : ℕ} (hd : 0 < d) {L : ℝ} (hL : 0 < L) (ε : ℝ)
    (Q : Fin 2 → Multiplier d) (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {R : ℝ}
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) (n : ℕ) (η η' : Fin 2) {t : ℝ}
    (ht : 0 ≤ t) (k : Fin d → ℤ) (H : (Fin 3 → ℕ) → ℝ → ℂ)
    (hH : ∀ p s, ∑ j : Fin 6, srComb ε L Q M η η' j (if j = 1 then swap01 p else p) k s = H p s) :
    resonantCoeff d ε L Q M (n + 1) 1 η η' t k =
      ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n, ∫ s in (0 : ℝ)..t, H p s := by
  have h := resonantCoeff_succ_eq ε Q M hd hL hM n η η' ht k
  change _ = ∑ j : Fin 6, ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n,
    ∫ s in (0 : ℝ)..t, srComb ε L Q M η η' j p k s at h
  have hre : ∀ j : Fin 6, ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n,
      ∫ s in (0 : ℝ)..t, srComb ε L Q M η η' j p k s =
      ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n,
        ∫ s in (0 : ℝ)..t, srComb ε L Q M η η' j (if j = 1 then swap01 p else p) k s := by
    intro j
    by_cases hj : j = 1
    · subst hj
      simp only [ite_true]
      exact sum_swap01 n fun p ↦ ∫ s in (0 : ℝ)..t, srComb ε L Q M η η' 1 p k s
    · simp only [hj, ite_false]
  rw [h, Finset.sum_congr rfl fun j _ ↦ hre j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← intervalIntegral.integral_finsetSum]
  · exact intervalIntegral.integral_congr fun s _ ↦ hH p s
  · intro j _
    exact ((intervalIntegrable_srTerm ε Q M hL hM true η η' j _ k ht).const_mul _).add
      ((intervalIntegrable_srTerm ε Q M hL hM false η η' j _ k ht).const_mul _)

/-- **The recursion eq. (5.9)** of Proposition 5.4. -/
theorem resTriple_succ {d : ℕ} (hd : 0 < d) {L : ℝ} (hL : 0 < L) (ε : ℝ)
    (Q : Fin 2 → Multiplier d) (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {R : ℝ} (hR : 0 < R)
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (hMherm : ∀ (η η' : Fin 2) (k : Fin d → ℤ), M η' η (freq L k) = conj (M η η' (freq L k)))
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (k : Fin d → ℤ) :
    (∀ η, (resTriple d ε L Q M (n + 1) t).1 η k =
      ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n, ∫ s in (0 : ℝ)..t,
        (latTri L Q (resTriple d ε L Q M (p 0) s) (resTriple d ε L Q M (p 1) s)
          (resTriple d ε L Q M (p 2) s)).1 η k) ∧
    (resTriple d ε L Q M (n + 1) t).2 k =
      ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n, ∫ s in (0 : ℝ)..t,
        (latTri L Q (resTriple d ε L Q M (p 0) s) (resTriple d ε L Q M (p 1) s)
          (resTriple d ε L Q M (p 2) s)).2 k :=
  ⟨fun η ↦ resonantCoeff_succ_of_pointwise hd hL ε Q M hM n η η ht k _ fun p s ↦
      diag_pointwise ε Q M hL hR hM hMherm η p k s,
    resonantCoeff_succ_of_pointwise hd hL ε Q M hM n 0 1 ht k _ fun p s ↦
      cross_pointwise ε Q M hL hR hM hMherm p k s⟩

/-! ### Proposition 5.4 -/

/-- **Proposition 5.4 in the library's form**, for `d ≥ 1`. `Λ ≥ 1` depends only on `d`, `R` and
`Q` (in particular not on `L`, `n`, `δ`, nor on `M`). The zero-order identity, the recursion
eq. (5.9) and the support hold for every `L > 0` and `t ≥ 0`. The lattice cubic bound eq. (5.14)
(which the paper proves inside the proof of Proposition 5.5) and the Catalan bound
`|ρ_{L,n}(t)| ≤ M_*(ΛM_*²δ)ⁿ c_n` on `[0,δ]` (which gives eq. (5.10) with `δ = t`) need `L ≥ 1`.
`M_*` is any `M_* ≥ 1` bounding `|M^{0,0}|, |M^{1,1}|, |M^{0,1}|`. The paper's statement is
`resonant_discrete_cubic_recursion` (`WaveTurbulence.Paper.Section5Resonant`). -/
theorem resonant_discrete_cubic_recursion_core {d : ℕ} (hd : 0 < d) (Q : Fin 2 → Multiplier d)
    {R : ℝ} (hR : 0 < R) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ (L : ℝ), 0 < L → ∀ (ε : ℝ) (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ),
      (∀ (η η' : Fin 2) (k : Fin d → ℤ), M η' η (freq L k) = conj (M η η' (freq L k))) →
      (∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) →
      -- `ρ_{L,0} = M|_{ℤ_L^d}`
      (∀ t, resTriple d ε L Q M 0 t = latInit L M) ∧
      -- eq. (5.9)
      (∀ (n : ℕ) (t : ℝ), 0 ≤ t → ∀ k : Fin d → ℤ,
        (∀ η, (resTriple d ε L Q M (n + 1) t).1 η k =
          ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n, ∫ s in (0 : ℝ)..t,
            (latTri L Q (resTriple d ε L Q M (p 0) s) (resTriple d ε L Q M (p 1) s)
              (resTriple d ε L Q M (p 2) s)).1 η k) ∧
        (resTriple d ε L Q M (n + 1) t).2 k =
          ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n, ∫ s in (0 : ℝ)..t,
            (latTri L Q (resTriple d ε L Q M (p 0) s) (resTriple d ε L Q M (p 1) s)
              (resTriple d ε L Q M (p 2) s)).2 k) ∧
      -- support in `B_R(0) ∩ ℤ_L^d`
      (∀ (n : ℕ) (t : ℝ), LatSupported L R (resTriple d ε L Q M n t)) ∧
      (1 ≤ L →
        -- eq. (5.14) (summed slots supported in `B_R`)
        (∀ (u v w : LatFun d) (a b c : ℝ), LatSupported L R u → LatSupported L R v →
          LatBound u a → LatBound v b → LatBound w c →
            LatBound (latTri L Q u v w) (Λ * a * b * c)) ∧
        -- the Catalan bound on `[0,δ]` (with `δ = t` it gives eq. (5.10))
        ∀ Ms : ℝ, 1 ≤ Ms → (∀ η ξ, ‖M η η ξ‖ ≤ Ms) → (∀ ξ, ‖M 0 1 ξ‖ ≤ Ms) →
          ∀ δ : ℝ, 0 ≤ δ → ∀ (n : ℕ), ∀ t ∈ Icc 0 δ,
            LatBound (resTriple d ε L Q M n t) (Ms * (Λ * Ms ^ 2 * δ) ^ n * ternCatalan n) ∧
            LatBound (resTriple d ε L Q M n t) (Ms * (8 * Λ * Ms ^ 2 * δ) ^ n)) := by
  refine ⟨latConst d R Q, one_le_latConst d R Q, fun L hL ε M hMherm hM ↦
    ⟨resTriple_zero ε L Q M, fun n t ht k ↦ resTriple_succ hd hL ε Q M hR hM hMherm n ht k,
      latSupported_resTriple ε L Q hM, fun hL1 ↦ ⟨fun u v w a b c hu hv hua hvb hwc ↦
        latBound_latTri hL1 hR Q u v w a b c hu hv hua hvb hwc, ?_⟩⟩⟩
  intro Ms hMs hMd hMx δ hδ n t ht
  refine latBound_of_recursion hL1 hR Q (resTriple d ε L Q M)
    (fun n t ht k ↦ resTriple_succ hd hL ε Q M hR hM hMherm n ht k)
    (latSupported_resTriple ε L Q hM) hMs (fun t ↦ ?_) hδ n t ht
  rw [resTriple_zero]
  exact ⟨fun η k ↦ hMd η (freq L k), fun k ↦ hMx (freq L k)⟩

end WaveTurbulence
