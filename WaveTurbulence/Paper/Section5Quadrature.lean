/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.LBDiscreteContinuum
public import WaveTurbulence.EffectiveSystemX

/-!
# The trilinear quadrature error (5.15)

Eq. (5.15) of the paper, in the proof of Proposition 5.5, in the library's convention (the torus
`(ℝ/2πLℤ)^d`, frequencies `n/L`, spatial measure `(2π)^{-d}` times Lebesgue measure): `𝓑` is the
library's `effTri` (without `(2π)^{-2d}`), `𝓑_L` is `latTri` (`L^{-2d} ∑_{k₁,k₂ ∈ ℤ^d}` with
momenta `freq L kᵢ = kᵢ/L`), and `‖·‖_{X_eff}` is the maximum `B`-norm of `EffSpace`.

* `effRestrict`: the lattice restriction `u|_{ℤ_L^d}` of a triple `u ∈ B³`.
* `latTri_restrict_sub_le`: the quadrature error for function triples with explicit bounds.
* `order_by_order_cubic_quadrature_error`: for `u, v, w ∈ X_eff` with `u, v` supported in
  `B_R(0)`, `sup_k |𝓑_L(u,v,w)(k) - 𝓑(u,v,w)(k)| ≤ (Λ/L) ‖u‖ ‖v‖ ‖w‖` for every box size `L ≥ 1`
  of the paper (`1 ≤ 2πL` at the library's box `L`).

The proof is the library's diagonal quadrature `dcAux_quadrature` with three arguments: each of
the six kernels `(ξ₁, ξ₂) ↦ ζ_l(ξ₁,ξ₂,k) f(ξ₁) g(ξ₂)` is supported in `B_R × B_R` and Lipschitz with
constant `(2B_Q + K_Q) ‖f‖ ‖g‖`, and `dcAux_quad` bounds its lattice quadrature error.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal ComplexConjugate
open MeasureTheory Filter Topology Set

set_option autoImplicit false

namespace WaveTurbulence

open Torus

variable {d : ℕ}

/-- The lattice restriction `u|_{ℤ_L^d} = ((u⁰, u¹), u^×)` at the momenta `freq L k`. -/
def effRestrict (L : ℝ) (u : EffSpace d) : LatFun d :=
  (fun η k ↦ u.1 η (freq L k), fun k ↦ u.2 (freq L k))

/-- The components `u^η` (`some η`) and `u^×` (`none`) of a triple of `B³`. -/
def effComp (u : EffSpace d) : Option (Fin 2) → (Fin d → ℝ) → ℂ
  | none, ξ => u.2 ξ
  | some η, ξ => u.1 η ξ

theorem latComp_effRestrict (L : ℝ) (u : EffSpace d) (o : Option (Fin 2)) (k : Fin d → ℤ) :
    latComp (effRestrict L u) o k = effComp u o (freq L k) := by
  rcases o with _ | η <;> rfl

theorem effRestrict_eq (L : ℝ) (u : EffSpace d) :
    effRestrict L u = latRestrict L u.toFun.1 u.toFun.2 := rfl

/-- `𝓑_L^η` on three lattice restrictions, with the sums written through the kernels. -/
theorem latDiagTri_restrict3 (L : ℝ) (Q : Fin 2 → Multiplier d) (u v w : EffFun d) (η : Fin 2)
    (k : Fin d → ℤ) :
    latDiagTri L Q η (latRestrict L u.1 u.2) (latRestrict L v.1 v.2) (latRestrict L w.1 w.2) k =
      2 * (∑ l ∈ ({0, 1} : Finset (Fin 6)),
        w.1 η (freq L k) * ((((L ^ (2 * d))⁻¹ * ∑' p : (Fin d → ℤ) × (Fin d → ℤ),
          (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦ (Q η (msSlice l q.1 q.2 (freq L k)) *
            conj (crossOrient η u.2 (-q.1)) * conj (crossOrient η v.2 (-q.2))).im)
              (freq L p.1, freq L p.2) : ℝ) : ℂ)) +
      ∑ l ∈ ({2, 3, 4, 5} : Finset (Fin 6)),
        ((((L ^ (2 * d))⁻¹ * ∑' p : (Fin d → ℤ) × (Fin d → ℤ),
          (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦ (conj (crossOrient η w.2 (freq L k)) *
            Q η (msSlice l q.1 q.2 (freq L k)) * u.1 η q.1 * conj (crossOrient η v.2 (-q.2))).im)
              (freq L p.1, freq L p.2) : ℝ) : ℂ))) := by
  simp only [latDiagTri, latRestrict, dcAux_latCrossOrient_freq, freq_neg]

/-- `𝓑_L^×` on three lattice restrictions, with the sums written through the kernels. -/
theorem latCrossTri_restrict3 (L : ℝ) (Q : Fin 2 → Multiplier d) (u v w : EffFun d)
    (k : Fin d → ℤ) :
    latCrossTri L Q (latRestrict L u.1 u.2) (latRestrict L v.1 v.2) (latRestrict L w.1 w.2) k =
      -Complex.I * ((∑ l ∈ ({0, 1} : Finset (Fin 6)),
        w.2 (freq L k) * (((L ^ (2 * d))⁻¹ : ℝ) • ∑' p : (Fin d → ℤ) × (Fin d → ℤ),
          (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦ (Q 0 (msSlice l q.1 q.2 (freq L k)) -
              conj (Q 1 (msSlice l q.1 q.2 (freq L k)))) *
            conj (u.2 (-q.1)) * conj (v.2 (-q.2))) (freq L p.1, freq L p.2))) +
      ∑ l ∈ ({2, 3, 4, 5} : Finset (Fin 6)),
        ((L ^ (2 * d))⁻¹ : ℝ) • ∑' p : (Fin d → ℤ) × (Fin d → ℤ),
          (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
            (w.1 1 (freq L k) * Q 0 (msSlice l q.1 q.2 (freq L k)) * u.1 0 q.1 -
              w.1 0 (freq L k) * conj (Q 1 (msSlice l q.1 q.2 (freq L k))) * u.1 1 q.1) *
            conj (v.2 (-q.2))) (freq L p.1, freq L p.2)) := by
  simp only [latCrossTri, latRestrict, freq_neg, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_pow]

/-- **The trilinear quadrature error** for function triples: if `u⁰, u¹, u^×` are bounded by `a`
and `a`-Lipschitz, `v^×` is bounded by `b` and `b`-Lipschitz, `w⁰, w¹, w^×` are bounded by `c`, and
`u, v^×` vanish outside `B_R(0)`, then for `L ≥ L₀ > 0` every component of
`𝓑_L(u|, v|, w|)(k) - 𝓑(u, v, w)(k/L)` is at most `C₀ a b c / L`; `C₀` depends only on `Q`,
`R`, `d` and `L₀`. -/
theorem latTri_restrict_sub_le (Q : Fin 2 → Multiplier d)
    (hQlip : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p) {R : ℝ} (hR : 0 ≤ R) {L₀ : ℝ}
    (hL₀ : 0 < L₀) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ (u v w : EffFun d) (a b c : ℝ≥0),
      (∀ η, BddLip (u.1 η) a a) → BddLip u.2 a a → BddLip v.2 b b →
      (∀ η ξ, ‖w.1 η ξ‖ ≤ c) → (∀ ξ, ‖w.2 ξ‖ ≤ c) →
      (∀ η x, R ^ 2 < sqNorm x → u.1 η x = 0) → (∀ x, R ^ 2 < sqNorm x → u.2 x = 0) →
      (∀ x, R ^ 2 < sqNorm x → v.2 x = 0) → ∀ k : Fin d → ℤ,
        (∀ η, ‖latDiagTri L Q η (latRestrict L u.1 u.2) (latRestrict L v.1 v.2)
            (latRestrict L w.1 w.2) k - effDiagTri Q η u v w (freq L k)‖ ≤ C₀ * a * b * c / L) ∧
        ‖latCrossTri L Q (latRestrict L u.1 u.2) (latRestrict L v.1 v.2)
            (latRestrict L w.1 w.2) k - effCrossTri Q u v w (freq L k)‖ ≤ C₀ * a * b * c / L := by
  choose KQ hKQ using hQlip
  set BQ : ℝ≥0 := ‖Q 0‖₊ + ‖Q 1‖₊ with hBQ
  set KQs : ℝ≥0 := KQ 0 + KQ 1 with hKQs
  set C : ℝ := (2 * R + 5 / L₀) ^ (2 * d) / 2 with hC
  have hC0 : 0 ≤ C := by positivity
  set S : ℝ := 2 * (BQ : ℝ) + KQs with hS
  have hS0 : 0 ≤ S := by positivity
  refine ⟨12 * C * S, by positivity, fun L hL u v w a b c hu hux hvx hw1 hw2 hus hux0 hvx0 k ↦ ?_⟩
  have hLpos : 0 < L := lt_of_lt_of_le hL₀ hL
  -- the quadrature error for a Lipschitz kernel supported in `B_R × B_R`
  have hq : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f : (Fin d → ℝ) × (Fin d → ℝ) → E) (K : ℝ≥0), LipschitzWith K f →
      (∀ p : (Fin d → ℝ) × (Fin d → ℝ), R ^ 2 < sqNorm p.1 ∨ R ^ 2 < sqNorm p.2 → f p = 0) →
      ‖(L ^ (2 * d))⁻¹ • (∑' p : (Fin d → ℤ) × (Fin d → ℤ), f (freq L p.1, freq L p.2)) -
        ∫ p, f p‖ ≤ C * K / L := by
    intro E _ _ _ f K hf hs
    refine (dcAux_quad_of_le hL₀ hL hf hR hs).trans (le_of_eq ?_)
    rw [hC]
    field_simp
  -- the factors
  have hBQη : ∀ η, ‖Q η‖₊ ≤ BQ := by
    intro η; fin_cases η
    · exact le_self_add
    · exact le_add_self
  have hKQη : ∀ η, KQ η ≤ KQs := by
    intro η; fin_cases η
    · exact le_self_add
    · exact le_add_self
  have fQ : ∀ (η : Fin 2) (l : Fin 6) (ξ : Fin d → ℝ),
      BddLip (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ Q η (msSlice l p.1 p.2 ξ)) BQ KQs := by
    intro η l ξ
    have h : BddLip (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ Q η (msSlice l p.1 p.2 ξ))
        ‖Q η‖₊ (KQ η * 1) :=
      ⟨fun p ↦ (Q η).norm_coe_le_norm _, (hKQ η).comp (dcAux_lipschitzWith_msSlice l ξ)⟩
    exact h.mono (hBQη η) (by rw [mul_one]; exact hKQη η)
  have fQc : ∀ (l : Fin 6) (ξ : Fin d → ℝ),
      BddLip (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ conj (Q 1 (msSlice l p.1 p.2 ξ))) BQ KQs :=
    fun l ξ ↦ (fQ 1 l ξ).cconj
  have fQd : ∀ (l : Fin 6) (ξ : Fin d → ℝ),
      BddLip (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
        Q 0 (msSlice l p.1 p.2 ξ) - conj (Q 1 (msSlice l p.1 p.2 ξ))) BQ KQs := by
    intro l ξ
    have h0 : BddLip (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ Q 0 (msSlice l p.1 p.2 ξ))
        ‖Q 0‖₊ (KQ 0 * 1) :=
      ⟨fun p ↦ (Q 0).norm_coe_le_norm _, (hKQ 0).comp (dcAux_lipschitzWith_msSlice l ξ)⟩
    have h1 : BddLip (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ Q 1 (msSlice l p.1 p.2 ξ))
        ‖Q 1‖₊ (KQ 1 * 1) :=
      ⟨fun p ↦ (Q 1).norm_coe_le_norm _, (hKQ 1).comp (dcAux_lipschitzWith_msSlice l ξ)⟩
    exact (h0.sub h1.cconj).mono le_rfl (by simp only [mul_one]; exact le_rfl)
  have fa : ∀ η, BddLip (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ u.1 η p.1) a a := fun η ↦
    ((hu η).comp dcAux_lip_fst).mono le_rfl (by rw [mul_one])
  have fc1 : ∀ η, BddLip (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ conj (crossOrient η u.2 (-p.1)))
      a a := fun η ↦
    (((dcAux_bddLip_crossOrient η hux).comp dcAux_lip_neg_fst).cconj).mono le_rfl
      (by rw [mul_one])
  have fc2 : ∀ η, BddLip (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ conj (crossOrient η v.2 (-p.2)))
      b b := fun η ↦
    (((dcAux_bddLip_crossOrient η hvx).comp dcAux_lip_neg_snd).cconj).mono le_rfl
      (by rw [mul_one])
  have fx1 : BddLip (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ conj (u.2 (-p.1))) a a := by
    simpa [crossOrient] using fc1 0
  have fx2 : BddLip (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ conj (v.2 (-p.2))) b b := by
    simpa [crossOrient] using fc2 0
  have fconst : ∀ z : ℂ, ‖z‖ ≤ c → BddLip (fun _ : (Fin d → ℝ) × (Fin d → ℝ) ↦ z) c 0 :=
    fun z hz ↦ BddLip.const z hz
  -- vanishing of the kernels outside `B_R × B_R`
  have hc0 : ∀ η x, R ^ 2 < sqNorm x → crossOrient η u.2 (-x) = 0 := by
    intro η x hx
    unfold crossOrient
    split_ifs <;> simp [hux0 _ (dcAux_sqNorm_neg hx)]
  have hv0 : ∀ η x, R ^ 2 < sqNorm x → crossOrient η v.2 (-x) = 0 := by
    intro η x hx
    unfold crossOrient
    split_ifs <;> simp [hvx0 _ (dcAux_sqNorm_neg hx)]
  have hux1 : ∀ x, R ^ 2 < sqNorm x → u.2 (-x) = 0 := fun x hx ↦ hux0 _ (dcAux_sqNorm_neg hx)
  have hvx1 : ∀ x, R ^ 2 < sqNorm x → v.2 (-x) = 0 := fun x hx ↦ hvx0 _ (dcAux_sqNorm_neg hx)
  have hBξ : ∀ η (ξ : Fin d → ℝ), ‖conj (crossOrient η w.2 ξ)‖ ≤ c := fun η ξ ↦ by
    rw [Complex.norm_conj]
    unfold crossOrient
    split_ifs
    · exact hw2 ξ
    · rw [Complex.norm_conj]; exact hw2 ξ
  -- the Lipschitz constants of the three kernel shapes
  have hK3 : ∀ (B₁ K₁ : ℝ≥0), B₁ ≤ BQ → K₁ ≤ KQs →
      B₁ * a * b + (B₁ * a + K₁ * a) * b ≤ (2 * BQ + KQs) * a * b := by
    intro B₁ K₁ hB hK
    calc B₁ * a * b + (B₁ * a + K₁ * a) * b = (2 * B₁ + K₁) * a * b := by ring
      _ ≤ (2 * BQ + KQs) * a * b := by gcongr
  have hS' : ((2 * BQ + KQs : ℝ≥0) : ℝ) = S := by rw [hS]; push_cast; ring
  have ha0 : (0 : ℝ) ≤ a := a.2
  have hb0 : (0 : ℝ) ≤ b := b.2
  have hcc0 : (0 : ℝ) ≤ c := c.2
  have hCL : 0 ≤ C / L := div_nonneg hC0 hLpos.le
  refine ⟨fun η ↦ ?_, ?_⟩
  · -- the diagonal components
    rw [latDiagTri_restrict3]
    unfold effDiagTri
    refine (dcAux_norm_sub_sums _ _ _ _ _ _ _ (α := c * (C * (S * a * b) / L))
      (β := C * (c * (S * a * b)) / L) ?_ ?_).trans ?_
    · intro l _
      rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul (hw1 η _) ?_ (abs_nonneg _) hcc0
      have hb := ((fQ η l (freq L k)).mul (fc1 η)).mul (fc2 η)
      have h := hq _ _ (dcAux_lipschitzWith_im hb.2) fun p hp ↦ by
        rcases hp with h | h
        · simp [hc0 η _ h]
        · simp [hv0 η _ h]
      rw [smul_eq_mul, Real.norm_eq_abs] at h
      refine h.trans ?_
      have hKle := hK3 BQ KQs le_rfl le_rfl
      have : ((BQ * a * b + (BQ * a + KQs * a) * b : ℝ≥0) : ℝ) ≤ S * a * b := by
        rw [← hS']
        exact_mod_cast hKle
      gcongr
    · intro l _
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hb := (((fconst _ (hBξ η (freq L k))).mul (fQ η l (freq L k))).mul (fa η)).mul
        (fc2 η)
      have h := hq _ _ (dcAux_lipschitzWith_im hb.2) fun p hp ↦ by
        rcases hp with h | h
        · simp [hus η _ h]
        · simp [hv0 η _ h]
      rw [smul_eq_mul, Real.norm_eq_abs] at h
      refine h.trans ?_
      have : ((c * BQ * a * b + (c * BQ * a + (c * KQs + 0 * BQ) * a) * b : ℝ≥0) : ℝ) ≤
          c * (S * a * b) := by
        rw [← hS']
        have e : c * BQ * a * b + (c * BQ * a + (c * KQs + 0 * BQ) * a) * b =
            c * ((2 * BQ + KQs) * a * b) := by ring
        rw [e]
        push_cast
        exact le_rfl
      gcongr
    · have h2 : (({0, 1} : Finset (Fin 6)).card : ℝ) = 2 := by rfl
      have h4 : (({2, 3, 4, 5} : Finset (Fin 6)).card : ℝ) = 4 := by rfl
      rw [h2, h4]
      have hn : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [hn]
      have e : 2 * (2 * (↑c * (C * (S * ↑a * ↑b) / L)) + 4 * (C * (↑c * (S * ↑a * ↑b)) / L)) =
          12 * C * S * a * b * c / L := by ring
      rw [e]
  · -- the cross component
    rw [latCrossTri_restrict3]
    unfold effCrossTri
    refine (dcAux_norm_sub_sums _ _ _ _ _ _ _ (α := c * (C * (S * a * b) / L))
      (β := C * (2 * c * (S * a * b)) / L) ?_ ?_).trans ?_
    · intro l _
      rw [← mul_sub, norm_mul]
      refine mul_le_mul (hw2 _) ?_ (norm_nonneg _) hcc0
      have hb := ((fQd l (freq L k)).mul fx1).mul fx2
      refine (hq _ _ hb.2 fun p hp ↦ ?_).trans ?_
      · rcases hp with h | h
        · simp [hux1 _ h]
        · simp [hvx1 _ h]
      · have : ((BQ * a * b + (BQ * a + KQs * a) * b : ℝ≥0) : ℝ) ≤ S * a * b := by
          rw [← hS']
          exact_mod_cast hK3 BQ KQs le_rfl le_rfl
        gcongr
    · intro l _
      have hb := ((((fconst _ (hw1 1 (freq L k))).mul (fQ 0 l (freq L k))).mul (fa 0)).sub
        (((fconst _ (hw1 0 (freq L k))).mul (fQc l (freq L k))).mul (fa 1))).mul fx2
      refine (hq _ _ hb.2 fun p hp ↦ ?_).trans ?_
      · rcases hp with h | h
        · simp [hus 0 _ h, hus 1 _ h]
        · simp [hvx1 _ h]
      · have : (((c * BQ * a + c * BQ * a) * b +
            ((c * BQ * a + (c * KQs + 0 * BQ) * a) + (c * BQ * a + (c * KQs + 0 * BQ) * a)) * b :
              ℝ≥0) : ℝ) ≤ 2 * c * (S * a * b) := by
          rw [← hS']
          have e : (c * BQ * a + c * BQ * a) * b +
              ((c * BQ * a + (c * KQs + 0 * BQ) * a) + (c * BQ * a + (c * KQs + 0 * BQ) * a)) * b =
              2 * c * ((2 * BQ + KQs) * a * b) := by ring
          rw [e]
          push_cast
          exact le_rfl
        gcongr
    · have h2 : (({0, 1} : Finset (Fin 6)).card : ℝ) = 2 := by rfl
      have h4 : (({2, 3, 4, 5} : Finset (Fin 6)).card : ℝ) = 4 := by rfl
      rw [h2, h4, norm_neg, Complex.norm_I, one_mul]
      have e1 : 2 * (↑c * (C * (S * ↑a * ↑b) / L)) + 4 * (C * (2 * ↑c * (S * ↑a * ↑b)) / L) =
          10 * (C * S * a * b * c) / L := by ring
      have e2 : 12 * C * S * (a : ℝ) * b * c / L = 12 * (C * S * a * b * c) / L := by ring
      rw [e1, e2]
      have h0 : 0 ≤ C * S * a * b * c := by positivity
      exact div_le_div_of_nonneg_right (by linarith) hLpos.le

/-- The quadrature error on `B³` for box sizes `L ≥ L₀ > 0`, with a nonnegative constant
depending only on `Q`, `R`, `d` and `L₀`. -/
theorem effTri_quadrature_aux_of_le (Q : Fin 2 → Multiplier d)
    (hQ : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p) {R : ℝ} (hR : 0 ≤ R) {L₀ : ℝ}
    (hL₀ : 0 < L₀) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ u v w : EffSpace d,
      (∀ ξ, R ^ 2 < sqNorm ξ → (∀ η, u.1 η ξ = 0) ∧ u.2 ξ = 0) →
      (∀ ξ, R ^ 2 < sqNorm ξ → (∀ η, v.1 η ξ = 0) ∧ v.2 ξ = 0) →
      ∀ k : Fin d → ℤ,
        (∀ η, ‖(latTri L Q (effRestrict L u) (effRestrict L v) (effRestrict L w)).1 η k -
            (effTri Q hQ u v w).1 η (freq L k)‖ ≤ Λ / L * (‖u‖ * ‖v‖ * ‖w‖)) ∧
        ‖(latTri L Q (effRestrict L u) (effRestrict L v) (effRestrict L w)).2 k -
            (effTri Q hQ u v w).2 (freq L k)‖ ≤ Λ / L * (‖u‖ * ‖v‖ * ‖w‖) := by
  obtain ⟨C₀, hC₀, hC⟩ := latTri_restrict_sub_le Q hQ hR hL₀
  refine ⟨C₀, hC₀, fun L hL u v w hu hv k ↦ ?_⟩
  have hb : ∀ x : EffSpace d, (∀ η, BddLip (x.toFun.1 η) ‖x‖₊ ‖x‖₊) ∧
      BddLip x.toFun.2 ‖x‖₊ ‖x‖₊ := by
    intro x
    refine ⟨fun η ↦ ⟨fun ξ ↦ ?_, ?_⟩, ⟨fun ξ ↦ ?_, ?_⟩⟩
    · exact (BSpace.norm_apply_le _ ξ).trans (effAux_norm_fst_le x η)
    · exact (BSpace.lipschitzWith (x.1 η)).weaken (effAux_norm_fst_le x η)
    · exact (BSpace.norm_apply_le _ ξ).trans (norm_snd_le x)
    · exact (BSpace.lipschitzWith x.2).weaken (norm_snd_le x)
  have h := hC L hL u.toFun v.toFun w.toFun ‖u‖₊ ‖v‖₊ ‖w‖₊ (hb u).1 (hb u).2 (hb v).2
    (fun η ξ ↦ (hb w).1 η |>.1 ξ) (fun ξ ↦ (hb w).2.1 ξ) (fun η x hx ↦ (hu x hx).1 η)
    (fun x hx ↦ (hu x hx).2) (fun x hx ↦ (hv x hx).2) k
  have e : ∀ x : ℝ, x * ‖u‖ * ‖v‖ * ‖w‖ / L = x / L * (‖u‖ * ‖v‖ * ‖w‖) := fun x ↦ by ring
  simp only [coe_nnnorm] at h
  refine ⟨fun η ↦ ?_, ?_⟩
  · rw [← e]
    exact (h.1 η)
  · rw [← e]
    exact h.2

/-- The quadrature error on `B³` for box sizes `L ≥ 1`, with a nonnegative constant (used in
`order_by_order_convergence`). -/
theorem effTri_quadrature_aux (Q : Fin 2 → Multiplier d)
    (hQ : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p) {R : ℝ} (hR : 0 ≤ R) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ L : ℝ, 1 ≤ L → ∀ u v w : EffSpace d,
      (∀ ξ, R ^ 2 < sqNorm ξ → (∀ η, u.1 η ξ = 0) ∧ u.2 ξ = 0) →
      (∀ ξ, R ^ 2 < sqNorm ξ → (∀ η, v.1 η ξ = 0) ∧ v.2 ξ = 0) →
      ∀ k : Fin d → ℤ,
        (∀ η, ‖(latTri L Q (effRestrict L u) (effRestrict L v) (effRestrict L w)).1 η k -
            (effTri Q hQ u v w).1 η (freq L k)‖ ≤ Λ / L * (‖u‖ * ‖v‖ * ‖w‖)) ∧
        ‖(latTri L Q (effRestrict L u) (effRestrict L v) (effRestrict L w)).2 k -
            (effTri Q hQ u v w).2 (freq L k)‖ ≤ Λ / L * (‖u‖ * ‖v‖ * ‖w‖) :=
  effTri_quadrature_aux_of_le Q hQ hR one_pos

/-- **Eq. (5.15)**, in the library's convention: there is `Λ < ∞` (depending only on `Q`, `R` and
`d`) such that for every box size `L ≥ 1` of the paper, i.e. `1 ≤ 2πL` at the library's box `L`,
all `u, v, w ∈ X_eff` with `u, v` supported in `B_R(0)`, and every `k ∈ ℤ_L^d`,
`|𝓑_L(u,v,w)(k) - 𝓑(u,v,w)(k)| ≤ (Λ/L) ‖u‖_{X_eff} ‖v‖_{X_eff} ‖w‖_{X_eff}` componentwise.
Here `𝓑_L(u,v,w)` is `latTri` on the lattice restrictions `effRestrict L u` etc. and `k` has
momentum `freq L k`.

The statement needs a lower bound on the box size: the display sits in a proof "for sufficiently
large `L`", and it fails as `L → 0`, where `L^{-2d} ∑` is of order `L^{-2d}`. The bound holds on
all of `B³` (no real-valuedness needed), and the support of `w` is not needed. -/
theorem order_by_order_cubic_quadrature_error (Q : Fin 2 → Multiplier d)
    (hQ : ∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p) {R : ℝ} (hR : 0 ≤ R) :
    ∃ Λ : ℝ, ∀ L : ℝ, 1 ≤ 2 * Real.pi * L → ∀ u v w : EffSpace d,
      (∀ ξ, R ^ 2 < sqNorm ξ → (∀ η, u.1 η ξ = 0) ∧ u.2 ξ = 0) →
      (∀ ξ, R ^ 2 < sqNorm ξ → (∀ η, v.1 η ξ = 0) ∧ v.2 ξ = 0) →
      ∀ k : Fin d → ℤ,
        (∀ η, ‖(latTri L Q (effRestrict L u) (effRestrict L v) (effRestrict L w)).1 η k -
            (effTri Q hQ u v w).1 η (freq L k)‖ ≤ Λ / L * (‖u‖ * ‖v‖ * ‖w‖)) ∧
        ‖(latTri L Q (effRestrict L u) (effRestrict L v) (effRestrict L w)).2 k -
            (effTri Q hQ u v w).2 (freq L k)‖ ≤ Λ / L * (‖u‖ * ‖v‖ * ‖w‖) := by
  obtain ⟨Λ, -, h⟩ :=
    effTri_quadrature_aux_of_le Q hQ hR (L₀ := 1 / (2 * Real.pi)) (by positivity)
  refine ⟨Λ, fun L hL ↦ h L ?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith

end WaveTurbulence
