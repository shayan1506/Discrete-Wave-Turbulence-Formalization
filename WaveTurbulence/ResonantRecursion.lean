/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.ResonantVolume

/-!
# The signed resonant recursion

`signed_resonant_recursion`: the recursion for the fully resonant coefficients
`ρ_{L,n}^{(η,η'),ι}` over all root configurations `(τ, j)`, the first step of the proof of
Proposition 5.4. It is obtained directly from the couples, without ternary trees:

* `J_C(ε^{-1}t, k) = P_C(t) \tilde J_C(k)` with `P_C(t) = |I_C(t)|` (as in the proof of
  Lemma 5.3), and `P_C(t) = ∫₀ᵗ ∑_τ (τ-side term)`, the time decomposition eq. (5.11);
* the τ-side term vanishes unless the τ-root is a node, and the couples branching at `τ` are
  exactly the gluings of Lemma 5.2 (`sum_side_resonantFinset`);
* for a glued couple the side term is `∏_m P_{C_m}` and `\tilde J` factorizes (eq. (5.5)).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal ComplexConjugate
open MeasureTheory Filter Topology Set

set_option autoImplicit false

namespace WaveTurbulence

open LabelledTree Torus ResGlue

namespace Couple

variable {d : ℕ}

theorem card_node_of_mem_resonantFinset {n : ℕ} {ι ι' : ℤˣ} {η η' : Fin 2} {C : Couple}
    (hC : C ∈ resonantFinset d n ι ι' η η') : Fintype.card C.Node = n := by
  obtain ⟨⟨n₁, hn₁, hCm⟩, -⟩ := mem_resonantFinset.mp hC
  rw [card_node_of_mem_coupleFinset (mem_coupleFinset.mpr hCm)]
  omega

theorem coupleTerm_eq_of_mem_resonantFinset {n : ℕ} {ι ι' : ℤˣ} {η η' : Fin 2} {C : Couple}
    (hC : C ∈ resonantFinset d n ι ι' η η') (ε L : ℝ) (Q : Fin 2 → Multiplier d)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {s : ℝ} (hs : 0 ≤ s) (k : Fin d → ℤ) :
    C.coupleTerm ε L Q M s k = (C.volPoly s : ℂ) * C.resCoeff L Q M k := by
  obtain ⟨⟨n₁, -, hCm⟩, hres⟩ := mem_resonantFinset.mp hC
  exact C.coupleTerm_eq_volPoly_mul_resCoeff hCm hres ε L Q M hs k

instance (C : Couple) (τ : Bool) : Decidable (C.SideIsNode τ) :=
  inferInstanceAs (Decidable (0 < (bif τ then C.T' else C.T).numNodes))

theorem continuous_volPoly (C : Couple) : Continuous C.volPoly :=
  C.T.continuous_volPoly.mul C.T'.continuous_volPoly

theorem continuous_sideTerm (C : Couple) (τ : Bool) : Continuous (C.sideTerm τ) := by
  cases τ
  · exact C.T.continuous_volPolyDeriv.mul C.T'.continuous_volPoly
  · exact C.T.continuous_volPoly.mul C.T'.continuous_volPolyDeriv

theorem sideTerm_eq_zero_of_not (C : Couple) {τ : Bool} (h : ¬C.SideIsNode τ) (s : ℝ) :
    C.sideTerm τ s = 0 := by
  cases τ
  · have h0 : C.T.numNodes = 0 := by
      simp only [SideIsNode, Bool.cond_false, not_lt, Nat.le_zero] at h
      exact h
    cases hT : C.T with
    | leaf ι η =>
      change C.T.volPolyDeriv s * C.T'.volPoly s = 0
      rw [hT]
      exact zero_mul _
    | node ι η T₀ T₁ T₂ T₃ T₄ =>
      rw [hT] at h0
      simp [numNodes] at h0
  · have h0 : C.T'.numNodes = 0 := by
      simp only [SideIsNode, Bool.cond_true, not_lt, Nat.le_zero] at h
      exact h
    cases hT : C.T' with
    | leaf ι η =>
      change C.T.volPoly s * C.T'.volPolyDeriv s = 0
      rw [hT]
      exact mul_zero _
    | node ι η T₀ T₁ T₂ T₃ T₄ =>
      rw [hT] at h0
      simp [numNodes] at h0

theorem resCoeff_neg_eq_zero {L R : ℝ} (hL : 0 < L) {Q : Fin 2 → Multiplier d}
    {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ} (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    {C : Couple} {a : Fin d → ℤ}
    (ha : a ∉ (C.ballDeco L d R).image fun κ ↦ C.nodeWaveRight κ []) :
    C.resCoeff L Q M (-a) = 0 := by
  rw [C.resCoeff_eq_resFinSum hL hM, Couple.resFinSum_eq_zero (by rwa [neg_neg]), mul_zero]

end Couple

/-- The subcouple classes of the table eq. (5.1). -/
abbrev subRes (d : ℕ) (τ : Bool) (ι : ℤˣ) (η η' : Fin 2) (j : Fin 6) (p : Fin 3 → ℕ)
    (i : Fin 3) : Finset Couple :=
  resonantFinset d (p i) (rootSign τ ι) (-rootSign τ ι)
    (subColours j (rootColour τ η η') (otherColour τ η η') i).1
    (subColours j (rootColour τ η η') (otherColour τ η η') i).2

theorem fin3_eq_vec (C : Fin 3 → Couple) : ![C 0, C 1, C 2] = C := by
  funext i
  fin_cases i <;> rfl

/-- **Lemma 5.2 as a reindexing of finite sums**: the couples of `Res_{n+1}(ι, η, η')` branching
at `τ` are the gluings of triples of the classes of the table eq. (5.1). -/
theorem sum_side_resonantFinset {d : ℕ} (hd : 0 < d) (n : ℕ) (ι : ℤˣ) (η η' : Fin 2)
    (τ : Bool) (F : Couple → ℂ) :
    ∑ C ∈ (resonantFinset d (n + 1) ι (-ι) η η').filter (fun C ↦ C.SideIsNode τ), F C =
      ∑ j : Fin 6, ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n,
        ∑ x ∈ subRes d τ ι η η' j p 0 ×ˢ (subRes d τ ι η η' j p 1 ×ˢ subRes d τ ι η η' j p 2),
          F (resGlue τ ι η η' j ![x.1, x.2.1, x.2.2]) := by
  classical
  obtain ⟨hglue, hsplit⟩ := all_types_of_resonant_nodes hd n ι η η' τ
  have hsig : ∀ G : Fin 6 → (Fin 3 → ℕ) → Couple × Couple × Couple → ℂ,
      ∑ j : Fin 6, ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n,
        ∑ x ∈ subRes d τ ι η η' j p 0 ×ˢ (subRes d τ ι η η' j p 1 ×ˢ subRes d τ ι η η' j p 2),
          G j p x =
      ∑ y ∈ Finset.univ.sigma fun j : Fin 6 ↦ (Finset.Nat.antidiagonalTuple 3 n).sigma fun p ↦
          subRes d τ ι η η' j p 0 ×ˢ (subRes d τ ι η η' j p 1 ×ˢ subRes d τ ι η η' j p 2),
        G y.1 y.2.1 y.2.2 := by
    intro G
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_sigma]
  rw [hsig fun j _ x ↦ F (resGlue τ ι η η' j ![x.1, x.2.1, x.2.2])]
  -- the memberships of an index
  have hmem : ∀ y ∈ Finset.univ.sigma fun j : Fin 6 ↦ (Finset.Nat.antidiagonalTuple 3 n).sigma
      fun p ↦ subRes d τ ι η η' j p 0 ×ˢ (subRes d τ ι η η' j p 1 ×ˢ subRes d τ ι η η' j p 2),
      y.2.1 0 + y.2.1 1 + y.2.1 2 = n ∧
        ∀ i, ![y.2.2.1, y.2.2.2.1, y.2.2.2.2] i ∈ subRes d τ ι η η' y.1 y.2.1 i := by
    rintro ⟨j, p, x⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three] at hy
    refine ⟨hy.1, fun i ↦ ?_⟩
    fin_cases i
    · exact hy.2.1
    · exact hy.2.2.1
    · exact hy.2.2.2
  symm
  refine Finset.sum_bij (fun y _ ↦ resGlue τ ι η η' y.1 ![y.2.2.1, y.2.2.2.1, y.2.2.2.2])
    (fun y hy ↦ ?_) (fun y₁ hy₁ y₂ hy₂ h ↦ ?_) (fun C hC ↦ ?_) fun _ _ ↦ rfl
  · obtain ⟨hs, hi⟩ := hmem y hy
    obtain ⟨h1, h2⟩ := hglue y.1 _ y.2.1 hs hi
    exact Finset.mem_filter.mpr ⟨h1, h2⟩
  · obtain ⟨hs₁, hi₁⟩ := hmem y₁ hy₁
    obtain ⟨hs₂, hi₂⟩ := hmem y₂ hy₂
    obtain ⟨hC, hside⟩ := hglue y₂.1 _ y₂.2.1 hs₂ hi₂
    have hu := (hsplit _ hC hside).unique
      (y₁ := (y₁.1, ![y₁.2.2.1, y₁.2.2.2.1, y₁.2.2.2.2])) (y₂ := (y₂.1, ![y₂.2.2.1, y₂.2.2.2.1,
        y₂.2.2.2.2])) ⟨⟨y₁.2.1, hs₁, hi₁⟩, h⟩ ⟨⟨y₂.2.1, hs₂, hi₂⟩, rfl⟩
    obtain ⟨j₁, p₁, x₁⟩ := y₁
    obtain ⟨j₂, p₂, x₂⟩ := y₂
    dsimp only at hi₁ hi₂ hu
    simp only [Prod.mk.injEq] at hu
    obtain ⟨rfl, hx⟩ := hu
    have e0 : x₁.1 = x₂.1 := congrFun hx 0
    have e1 : x₁.2.1 = x₂.2.1 := congrFun hx 1
    have e2 : x₁.2.2 = x₂.2.2 := congrFun hx 2
    have hp : p₁ = p₂ := funext fun i ↦
      (Couple.card_node_of_mem_resonantFinset (hi₁ i)).symm.trans
        ((congrArg (fun C : Couple ↦ Fintype.card C.Node) (congrFun hx i)).trans
          (Couple.card_node_of_mem_resonantFinset (hi₂ i)))
    subst hp
    obtain ⟨a₁, b₁, c₁⟩ := x₁
    obtain ⟨a₂, b₂, c₂⟩ := x₂
    dsimp only at e0 e1 e2
    subst e0 e1 e2
    rfl
  · obtain ⟨hC, hside⟩ := Finset.mem_filter.mp hC
    obtain ⟨⟨j, C'⟩, ⟨m, hm, hmem'⟩, heq⟩ := (hsplit C hC hside).exists
    refine ⟨⟨j, m, (C' 0, C' 1, C' 2)⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three]
      exact ⟨hm, hmem' 0, hmem' 1, hmem' 2⟩
    · change resGlue τ ι η η' j ![C' 0, C' 1, C' 2] = C
      rw [fin3_eq_vec]
      exact heq

theorem prod_three_sums {α β γ : Type*} (A : Finset α) (B : Finset β) (G : Finset γ)
    (f : α → ℂ) (g : β → ℂ) (h : γ → ℂ) (c : ℂ) :
    c * (∑ a ∈ A, f a) * (∑ b ∈ B, g b) * (∑ x ∈ G, h x) =
      ∑ x ∈ A ×ˢ (B ×ˢ G), c * f x.1 * g x.2.1 * h x.2.2 := by
  have e : c * (∑ a ∈ A, f a) * (∑ b ∈ B, g b) * (∑ x ∈ G, h x) =
      c * ((∑ a ∈ A, f a) * ((∑ b ∈ B, g b) * (∑ x ∈ G, h x))) := by ring
  rw [e, Finset.sum_mul_sum B G, Finset.sum_mul_sum A B, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

section Integrand

variable {d : ℕ} {L : ℝ} (hL : 0 < L) (ε : ℝ) (Q : Fin 2 → Multiplier d)
  (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {R : ℝ}
  (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)

include hL hM in
/-- The `q`-series of a triple of subcouples has finite support. -/
theorem summable_triple (g : (Fin d → ℤ) × (Fin d → ℤ) → ℂ) (a b c : ℂ) (C₀ C₁ C₂ : Couple)
    (k : Fin d → ℤ) :
    Summable fun q : (Fin d → ℤ) × (Fin d → ℤ) ↦
      g q * (a * C₀.resCoeff L Q M (-q.1)) * (b * C₁.resCoeff L Q M (-q.2)) *
        (c * C₂.resCoeff L Q M k) := by
  classical
  refine summable_of_ne_finset_zero (s := ((C₀.ballDeco L d R).image fun κ ↦
    C₀.nodeWaveRight κ []) ×ˢ ((C₁.ballDeco L d R).image fun κ ↦ C₁.nodeWaveRight κ []))
    fun q hq ↦ ?_
  rw [Finset.mem_product, not_and_or] at hq
  rcases hq with h | h
  · rw [Couple.resCoeff_neg_eq_zero hL hM h]
    ring
  · rw [Couple.resCoeff_neg_eq_zero hL hM h]
    ring

include hL hM in
/-- The integrand of the recursion, expanded over triples of subcouples (for `s ≥ 0`). -/
theorem tsum_triple_expand (τ : Bool) (ι : ℤˣ) (η η' : Fin 2) (j : Fin 6) (p : Fin 3 → ℕ)
    (k : Fin d → ℤ) {s : ℝ} (hs : 0 ≤ s) :
    ∑' q : (Fin d → ℤ) × (Fin d → ℤ),
        signedMultiplier (Q (rootColour τ η η')) (rootSign τ ι)
            (fun i ↦ freq L (resSlots j q.1 q.2 (kStar τ k) i)) *
          resonantCoeff d ε L Q M (p 0) (rootSign τ ι)
            (subColours j (rootColour τ η η') (otherColour τ η η') 0).1
            (subColours j (rootColour τ η η') (otherColour τ η η') 0).2 s (-q.1) *
          resonantCoeff d ε L Q M (p 1) (rootSign τ ι)
            (subColours j (rootColour τ η η') (otherColour τ η η') 1).1
            (subColours j (rootColour τ η η') (otherColour τ η η') 1).2 s (-q.2) *
          resonantCoeff d ε L Q M (p 2) (rootSign τ ι)
            (subColours j (rootColour τ η η') (otherColour τ η η') 2).1
            (subColours j (rootColour τ η η') (otherColour τ η η') 2).2 s (kStar τ k) =
      ∑ x ∈ subRes d τ ι η η' j p 0 ×ˢ (subRes d τ ι η η' j p 1 ×ˢ subRes d τ ι η η' j p 2),
        ((x.1.volPoly s * x.2.1.volPoly s * x.2.2.volPoly s : ℝ) : ℂ) *
          ∑' q : (Fin d → ℤ) × (Fin d → ℤ),
            signedMultiplier (Q (rootColour τ η η')) (rootSign τ ι)
                (fun i ↦ freq L (resSlots j q.1 q.2 (kStar τ k) i)) *
              x.1.resCoeff L Q M (-q.1) * x.2.1.resCoeff L Q M (-q.2) *
              x.2.2.resCoeff L Q M (kStar τ k) := by
  classical
  have hrc : ∀ (i : Fin 3) (k' : Fin d → ℤ),
      resonantCoeff d ε L Q M (p i) (rootSign τ ι)
        (subColours j (rootColour τ η η') (otherColour τ η η') i).1
        (subColours j (rootColour τ η η') (otherColour τ η η') i).2 s k' =
      ∑ C ∈ subRes d τ ι η η' j p i, (C.volPoly s : ℂ) * C.resCoeff L Q M k' := fun i k' ↦
    Finset.sum_congr rfl fun C hC ↦ Couple.coupleTerm_eq_of_mem_resonantFinset hC ε L Q M hs k'
  simp only [hrc]
  simp only [prod_three_sums]
  rw [Summable.tsum_finsetSum fun x _ ↦ summable_triple hL Q M hM _ _ _ _ _ _ _ _]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun q ↦ ?_
  push_cast
  ring

end Integrand

/-- **Signed resonant recursion**: `ρ_{L,n+1}^{(η,η'),ι}(t,k)` is a sum over the root
configurations `(τ, j)` and the orders `p` of the three subcouples of time integrals of products of
lower-order coefficients, as in the proof of Proposition 5.4. It follows from the time
decomposition eq. (5.11), Lemma 5.2 and its converse, and the factorization eq. (5.5); for `d ≥ 1`,
`L > 0`, `M` supported in `B_R`, `t ≥ 0`. -/
theorem signed_resonant_recursion {d : ℕ} (hd : 0 < d) {L : ℝ} (hL : 0 < L) (ε : ℝ)
    (Q : Fin 2 → Multiplier d) (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {R : ℝ}
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) (n : ℕ) (ι : ℤˣ) (η η' : Fin 2) {t : ℝ}
    (ht : 0 ≤ t) (k : Fin d → ℤ) :
    resonantCoeff d ε L Q M (n + 1) ι η η' t k =
      ∑ τ : Bool, ∑ j : Fin 6, ∑ p ∈ Finset.Nat.antidiagonalTuple 3 n,
        -Complex.I * ((rootSign τ ι : ℤ) : ℂ) * ((L : ℂ) ^ (2 * d))⁻¹ *
          ∫ s in (0 : ℝ)..t, ∑' q : (Fin d → ℤ) × (Fin d → ℤ),
            signedMultiplier (Q (rootColour τ η η')) (rootSign τ ι)
                (fun i ↦ freq L (resSlots j q.1 q.2 (kStar τ k) i)) *
              resonantCoeff d ε L Q M (p 0) (rootSign τ ι)
                (subColours j (rootColour τ η η') (otherColour τ η η') 0).1
                (subColours j (rootColour τ η η') (otherColour τ η η') 0).2 s (-q.1) *
              resonantCoeff d ε L Q M (p 1) (rootSign τ ι)
                (subColours j (rootColour τ η η') (otherColour τ η η') 1).1
                (subColours j (rootColour τ η η') (otherColour τ η η') 1).2 s (-q.2) *
              resonantCoeff d ε L Q M (p 2) (rootSign τ ι)
                (subColours j (rootColour τ η η') (otherColour τ η η') 2).1
                (subColours j (rootColour τ η η') (otherColour τ η η') 2).2 s (kStar τ k) := by
  classical
  -- the left-hand side: `J_C = P_C \tilde J_C`, eq. (5.11), and the vanishing of the leaf sides
  have hL1 : resonantCoeff d ε L Q M (n + 1) ι η η' t k =
      ∑ τ : Bool, ∑ C ∈ (resonantFinset d (n + 1) ι (-ι) η η').filter
        (fun C ↦ C.SideIsNode τ),
        ((∫ s in (0 : ℝ)..t, C.sideTerm τ s : ℝ) : ℂ) * C.resCoeff L Q M k := by
    unfold resonantCoeff
    have hA : ∑ C ∈ resonantFinset d (n + 1) ι (-ι) η η', C.coupleTerm ε L Q M t k =
        ∑ C ∈ resonantFinset d (n + 1) ι (-ι) η η', ∑ τ : Bool,
          ((∫ s in (0 : ℝ)..t, C.sideTerm τ s : ℝ) : ℂ) * C.resCoeff L Q M k := by
      refine Finset.sum_congr rfl fun C hC ↦ ?_
      rw [Couple.coupleTerm_eq_of_mem_resonantFinset hC ε L Q M ht k,
        C.volPoly_eq_integral_sideTerm (by rw [Couple.card_node_of_mem_resonantFinset hC]; omega),
        intervalIntegral.integral_finsetSum fun τ _ ↦
          (C.continuous_sideTerm τ).intervalIntegrable _ _]
      push_cast
      rw [Finset.sum_mul]
    rw [hA, Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ ↦ (Finset.sum_filter_of_ne fun C _ hne ↦ ?_).symm
    by_contra hside
    apply hne
    have : (fun s ↦ C.sideTerm τ s) = fun _ ↦ 0 := funext (C.sideTerm_eq_zero_of_not hside)
    rw [this, intervalIntegral.integral_zero]
    simp
  rw [hL1]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [sum_side_resonantFinset hd n ι η η' τ]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  have hint := intervalIntegral.integral_congr (μ := volume) (a := 0) (b := t) fun s hs ↦
    tsum_triple_expand hL ε Q M hM τ ι η η' j p k (s := s)
      ((Set.uIcc_of_le ht ▸ hs : s ∈ Set.Icc 0 t).1)
  rw [hint, intervalIntegral.integral_finsetSum, Finset.mul_sum]
  swap
  · intro x _
    exact ((Complex.continuous_ofReal.comp
      ((x.1.continuous_volPoly.mul x.2.1.continuous_volPoly).mul
        x.2.2.continuous_volPoly)).mul continuous_const).intervalIntegrable _ _
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [sideTerm_resGlue, Fin.prod_univ_three]
  rw [(resonant_decoration_factorization_d hL Q M hM) τ ι η η' j _ k,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

end WaveTurbulence
