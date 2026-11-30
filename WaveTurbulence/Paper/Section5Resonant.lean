/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.Paper.Section3Nodes
public import WaveTurbulence.ResonantProps
public import WaveTurbulence.ResonantSymmetry
public import WaveTurbulence.ResonantDiscreteB
public import WaveTurbulence.ResonantPairsUnique

/-!
# Lemmas 5.1–5.3, eq. (5.8) and Proposition 5.4: resonant couples and the discrete recursion

Statements of Sections 5.1–5.2 of the paper, in the library's convention (the torus
`(ℝ/2πLℤ)^d`, frequencies `n/L`, spatial measure `(2π)^{-d}` times Lebesgue measure). Couples,
`ℛ_n(ι,η,η')` (`resonantFinset`, equal to the paper's set by `mem_resonantFinset_iff`),
`ρ_{L,n}^{(η,η'),ι}` (`resonantCoeff`, eq. (5.7)), the triple `ρ_{L,n}` (`resTriple`) and `𝓑_L`
(`latTri`) are the library's.

* `properties_of_resonant_nodes`: Lemma 5.1, including the uniqueness of the carried leaf.
* `resonant_subcouple_decomposition`: Lemma 5.2 (decomposition into resonant subcouples), from
  `all_types_of_resonant_nodes` and `Couple.cancellingPairs_unique`: the configurations `jl`/`jr`
  of the paper's figure of root configurations are the patterns `ResGlue.resPattern j` with side
  `τ`, the subcouples are glued by `resGlue` (equivalently, they are the restrictions of `σ`), the
  table of root colours is `ResGlue.subColours` and the root signs `(ι_*, -ι_*)` are
  `ResGlue.rootSign`.
* `resonant_decoration_factorization`: Lemma 5.3, from `resonant_decoration_factorization_core`;
  the coefficient lookup is `resLookup` (the slices `ζ_{j,ι_*}^{η_*}` of eq. (1.8) at the paper's
  arguments).
* `resonant_signed_reflection_identities`: eq. (5.8), in the paper's form, and the realness of
  `ρ_{L,n}^{(η,η),+}`.
* `resonant_discrete_cubic_recursion`: Proposition 5.4 (discrete cubic recursion), with the
  paper's bound `Λ(Λt)ⁿ`, for every box size `L ≥ 1` of the paper: the recursion and the support
  from `resonant_discrete_cubic_recursion_core`, the bound from `latBound_of_recursion_of_le`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Set

set_option autoImplicit false

namespace WaveTurbulence

open LabelledTree Torus

variable {d : ℕ}

/-! ### Lemma 5.1 (properties of resonant nodes) -/

section ResonantNodes

variable {C : Couple}

/-- For `d ≥ 1` distinct leaves of a couple have distinct momentum maps (`K_C(𝔩) = ±κ(𝔩₊)`, where
`𝔩₊` is the positive leaf of the pair `{𝔩, σ(𝔩)}`). -/
theorem momentum_leafVtx_injective (hd : 0 < d) (C : Couple) :
    Function.Injective fun ℓ : CoupleLeaf C.T C.T' ↦ C.momentum d (C.leafVtx ℓ) := by
  intro ℓ ℓ' h
  simp only [Couple.momentum_leafVtx, Couple.leafMomentum_eq_smul] at h
  have hP : ∀ p : C.PosLeaf,
      (LinearMap.proj p : (C.PosLeaf → Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) ≠ 0 :=
    fun p ↦ (C.linearIndependent_proj d hd).ne_zero p
  by_cases hp : C.posRep ℓ = C.posRep ℓ'
  · rcases Couple.eq_or_eq_σ_of_posRep_eq hp with h' | h'
    · exact h'.symm
    · exfalso
      have hs : (C.sgnUnit ℓ' : ℝ) = -(C.sgnUnit ℓ : ℝ) := by
        rw [h']
        unfold Couple.sgnUnit
        rw [Couple.coupleLeafSign_σ]
        have hne : (-1 : ℤˣ) ≠ 1 := by decide
        rcases C.sign_eq_one_or_neg_one ℓ with h1 | h1
        · simp [h1, hne]
        · simp [h1, hne]
      rw [← hp, Units.smul_def, Units.smul_def, hs] at h
      have h2 : (2 * (C.sgnUnit ℓ : ℝ)) • (LinearMap.proj (C.posRep ℓ) :
          (C.PosLeaf → Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) = 0 := by
        rw [two_mul, add_smul]
        nth_rewrite 1 [h]
        rw [neg_smul, neg_add_cancel]
      rcases smul_eq_zero.mp h2 with h3 | h3
      · have hu : (C.sgnUnit ℓ : ℝ) ≠ 0 := (C.sgnUnit ℓ).ne_zero
        exact hu (by linarith)
      · exact hP _ h3
  · exfalso
    have hinj : Function.Injective fun i ↦ C.posRep (![ℓ, ℓ'] i) := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij hp
      · exact absurd hij.symm hp
      · rfl
    have hli := Couple.linearIndependent_leafMomentum hd ![ℓ, ℓ'] hinj
    have hne := hli.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
    apply hne
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Couple.leafMomentum_eq_smul]
    exact h

/-- The labelling of Definition 3.6 (no sign conditions) is a resonant labelling of the library
for a couple of signed trees: the signs follow from Remark 3.7. -/
theorem isResonantLabelling_of_momentum (hd : 0 < d) {n₁ n₂ : ℕ} {η η' : Fin 2} {ι ι' : ℤˣ}
    (hC : C ∈ couples n₁ n₂ η η' ι ι') {ν : C.Node} {π : Equiv.Perm (Fin 5)}
    (h1 : C.momentum d (C.child ν (π 0)) + C.momentum d (C.child ν (π 1)) = 0)
    (h2 : C.momentum d (C.child ν (π 2)) + C.momentum d (C.child ν (π 3)) = 0) :
    C.IsResonantLabelling d ν π := by
  have hab : ∀ a b : Fin 5, a ≠ b → π a ≠ π b := fun a b h ↦ π.injective.ne h
  exact ⟨⟨Couple.vtxSign_child_add_child_eq_zero hC ν (hab 0 1 (by decide))
      ((Couple.momentum_child_add_child_eq_zero_iff hd ν (hab 0 1 (by decide))).mp h1), h1⟩,
    ⟨Couple.vtxSign_child_add_child_eq_zero hC ν (hab 2 3 (by decide))
      ((Couple.momentum_child_add_child_eq_zero_iff hd ν (hab 2 3 (by decide))).mp h2), h2⟩⟩

theorem nodeLE_of_vtxLE_nodeVtx {μ ν : C.Node} (h : C.vtxLE (C.nodeVtx μ) (C.nodeVtx ν)) :
    C.nodeLE μ ν := by
  rcases μ with μ | μ <;> rcases ν with ν | ν
  · exact h
  · exact absurd h id
  · exact absurd h id
  · exact h

end ResonantNodes

/-- **Lemma 5.1 (properties of resonant nodes)**, in the library's convention. Let `C` be a couple
(of signed trees, `C ∈ 𝒞_{n,n'}^{η,η',ι,ι'}`, the couples of the paper), `d ≥ 1`, and let `𝔫` be
resonant (Definition 3.6, `IsResonantNode`). Then:
* `𝔫` is `1`-, `4`- or `5`-resonant (Lean child indices `0, 3, 4`);
* if every branching node `μ ≤ 𝔫` is resonant, there is a **unique** leaf `𝔩 < 𝔫` with
  `K_C(𝔫) = K_C(𝔩)` and `ι_𝔫 = ι_𝔩`;
* moreover, for every labelling `𝔫₁, …, 𝔫₅` of the children as in eq. (3.11)
  (`𝔫_{i+1} = C.child 𝔫 (π i)`), `K_C(𝔫₁)`, `K_C(𝔫₃)`, `K_C(𝔫₅)` are linearly independent.

The leaves `𝔩 < 𝔫` are `C.leavesBelow (C.nodeVtx 𝔫)` (a node is not a leaf). -/
theorem properties_of_resonant_nodes (hd : 0 < d) {C : Couple} {n n' : ℕ} {η η' : Fin 2}
    {ι ι' : ℤˣ} (hC : C ∈ couples n n' η η' ι ι') (ν : C.Node) (hν : IsResonantNode C d ν) :
    (IsJResonantNode C d ν 0 ∨ IsJResonantNode C d ν 3 ∨ IsJResonantNode C d ν 4) ∧
    ((∀ μ : C.Node, C.nodeLE μ ν → IsResonantNode C d μ) →
      (∃! ℓ : CoupleLeaf C.T C.T', ℓ ∈ C.leavesBelow (C.nodeVtx ν) ∧
        C.momentum d (C.nodeVtx ν) = C.momentum d (C.leafVtx ℓ) ∧
        coupleLeafSign ℓ = C.nodeSign ν) ∧
      ∀ π : Equiv.Perm (Fin 5),
        C.momentum d (C.child ν (π 0)) + C.momentum d (C.child ν (π 1)) = 0 →
        C.momentum d (C.child ν (π 2)) + C.momentum d (C.child ν (π 3)) = 0 →
        LinearIndependent ℝ ![C.momentum d (C.child ν (π 0)), C.momentum d (C.child ν (π 2)),
          C.momentum d (C.child ν (π 4))]) := by
  have hprops := WaveTurbulence.properties_of_resonant_nodes_core hd C hC ν
  obtain ⟨π, h1, h2⟩ := hν
  have hlab := isResonantLabelling_of_momentum hd hC h1 h2
  refine ⟨?_, fun hres ↦ ?_⟩
  · obtain ⟨-, hpos⟩ := hprops.1 π hlab
    have hj : IsJResonantNode C d ν (π 4) := ⟨⟨π, h1, h2⟩, Couple.momentum_fifth_eq h1 h2⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpos
    rcases hpos with h | h | h
    · exact Or.inl (h ▸ hj)
    · exact Or.inr (Or.inl (h ▸ hj))
    · exact Or.inr (Or.inr (h ▸ hj))
  · have hres' : ∀ μ : C.Node, C.nodeLE μ ν → C.IsResonant d μ := fun μ hμ ↦
      ((resonant_node_definition hd hC μ).1).mp (hres μ hμ)
    refine ⟨?_, fun π' h1' h2' ↦ ?_⟩
    · obtain ⟨ℓ, hℓ, hs, hm⟩ := Couple.exists_carried_leaf hC (C.nodeVtx ν)
        fun μ hμ ↦ hres' μ (nodeLE_of_vtxLE_nodeVtx hμ)
      refine ⟨ℓ, ⟨hℓ, hm, hs.trans (Couple.vtxSign_nodeVtx' ν)⟩, ?_⟩
      rintro ℓ' ⟨-, hm', -⟩
      exact momentum_leafVtx_injective hd C (hm'.symm.trans hm)
    · obtain ⟨ℓs, -, -, -, -, -, -, hli, -⟩ :=
        hprops.2 hres' π' (isResonantLabelling_of_momentum hd hC h1' h2')
      exact hli

/-! ### Lemmas 5.2 and 5.3 (resonant subcouple decomposition, resonant decoration factorization) -/

open ResGlue in
/-- **Lemma 5.2 (decomposition into resonant subcouples)**, in the library's convention. Let
`d ≥ 1`, `n ≥ 1`, `C = (A, A', σ) ∈ ℛ_n(ι, η, η')` and let `𝔫_*` be a branching root of `C`, on
the side `τ` (`false`: `r_A`, `true`: `r_{A'}`; `C.SideIsNode τ`). Then:
* the two pairs of children satisfying eq. (3.11) are uniquely determined by `σ` (at every node,
  in particular at `𝔫_*`; the labelling of Definition 3.6, without sign conditions);
* there is a unique configuration `j ∈ {1, …, 6}` (Lean `Fin 6`, the patterns
  `ResGlue.resPattern`: `jl` for `τ = false`, `jr` for `τ = true`) and a unique triple of
  subcouples `C₁, C₂, C₃` (Lean `x.2 0, x.2 1, x.2 2`) with `C_i ∈ ℛ_{n_i}(ι_*, η_i, η_i')`,
  `n₁ + n₂ + n₃ = n - 1`, such that `C` is obtained by gluing them at `𝔫_*` (`resGlue`; the `C_i`
  are the restrictions of `σ`); the root signs of each `C_i` are `(ι_*, -ι_*)`
  (`ι_* = rootSign τ ι`) and the root colours `(η_i, η_i')` are given by the table
  eq. (5.1) (`subColours j η_* η_∘`, `η_* = rootColour τ η η'`, `η_∘ = otherColour τ η η'`). -/
theorem resonant_subcouple_decomposition (hd : 0 < d) {n : ℕ} (hn : 1 ≤ n) {ι : ℤˣ}
    {η η' : Fin 2} {C : Couple} (hC : C ∈ resonantFinset d n ι (-ι) η η') (τ : Bool)
    (hτ : C.SideIsNode τ) :
    (∀ v : C.Node, ∃! P : Finset (Sym2 (Fin 5)), ∃ π : Equiv.Perm (Fin 5),
      (C.momentum d (C.child v (π 0)) + C.momentum d (C.child v (π 1)) = 0 ∧
        C.momentum d (C.child v (π 2)) + C.momentum d (C.child v (π 3)) = 0) ∧
      P = {s(π 0, π 1), s(π 2, π 3)}) ∧
    ∃! x : Fin 6 × (Fin 3 → Couple),
      (∃ m : Fin 3 → ℕ, m 0 + m 1 + m 2 = n - 1 ∧
        ∀ i, x.2 i ∈ resonantFinset d (m i) (rootSign τ ι) (-rootSign τ ι)
          (subColours x.1 (rootColour τ η η') (otherColour τ η η') i).1
          (subColours x.1 (rootColour τ η η') (otherColour τ η η') i).2) ∧
      resGlue τ ι η η' x.1 x.2 = C := by
  obtain ⟨⟨n₁, -, hCm⟩, hres⟩ := mem_resonantFinset.mp hC
  refine ⟨fun v ↦ ?_, ?_⟩
  · obtain ⟨π, hπ⟩ := (C.isResonant_iff v).mp (hres v)
    refine ⟨_, ⟨π, ⟨hπ.1.2, hπ.2.2⟩, rfl⟩, ?_⟩
    rintro P ⟨π', ⟨h1, h2⟩, rfl⟩
    exact (Couple.cancellingPairs_unique hd v hπ
      (isResonantLabelling_of_momentum hd hCm h1 h2)).1.symm
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.add_sub_cancel]
    exact (all_types_of_resonant_nodes hd m ι η η' τ).2 C hC hτ

open ResGlue in
/-- **Lemma 5.3 (resonant decoration factorization)**, in the library's convention, with
`\tilde J_C = resCoeff` (eq. (5.2)):
* (eq. (5.3)) for `C ∈ ℛ_n(ι, η, η')`, every `ε`, `t ≥ 0` (the paper: `t ∈ [0,δ]`) and `k`,
  `J_C(ε^{-1}t, k) = |𝕄(𝒩(C))| tⁿ/n! \tilde J_C(k)`;
* (eq. (5.4)) for `n = 0`, `\tilde J_C(k) = M^{η,η'}(k)` if `ι = +` and `M^{η',η}(-k)` if
  `ι = -`;
* (eq. (5.5)) for `n ≥ 1` and the decomposition of
  `resonant_subcouple_decomposition` at the side `τ` in configuration `j`, i.e. for the glued
  couple `C = resGlue τ ι η η' j (C₁, C₂, C₃)`,
  `\tilde J_C(k) = -i ι_* L^{-2d} ∑_{k₁,k₂} \tilde J_{C₁}(-k₁) \tilde J_{C₂}(-k₂) \tilde J_{C₃}(k_*)
    ζ`, with `k_* = kStar τ k` and `ζ = resLookup …`: `ζ_{1,ι_*}^{η_*}(k₁,k₂,k_*)` for `j = 1`,
  `ζ_{2,ι_*}^{η_*}(k₂,k₁,k_*)` for `j = 2`, `ζ_{j,ι_*}^{η_*}(-k₁,k₂,k_*)` for `j ≥ 3`
  (Lean index `j - 1`). This identity holds for arbitrary subcouples. -/
theorem resonant_decoration_factorization {L : ℝ} (hL : 0 < L) (Q : Fin 2 → Multiplier d)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {R : ℝ}
    (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) :
    (∀ {n : ℕ} {ι : ℤˣ} {η η' : Fin 2} {C : Couple}, C ∈ resonantFinset d n ι (-ι) η η' →
      ∀ (ε t : ℝ), 0 ≤ t → ∀ k : Fin d → ℤ,
        C.coupleTerm ε L Q M t k =
          (C.compatibleOrders.card : ℂ) * (t : ℂ) ^ n / (n.factorial : ℂ) *
            C.resCoeff L Q M k) ∧
    (∀ (ι : ℤˣ) (η η' : Fin 2), ∀ C ∈ resonantFinset d 0 ι (-ι) η η', ∀ k : Fin d → ℤ,
      C.resCoeff L Q M k = if ι = 1 then M η η' (freq L k) else M η' η (freq L (-k))) ∧
    (∀ (τ : Bool) (ι : ℤˣ) (η η' : Fin 2) (j : Fin 6) (C' : Fin 3 → Couple) (k : Fin d → ℤ),
      (resGlue τ ι η η' j C').resCoeff L Q M k =
        -Complex.I * ((rootSign τ ι : ℤ) : ℂ) * ((L : ℂ) ^ (2 * d))⁻¹ *
          ∑' q : (Fin d → ℤ) × (Fin d → ℤ),
            (C' 0).resCoeff L Q M (-q.1) * (C' 1).resCoeff L Q M (-q.2) *
              (C' 2).resCoeff L Q M (kStar τ k) *
              resLookup L Q (rootColour τ η η') (rootSign τ ι) j q.1 q.2 (kStar τ k)) := by
  obtain ⟨-, -, hb, hc, hfac, he⟩ :=
    WaveTurbulence.resonant_decoration_factorization_core (d := d) hL Q M hM
  refine ⟨fun {n ι η η' C} hC ε t ht k ↦ ?_, hc, fun τ ι η η' j C' k ↦ ?_⟩
  · obtain ⟨⟨n₁, -, hCm⟩, hres⟩ := mem_resonantFinset.mp hC
    have hn := Couple.card_node_of_mem_resonantFinset hC
    rw [he C hCm hres ε t ht k]
    simp only [hn]
  · rw [hfac τ ι η η' j C' k]
    congr 1
    refine tsum_congr fun q ↦ ?_
    rw [hb]
    ring

/-! ### Eq. (5.8) (resonant signed reflection identities) -/

/-- **Eq. (5.8)**, in the library's convention: for every `n`, `t`, `k`, `η, η'` and `ι`,
`ρ_{L,n}^{(η,η'),-ι}(t,-k) = \overline{ρ_{L,n}^{(η,η'),ι}(t,k)}` and
`ρ_{L,n}^{(η',η),-ι}(t,-k) = ρ_{L,n}^{(η,η'),ι}(t,k)`; in particular `ρ_{L,n}^{(η,η),+}` is
real-valued. The hypothesis is the consequence `\overline{M^{η,η'}(k)} = M^{η',η}(k)` of eq. (1.6)
at the lattice points (`hermitian_of_isGaussianInitialData`). The library's forms are
`resonantCoeff_neg_sign` and `resonantCoeff_swap` (at `-k`, `-ι`). -/
theorem resonant_signed_reflection_identities {L : ℝ} (ε : ℝ) (Q : Fin 2 → Multiplier d)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ)
    (hMherm : ∀ (η η' : Fin 2) (k : Fin d → ℤ), M η' η (freq L k) = conj (M η η' (freq L k)))
    (n : ℕ) (t : ℝ) (k : Fin d → ℤ) (η η' : Fin 2) (ι : ℤˣ) :
    resonantCoeff d ε L Q M n (-ι) η η' t (-k) = conj (resonantCoeff d ε L Q M n ι η η' t k) ∧
    resonantCoeff d ε L Q M n (-ι) η' η t (-k) = resonantCoeff d ε L Q M n ι η η' t k ∧
    (resonantCoeff d ε L Q M n 1 η η t k).im = 0 := by
  refine ⟨?_, ?_, (resonant_signed_covariance_symmetries ε Q M hMherm n t k η η 1).2.2⟩
  · have h := resonantCoeff_neg_sign ε Q M hMherm n t (-k) η η' ι
    rwa [neg_neg] at h
  · have h := resonantCoeff_swap (L := L) ε Q M n t (-k) η η' (-ι)
    rwa [neg_neg, neg_neg] at h

/-! ### Proposition 5.4 (discrete cubic recursion) -/

theorem latBound_mono {u : LatFun d} {a b : ℝ} (h : LatBound u a) (hab : a ≤ b) :
    LatBound u b :=
  ⟨fun η k ↦ (h.1 η k).trans hab, fun k ↦ (h.2 k).trans hab⟩

/-- **Proposition 5.4 (discrete cubic recursion)**, in the library's convention. Let `d ≥ 1`, let
`M^{η,η'}` be bounded and supported in `B_R(0)` (read as `M = 0` outside the closed ball), and let
`M` be Hermitian at the lattice points of `ℤ_L^d` (the consequence of eq. (1.6);
`resonant_discrete_cubic_recursion_core` has the same hypothesis). Then:
* for every box size `L ≥ 1` of the paper, i.e. `1 ≤ 2πL` at the library's box `L`,
  `ρ_{L,0} = M|_{ℤ_L^d}`, and for every `n ≥ 1` and `t ∈ [0,δ]`,
  `ρ_{L,n}(t) = ∑_{n₁+n₂+n₃=n-1} ∫_0^t 𝓑_L(ρ_{L,n₁}(s), ρ_{L,n₂}(s), ρ_{L,n₃}(s)) ds`
  (eq. (5.9), componentwise);
* there is `Λ < ∞` such that for every box size `L ≥ 1` of the paper, i.e. `1 ≤ 2πL` at the
  library's box `L`, every `n ≥ 0` and `t ∈ [0,δ]`,
  `supp ρ_{L,n}(t) ⊆ B_R(0) ∩ ℤ_L^d` and `sup_k |ρ_{L,n}(t,k)| ≤ Λ(Λt)ⁿ`
  (eq. (5.10); `|·|` is the maximum over the three components).

`δ` is arbitrary (the paper's fixed `δ`), and `Λ` does not depend on `δ`, `L` or `ε`; `ε` is a free
real parameter (`ρ_{L,n}` does not depend on it, the phases of fully resonant couples vanish). -/
theorem resonant_discrete_cubic_recursion (hd : 0 < d) (Q : Fin 2 → Multiplier d) {R : ℝ}
    (hR : 0 < R) (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) {BM : ℝ}
    (hMb : ∀ η η' ξ, ‖M η η' ξ‖ ≤ BM) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) :
    (∀ L : ℝ, 1 ≤ 2 * Real.pi * L → ∀ ε : ℝ,
      (∀ (η η' : Fin 2) (k : Fin d → ℤ), M η' η (freq L k) = conj (M η η' (freq L k))) →
      (∀ t, resTriple d ε L Q M 0 t = latInit L M) ∧
      ∀ (δ : ℝ) (n : ℕ), 1 ≤ n → ∀ t ∈ Icc 0 δ, ∀ k : Fin d → ℤ,
        (∀ η, (resTriple d ε L Q M n t).1 η k =
          ∑ p ∈ Finset.Nat.antidiagonalTuple 3 (n - 1), ∫ s in (0 : ℝ)..t,
            (latTri L Q (resTriple d ε L Q M (p 0) s) (resTriple d ε L Q M (p 1) s)
              (resTriple d ε L Q M (p 2) s)).1 η k) ∧
        (resTriple d ε L Q M n t).2 k =
          ∑ p ∈ Finset.Nat.antidiagonalTuple 3 (n - 1), ∫ s in (0 : ℝ)..t,
            (latTri L Q (resTriple d ε L Q M (p 0) s) (resTriple d ε L Q M (p 1) s)
              (resTriple d ε L Q M (p 2) s)).2 k) ∧
    ∃ Λ : ℝ, ∀ L : ℝ, 1 ≤ 2 * Real.pi * L → ∀ ε : ℝ,
      (∀ (η η' : Fin 2) (k : Fin d → ℤ), M η' η (freq L k) = conj (M η η' (freq L k))) →
      ∀ (δ : ℝ) (n : ℕ), ∀ t ∈ Icc 0 δ,
        LatSupported L R (resTriple d ε L Q M n t) ∧
        LatBound (resTriple d ε L Q M n t) (Λ * (Λ * t) ^ n) := by
  obtain ⟨_, _, H⟩ := WaveTurbulence.resonant_discrete_cubic_recursion_core hd Q hR
  -- the paper's box sizes `L ≥ 1` are the library's box sizes `L ≥ L₀ = 1/(2π)`
  have hL₀ : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
  have hLL : ∀ L : ℝ, 1 ≤ 2 * Real.pi * L → 1 / (2 * Real.pi) ≤ L := fun L hL ↦ by
    rw [div_le_iff₀ (by positivity)]
    linarith
  set ΛR := latConstAt (1 / (2 * Real.pi)) d R Q with hΛR
  have hΛR0 : 0 ≤ ΛR := zero_le_one.trans (one_le_latConstAt _ d R Q)
  set Ms := max 1 BM with hMs
  have hMs1 : 1 ≤ Ms := le_max_left _ _
  have hMs0 : 0 ≤ Ms := zero_le_one.trans hMs1
  have hMd : ∀ η ξ, ‖M η η ξ‖ ≤ Ms := fun η ξ ↦ (hMb η η ξ).trans (le_max_right _ _)
  have hMx : ∀ ξ, ‖M 0 1 ξ‖ ≤ Ms := fun ξ ↦ (hMb 0 1 ξ).trans (le_max_right _ _)
  refine ⟨fun L hL ε hherm ↦ ?_, max Ms (8 * ΛR * Ms ^ 2), fun L hL ε hherm δ n t ht ↦ ?_⟩
  · obtain ⟨h0, hrec, -, -⟩ := H L (hL₀.trans_le (hLL L hL)) ε M hherm hM
    refine ⟨h0, fun δ n hn t ht k ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simpa using hrec m t ht.1 k
  · obtain ⟨h0, hrec, hsupp, -⟩ := H L (hL₀.trans_le (hLL L hL)) ε M hherm hM
    refine ⟨hsupp n t, ?_⟩
    have hinit : ∀ s, LatBound (resTriple d ε L Q M 0 s) Ms := fun s ↦ by
      rw [h0]
      exact ⟨fun η k ↦ hMd η (freq L k), fun k ↦ hMx (freq L k)⟩
    have hcat := (latBound_of_recursion_of_le hL₀ (hLL L hL) hR Q (resTriple d ε L Q M) hrec
      hsupp hMs1 hinit ht.1 n t ⟨ht.1, le_rfl⟩).2
    refine latBound_mono hcat ?_
    set Λ := max Ms (8 * ΛR * Ms ^ 2)
    have h1 : Ms ≤ Λ := le_max_left _ _
    have h2 : 8 * ΛR * Ms ^ 2 ≤ Λ := le_max_right _ _
    have hq0 : 0 ≤ 8 * ΛR * Ms ^ 2 * t := by have := ht.1; positivity
    have hq : 8 * ΛR * Ms ^ 2 * t ≤ Λ * t := mul_le_mul_of_nonneg_right h2 ht.1
    exact mul_le_mul h1 (pow_le_pow_left₀ hq0 hq n) (pow_nonneg hq0 n) (hMs0.trans h1)

end WaveTurbulence
