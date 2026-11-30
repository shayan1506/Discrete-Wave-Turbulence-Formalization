/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.FlowerFourierMacro
public import WaveTurbulence.CoupleExpectation
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Flower-couple kernels

The kernels of the flower couples of Definition 3.22: the kernel `𝒢_C` of eq. (3.59) in
Proposition 3.23 (flower couple representation), and the kernels `d/dt 𝒢_T` and `𝒢'_C` of the
time derivatives of the flower kernels, which the library uses in its proof of Proposition 3.25.

* `FlowerTree.rootNode`, `flowerParent_eq_rootNode_iff` (`P(𝔣) = 𝔯_T ↔ m = 1`);
* `LabelledTree.rootPinnedTimeDomain` (`I'_T(t, t_𝔣)`);
* `FlowerCouple.PinnedNode`, `pinnedTimeDomain` (`I_C(t,t_𝔣) = I_{T₀} × I_{T₁}`), `PairedLeaf`
  (`ℒ(C)_+ ∖ {𝔣₀, 𝔣₁}`), `kernel` (`𝒢_C`), `derivKernel` (`𝒢'_C`, which is `0` when some
  `P(𝔣_i) = 𝔯_i`);
* `FlowerTree.derivKernel` (`d/dt 𝒢_T`), summability of the decoration series under `hM`.

The kernels are defined on the exact carrier `σ(𝔣₀) = 𝔣₁`, so the decoration series are summable.
Proposition 3.23 and its analogue for the time derivatives are proved in
`FlowerCoupleDecomposition.lean` and `FlowerCoupleDerivative.lean`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree Finset MeasureTheory Torus WienerAlgebra

/-! ### Tree level: the root node and the differentiated pinned region `I'_T(t, t_𝔣)` -/

namespace FlowerTree

variable {N n : ℕ} {ι : ℤˣ} {η : Fin 2}

theorem nil_mem_nodeSet_toTree (F : FlowerTree N n ι η) (hn : 1 ≤ n) :
    [] ∈ F.toTree.nodeSet := by
  cases F with
  | flower => exact absurd hn (by norm_num)
  | node i F T =>
    rw [toTree, nodeSet_nodeOf]
    exact Finset.mem_insert_self _ _

/-- The root `r_T ∈ 𝒩(T)` of a flower tree of height `n ≥ 1`. -/
def rootNode (F : FlowerTree N n ι η) (hn : 1 ≤ n) : ↥F.toTree.nodeSet :=
  ⟨[], F.nil_mem_nodeSet_toTree hn⟩

/-- Sanity check: `P(𝔣) = r_T` iff the height is `1`. -/
theorem flowerParent_eq_rootNode_iff (F : FlowerTree N n ι η) (hn : 1 ≤ n) :
    F.flowerParent hn = F.rootNode hn ↔ n = 1 := by
  rw [flowerParent, rootNode, Subtype.mk.injEq, List.dropLast_eq_nil_iff, length_flowerPos]
  omega

end FlowerTree

namespace LabelledTree

/-- `I'_T(t, t_𝔣)`, the time domain of `d/dt 𝒢_T`, with `s = t_𝔣` and `ñ = P(𝔣)`:
`(t_𝔫)_{𝔫 ∈ 𝒩(T) ∖ {r_T, ñ}} ∈ [0,t]^{n(T)-2}` with `t_𝔫 ≤ t_{𝔫'}` for `𝔫 < 𝔫'` (both retained),
`t_𝔫 ≤ t_ñ` for `𝔫 < ñ` and `t_ñ ≤ t_𝔫` for `ñ < 𝔫`. The root is the position `[]`. -/
def rootPinnedTimeDomain (T : LabelledTree) (ñ : ↥T.nodeSet) (t s : ℝ) :
    Set ({v : ↥T.nodeSet // v ≠ ñ ∧ v.1 ≠ []} → ℝ) :=
  {τ | (∀ v, τ v ∈ Set.Icc 0 t) ∧
    (∀ v w : {v : ↥T.nodeSet // v ≠ ñ ∧ v.1 ≠ []}, w.1.1 <+: v.1.1 → τ v ≤ τ w) ∧
    (∀ v : {v : ↥T.nodeSet // v ≠ ñ ∧ v.1 ≠ []}, v.1.1 <+: ñ.1 → s ≤ τ v) ∧
    (∀ v : {v : ↥T.nodeSet // v ≠ ñ ∧ v.1 ≠ []}, ñ.1 <+: v.1.1 → τ v ≤ s)}

end LabelledTree

/-! ### The flower-couple kernel `𝒢_C` -/

namespace FlowerCouple

variable {N m₁ m₂ : ℕ} {η η' : Fin 2} {ι : ℤˣ} (C : FlowerCouple N m₁ m₂ η η' ι) {d : ℕ}

/-- The integrated nodes `𝒩(C) ∖ {P(𝔣₀), P(𝔣₁)} = (𝒩(T₀) ∖ {P(𝔣₀)}) ⊔ (𝒩(T₁) ∖ {P(𝔣₁)})`. -/
abbrev PinnedNode (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :=
  {v : ↥C.T₀.toTree.nodeSet // v ≠ C.T₀.flowerParent hm₁} ⊕
    {v : ↥C.T₁.toTree.nodeSet // v ≠ C.T₁.flowerParent hm₂}

/-- The inclusion `𝒩(C) ∖ {P(𝔣₀), P(𝔣₁)} → 𝒩(C)`. -/
def pinnedNodeVal {hm₁ : 1 ≤ m₁} {hm₂ : 1 ≤ m₂} : C.PinnedNode hm₁ hm₂ → C.toCouple.Node :=
  Sum.map Subtype.val Subtype.val

/-- `I_C(t, t_𝔣) = I_{T₀}(t, t_𝔣) × I_{T₁}(t, t_𝔣)`, with `s = t_𝔣`. -/
def pinnedTimeDomain (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (t s : ℝ) :
    Set (C.PinnedNode hm₁ hm₂ → ℝ) :=
  {τ | (fun v ↦ τ (Sum.inl v)) ∈ C.T₀.toTree.pinnedTimeDomain (C.T₀.flowerParent hm₁) t s ∧
    (fun v ↦ τ (Sum.inr v)) ∈ C.T₁.toTree.pinnedTimeDomain (C.T₁.flowerParent hm₂) t s}

/-- The flower `𝔣₀` of `T₀` as a leaf of `C`. -/
def flowerLeaf₀ : CoupleLeaf C.toCouple.T C.toCouple.T' := Sum.inl C.T₀.flowerLeaf

/-- The flower `𝔣₁` of `T₁` as a leaf of `C`. -/
def flowerLeaf₁ : CoupleLeaf C.toCouple.T C.toCouple.T' := Sum.inr C.T₁.flowerLeaf

/-- The positive non-flower leaves `ℒ(C)_+ ∖ {𝔣₀, 𝔣₁}`. -/
abbrev PairedLeaf :=
  {l : C.toCouple.PosLeaf // l.1 ≠ C.flowerLeaf₀ ∧ l.1 ≠ C.flowerLeaf₁}

/-- **The flower-couple kernel** `𝒢_C(ε^{-1}t, ε^{-1}t_𝔣, k, k_𝔣)` of eq. (3.59),
in the macroscopic times `t`, `s = t_𝔣` (as `Couple.coupleTerm` for `J_C(ε^{-1}t, k)`):
`ε² (-i)^{n(C)} / L^{2d(n(C)-1)} ∏_{𝔫 ∈ 𝒩(C)} ι_𝔫 ∑_{κ ∈ 𝒟_{k,k_𝔣}(C)} ∏_{𝔫 ∈ 𝒩(C)} Q_𝔫(κ)
  · exp(i ε^{-1} t_𝔣 ∑_{i=0}^1 ι_{P(𝔣_i)} Ω_{P(𝔣_i)}(κ))
  · ∫_{I_C(t,t_𝔣)} ∏_{𝔫 ∈ 𝒩(C) ∖ {P(𝔣₀),P(𝔣₁)}} e^{i ε^{-1} ι_𝔫 Ω_𝔫(κ) t_𝔫} dt_𝔫
  · ∏_{𝔩 ∈ ℒ(C)_+ ∖ {𝔣₀,𝔣₁}} M^{η_𝔩,η_{σ(𝔩)}}(κ(𝔩))^{ι_𝔩}`.
Carrier: flower couples with `m₁, m₂ ≥ 1` (so `P(𝔣_i)` exists) and `σ(𝔣₀) = 𝔣₁` (`_hσ`), the
defining conditions of `\tilde 𝒞` that the formula needs. `n(C) = |𝒩(C)| ≥ 2`, so `n(C) - 1` is
exact; on `\tilde 𝒞` it equals `b₁ + b₂` (`FlowerCouple.numNodes_eq`). On `ℒ(C)_+`, `ι_𝔩 = +`,
so `z^{ι_𝔩} = z`. -/
def kernel (ε L : ℝ) (Q : Fin 2 → Multiplier d) (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ)
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (_hσ : C.σ (Sum.inl C.T₀.flowerLeaf) = Sum.inr C.T₁.flowerLeaf)
    (t s : ℝ) (k k𝔣 : Fin d → ℤ) : ℂ :=
  (ε : ℂ) ^ 2 * (-Complex.I) ^ Fintype.card C.toCouple.Node /
      (L : ℂ) ^ (2 * d * (Fintype.card C.toCouple.Node - 1)) *
    (∏ v : C.toCouple.Node, ((C.toCouple.nodeSign v : ℤ) : ℂ)) *
    ∑' κ : C.Decorations d k k𝔣,
      (∏ v : C.toCouple.Node, C.toCouple.nodeWeight L Q κ.1.1 v) *
        Complex.exp (Complex.I * (ε⁻¹ : ℂ) * s *
          (((C.toCouple.nodeSign (Sum.inl (C.T₀.flowerParent hm₁)) : ℤ) : ℂ) *
              (C.toCouple.nodeResonance L κ.1.1 (Sum.inl (C.T₀.flowerParent hm₁)) : ℂ) +
            ((C.toCouple.nodeSign (Sum.inr (C.T₁.flowerParent hm₂)) : ℤ) : ℂ) *
              (C.toCouple.nodeResonance L κ.1.1 (Sum.inr (C.T₁.flowerParent hm₂)) : ℂ))) *
        (∫ τ in C.pinnedTimeDomain hm₁ hm₂ t s, ∏ v : C.PinnedNode hm₁ hm₂,
          Complex.exp (Complex.I * ((C.toCouple.nodeSign (C.pinnedNodeVal v) : ℤ) : ℂ) *
            (ε⁻¹ : ℂ) * (C.toCouple.nodeResonance L κ.1.1 (C.pinnedNodeVal v) : ℂ) * τ v)) *
        ∏ l : C.PairedLeaf,
          M (C.toCouple.leafColour l.1.1) (C.toCouple.leafColour (C.toCouple.σ l.1.1))
            (freq L (κ.1.1 l.1))

/-- With `σ(𝔣₀) = 𝔣₁`, `K_C(𝔣₁)(κ) = -k_𝔣` (as in Definition 3.22; only `σ(𝔣₀) = 𝔣₁` is used). -/
theorem leafWave_flower₁_of_σ (hσ : C.σ (Sum.inl C.T₀.flowerLeaf) = Sum.inr C.T₁.flowerLeaf)
    {k k𝔣 : Fin d → ℤ} (κ : C.Decorations d k k𝔣) :
    C.toCouple.leafWave κ.1.1 (Sum.inr C.T₁.flowerLeaf) = -k𝔣 := by
  have h := C.toCouple.leafWave_add_leafWave_σ κ.1.1 (Sum.inl C.T₀.flowerLeaf)
  have h2 : C.toCouple.σ (Sum.inl C.T₀.flowerLeaf) = Sum.inr C.T₁.flowerLeaf := hσ
  rw [h2, κ.2] at h
  rw [eq_neg_iff_add_eq_zero, add_comm]
  exact h

/-- **Summability of the decoration series of `𝒢_C`** (as in the proof of Proposition 2.12): if
`M^{η,η'}` vanishes outside `B_R` and `σ(𝔣₀) = 𝔣₁`, every family
`g(κ) ∏_{𝔩 ∈ ℒ(C)_+ ∖ {𝔣₀,𝔣₁}} M(κ(𝔩))` on `𝒟_{k,k_𝔣}(C)` has finite support: all positive leaf
momenta lie in `B_R ∪ {k_𝔣, -k_𝔣}`. -/
theorem finite_support_mul_prod_M [Fact (0 < L)] {M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ}
    {R : ℝ} (hR : 0 ≤ R) (hM : ∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0)
    (hσ : C.σ (Sum.inl C.T₀.flowerLeaf) = Sum.inr C.T₁.flowerLeaf) (k k𝔣 : Fin d → ℤ)
    (g : C.Decorations d k k𝔣 → ℂ) :
    (Function.support fun κ : C.Decorations d k k𝔣 ↦ g κ *
      ∏ l : C.PairedLeaf,
        M (C.toCouple.leafColour l.1.1) (C.toCouple.leafColour (C.toCouple.σ l.1.1))
          (freq L (κ.1.1 l.1))).Finite := by
  classical
  set S : Finset (Fin d → ℤ) := insert k𝔣 (insert (-k𝔣) (ballFinset L R d)) with hS
  have hinj : Function.Injective fun κ : C.Decorations d k k𝔣 ↦ κ.1.1 :=
    Subtype.val_injective.comp Subtype.val_injective
  refine ((Fintype.piFinset fun _ : C.toCouple.PosLeaf ↦ S).finite_toSet.preimage
    hinj.injOn).subset fun κ hκ ↦ ?_
  simp only [Set.mem_preimage, Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ, mem_coe,
    true_implies]
  intro l
  by_contra hl
  apply hκ
  by_cases h0 : l.1 = C.flowerLeaf₀
  · exfalso
    apply hl
    have : κ.1.1 l = k𝔣 := by
      rw [← C.toCouple.leafWave_pos κ.1.1 l, h0]
      exact κ.2
    rw [this, hS]
    exact mem_insert_self _ _
  by_cases h1 : l.1 = C.flowerLeaf₁
  · exfalso
    apply hl
    have : κ.1.1 l = -k𝔣 := by
      rw [← C.toCouple.leafWave_pos κ.1.1 l, h1]
      exact C.leafWave_flower₁_of_σ hσ κ
    rw [this, hS]
    exact mem_insert_of_mem (mem_insert_self _ _)
  · refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ ⟨l, h0, h1⟩) (hM _ _ _ ?_))
    have hb : κ.1.1 l ∉ ballFinset L R d := fun hb ↦ hl (by
      rw [hS]
      exact mem_insert_of_mem (mem_insert_of_mem hb))
    rw [mem_ballFinset (Fact.out : (0 : ℝ) < L) hR] at hb
    exact lt_of_not_ge hb

/-! ### The differentiated kernel `𝒢'_C` -/

/-- The integrated nodes of `𝒢'_C`: `𝒩(C) ∖ {r_{T₀}, r_{T₁}, P(𝔣₀), P(𝔣₁)}`. -/
abbrev RootPinnedNode (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :=
  {v : ↥C.T₀.toTree.nodeSet // v ≠ C.T₀.flowerParent hm₁ ∧ v.1 ≠ []} ⊕
    {v : ↥C.T₁.toTree.nodeSet // v ≠ C.T₁.flowerParent hm₂ ∧ v.1 ≠ []}

/-- The inclusion `𝒩(C) ∖ {r_{T₀}, r_{T₁}, P(𝔣₀), P(𝔣₁)} → 𝒩(C)`. -/
def rootPinnedNodeVal {hm₁ : 1 ≤ m₁} {hm₂ : 1 ≤ m₂} :
    C.RootPinnedNode hm₁ hm₂ → C.toCouple.Node :=
  Sum.map Subtype.val Subtype.val

/-- `I'_C(t, t_𝔣) = I'_{T₀}(t, t_𝔣) × I'_{T₁}(t, t_𝔣)`. -/
def rootPinnedTimeDomain (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (t s : ℝ) :
    Set (C.RootPinnedNode hm₁ hm₂ → ℝ) :=
  {τ | (fun v ↦ τ (Sum.inl v)) ∈ C.T₀.toTree.rootPinnedTimeDomain (C.T₀.flowerParent hm₁) t s ∧
    (fun v ↦ τ (Sum.inr v)) ∈ C.T₁.toTree.rootPinnedTimeDomain (C.T₁.flowerParent hm₂) t s}

/-- **The differentiated flower-couple kernel** `𝒢'_C(ε^{-1}t, ε^{-1}t_𝔣, k, k_𝔣)`, the kernel
of the couple representation of the time derivatives (`FlowerCoupleDerivative.lean`), macroscopic
times `t`, `s = t_𝔣`: `0` if `P(𝔣_i) = r_{T_i}` for some `i`; otherwise eq. (3.59) with its
time-integral factor replaced by
`exp(i ε^{-1} t ∑_{i=0}^1 ι_{r_{T_i}} Ω_{r_{T_i}}(κ))
  ∫_{I'_C(t,t_𝔣)} ∏_{𝔫 ∈ 𝒩(C) ∖ {r_{T₀},r_{T₁},P(𝔣₀),P(𝔣₁)}} e^{i ε^{-1} ι_𝔫 Ω_𝔫(κ) t_𝔫} dt_𝔫`.
Same carrier as `kernel`. -/
def derivKernel (ε L : ℝ) (Q : Fin 2 → Multiplier d) (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ)
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (_hσ : C.σ (Sum.inl C.T₀.flowerLeaf) = Sum.inr C.T₁.flowerLeaf)
    (t s : ℝ) (k k𝔣 : Fin d → ℤ) : ℂ :=
  if C.T₀.flowerParent hm₁ = C.T₀.rootNode hm₁ ∨ C.T₁.flowerParent hm₂ = C.T₁.rootNode hm₂ then 0
  else
  (ε : ℂ) ^ 2 * (-Complex.I) ^ Fintype.card C.toCouple.Node /
      (L : ℂ) ^ (2 * d * (Fintype.card C.toCouple.Node - 1)) *
    (∏ v : C.toCouple.Node, ((C.toCouple.nodeSign v : ℤ) : ℂ)) *
    ∑' κ : C.Decorations d k k𝔣,
      (∏ v : C.toCouple.Node, C.toCouple.nodeWeight L Q κ.1.1 v) *
        Complex.exp (Complex.I * (ε⁻¹ : ℂ) * s *
          (((C.toCouple.nodeSign (Sum.inl (C.T₀.flowerParent hm₁)) : ℤ) : ℂ) *
              (C.toCouple.nodeResonance L κ.1.1 (Sum.inl (C.T₀.flowerParent hm₁)) : ℂ) +
            ((C.toCouple.nodeSign (Sum.inr (C.T₁.flowerParent hm₂)) : ℤ) : ℂ) *
              (C.toCouple.nodeResonance L κ.1.1 (Sum.inr (C.T₁.flowerParent hm₂)) : ℂ))) *
        (Complex.exp (Complex.I * (ε⁻¹ : ℂ) * t *
          (((C.toCouple.nodeSign (Sum.inl (C.T₀.rootNode hm₁)) : ℤ) : ℂ) *
              (C.toCouple.nodeResonance L κ.1.1 (Sum.inl (C.T₀.rootNode hm₁)) : ℂ) +
            ((C.toCouple.nodeSign (Sum.inr (C.T₁.rootNode hm₂)) : ℤ) : ℂ) *
              (C.toCouple.nodeResonance L κ.1.1 (Sum.inr (C.T₁.rootNode hm₂)) : ℂ))) *
          ∫ τ in C.rootPinnedTimeDomain hm₁ hm₂ t s, ∏ v : C.RootPinnedNode hm₁ hm₂,
            Complex.exp (Complex.I * ((C.toCouple.nodeSign (C.rootPinnedNodeVal v) : ℤ) : ℂ) *
              (ε⁻¹ : ℂ) * (C.toCouple.nodeResonance L κ.1.1 (C.rootPinnedNodeVal v) : ℂ) *
                τ v)) *
        ∏ l : C.PairedLeaf,
          M (C.toCouple.leafColour l.1.1) (C.toCouple.leafColour (C.toCouple.σ l.1.1))
            (freq L (κ.1.1 l.1))

end FlowerCouple

/-- Membership in `\tilde 𝒞` gives `σ(𝔣₀) = 𝔣₁` (the carrier condition of `FlowerCouple.kernel`). -/
theorem FlowerCouple.σ_flowerLeaf_of_mem {N m₁ b₁ m₂ b₂ : ℕ} {hm₁ : 1 ≤ m₁} {hm₂ : 1 ≤ m₂}
    {η η' η𝔣 η𝔣' : Fin 2} {ι ι𝔣 : ℤˣ} {C : FlowerCouple N m₁ m₂ η η' ι}
    (hC : C ∈ flowerCoupleFinset N m₁ b₁ m₂ b₂ hm₁ hm₂ η η' ι ι𝔣 η𝔣 η𝔣') :
    C.σ (Sum.inl C.T₀.flowerLeaf) = Sum.inr C.T₁.flowerLeaf :=
  ((Set.Finite.mem_toFinset _).mp hC).2.2.2

/-- Sanity check: on `\tilde 𝒞`, `n(C) = |𝒩(C)| = b₁ + b₂`. -/
theorem FlowerCouple.card_node_eq_of_mem {N m₁ b₁ m₂ b₂ : ℕ} {hm₁ : 1 ≤ m₁} {hm₂ : 1 ≤ m₂}
    {η η' η𝔣 η𝔣' : Fin 2} {ι ι𝔣 : ℤˣ} {C : FlowerCouple N m₁ m₂ η η' ι}
    (hC : C ∈ flowerCoupleFinset N m₁ b₁ m₂ b₂ hm₁ hm₂ η η' ι ι𝔣 η𝔣 η𝔣') :
    Fintype.card C.toCouple.Node = b₁ + b₂ := by
  have h := FlowerCouple.numNodes_eq ((Set.Finite.mem_toFinset _).mp hC)
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, card_nodeSet, card_nodeSet]
  exact congrArg₂ (· + ·) h.1 h.2

/-! ### Tree level derivative `d/dt 𝒢_T(ε^{-1}t, ε^{-1}t_𝔣, k, k_𝔣)` -/

section TreeDeriv

variable {d : ℕ} {L : ℝ} [Fact (0 < L)]
variable (ε : ℝ) (Q : Fin 2 → Multiplier d) (fIni : Fin 2 → WienerAlgebra d L)

/-- `d/dt 𝒢_T(ε^{-1}t, ε^{-1}t_𝔣, k, k_𝔣)`, macroscopic `t`, `s = t_𝔣`: `0` if `P(𝔣) = r_T`,
otherwise
`ε (-i)^{n(T)} / L^{d(2n(T)-1)} ∏_𝔫 ι_𝔫 ∑_{κ ∈ 𝒟_{k,k_𝔣}(T)} ∏_𝔫 Q_𝔫^T(κ)
  e^{iε^{-1}ι_{P(𝔣)}Ω_{P(𝔣)}^T(κ)t_𝔣} e^{iε^{-1}ι_{r_T}Ω_{r_T}^T(κ)t}
  ∫_{I'_T(t,t_𝔣)} ∏_{𝔫 ≠ r_T, P(𝔣)} e^{iε^{-1}ι_𝔫Ω_𝔫^T(κ)t_𝔫} dt_𝔫 ∏_{𝔩 ≠ 𝔣} μ_{κ(𝔩)}^{η_𝔩,ι_𝔩}`.
The series is summable for all initial data `fIni` in the Wiener algebra (as for
`FlowerTree.kernel`). -/
def FlowerTree.derivKernel {N n : ℕ} {ι : ℤˣ} {η : Fin 2} (F : FlowerTree N n ι η) (hn : 1 ≤ n)
    (t s : ℝ) (k k𝔣 : Fin d → ℤ) : ℂ :=
  if F.flowerParent hn = F.rootNode hn then 0 else
  (ε : ℂ) * (-Complex.I) ^ F.toTree.numNodes / (L : ℂ) ^ (d * (2 * F.toTree.numNodes - 1)) *
    (∏ w ∈ F.toTree.nodeSet, ((F.toTree.signAt w : ℤ) : ℂ)) *
    ∑' κ : F.Decorations d k k𝔣,
      (∏ w ∈ F.toTree.nodeSet, nodeWeight L Q F.toTree w κ.1.1) *
        nodePhase L F.toTree κ.1.1 (F.flowerParent hn).1 (ε⁻¹ * s) *
        nodePhase L F.toTree κ.1.1 [] (ε⁻¹ * t) *
        (∫ τ in F.toTree.rootPinnedTimeDomain (F.flowerParent hn) t s,
          ∏ w : {w : ↥F.toTree.nodeSet // w ≠ F.flowerParent hn ∧ w.1 ≠ []},
            nodePhase L F.toTree κ.1.1 w.1.1 (ε⁻¹ * τ w)) *
        ∏ l : {l : ↥F.toTree.leafSet // l ≠ F.flowerLeaf},
          initialMode fIni (F.toTree.colourAt l.1.1) (F.toTree.signAt l.1.1) (κ.1.1 l.1)

end TreeDeriv

end WaveTurbulence
