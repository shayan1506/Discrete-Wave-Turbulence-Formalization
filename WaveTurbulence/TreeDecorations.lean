/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.TreeVertices
public import WaveTurbulence.TreeFinset
public import WaveTurbulence.SignedOperator

/-!
# Decorations, wave numbers, node resonance factors and vertex weights of a tree

Definition 2.6 (with the momentum map of eq. (2.7)), and the signed initial modes of
Section 1.2.1.

For `T ∈ 𝒯_n^{ι,η}`:
* a decoration is `κ ∈ (ℤ_L^d)^{ℒ(T)}`; frequencies are labelled by `ℤ^d` via `freq`;
* `K_T(𝔳)(κ) = ∑_{𝔩 ∈ ℒ(T), 𝔩 ≤ 𝔳} κ(𝔩)` (`waveNumber`); with vertices as positions, `𝔩 ≤ 𝔳` iff
  the position of `𝔳` is a prefix of that of `𝔩`;
* `𝒟_k(T) = {κ | K_T(r_T)(κ) = k}` (`Decorations`);
* `Ω_𝔫^T(κ) = |K_T(𝔫)(κ)|² - ι_𝔫 ∑_{𝔫' ∈ C(𝔫)} ι_{𝔫'} |K_T(𝔫')(κ)|²`
  (`nodeResonance`);
* `Q_𝔫^T(κ) = Q_{ι_𝔫}^{η_𝔫}(K_T(𝔫₁)(κ), …, K_T(𝔫₅)(κ))` (`nodeWeight`);
* `μ_k^{η,ι}`: `μ_k^{η,+} = \widehat{f_ini^η}(k)`, `μ_k^{η,-} = \overline{μ_{-k}^η}`
  (`initialMode`).

We also prove how all of these decompose at the root of `•(T₁,…,T₅)`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate

namespace WaveTurbulence

open LabelledTree Torus Finset

variable {d : ℕ}

/-- Decorations `κ ∈ (ℤ_L^d)^{ℒ(T)}` of a tree, with frequencies labelled by `ℤ^d`. -/
abbrev Decoration (d : ℕ) (T : LabelledTree) := ↥T.leafSet → (Fin d → ℤ)

/-- The wave number `K_T(𝔳)(κ) = ∑_{𝔩 ≤ 𝔳} κ(𝔩)` of the vertex at position `v`. -/
def waveNumber (T : LabelledTree) (v : List (Fin 5)) (κ : Decoration d T) : Fin d → ℤ :=
  ∑ l ∈ univ.filter fun l : ↥T.leafSet ↦ v <+: l.1, κ l

/-- The decorations `𝒟_k(T) = {κ | K_T(r_T)(κ) = k}`. -/
abbrev Decorations (d : ℕ) (T : LabelledTree) (k : Fin d → ℤ) :=
  {κ : Decoration d T // waveNumber T [] κ = k}

/-- The node resonance factor
`Ω_𝔫^T(κ) = |K_T(𝔫)(κ)|² - ι_𝔫 ∑_{𝔫' ∈ C(𝔫)} ι_{𝔫'} |K_T(𝔫')(κ)|²` (children `𝔫 ++ [i]`). -/
def nodeResonance (L : ℝ) (T : LabelledTree) (v : List (Fin 5)) (κ : Decoration d T) : ℝ :=
  sqNorm (freq L (waveNumber T v κ)) -
    ((T.signAt v : ℤ) : ℝ) * ∑ i : Fin 5,
      ((T.signAt (v ++ [i]) : ℤ) : ℝ) * sqNorm (freq L (waveNumber T (v ++ [i]) κ))

/-- The vertex weight `Q_𝔫^T(κ) = Q_{ι_𝔫}^{η_𝔫}(K_T(𝔫₁)(κ), …, K_T(𝔫₅)(κ))`. -/
def nodeWeight (L : ℝ) (Q : Fin 2 → Multiplier d) (T : LabelledTree) (v : List (Fin 5))
    (κ : Decoration d T) : ℂ :=
  signedMultiplier (Q (T.colourAt v)) (T.signAt v) fun i ↦ freq L (waveNumber T (v ++ [i]) κ)

/-- The signed initial modes `μ_k^{η,ι}`: `μ_k^{η,+} = \widehat{f_ini^η}(k)` and
`μ_k^{η,-} = \overline{μ_{-k}^η}`. -/
def initialMode {L : ℝ} [Fact (0 < L)] (fIni : Fin 2 → WienerAlgebra d L) (η : Fin 2) (ι : ℤˣ)
    (k : Fin d → ℤ) : ℂ :=
  if ι = 1 then fourierHat (fIni η) k else conj (fourierHat (fIni η) (-k))

@[simp] theorem childSign_zero (ι : ℤˣ) : childSign ι 0 = ι := rfl
@[simp] theorem childSign_one (ι : ℤˣ) : childSign ι 1 = -ι := rfl
@[simp] theorem childSign_two (ι : ℤˣ) : childSign ι 2 = -ι := rfl
@[simp] theorem childSign_three (ι : ℤˣ) : childSign ι 3 = ι := rfl
@[simp] theorem childSign_four (ι : ℤˣ) : childSign ι 4 = ι := rfl

/-! ### Decomposition at the root of `•(T₀,…,T₄)` -/

section Node

variable {ι : ℤˣ} {η : Fin 2} {T₀ T₁ T₂ T₃ T₄ : LabelledTree}

local notation "𝐓" => node ι η T₀ T₁ T₂ T₃ T₄

theorem nil_not_mem_leafSet_node : [] ∉ 𝐓.leafSet := by
  rw [leafSet_node]
  exact nil_not_mem_map_consEmb _

theorem ne_nil_of_mem_leafSet_node {p : List (Fin 5)} (hp : p ∈ 𝐓.leafSet) : p ≠ [] := by
  rintro rfl
  exact nil_not_mem_leafSet_node hp

theorem tail_mem_leafSet_node {p : List (Fin 5)} (hp : p ∈ 𝐓.leafSet) :
    p.tail ∈ (𝐓.child (p.head (ne_nil_of_mem_leafSet_node hp))).leafSet := by
  have h := hp
  rw [← List.cons_head_tail (ne_nil_of_mem_leafSet_node hp)] at h
  exact (mem_leafSet_cons.mp h).2

/-- The leaf of `𝐓` corresponding to a leaf of the `i`-th child. -/
def leafIncl (i : Fin 5) (l : ↥(𝐓.child i).leafSet) : ↥𝐓.leafSet :=
  ⟨i :: l.1, mem_leafSet_cons.mpr ⟨⟨ι, η, T₀, T₁, T₂, T₃, T₄, rfl⟩, l.2⟩⟩

/-- `ℒ(•(T₀,…,T₄)) = ⨆ᵢ ℒ(Tᵢ)`. -/
def leafEquiv : ↥𝐓.leafSet ≃ Σ i : Fin 5, ↥(𝐓.child i).leafSet where
  toFun l := ⟨l.1.head (ne_nil_of_mem_leafSet_node l.2), ⟨l.1.tail, tail_mem_leafSet_node l.2⟩⟩
  invFun x := leafIncl x.1 x.2
  left_inv l := Subtype.ext (List.cons_head_tail _)
  right_inv := by rintro ⟨i, q, hq⟩; rfl

@[simp]
theorem leafEquiv_symm_apply (x : Σ i : Fin 5, ↥(𝐓.child i).leafSet) :
    leafEquiv.symm x = leafIncl x.1 x.2 := rfl

/-- The restriction of a decoration of `𝐓` to the `i`-th child. -/
def restrictChild (κ : Decoration d 𝐓) (i : Fin 5) : Decoration d (𝐓.child i) :=
  fun l ↦ κ (leafIncl i l)

/-- A decoration of `•(T₀,…,T₄)` is a tuple of decorations of the children. -/
def decorationEquiv : Decoration d 𝐓 ≃ ∀ i : Fin 5, Decoration d (𝐓.child i) where
  toFun κ := restrictChild κ
  invFun κs l := κs (leafEquiv l).1 (leafEquiv l).2
  left_inv κ := by
    funext l
    simp only [restrictChild]
    congr 1
    exact leafEquiv.symm_apply_apply l
  right_inv κs := by
    funext i l
    rfl

theorem waveNumber_cons (κ : Decoration d 𝐓) (i : Fin 5) (v : List (Fin 5)) :
    waveNumber 𝐓 (i :: v) κ = waveNumber (𝐓.child i) v (restrictChild κ i) := by
  unfold waveNumber
  rw [Finset.sum_filter, Finset.sum_filter, ← (leafEquiv (ι := ι) (η := η) (T₀ := T₀) (T₁ := T₁)
    (T₂ := T₂) (T₃ := T₃) (T₄ := T₄)).symm.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp [leafIncl, restrictChild, List.cons_prefix_cons]
  · intro j _ hji
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp only [leafEquiv_symm_apply, leafIncl, List.cons_prefix_cons, ite_eq_right_iff, and_imp]
    intro h
    exact absurd h.symm hji
  · simp

theorem waveNumber_nil (κ : Decoration d 𝐓) :
    waveNumber 𝐓 [] κ = ∑ i : Fin 5, waveNumber (𝐓.child i) [] (restrictChild κ i) := by
  unfold waveNumber
  simp only [List.nil_prefix, Finset.filter_true]
  rw [← (leafEquiv (ι := ι) (η := η) (T₀ := T₀) (T₁ := T₁) (T₂ := T₂) (T₃ := T₃)
    (T₄ := T₄)).symm.sum_comp, Fintype.sum_sigma]
  rfl

theorem signAt_cons (i : Fin 5) (v : List (Fin 5)) :
    𝐓.signAt (i :: v) = (𝐓.child i).signAt v := rfl

theorem colourAt_cons (i : Fin 5) (v : List (Fin 5)) :
    𝐓.colourAt (i :: v) = (𝐓.child i).colourAt v := rfl

@[simp] theorem signAt_nil : 𝐓.signAt [] = ι := rfl

@[simp] theorem colourAt_nil : 𝐓.colourAt [] = η := rfl

theorem nodeResonance_cons (L : ℝ) (κ : Decoration d 𝐓) (i : Fin 5) (v : List (Fin 5)) :
    nodeResonance L 𝐓 (i :: v) κ = nodeResonance L (𝐓.child i) v (restrictChild κ i) := by
  simp only [nodeResonance, List.cons_append, waveNumber_cons, signAt_cons]

theorem nodeWeight_cons (L : ℝ) (Q : Fin 2 → Multiplier d) (κ : Decoration d 𝐓) (i : Fin 5)
    (v : List (Fin 5)) :
    nodeWeight L Q 𝐓 (i :: v) κ = nodeWeight L Q (𝐓.child i) v (restrictChild κ i) := by
  simp only [nodeWeight, List.cons_append, waveNumber_cons, signAt_cons, colourAt_cons]

theorem nodeWeight_nil (L : ℝ) (Q : Fin 2 → Multiplier d) (κ : Decoration d 𝐓) :
    nodeWeight L Q 𝐓 [] κ = signedMultiplier (Q η) ι
      fun i ↦ freq L (waveNumber (𝐓.child i) [] (restrictChild κ i)) := by
  simp only [nodeWeight, List.nil_append, waveNumber_cons, signAt_nil, colourAt_nil]

theorem signAt_child_nil {n : ℕ} (hT : IsTree n ι η 𝐓) (i : Fin 5) :
    (𝐓.child i).signAt [] = childSign ι i := by
  cases hT with
  | node h₁ h₂ h₃ h₄ h₅ =>
    fin_cases i
    · exact h₁.sign_eq
    · exact h₂.sign_eq
    · exact h₃.sign_eq
    · exact h₄.sign_eq
    · exact h₅.sign_eq

/-- At the root of a tree of `𝒯^{ι,η}`, `Ω_{r_T}^T(κ)` is the resonance factor
`Ω(k, k₁, …, k₅)` of (1.5), with `k = K_T(r_T)(κ)` and `kᵢ` the wave numbers of the children. -/
theorem nodeResonance_nil {n : ℕ} (hT : IsTree n ι η 𝐓) (L : ℝ) (κ : Decoration d 𝐓) :
    nodeResonance L 𝐓 [] κ = resonanceFactor (freq L (waveNumber 𝐓 [] κ))
      fun i ↦ freq L (waveNumber (𝐓.child i) [] (restrictChild κ i)) := by
  have hι : ((ι : ℤ) : ℝ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or ι with rfl | rfl <;> norm_num
  simp only [nodeResonance, resonanceFactor, List.nil_append, waveNumber_cons, signAt_cons,
    signAt_nil, signAt_child_nil hT, Fin.sum_univ_five, childSign_zero, childSign_one,
    childSign_two, childSign_three, childSign_four, Units.val_neg, Int.cast_neg]
  generalize sqNorm (freq L (waveNumber (𝐓.child 0) [] (restrictChild κ 0))) = K₀
  generalize sqNorm (freq L (waveNumber (𝐓.child 1) [] (restrictChild κ 1))) = K₁
  generalize sqNorm (freq L (waveNumber (𝐓.child 2) [] (restrictChild κ 2))) = K₂
  generalize sqNorm (freq L (waveNumber (𝐓.child 3) [] (restrictChild κ 3))) = K₃
  generalize sqNorm (freq L (waveNumber (𝐓.child 4) [] (restrictChild κ 4))) = K₄
  linear_combination (-(K₀ - K₁ - K₂ + K₃ + K₄)) * hι

end Node

end WaveTurbulence
