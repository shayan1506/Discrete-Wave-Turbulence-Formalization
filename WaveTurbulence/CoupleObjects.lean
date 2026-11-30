/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.Couples
public import WaveTurbulence.CouplingPairings
public import WaveTurbulence.FourierTreeFormula
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The couple objects `𝒩(C)`, `Q_𝔫`, `Ω_𝔫`, `I_C(t)` and `J_C`

The objects of Proposition 2.12: the couple term `J_C` of eq. (2.13), with `Q_𝔫` and `Ω_𝔫` of
eq. (2.14), `I_C(t) = I_{T₁}(t) × I_{T₂}(t)`, and `n(C) = |𝒩(C)|` and `𝒟_k(C)` from
Definition 2.10.

For a couple `C = (T, T', σ)`:
* the nodes are `𝒩(C) = 𝒩(T) ⊔ 𝒩(T')` (`Couple.Node`), with signs and colours from the trees;
* `Q_𝔫(κ) = Q_{ι_𝔫}^{η_𝔫}(K_C(𝔫₁)(κ), …, K_C(𝔫₅)(κ))` (`Couple.nodeWeight`);
* `Ω_𝔫(κ) = |K_C(𝔫)(κ)|² - ι_𝔫 ∑_{𝔫' ∈ C(𝔫)} ι_{𝔫'} |K_C(𝔫')(κ)|²` (`Couple.nodeResonance`);
* `I_C(t) = I_T(t) × I_{T'}(t)` (`Couple.timeDomain`);
* `𝒟_k(C) = {κ | K_C(r_C)(κ) = k}` (`Couple.Decorations`);
* `J_C(ε^{-1}t, k)` is the right-hand side of eq. (2.13) (`Couple.coupleTerm`).

Finally `coupleFinset n n' η η' ι ι'` enumerates `𝒞_{n,n'}^{η,η',ι,ι'}` (`mem_coupleFinset`).
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree Finset MeasureTheory Torus

namespace Couple

variable (C : Couple) {d : ℕ}

/-- The nodes `𝒩(C) = 𝒩(T) ⊔ 𝒩(T')` of a couple. -/
abbrev Node := ↥C.T.nodeSet ⊕ ↥C.T'.nodeSet

/-- The sign `ι_𝔫` of a node of a couple. -/
def nodeSign : C.Node → ℤˣ :=
  Sum.elim (fun v ↦ C.T.signAt v.1) (fun v ↦ C.T'.signAt v.1)

/-- The colour `η_𝔩` of a leaf of a couple. -/
def leafColour : CoupleLeaf C.T C.T' → Fin 2 :=
  Sum.elim (fun l ↦ C.T.colourAt l.1) (fun l ↦ C.T'.colourAt l.1)

/-- The vertex weight `Q_𝔫(κ) = Q_{ι_𝔫}^{η_𝔫}(K_C(𝔫₁)(κ), …, K_C(𝔫₅)(κ))` of eq. (2.14); the
children of the node at position `v` are at `v ++ [i]`. -/
def nodeWeight (L : ℝ) (Q : Fin 2 → Multiplier d) (κ : C.Decoration d) : C.Node → ℂ :=
  Sum.elim
    (fun v ↦ signedMultiplier (Q (C.T.colourAt v.1)) (C.T.signAt v.1)
      fun i ↦ freq L (C.nodeWaveLeft κ (v.1 ++ [i])))
    (fun v ↦ signedMultiplier (Q (C.T'.colourAt v.1)) (C.T'.signAt v.1)
      fun i ↦ freq L (C.nodeWaveRight κ (v.1 ++ [i])))

/-- The local phase `Ω_𝔫(κ) = |K_C(𝔫)(κ)|² - ι_𝔫 ∑_{𝔫' ∈ C(𝔫)} ι_{𝔫'} |K_C(𝔫')(κ)|²`,
eq. (2.14). -/
def nodeResonance (L : ℝ) (κ : C.Decoration d) : C.Node → ℝ :=
  Sum.elim
    (fun v ↦ sqNorm (freq L (C.nodeWaveLeft κ v.1)) -
      ((C.T.signAt v.1 : ℤ) : ℝ) * ∑ i : Fin 5,
        ((C.T.signAt (v.1 ++ [i]) : ℤ) : ℝ) * sqNorm (freq L (C.nodeWaveLeft κ (v.1 ++ [i]))))
    (fun v ↦ sqNorm (freq L (C.nodeWaveRight κ v.1)) -
      ((C.T'.signAt v.1 : ℤ) : ℝ) * ∑ i : Fin 5,
        ((C.T'.signAt (v.1 ++ [i]) : ℤ) : ℝ) * sqNorm (freq L (C.nodeWaveRight κ (v.1 ++ [i]))))

/-- The time domain `I_C(t) = I_T(t) × I_{T'}(t)`. -/
def timeDomain (t : ℝ) : Set (C.Node → ℝ) :=
  {τ | (fun v ↦ τ (Sum.inl v)) ∈ C.T.timeDomain t ∧ (fun v ↦ τ (Sum.inr v)) ∈ C.T'.timeDomain t}

/-- The decorations `𝒟_k(C) = {κ ∈ (ℤ_L^d)^{ℒ(C)_+} | K_C(r_C)(κ) = k}`. -/
abbrev Decorations (d : ℕ) (k : Fin d → ℤ) := {κ : C.Decoration d // C.nodeWaveLeft κ [] = k}

/-- The couple term `J_C(ε^{-1}t, k)` of eq. (2.13):
`(-i/L^{2d})^{n(C)} ∏_{𝔫 ∈ 𝒩(C)} ι_𝔫 ∑_{κ ∈ 𝒟_k(C)} ∏_{𝔫 ∈ 𝒩(C)} Q_𝔫(κ)
  ∫_{I_C(t)} ∏_{𝔫 ∈ 𝒩(C)} e^{i ι_𝔫 ε^{-1} Ω_𝔫(κ) t_𝔫} dt_𝔫 ∏_{𝔩 ∈ ℒ(C)_+} M^{η_𝔩,η_{σ(𝔩)}}(κ(𝔩))`,
with `n(C) = |𝒩(C)|`. -/
def coupleTerm (ε L : ℝ) (Q : Fin 2 → Multiplier d) (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ)
    (t : ℝ) (k : Fin d → ℤ) : ℂ :=
  (-Complex.I / (L : ℂ) ^ (2 * d)) ^ Fintype.card C.Node *
    (∏ v : C.Node, ((C.nodeSign v : ℤ) : ℂ)) *
    ∑' κ : C.Decorations d k,
      (∏ v : C.Node, C.nodeWeight L Q κ.1 v) *
        (∫ τ in C.timeDomain t, ∏ v : C.Node,
          Complex.exp (Complex.I * ((C.nodeSign v : ℤ) : ℂ) * (ε⁻¹ : ℂ) *
            (C.nodeResonance L κ.1 v : ℂ) * τ v)) *
        ∏ l : C.PosLeaf, M (C.leafColour l.1) (C.leafColour (C.σ l.1)) (freq L (κ.1 l))

end Couple

/-! ### The finite set of couples -/

theorem couples_finite (n n' : ℕ) (η η' : Fin 2) (ι ι' : ℤˣ) :
    (couples n n' η η' ι ι').Finite := by
  let S := {p : LabelledTree × LabelledTree // p ∈ treesFinset n ι η ×ˢ treesFinset n' ι' η'}
  let Φ : (Σ p : S, {σ : CoupleLeaf p.1.1 p.1.2 → CoupleLeaf p.1.1 p.1.2 // IsCouplingMap σ}) →
      Couple := fun x ↦ ⟨x.1.1.1, x.1.1.2, x.2.1, x.2.2⟩
  refine (Set.finite_range Φ).subset fun C hC ↦ ?_
  have hp : (C.T, C.T') ∈ treesFinset n ι η ×ˢ treesFinset n' ι' η' :=
    mem_product.mpr ⟨mem_treesFinset.mpr hC.1, mem_treesFinset.mpr hC.2⟩
  exact ⟨⟨⟨(C.T, C.T'), hp⟩, ⟨C.σ, C.isCouplingMap⟩⟩, rfl⟩

/-- The finite set `𝒞_{n,n'}^{η,η',ι,ι'}` of couples (Definition 2.9). -/
def coupleFinset (n n' : ℕ) (η η' : Fin 2) (ι ι' : ℤˣ) : Finset Couple :=
  (couples_finite n n' η η' ι ι').toFinset

theorem mem_coupleFinset {n n' : ℕ} {η η' : Fin 2} {ι ι' : ℤˣ} {C : Couple} :
    C ∈ coupleFinset n n' η η' ι ι' ↔ C ∈ couples n n' η η' ι ι' :=
  Set.Finite.mem_toFinset _

end WaveTurbulence
