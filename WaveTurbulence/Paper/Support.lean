/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.Paper.Statement

/-!
# The support of the effective cubic map

Section 1.2.2 of the paper, after eq. (1.9): "By (1.9), `supp 𝓑(u,v,w) ⊆ supp w`, where the
support of a triple denotes the union of the supports of its components."

* `effB_eq_zero_of_eq_zero`, `effBx_eq_zero_of_eq_zero`: if every component of `w` vanishes at
  `ξ`, every component of `𝓑(u,v,w)` vanishes at `ξ`. There is no hypothesis on `Q`, `u`, `v`:
  every term of the integrands of eq. (1.9) carries a factor `w^η(ξ)` or `w^{×,η}(ξ)`.
* `EffTriple.tsupport` (the support of a triple), `effBTriple` (the triple `𝓑(u,v,w)`) and
  `tsupport_effBTriple_subset`: the sentence of the paper, with `supp` the closed support
  (`tsupport`); `support_effBTriple_subset` is the same inclusion for the sets where the components
  do not vanish.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open Set

set_option autoImplicit false

namespace WaveTurbulence

variable {d : ℕ}

/-- **Pointwise vanishing, diagonal components** (Section 1.2.2): if `w⁰(ξ) = w¹(ξ) = 0` and
`w^×(ξ) = 0`, then `𝓑^η(u,v,w)(ξ) = 0`. -/
theorem effB_eq_zero_of_eq_zero (Q : Fin 2 → Multiplier d) (η : Fin 2) (u v w : EffTriple d)
    {ξ : Fin d → ℝ} (h0 : w.diag 0 ξ = 0) (h1 : w.diag 1 ξ = 0) (hx : w.cross ξ = 0) :
    effB Q η u v w ξ = 0 := by
  have hη : w.diag η ξ = 0 := by fin_cases η <;> assumption
  have hc : crossOrient (1 - η) w.cross ξ = 0 := by
    unfold crossOrient
    split_ifs <;> simp [hx]
  simp [effB, hη, hc]

/-- **Pointwise vanishing, cross component** (Section 1.2.2): if `w⁰(ξ) = w¹(ξ) = 0` and
`w^×(ξ) = 0`, then `𝓑^×(u,v,w)(ξ) = 0`. -/
theorem effBx_eq_zero_of_eq_zero (Q : Fin 2 → Multiplier d) (u v w : EffTriple d)
    {ξ : Fin d → ℝ} (h0 : w.diag 0 ξ = 0) (h1 : w.diag 1 ξ = 0) (hx : w.cross ξ = 0) :
    effBx Q u v w ξ = 0 := by
  simp [effBx, h0, h1, hx]

/-- The support of a triple `u = (u⁰, u¹, u^×)`: the union of the supports (closures of the sets
where the components do not vanish) of its components (Section 1.2.2). -/
def EffTriple.tsupport (u : EffTriple d) : Set (Fin d → ℝ) :=
  _root_.tsupport (u.diag 0) ∪ _root_.tsupport (u.diag 1) ∪ _root_.tsupport u.cross

/-- The union of the sets where the components of `u` do not vanish. -/
def EffTriple.support (u : EffTriple d) : Set (Fin d → ℝ) :=
  Function.support (u.diag 0) ∪ Function.support (u.diag 1) ∪ Function.support u.cross

/-- The triple `𝓑(u,v,w) = (𝓑⁰(u,v,w), 𝓑¹(u,v,w), 𝓑^×(u,v,w))` of eq. (1.9). -/
def effBTriple (Q : Fin 2 → Multiplier d) (u v w : EffTriple d) : EffTriple d :=
  ⟨fun η ↦ effB Q η u v w, effBx Q u v w⟩

/-- The support of a triple is the closure of the union of the sets where its components do not
vanish. -/
theorem EffTriple.tsupport_eq_closure (u : EffTriple d) : u.tsupport = closure u.support := by
  simp only [EffTriple.tsupport, EffTriple.support, _root_.tsupport, closure_union]

theorem mem_support_of_mem_support_effBTriple (Q : Fin 2 → Multiplier d) (u v w : EffTriple d)
    {ξ : Fin d → ℝ} (h : ξ ∈ (effBTriple Q u v w).support) : ξ ∈ w.support := by
  by_contra hw
  simp only [EffTriple.support, mem_union, Function.mem_support, not_or, not_not] at hw
  obtain ⟨⟨h0, h1⟩, hx⟩ := hw
  simp only [EffTriple.support, effBTriple, mem_union, Function.mem_support,
    effB_eq_zero_of_eq_zero Q _ u v w h0 h1 hx, effBx_eq_zero_of_eq_zero Q u v w h0 h1 hx,
    ne_eq, not_true_eq_false, or_self] at h

/-- `{𝓑(u,v,w) ≠ 0} ⊆ {w ≠ 0}`, componentwise unions (Section 1.2.2). -/
theorem support_effBTriple_subset (Q : Fin 2 → Multiplier d) (u v w : EffTriple d) :
    (effBTriple Q u v w).support ⊆ w.support :=
  fun _ h ↦ mem_support_of_mem_support_effBTriple Q u v w h

/-- **`supp 𝓑(u,v,w) ⊆ supp w`** (Section 1.2.2, after eq. (1.9)), with the support of a triple
the union of the supports of its components. -/
theorem tsupport_effBTriple_subset (Q : Fin 2 → Multiplier d) (u v w : EffTriple d) :
    (effBTriple Q u v w).tsupport ⊆ w.tsupport := by
  rw [EffTriple.tsupport_eq_closure, EffTriple.tsupport_eq_closure]
  exact closure_mono (support_effBTriple_subset Q u v w)

end WaveTurbulence
