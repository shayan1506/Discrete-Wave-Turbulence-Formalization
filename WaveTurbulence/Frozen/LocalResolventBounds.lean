/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.Paper.Section3Resolvent

/-!
# Lemma 3.12

Lemma 3.12 of S. Zahedi, *Discrete wave turbulence for a coupled system of quintic Schrödinger
equations*, its first display and eq. (3.19): the local resolvent bounds, with the gain
`ε^{(j/16) min(1, 2β)}` at good nodes. The author approved this statement. Its proof is
`WaveTurbulence.local_resolvent_bounds`. It is stated in the library's convention, explained in
`docs/ERRATA-AND-DEVIATIONS.md`.
-/

public section

namespace WaveTurbulence.Frozen

open WaveTurbulence
open LabelledTree Finset Torus MeasureTheory Couple
open scoped NNReal

theorem local_resolvent_bounds {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β) (BQ I : ℝ)
    (K : ℝ≥0) :
    ∃ Λ > (0 : ℝ),
      (∀ L : ℝ, 1 ≤ 2 * Real.pi * L → ∀ δ : ℝ, 0 < δ →
        ∀ Q : Fin 2 → Multiplier d, (∀ η, ‖Q η‖ ≤ BQ) → (∀ η, LipschitzWith K fun p ↦ Q η p) →
          (∀ η, Integrable fun p ↦ Q η p) → (∀ η ι, ∫ p, ‖signedMultiplier (Q η) ι p‖ ≤ I) →
        ∀ (C : Couple) {n₁ n₂ : ℕ} {ι₁ ι₂ : ℤˣ} {η₁ η₂ : Fin 2}, C.T ∈ trees n₁ ι₁ η₁ →
          C.T' ∈ trees n₂ ι₂ η₂ → ∀ e ∈ C.compatibleOrders,
        ∀ (a : Fin (Fintype.card C.Node)) (x : Fin (Fintype.card C.Node) → Fin 5 → Fin d → ℤ)
          (k : Fin d → ℤ) (ξ : ℝ) (S : Finset (Fin 5 → Fin d → ℤ)),
          (∀ z ∈ S, ∀ i, C.child (e a) i ∉ C.freeSet (C.edgeEnum e) → z i = 0) →
          (L ^ (C.nodeDeg e (e a) * d))⁻¹ * ∑ z ∈ S,
              C.resolventFactor e L (L ^ (-1 / β)) δ ξ Q
                (C.coordMapInv e fun g ↦ C.assemble e (Function.update x a z) k g.1) (e a) ^
                  (6 * d + 2) ≤
            Λ * (δ / Fintype.card C.Node) ^ (6 * d + 2)) ∧
      (∀ ρ : ℝ, 0 < ρ → ∀ δ : ℝ, 0 < δ → ∃ L₀ > (0 : ℝ), ∀ L : ℝ, L₀ ≤ L →
        ∀ Q : Fin 2 → Multiplier d, (∀ η, ‖Q η‖ ≤ BQ) → (∀ η, LipschitzWith K fun p ↦ Q η p) →
          (∀ η, Integrable fun p ↦ Q η p) → (∀ η ι, ∫ p, ‖signedMultiplier (Q η) ι p‖ ≤ I) →
        ∀ (C : Couple) {n₁ n₂ : ℕ} {ι₁ ι₂ : ℤˣ} {η₁ η₂ : Fin 2}, C.T ∈ trees n₁ ι₁ η₁ →
          C.T' ∈ trees n₂ ι₂ η₂ → 1 ≤ Fintype.card C.Node →
          (Fintype.card C.Node : ℝ) ≤ |Real.log (L ^ (-1 / β))| ^ 3 →
          ∀ e ∈ C.compatibleOrders,
        ∀ (a : Fin (Fintype.card C.Node)) (x : Fin (Fintype.card C.Node) → Fin 5 → Fin d → ℤ)
          (k : Fin d → ℤ),
          C.IsGoodAt e L (L ^ (-1 / β))
            (C.vtxWave (C.coordMapInv e fun g ↦ C.assemble e x k g.1)) (e a) →
        ∀ (ξ : ℝ) (zc : Fin 5 → Fin d → ℝ) (S : Finset (Fin 5 → Fin d → ℤ)),
          (∀ z ∈ S, ∀ i, (C.child (e a) i ∉ C.freeSet (C.edgeEnum e) → z i = 0) ∧
            (C.child (e a) i ∈ C.freeSet (C.edgeEnum e) →
              sqNorm (freq L (z i) - zc i) ≤ (ρ * Fintype.card C.Node) ^ 2)) →
          (L ^ (C.nodeDeg e (e a) * d))⁻¹ * ∑ z ∈ S,
              C.resolventFactor e L (L ^ (-1 / β)) δ ξ Q
                (C.coordMapInv e fun g ↦ C.assemble e (Function.update x a z) k g.1) (e a) ^
                  (6 * d + 2) ≤
            Λ * (δ / Fintype.card C.Node) ^ (6 * d + 2) *
              (L ^ (-1 / β)) ^ ((C.nodeDeg e (e a) : ℝ) / 16 * min 1 (2 * β))) := by
  exact WaveTurbulence.local_resolvent_bounds hd hβ BQ I K

end WaveTurbulence.Frozen
