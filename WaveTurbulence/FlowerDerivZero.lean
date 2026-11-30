/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.FlowerCouples
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Vanishing of the differentiated flower-couple kernels for `n < 4`

For the time derivatives of the flower kernels, the sum of the differentiated flower-couple
kernels `𝒢'_C` vanishes for `n = b₁ + b₂ < 4`. If `b₁ + b₂ < 4` and `b_i ≥ m_i ≥ 1`, some
`m_i = 1`; then `P(𝔣_i)` is the root (`flowerParent_eq_rootNode_iff`), and `𝒢'_C = 0` by the
definition of `derivKernel`.
-/

@[expose] public section

namespace WaveTurbulence

open Finset

theorem derivKernel_sum_eq_zero_of_lt_four {d : ℕ} (β L δ : ℝ) (Q : Fin 2 → Multiplier d)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) (N : ℕ) {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (b₁ b₂ : ℕ) (η η' η𝔣 η𝔣' : Fin 2) (ι ι𝔣 : ℤˣ) (hb : b₁ + b₂ < 4)
    (tt ss : FlowerCouple N m₁ m₂ η η' ι → ℝ) (kk kf : FlowerCouple N m₁ m₂ η η' ι → Fin d → ℤ)
    (_hts : ∀ C, 0 ≤ ss C ∧ ss C ≤ tt C ∧ tt C ≤ δ) :
    ∑ C ∈ (flowerCoupleFinset N m₁ b₁ m₂ b₂ hm₁ hm₂ η η' ι ι𝔣 η𝔣 η𝔣').attach,
      ‖C.1.derivKernel (L ^ (-1 / β)) L Q M hm₁ hm₂ (FlowerCouple.σ_flowerLeaf_of_mem C.2)
        (tt C.1) (ss C.1) (kk C.1) (kf C.1)‖ = 0 := by
  refine sum_eq_zero fun C _ ↦ ?_
  have hC := (Set.Finite.mem_toFinset _).mp C.2
  obtain ⟨h0, h1⟩ := FlowerCouple.numNodes_eq hC
  have l0 := C.1.T₀.le_numNodes
  have l1 := C.1.T₁.le_numNodes
  have hroot : C.1.T₀.flowerParent hm₁ = C.1.T₀.rootNode hm₁ ∨
      C.1.T₁.flowerParent hm₂ = C.1.T₁.rootNode hm₂ := by
    rw [FlowerTree.flowerParent_eq_rootNode_iff, FlowerTree.flowerParent_eq_rootNode_iff]
    omega
  rw [FlowerCouple.derivKernel, ite_eq_left_iff.mpr (fun h ↦ absurd hroot h), norm_zero]

end WaveTurbulence
