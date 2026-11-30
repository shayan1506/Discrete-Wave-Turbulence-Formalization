/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.SignedOperatorBounds
public import WaveTurbulence.Trees
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The tree terms `J_T` and complex conjugation

Definition 2.4 (eq. (2.5)). For `T ∈ 𝒯_n^{ι,η}`,
`J_T(t) = f_ini^{η,ι}` if `n = 0`, and
`J_T(t) = ∫_0^t C^ι(τ, J_{T₁}(τ), …, J_{T₅}(τ)) dτ` if `T = •(T₁,…,T₅)`,
where `C^ι` is the operator `C_η^ι` of Definition 2.1, with the colour `η` of the root, and
`f_ini^{η,ι} = (f_ini^η)^ι`. The time integral is the Bochner integral in the Wiener algebra
`A(𝕋_L^d)`, over the oriented interval from `0` to `t`.

Well-definedness of (2.5): `t ↦ J_T(t)` is continuous (`continuous_treeTermAux`), hence the
Duhamel integrand `τ ↦ C^ι(τ, J_{T₁}(τ), …, J_{T₅}(τ))` is continuous and interval-integrable
(`intervalIntegrable_treeIntegrand`), so the Bochner integral in (2.5) is a genuine integral.

Complex conjugation: if `T'` is obtained from `T ∈ 𝒯_n^{ι,η}` by multiplying all vertex signs by
`-1`, then `\overline{J_T} = J_{T'}` (`conjugate_treeTermAux`). The library uses this in its proof
of Lemma 2.5 for the sign `ι = -`.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree

variable {d : ℕ} {L : ℝ} [Fact (0 < L)]

namespace WienerAlgebra

/-- Signed conjugation `f^ι` of a function: `f^+ = f` and `f^- = \bar f`. -/
def signConjugate (ι : ℤˣ) (f : WienerAlgebra d L) : WienerAlgebra d L :=
  if ι = 1 then f else conjugate f

@[simp]
theorem signConjugate_one (f : WienerAlgebra d L) : signConjugate 1 f = f := by
  simp [signConjugate]

@[simp]
theorem signConjugate_neg_one (f : WienerAlgebra d L) : signConjugate (-1) f = conjugate f := by
  simp [signConjugate]

/-- `(f^ι)^{ι'} = f^{ι'ι}`. -/
theorem signConjugate_signConjugate (ι' ι : ℤˣ) (f : WienerAlgebra d L) :
    signConjugate ι' (signConjugate ι f) = signConjugate (ι' * ι) f := by
  rcases Int.units_eq_one_or ι' with rfl | rfl <;>
    rcases Int.units_eq_one_or ι with rfl | rfl <;> simp

/-- Complex conjugation commutes with the (Bochner) time integral; no integrability is needed
since conjugation is a real-linear isometric equivalence. -/
theorem conjugate_intervalIntegral (F : ℝ → WienerAlgebra d L) (a b : ℝ) :
    conjugate (∫ τ in a..b, F τ) = ∫ τ in a..b, conjugate (F τ) :=
  ((conjₗᵢ (d := d) (L := L)).toLinearIsometry.intervalIntegral_comp_comm F).symm

end WienerAlgebra

open WienerAlgebra

variable (ε : ℝ) (Q : Fin 2 → Multiplier d) (fIni : Fin 2 → WienerAlgebra d L)

/-- The signed initial datum `f_ini^{η,ι} = (f_ini^η)^ι`. -/
def signedInitialDatum (ι : ℤˣ) (η : Fin 2) : WienerAlgebra d L :=
  signConjugate ι (fIni η)

/-- The recursion (2.5), evaluated on an arbitrary labelled tree using the vertex labels; on
`𝒯_n^{ι,η}` it is the paper's `J_T` (see `treeTerm`). -/
def treeTermAux : LabelledTree → ℝ → WienerAlgebra d L
  | leaf ι η, _ => signedInitialDatum fIni ι η
  | node ι η T₁ T₂ T₃ T₄ T₅, t =>
      ∫ τ in (0 : ℝ)..t, signedOperator ε Q η ι τ
        ![treeTermAux T₁ τ, treeTermAux T₂ τ, treeTermAux T₃ τ, treeTermAux T₄ τ,
          treeTermAux T₅ τ]

/-- The tree term `J_T(t)` of Definition 2.4, for `T ∈ 𝒯_n^{ι,η}`. -/
def treeTerm {n : ℕ} {ι : ℤˣ} {η : Fin 2} (T : trees n ι η) (t : ℝ) : WienerAlgebra d L :=
  treeTermAux ε Q fIni T.1 t

/-- The two defining equations of (2.5). -/
theorem treeTerm_leaf {ι : ℤˣ} {η : Fin 2} (t : ℝ) :
    treeTerm ε Q fIni (⟨leaf ι η, mem_trees_zero.mpr rfl⟩ : trees 0 ι η) t =
      signedInitialDatum fIni ι η :=
  rfl

theorem treeTerm_node {n₁ n₂ n₃ n₄ n₅ : ℕ} {ι : ℤˣ} {η : Fin 2}
    (T₁ : trees n₁ ι η) (T₂ : trees n₂ (-ι) η) (T₃ : trees n₃ (-ι) η)
    (T₄ : trees n₄ ι (1 - η)) (T₅ : trees n₅ ι (1 - η)) (t : ℝ) :
    treeTerm ε Q fIni
        (⟨node ι η T₁ T₂ T₃ T₄ T₅, IsTree.node T₁.2 T₂.2 T₃.2 T₄.2 T₅.2⟩ :
          trees (n₁ + n₂ + n₃ + n₄ + n₅ + 1) ι η) t =
      ∫ τ in (0 : ℝ)..t, signedOperator ε Q η ι τ
        ![treeTerm ε Q fIni T₁ τ, treeTerm ε Q fIni T₂ τ, treeTerm ε Q fIni T₃ τ,
          treeTerm ε Q fIni T₄ τ, treeTerm ε Q fIni T₅ τ] :=
  rfl

/-! ### Well-definedness: continuity and integrability -/

theorem continuous_vecFive {X : Type*} [TopologicalSpace X]
    {g₁ g₂ g₃ g₄ g₅ : X → WienerAlgebra d L} (h₁ : Continuous g₁) (h₂ : Continuous g₂)
    (h₃ : Continuous g₃) (h₄ : Continuous g₄) (h₅ : Continuous g₅) :
    Continuous fun x ↦ ![g₁ x, g₂ x, g₃ x, g₄ x, g₅ x] := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅

/-- The Duhamel integrand at a node `•(T₁,…,T₅)` with root sign `ι` and colour `η`. -/
def treeIntegrand (ι : ℤˣ) (η : Fin 2) (T₁ T₂ T₃ T₄ T₅ : LabelledTree) (τ : ℝ) :
    WienerAlgebra d L :=
  signedOperator ε Q η ι τ
    ![treeTermAux ε Q fIni T₁ τ, treeTermAux ε Q fIni T₂ τ, treeTermAux ε Q fIni T₃ τ,
      treeTermAux ε Q fIni T₄ τ, treeTermAux ε Q fIni T₅ τ]

theorem treeTermAux_node (ι : ℤˣ) (η : Fin 2) (T₁ T₂ T₃ T₄ T₅ : LabelledTree) :
    treeTermAux ε Q fIni (node ι η T₁ T₂ T₃ T₄ T₅) =
      fun t ↦ ∫ τ in (0 : ℝ)..t, treeIntegrand ε Q fIni ι η T₁ T₂ T₃ T₄ T₅ τ :=
  rfl

theorem continuous_treeTermAux (T : LabelledTree) : Continuous (treeTermAux ε Q fIni T) := by
  induction T with
  | leaf ι η => exact continuous_const
  | node ι η T₁ T₂ T₃ T₄ T₅ h₁ h₂ h₃ h₄ h₅ =>
    have hF : Continuous (treeIntegrand ε Q fIni ι η T₁ T₂ T₃ T₄ T₅) := by
      unfold treeIntegrand
      exact Continuous.signedOperator ε Q η ι continuous_id (continuous_vecFive h₁ h₂ h₃ h₄ h₅)
    rw [treeTermAux_node]
    exact continuous_iff_continuousAt.mpr fun t ↦
      (hF.integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt

theorem continuous_treeIntegrand (ι : ℤˣ) (η : Fin 2) (T₁ T₂ T₃ T₄ T₅ : LabelledTree) :
    Continuous (treeIntegrand ε Q fIni ι η T₁ T₂ T₃ T₄ T₅) := by
  unfold treeIntegrand
  exact Continuous.signedOperator ε Q η ι continuous_id (continuous_vecFive
    (continuous_treeTermAux ε Q fIni T₁) (continuous_treeTermAux ε Q fIni T₂)
    (continuous_treeTermAux ε Q fIni T₃) (continuous_treeTermAux ε Q fIni T₄)
    (continuous_treeTermAux ε Q fIni T₅))

/-- **Well-definedness of (2.5).** The Duhamel integrand is interval-integrable on every
interval, so the time integral in (2.5) is a genuine (Bochner) integral. -/
theorem intervalIntegrable_treeIntegrand (ι : ℤˣ) (η : Fin 2) (T₁ T₂ T₃ T₄ T₅ : LabelledTree)
    (a b : ℝ) :
    IntervalIntegrable (treeIntegrand ε Q fIni ι η T₁ T₂ T₃ T₄ T₅) MeasureTheory.volume a b :=
  (continuous_treeIntegrand ε Q fIni ι η T₁ T₂ T₃ T₄ T₅).intervalIntegrable a b

/-! ### Complex conjugation -/

/-- Conjugation of the signed operator in the form used for the conjugation of the tree terms:
`\overline{C^{η,ι}(t, g)} = C^{η,-ι}(t, \bar g)`. -/
theorem conjugate_signedOperator (ι : ℤˣ) (t : ℝ) (g : Fin 5 → WienerAlgebra d L) :
    conjugate (signedOperator ε Q η ι t g) =
      signedOperator ε Q η (-ι) t (fun i ↦ conjugate (g i)) := by
  rw [signedOperator_neg]
  simp only [conjugate_conjugate]

theorem conjugate_treeTermAux (T : LabelledTree) (t : ℝ) :
    conjugate (treeTermAux ε Q fIni T t) = treeTermAux ε Q fIni (T.mulSign (-1)) t := by
  induction T generalizing t with
  | leaf ι η =>
    simp only [treeTermAux, mulSign, signedInitialDatum, ← signConjugate_neg_one,
      signConjugate_signConjugate]
  | node ι η T₁ T₂ T₃ T₄ T₅ h₁ h₂ h₃ h₄ h₅ =>
    simp only [treeTermAux, mulSign, neg_one_mul]
    rw [conjugate_intervalIntegral]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    simp only [conjugate_signedOperator]
    congr 1
    ext i : 1
    fin_cases i
    · exact h₁ τ
    · exact h₂ τ
    · exact h₃ τ
    · exact h₄ τ
    · exact h₅ τ

end WaveTurbulence
