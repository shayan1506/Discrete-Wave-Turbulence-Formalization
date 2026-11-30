/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.FlowerX
public import WaveTurbulence.QNLSSystem
public import WaveTurbulence.FlowerDecomposition

/-!
# Bridges between the operators on `𝒳²` and on Wiener-algebra paths

The operators of Sections 3.5 and 3.6 on `𝒳²` (`FlowerX.lean`) agree with the internal
Wiener-algebra operators of `FlowerTrees.lean` through `toWiener`:

* `toWiener_flowerLinearX` (`𝓛`), `toWiener_flowerLinearX_pow` (`𝓛^m`),
  `toWiener_flowerForcingX` (`𝒲`), `toWiener_flowerRemainderX` (`𝓡`);
* `isIPSolutionX_add_iff`: the remainder equation (3.46) on `𝒳²`, as an equivalence.

Helpers carry the prefix `bridgeAux_`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal ComplexConjugate
open MeasureTheory Set

set_option autoImplicit false

namespace WaveTurbulence

open Torus Sobolev

/-! ## Helpers -/

section BridgeAux

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {s : ℝ} {hs : (d : ℝ) / 2 < s}
variable (ε : ℝ) (Q : Fin 2 → Multiplier d) (fIni : Fin 2 → WienerAlgebra d L)

/-- The Duhamel integral of an `𝒳²` path, read in `A`, is the A-level integral of any A-level
integrand that agrees with it on `[0,T]`. -/
theorem bridgeAux_toWiener_duhamelX {T : ℝ} (g : PathPair d L s hs T) (η : Fin 2)
    (t : Icc (0 : ℝ) T) (G : ℝ → WienerAlgebra d L)
    (hG : ∀ τ : Icc (0 : ℝ) T, (g η τ).toWiener = G τ) :
    (duhamelX T g η t).toWiener = ∫ τ in (0 : ℝ)..t, G τ := by
  rw [duhamelX_apply, toWiener_intervalIntegral
    ((ContinuousMap.IccExtend _ _).continuous.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [Set.uIcc_of_le t.2.1] at hτ
  have hτT : τ ∈ Icc (0 : ℝ) T := ⟨hτ.1, hτ.2.trans t.2.2⟩
  simp only [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ hτT]
  exact hG ⟨τ, hτT⟩

/-- `\tilde C^η` on `𝒳²`, read in `A` at time `τ`, is `flowerOperator` of the A-level values. -/
theorem bridgeAux_toWiener_tildeCX {T : ℝ} (u : Fin 5 → PathPair d L s hs T) (η : Fin 2)
    (τ : Icc (0 : ℝ) T) (a : Fin 5 → Fin 2 → WienerAlgebra d L)
    (ha : ∀ l e, (u l e τ).toWiener = a l e) :
    (tildeCX ε Q T u η τ).toWiener = flowerOperator ε Q η τ a := by
  rw [tildeCX_apply, toWiener_signedOperatorHs, flowerOperator]
  congr 1
  funext i
  fin_cases i <;> simp [ha]

/-- `F_{≤N}` on `𝒳²`, read in `A`, is the A-level `dysonPartialSum`. -/
theorem bridgeAux_toWiener_dysonPartialSumX {R : ℝ}
    (hz : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode fIni η ι k = 0) (N : ℕ) {T : ℝ} (e : Fin 2) (τ : Icc (0 : ℝ) T) :
    (dysonPartialSumX hs ε Q fIni hz N T e τ).toWiener = dysonPartialSum ε Q fIni N τ e :=
  toWiener_dysonPartialSumPath hs ε Q fIni hz N e T τ

theorem bridgeAux_toWiener_sum {T : ℝ} {ι : Type*} (S : Finset ι)
    (g : ι → PathPair d L s hs T) (η : Fin 2) (τ : Icc (0 : ℝ) T) :
    ((∑ i ∈ S, g i) η τ).toWiener = ∑ i ∈ S, (g i η τ).toWiener := by
  rw [Finset.sum_apply, ContinuousMap.sum_apply]
  exact map_sum (toWienerₗ (d := d) (L := L) (s := s) (hs := hs)) _ _

variable {R : ℝ} (hz : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
  initialMode fIni η ι k = 0) (N : ℕ) {T : ℝ} (v : PathPair d L s hs T)
  (w : ℝ → Fin 2 → WienerAlgebra d L)

/-- Slot values: `v` read in `A` is `w`, `F_{≤N}` read in `A` is `dysonPartialSum`. -/
theorem bridgeAux_slot (hw : ∀ (η : Fin 2) (τ : Icc (0 : ℝ) T), w τ η = (v η τ).toWiener)
    (c : Prop) [Decidable c] (e : Fin 2) (τ : Icc (0 : ℝ) T) :
    ((if c then v else dysonPartialSumX hs ε Q fIni hz N T) e τ).toWiener =
      (if c then w τ else dysonPartialSum ε Q fIni N τ) e := by
  split_ifs
  · exact (hw e τ).symm
  · exact bridgeAux_toWiener_dysonPartialSumX ε Q fIni hz N e τ

theorem bridgeAux_toWiener_flowerRemainder1X
    (hw : ∀ (η : Fin 2) (τ : Icc (0 : ℝ) T), w τ η = (v η τ).toWiener) (η : Fin 2)
    (t : Icc (0 : ℝ) T) :
    (flowerRemainder1X ε Q (dysonPartialSumX hs ε Q fIni hz N T) v η t).toWiener =
      flowerRemainder1 ε Q fIni N w t η := by
  simp only [flowerRemainder1X, flowerRemainder1]
  refine bridgeAux_toWiener_duhamelX _ η t _ fun τ ↦ ?_
  rw [bridgeAux_toWiener_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [bridgeAux_toWiener_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact bridgeAux_toWiener_tildeCX ε Q _ η τ _ fun l e ↦
    bridgeAux_slot ε Q fIni hz N v w hw _ e τ

theorem bridgeAux_toWiener_flowerRemainder2X
    (hw : ∀ (η : Fin 2) (τ : Icc (0 : ℝ) T), w τ η = (v η τ).toWiener) (η : Fin 2)
    (t : Icc (0 : ℝ) T) :
    (flowerRemainder2X ε Q (dysonPartialSumX hs ε Q fIni hz N T) v η t).toWiener =
      flowerRemainder2 ε Q fIni N w t η := by
  simp only [flowerRemainder2X, flowerRemainder2]
  refine bridgeAux_toWiener_duhamelX _ η t _ fun τ ↦ ?_
  rw [bridgeAux_toWiener_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [bridgeAux_toWiener_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [bridgeAux_toWiener_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact bridgeAux_toWiener_tildeCX ε Q _ η τ _ fun l e ↦
    bridgeAux_slot ε Q fIni hz N v w hw _ e τ

theorem bridgeAux_toWiener_flowerRemainder3X
    (hw : ∀ (η : Fin 2) (τ : Icc (0 : ℝ) T), w τ η = (v η τ).toWiener) (η : Fin 2)
    (t : Icc (0 : ℝ) T) :
    (flowerRemainder3X ε Q (dysonPartialSumX hs ε Q fIni hz N T) v η t).toWiener =
      flowerRemainder3 ε Q fIni N w t η := by
  simp only [flowerRemainder3X, flowerRemainder3]
  refine bridgeAux_toWiener_duhamelX _ η t _ fun τ ↦ ?_
  rw [bridgeAux_toWiener_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine bridgeAux_toWiener_tildeCX ε Q _ η τ _ fun l e ↦ ?_
  simp only [Function.update_apply]
  split_ifs
  · exact bridgeAux_toWiener_dysonPartialSumX ε Q fIni hz N e τ
  · exact (hw e τ).symm

theorem bridgeAux_toWiener_flowerRemainder4X
    (hw : ∀ (η : Fin 2) (τ : Icc (0 : ℝ) T), w τ η = (v η τ).toWiener) (η : Fin 2)
    (t : Icc (0 : ℝ) T) :
    (flowerRemainder4X ε Q v η t).toWiener = flowerRemainder4 ε Q w t η := by
  simp only [flowerRemainder4X, flowerRemainder4]
  exact bridgeAux_toWiener_duhamelX _ η t _ fun τ ↦
    bridgeAux_toWiener_tildeCX ε Q _ η τ (fun _ ↦ w τ) fun _ e ↦ (hw e τ).symm

end BridgeAux

/-! ## The bridges -/

section Obligations

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {s : ℝ} {hs : (d : ℝ) / 2 < s}
variable (ε : ℝ) (Q : Fin 2 → Multiplier d) (fIni : Fin 2 → WienerAlgebra d L)

open Sobolev

/-- **Bridge for `𝓛`**: `𝓛` on `𝒳²` is the internal A-level `flowerLinear` through `toWiener`. -/
theorem toWiener_flowerLinearX {R : ℝ}
    (hz : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode fIni η ι k = 0) (N : ℕ) {T : ℝ} (v : PathPair d L s hs T)
    (w : ℝ → Fin 2 → WienerAlgebra d L) (hw : ∀ (η : Fin 2) (τ : Icc (0 : ℝ) T),
      w τ η = (v η τ).toWiener) (η : Fin 2) (t : Icc (0 : ℝ) T) :
    (flowerLinearX ε Q (dysonPartialSumX hs ε Q fIni hz N T) v η t).toWiener =
      flowerLinear ε Q fIni N w t η := by
  have e : flowerLinearX ε Q (dysonPartialSumX hs ε Q fIni hz N T) v =
      duhamelX T (∑ i : Fin 5, tildeCX ε Q T
        (Function.update (fun _ ↦ dysonPartialSumX hs ε Q fIni hz N T) i v)) := by
    simp [flowerLinearX]
  rw [e]
  simp only [flowerLinear]
  refine bridgeAux_toWiener_duhamelX _ η t _ fun τ ↦ ?_
  rw [bridgeAux_toWiener_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine bridgeAux_toWiener_tildeCX ε Q _ η τ _ fun l e ↦ ?_
  simp only [Function.update_apply]
  exact bridgeAux_slot ε Q fIni hz N v w hw _ e τ

/-- **Bridge for the iterates**: `𝓛^m` (power in `𝓑(𝒳²)`) vs `flowerLinear^[m]`. -/
theorem toWiener_flowerLinearX_pow {R : ℝ}
    (hz : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode fIni η ι k = 0) (N m : ℕ) {T : ℝ} (v : PathPair d L s hs T)
    (w : ℝ → Fin 2 → WienerAlgebra d L) (hw : ∀ (η : Fin 2) (τ : Icc (0 : ℝ) T),
      w τ η = (v η τ).toWiener) (η : Fin 2) (t : Icc (0 : ℝ) T) :
    ((flowerLinearX ε Q (dysonPartialSumX hs ε Q fIni hz N T) ^ m) v η t).toWiener =
      (flowerLinear ε Q fIni N)^[m] w t η := by
  induction m generalizing η t with
  | zero =>
    rw [pow_zero, Function.iterate_zero_apply]
    exact (hw η t).symm
  | succ m ih =>
    rw [pow_succ', Function.iterate_succ_apply']
    exact toWiener_flowerLinearX ε Q fIni hz N _ _ (fun η τ ↦ (ih η τ).symm) η t

/-- **Bridge for `𝒲`**: `𝒲` on `𝒳²` is the A-level `flowerForcing`. -/
theorem toWiener_flowerForcingX {R : ℝ}
    (hz : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode fIni η ι k = 0) (N : ℕ) {T : ℝ} (η : Fin 2) (t : Icc (0 : ℝ) T) :
    (flowerForcingX ε Q (dysonPartialSumX hs ε Q fIni hz N T) (dysonX hs ε Q fIni hz 0 T)
      η t).toWiener = flowerForcing ε Q fIni N t η := by
  have h3 : (duhamelX T (tildeCX ε Q T fun _ ↦ dysonPartialSumX hs ε Q fIni hz N T)
      η t).toWiener = ∫ τ in (0 : ℝ)..t,
        flowerOperator ε Q η τ fun _ ↦ dysonPartialSum ε Q fIni N τ :=
    bridgeAux_toWiener_duhamelX _ η t _ fun τ ↦
      bridgeAux_toWiener_tildeCX ε Q _ η τ _ fun _ e ↦
        bridgeAux_toWiener_dysonPartialSumX ε Q fIni hz N e τ
  simp only [flowerForcingX, Pi.add_apply, Pi.neg_apply, ContinuousMap.add_apply,
    ContinuousMap.neg_apply, toWiener_add, toWiener_neg, h3,
    bridgeAux_toWiener_dysonPartialSumX]
  rfl

/-- **Bridge for `𝓡`**: `𝓡 = ∑ 𝓡^j` on `𝒳²` is the sum of the A-level remainders. -/
theorem toWiener_flowerRemainderX {R : ℝ}
    (hz : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode fIni η ι k = 0) (N : ℕ) {T : ℝ} (v : PathPair d L s hs T)
    (w : ℝ → Fin 2 → WienerAlgebra d L) (hw : ∀ (η : Fin 2) (τ : Icc (0 : ℝ) T),
      w τ η = (v η τ).toWiener) (η : Fin 2) (t : Icc (0 : ℝ) T) :
    (flowerRemainderX ε Q (dysonPartialSumX hs ε Q fIni hz N T) v η t).toWiener =
      flowerRemainder1 ε Q fIni N w t η + flowerRemainder2 ε Q fIni N w t η +
        flowerRemainder3 ε Q fIni N w t η + flowerRemainder4 ε Q w t η := by
  simp only [flowerRemainderX, Pi.add_apply, ContinuousMap.add_apply, toWiener_add]
  rw [bridgeAux_toWiener_flowerRemainder1X ε Q fIni hz N v w hw,
    bridgeAux_toWiener_flowerRemainder2X ε Q fIni hz N v w hw,
    bridgeAux_toWiener_flowerRemainder3X ε Q fIni hz N v w hw,
    bridgeAux_toWiener_flowerRemainder4X ε Q v w hw]

/-- **The remainder equation on `𝒳²`** (eq. (3.46), as an equivalence): `F_{≤N} + v` solves the
interaction-picture equation iff `v = 𝒲 + 𝓛(v) + 𝓡(v)`. -/
theorem isIPSolutionX_add_iff {R : ℝ}
    (hz : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode fIni η ι k = 0) (N : ℕ) {T : ℝ} (v : PathPair d L s hs T) :
    IsIPSolutionX ε Q fIni (dysonPartialSumX hs ε Q fIni hz N T + v) ↔
      v = flowerForcingX ε Q (dysonPartialSumX hs ε Q fIni hz N T) (dysonX hs ε Q fIni hz 0 T) +
        flowerLinearX ε Q (dysonPartialSumX hs ε Q fIni hz N T) v +
        flowerRemainderX ε Q (dysonPartialSumX hs ε Q fIni hz N T) v := by
  set Fx := dysonPartialSumX hs ε Q fIni hz N T with hFx
  set P := dysonPartialSum ε Q fIni N with hP
  have key : ∀ (η : Fin 2) (t : Icc (0 : ℝ) T),
      ((Fx + v) η t).toWiener = fIni η + (duhamelX T (tildeCX ε Q T fun _ ↦ Fx + v) η t).toWiener
        ↔ v η t = (flowerForcingX ε Q Fx (dysonX hs ε Q fIni hz 0 T) + flowerLinearX ε Q Fx v +
          flowerRemainderX ε Q Fx v) η t := by
    intro η t
    have hT : (0 : ℝ) ≤ T := t.2.1.trans t.2.2
    -- the A-level path of `v`
    set w : ℝ → Fin 2 → WienerAlgebra d L :=
      fun τ e ↦ (ContinuousMap.IccExtend hT (v e) τ).toWiener with hwdef
    have hw : ∀ (e : Fin 2) (τ : Icc (0 : ℝ) T), w τ e = (v e τ).toWiener := fun e τ ↦ by
      simp only [hwdef, ContinuousMap.coe_IccExtend, Set.IccExtend_val]
    have hwc : ContinuousOn w (Icc 0 T) :=
      (continuous_pi fun e ↦ continuous_toWiener.comp
        (ContinuousMap.IccExtend hT (v e)).continuous).continuousOn
    have hF1 := flower_decomposition_iff ε Q fIni N (F := P + w) (v := w) rfl hwc t.2 η
    have hPw : ∀ τ : Icc (0 : ℝ) T, ∀ e, ((Fx + v) e τ).toWiener = (P + w) τ e := fun τ e ↦ by
      simp only [Pi.add_apply, ContinuousMap.add_apply, toWiener_add, hFx, hP,
        bridgeAux_toWiener_dysonPartialSumX, hw]
    have hD : (duhamelX T (tildeCX ε Q T fun _ ↦ Fx + v) η t).toWiener =
        ∫ τ in (0 : ℝ)..t, flowerOperator ε Q η τ fun _ ↦ (P + w) τ :=
      bridgeAux_toWiener_duhamelX _ η t _ fun τ ↦
        bridgeAux_toWiener_tildeCX ε Q _ η τ _ fun _ e ↦ hPw τ e
    have hR : ((flowerForcingX ε Q Fx (dysonX hs ε Q fIni hz 0 T) + flowerLinearX ε Q Fx v +
        flowerRemainderX ε Q Fx v) η t).toWiener =
        flowerForcing ε Q fIni N t η + flowerLinear ε Q fIni N w t η +
          flowerRemainder1 ε Q fIni N w t η + flowerRemainder2 ε Q fIni N w t η +
          flowerRemainder3 ε Q fIni N w t η + flowerRemainder4 ε Q w t η := by
      simp only [Pi.add_apply, ContinuousMap.add_apply, toWiener_add, hFx]
      rw [toWiener_flowerForcingX ε Q fIni hz N η t,
        toWiener_flowerLinearX ε Q fIni hz N v w hw η t,
        toWiener_flowerRemainderX ε Q fIni hz N v w hw η t]
      simp only [add_assoc]
    rw [hPw t η, hD]
    refine hF1.trans ?_
    rw [← hR, hw η t]
    exact toWiener_injective.eq_iff
  constructor
  · intro h
    funext η
    exact ContinuousMap.ext fun t ↦ (key η t).1 (h η t)
  · intro h η t
    exact (key η t).2 (congrArg (fun G : PathPair d L s hs T ↦ G η t) h)

end Obligations

end WaveTurbulence
