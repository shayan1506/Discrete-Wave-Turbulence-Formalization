/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.FlowerTrees

/-!
# The remainder equation `v = 𝒲 + 𝓛(v) + 𝓡¹ + 𝓡² + 𝓡³ + 𝓡⁴`

Eq. (3.46) with the terms of eq. (3.47), where `𝓡 = 𝓡¹ + 𝓡² + 𝓡³ + 𝓡⁴` is grouped by the number
`2, …, 5` of slots carrying `v`.

* `flower_decomposition_iff`: under `F = F_{≤N} + v`, with `v` continuous on `[0, tEnd]`, the signed
  Duhamel equation for `F` holds at `(t, η)` iff `v = 𝒲 + 𝓛(v) + 𝓡¹(v) + 𝓡²(v) + 𝓡³(v) + 𝓡⁴(v)`
  at `(t, η)`. The proof is the 32-term multilinear expansion of `C^+(F_{≤N} + v, …)`. Both
  directions are used in the proof of Proposition 3.26;
* `flowerForcing_eq_sum`: `𝒲^η(t) = ∫_0^t ∑_{m ∈ {0..N}^5, Σm_i ≥ N} C^+(F_{m_1}^η, …) dτ`, the
  form of `𝒲` in eq. (3.47).
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence

open LabelledTree Finset MeasureTheory Torus WienerAlgebra

variable {d : ℕ} {L : ℝ} [Fact (0 < L)]
variable (ε : ℝ) (Q : Fin 2 → Multiplier d) (fIni : Fin 2 → WienerAlgebra d L)

/-! ### Algebraic helpers -/

theorem flowerAux_conjugate_add (a b : WienerAlgebra d L) :
    conjugate (a + b) = conjugate a + conjugate b :=
  map_add (conjₗᵢ (d := d) (L := L)) a b

section Slots

variable (η : Fin 2) (τ : ℝ) (x y z u w c c' : WienerAlgebra d L)

theorem flowerAux_add_slot0 :
    signedOperator ε Q η 1 τ ![c + c', y, z, u, w] =
      signedOperator ε Q η 1 τ ![c, y, z, u, w] + signedOperator ε Q η 1 τ ![c', y, z, u, w] := by
  have h := signedOperator_update_add ε Q η 1 τ ![c + c', y, z, u, w] 0 c c'
  have e : ∀ g, Function.update ![c + c', y, z, u, w] 0 g = ![g, y, z, u, w] := fun _ ↦ by
    funext i; fin_cases i <;> rfl
  simpa only [e] using h

theorem flowerAux_add_slot1 :
    signedOperator ε Q η 1 τ ![x, c + c', z, u, w] =
      signedOperator ε Q η 1 τ ![x, c, z, u, w] + signedOperator ε Q η 1 τ ![x, c', z, u, w] := by
  have h := signedOperator_update_add ε Q η 1 τ ![x, c + c', z, u, w] 1 c c'
  have e : ∀ g, Function.update ![x, c + c', z, u, w] 1 g = ![x, g, z, u, w] := fun _ ↦ by
    funext i; fin_cases i <;> rfl
  simpa only [e] using h

theorem flowerAux_add_slot2 :
    signedOperator ε Q η 1 τ ![x, y, c + c', u, w] =
      signedOperator ε Q η 1 τ ![x, y, c, u, w] + signedOperator ε Q η 1 τ ![x, y, c', u, w] := by
  have h := signedOperator_update_add ε Q η 1 τ ![x, y, c + c', u, w] 2 c c'
  have e : ∀ g, Function.update ![x, y, c + c', u, w] 2 g = ![x, y, g, u, w] := fun _ ↦ by
    funext i; fin_cases i <;> rfl
  simpa only [e] using h

theorem flowerAux_add_slot3 :
    signedOperator ε Q η 1 τ ![x, y, z, c + c', w] =
      signedOperator ε Q η 1 τ ![x, y, z, c, w] + signedOperator ε Q η 1 τ ![x, y, z, c', w] := by
  have h := signedOperator_update_add ε Q η 1 τ ![x, y, z, c + c', w] 3 c c'
  have e : ∀ g, Function.update ![x, y, z, c + c', w] 3 g = ![x, y, z, g, w] := fun _ ↦ by
    funext i; fin_cases i <;> rfl
  simpa only [e] using h

theorem flowerAux_add_slot4 :
    signedOperator ε Q η 1 τ ![x, y, z, u, c + c'] =
      signedOperator ε Q η 1 τ ![x, y, z, u, c] + signedOperator ε Q η 1 τ ![x, y, z, u, c'] := by
  have h := signedOperator_update_add ε Q η 1 τ ![x, y, z, u, c + c'] 4 c c'
  have e : ∀ g, Function.update ![x, y, z, u, c + c'] 4 g = ![x, y, z, u, g] := fun _ ↦ by
    funext i; fin_cases i <;> rfl
  simpa only [e] using h

end Slots

theorem flowerAux_sum_Ioi {M : Type*} [AddCommMonoid M] (g : Fin 5 → M) (i : Fin 5) :
    ∑ j ∈ Ioi i, g j = ∑ j, if i < j then g j else 0 := by
  rw [← Finset.sum_filter, Finset.filter_lt_eq_Ioi]

/-- The 32-term multilinear expansion of `C^+(τ, a+b, \bar{a+b}, \bar{a+b}, a+b, a+b)`, grouped by
the number of slots carrying `b`. -/
theorem flowerAux_expand (η : Fin 2) (τ : ℝ) (a b : Fin 2 → WienerAlgebra d L) :
    signedOperator ε Q η 1 τ ![(a + b) η, conjugate ((a + b) η), conjugate ((a + b) η),
        (a + b) (1 - η), (a + b) (1 - η)] =
      signedOperator ε Q η 1 τ ![a η, conjugate (a η), conjugate (a η), a (1 - η), a (1 - η)] +
      ∑ i : Fin 5, flowerOperator ε Q η τ (Function.update (fun _ ↦ a) i b) +
      ∑ i : Fin 5, ∑ j ∈ Ioi i, flowerOperator ε Q η τ (fun l ↦ if l = i ∨ l = j then b else a) +
      ∑ i : Fin 5, ∑ j ∈ Ioi i, ∑ k ∈ Ioi j,
        flowerOperator ε Q η τ (fun l ↦ if l = i ∨ l = j ∨ l = k then b else a) +
      ∑ i : Fin 5, flowerOperator ε Q η τ (Function.update (fun _ ↦ b) i a) +
      signedOperator ε Q η 1 τ ![b η, conjugate (b η), conjugate (b η), b (1 - η), b (1 - η)] := by
  simp only [Pi.add_apply, flowerAux_conjugate_add, flowerAux_add_slot0,
    flowerAux_add_slot1, flowerAux_add_slot2, flowerAux_add_slot3, flowerAux_add_slot4]
  simp only [flowerAux_sum_Ioi, Fin.sum_univ_five]
  simp [flowerOperator]
  abel



/-! ### Continuity helpers -/

theorem flowerAux_continuous_dysonCoeff (n : ℕ) (η : Fin 2) :
    Continuous (dysonCoeff ε Q fIni n η) := by
  rw [dysonCoeff_eq_dysonPhys]
  exact continuous_dysonPhys ε Q fIni n η

theorem flowerAux_continuous_dysonPartialSum (N : ℕ) :
    Continuous (dysonPartialSum ε Q fIni N) :=
  continuous_pi fun η ↦ continuous_finsetSum _ fun n _ ↦
    flowerAux_continuous_dysonCoeff ε Q fIni n η

theorem flowerAux_continuousOn_signedOperator (η : Fin 2) (ι : ℤˣ) {s : Set ℝ}
    {g : ℝ → Fin 5 → WienerAlgebra d L} (hg : ContinuousOn g s) :
    ContinuousOn (fun τ ↦ signedOperator ε Q η ι τ (g τ)) s :=
  (continuous_signedOperator ε Q η ι).comp_continuousOn
    (g := fun y : ℝ × (Fin 5 → WienerAlgebra d L) ↦ signedOperator ε Q η ι y.1 y.2)
    (f := fun τ ↦ (τ, g τ)) (continuousOn_id.prodMk hg)

theorem flowerAux_continuousOn_flowerOperator (η : Fin 2) {s : Set ℝ}
    {f : ℝ → Fin 5 → Fin 2 → WienerAlgebra d L} (hf : ∀ l, ContinuousOn (fun τ ↦ f τ l) s) :
    ContinuousOn (fun τ ↦ flowerOperator ε Q η τ (f τ)) s := by
  have h : ∀ l e, ContinuousOn (fun τ ↦ f τ l e) s := fun l e ↦
    (continuous_apply e).comp_continuousOn (hf l)
  have hc : ∀ l e, ContinuousOn (fun τ ↦ conjugate (f τ l e)) s := fun l e ↦
    continuous_conjugate.comp_continuousOn (h l e)
  exact flowerAux_continuousOn_signedOperator ε Q η 1
    ((h 0 η).matrixVecCons ((hc 1 η).matrixVecCons ((hc 2 η).matrixVecCons
      ((h 3 (1 - η)).matrixVecCons ((h 4 (1 - η)).matrixVecCons continuousOn_const)))))

theorem flowerAux_continuousOn_ite {s : Set ℝ} {a b : ℝ → Fin 2 → WienerAlgebra d L}
    (ha : ContinuousOn a s) (hb : ContinuousOn b s) (c : Prop) [Decidable c] :
    ContinuousOn (fun τ ↦ if c then b τ else a τ) s := by
  split_ifs
  · exact hb
  · exact ha

/-! ### The remainder equation -/

theorem flower_decomposition_iff (N : ℕ) {tEnd : ℝ} {F v : ℝ → Fin 2 → WienerAlgebra d L}
    (hFv : F = dysonPartialSum ε Q fIni N + v) (hv : ContinuousOn v (Set.Icc 0 tEnd)) {t : ℝ}
    (ht : t ∈ Set.Icc 0 tEnd) (η : Fin 2) :
    F t η = fIni η + ∫ τ in (0 : ℝ)..t, signedOperator ε Q η 1 τ
        ![F τ η, conjugate (F τ η), conjugate (F τ η), F τ (1 - η), F τ (1 - η)] ↔
      v t η = flowerForcing ε Q fIni N t η + flowerLinear ε Q fIni N v t η +
        flowerRemainder1 ε Q fIni N v t η + flowerRemainder2 ε Q fIni N v t η +
        flowerRemainder3 ε Q fIni N v t η + flowerRemainder4 ε Q v t η := by
  subst hFv
  set P := dysonPartialSum ε Q fIni N
  have hsub : Set.uIcc 0 t ⊆ Set.Icc 0 tEnd := by
    rw [Set.uIcc_of_le ht.1]
    exact Set.Icc_subset_Icc le_rfl ht.2
  have hvs : ContinuousOn v (Set.uIcc 0 t) := hv.mono hsub
  have hPs : ContinuousOn P (Set.uIcc 0 t) :=
    (flowerAux_continuous_dysonPartialSum ε Q fIni N).continuousOn
  have hFO : ∀ {f : ℝ → Fin 5 → Fin 2 → WienerAlgebra d L},
      (∀ l, ContinuousOn (fun τ ↦ f τ l) (Set.uIcc 0 t)) →
        ContinuousOn (fun τ ↦ flowerOperator ε Q η τ (f τ)) (Set.uIcc 0 t) :=
    fun hf ↦ flowerAux_continuousOn_flowerOperator ε Q η hf
  have i0 : IntervalIntegrable (fun τ ↦ signedOperator ε Q η 1 τ
      ![P τ η, conjugate (P τ η), conjugate (P τ η), P τ (1 - η), P τ (1 - η)]) volume 0 t :=
    (hFO (f := fun τ _ ↦ P τ) fun _ ↦ hPs).intervalIntegrable
  have iV : IntervalIntegrable (fun τ ↦ signedOperator ε Q η 1 τ
      ![v τ η, conjugate (v τ η), conjugate (v τ η), v τ (1 - η), v τ (1 - η)]) volume 0 t :=
    (hFO (f := fun τ _ ↦ v τ) fun _ ↦ hvs).intervalIntegrable
  have iL : IntervalIntegrable (fun τ ↦ ∑ i : Fin 5,
      flowerOperator ε Q η τ (Function.update (fun _ ↦ P τ) i (v τ))) volume 0 t := by
    refine ContinuousOn.intervalIntegrable
      (continuousOn_finsetSum _ fun i _ ↦ hFO fun l ↦ ?_)
    simp only [Function.update_apply]
    exact flowerAux_continuousOn_ite hPs hvs _
  have i1 : IntervalIntegrable (fun τ ↦ ∑ i : Fin 5, ∑ j ∈ Ioi i,
      flowerOperator ε Q η τ fun l ↦ if l = i ∨ l = j then v τ else P τ) volume 0 t := by
    refine ContinuousOn.intervalIntegrable (continuousOn_finsetSum _ fun i _ ↦
      continuousOn_finsetSum _ fun j _ ↦ hFO fun l ↦ ?_)
    exact flowerAux_continuousOn_ite hPs hvs _
  have i2 : IntervalIntegrable (fun τ ↦ ∑ i : Fin 5, ∑ j ∈ Ioi i, ∑ k ∈ Ioi j,
      flowerOperator ε Q η τ fun l ↦ if l = i ∨ l = j ∨ l = k then v τ else P τ) volume 0 t := by
    refine ContinuousOn.intervalIntegrable (continuousOn_finsetSum _ fun i _ ↦
      continuousOn_finsetSum _ fun j _ ↦ continuousOn_finsetSum _ fun k _ ↦ hFO fun l ↦ ?_)
    exact flowerAux_continuousOn_ite hPs hvs _
  have i3 : IntervalIntegrable (fun τ ↦ ∑ i : Fin 5,
      flowerOperator ε Q η τ (Function.update (fun _ ↦ v τ) i (P τ))) volume 0 t := by
    refine ContinuousOn.intervalIntegrable
      (continuousOn_finsetSum _ fun i _ ↦ hFO fun l ↦ ?_)
    simp only [Function.update_apply]
    exact flowerAux_continuousOn_ite hvs hPs _
  have hint : (∫ τ in (0 : ℝ)..t, signedOperator ε Q η 1 τ
      ![(P + v) τ η, conjugate ((P + v) τ η), conjugate ((P + v) τ η), (P + v) τ (1 - η),
        (P + v) τ (1 - η)]) =
      (∫ τ in (0 : ℝ)..t, signedOperator ε Q η 1 τ
        ![P τ η, conjugate (P τ η), conjugate (P τ η), P τ (1 - η), P τ (1 - η)]) +
      flowerLinear ε Q fIni N v t η + flowerRemainder1 ε Q fIni N v t η +
      flowerRemainder2 ε Q fIni N v t η + flowerRemainder3 ε Q fIni N v t η +
      flowerRemainder4 ε Q v t η := by
    have hexp : ∀ τ, signedOperator ε Q η 1 τ
        ![(P + v) τ η, conjugate ((P + v) τ η), conjugate ((P + v) τ η), (P + v) τ (1 - η),
          (P + v) τ (1 - η)] = _ := fun τ ↦ flowerAux_expand ε Q η τ (P τ) (v τ)
    rw [intervalIntegral.integral_congr fun τ _ ↦ hexp τ,
      intervalIntegral.integral_add ((((i0.add iL).add i1).add i2).add i3) iV,
      intervalIntegral.integral_add (((i0.add iL).add i1).add i2) i3,
      intervalIntegral.integral_add ((i0.add iL).add i1) i2,
      intervalIntegral.integral_add (i0.add iL) i1,
      intervalIntegral.integral_add i0 iL]
    rfl
  have hW : flowerForcing ε Q fIni N t η = -P t η + fIni η +
      ∫ τ in (0 : ℝ)..t, signedOperator ε Q η 1 τ
        ![P τ η, conjugate (P τ η), conjugate (P τ η), P τ (1 - η), P τ (1 - η)] := by
    rw [flowerForcing, dysonCoeff_zero]
  rw [hint, hW, Pi.add_apply, Pi.add_apply, ← sub_eq_zero, ← sub_eq_zero (a := v t η)]
  constructor <;> intro h <;> (rw [← h]; abel)

/-! ### `flowerForcing_eq_sum` -/

/-- The integrand `C^+(τ, F_{m₁}^η, \bar F_{m₂}^η, \bar F_{m₃}^η, F_{m₄}^{\bar η}, F_{m₅}^{\bar η})`
is continuous in `τ`. -/
theorem flowerAux_continuous_dysonTerm (η : Fin 2) (m : Fin 5 → ℕ) :
    Continuous fun τ ↦ signedOperator ε Q η 1 τ
      ![dysonCoeff ε Q fIni (m 0) η τ, conjugate (dysonCoeff ε Q fIni (m 1) η τ),
        conjugate (dysonCoeff ε Q fIni (m 2) η τ), dysonCoeff ε Q fIni (m 3) (1 - η) τ,
        dysonCoeff ε Q fIni (m 4) (1 - η) τ] := by
  have h : ∀ n e, Continuous (dysonCoeff ε Q fIni n e) := flowerAux_continuous_dysonCoeff ε Q fIni
  have hc : ∀ n e, Continuous fun τ ↦ conjugate (dysonCoeff ε Q fIni n e τ) := fun n e ↦
    continuous_conjugate.comp (h n e)
  exact Continuous.signedOperator ε Q η 1 continuous_id
    ((h _ _).matrixVecCons ((hc _ _).matrixVecCons ((hc _ _).matrixVecCons
      ((h _ _).matrixVecCons ((h _ _).matrixVecCons continuous_const)))))

/-- Multilinear expansion of `C^+(τ, F_{≤N}^η, …)` over `m ∈ {0,…,N}^5`. -/
theorem flowerAux_signedOperator_dysonPartialSum (N : ℕ) (η : Fin 2) (τ : ℝ) :
    signedOperator ε Q η 1 τ
      ![dysonPartialSum ε Q fIni N τ η, conjugate (dysonPartialSum ε Q fIni N τ η),
        conjugate (dysonPartialSum ε Q fIni N τ η), dysonPartialSum ε Q fIni N τ (1 - η),
        dysonPartialSum ε Q fIni N τ (1 - η)] =
      ∑ m ∈ Fintype.piFinset (fun _ : Fin 5 ↦ range (N + 1)),
        signedOperator ε Q η 1 τ
          ![dysonCoeff ε Q fIni (m 0) η τ, conjugate (dysonCoeff ε Q fIni (m 1) η τ),
            conjugate (dysonCoeff ε Q fIni (m 2) η τ), dysonCoeff ε Q fIni (m 3) (1 - η) τ,
            dysonCoeff ε Q fIni (m 4) (1 - η) τ] := by
  set g : Fin 5 → ℕ → WienerAlgebra d L := fun i n ↦
    ![dysonCoeff ε Q fIni n η τ, conjugate (dysonCoeff ε Q fIni n η τ),
      conjugate (dysonCoeff ε Q fIni n η τ), dysonCoeff ε Q fIni n (1 - η) τ,
      dysonCoeff ε Q fIni n (1 - η) τ] i with hg
  have hvec : ![dysonPartialSum ε Q fIni N τ η, conjugate (dysonPartialSum ε Q fIni N τ η),
      conjugate (dysonPartialSum ε Q fIni N τ η), dysonPartialSum ε Q fIni N τ (1 - η),
      dysonPartialSum ε Q fIni N τ (1 - η)] = fun i ↦ ∑ n ∈ range (N + 1), g i n := by
    funext i
    fin_cases i <;> simp [hg, dysonPartialSum, conjugate_sum]
  rw [hvec]
  refine ((signedOperatorML ε Q η 1 τ).map_sum_finset g fun _ ↦ range (N + 1)).trans ?_
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  change signedOperator ε Q η 1 τ _ = _
  congr 1
  funext i
  fin_cases i <;> rfl

/-- `{0,…,N}^5 ∩ {∑ m_i < N} = ⨆_{k < N} {∑ m_i = k}`. -/
theorem flowerAux_sum_lower {M : Type*} [AddCommMonoid M] (N : ℕ) (f : (Fin 5 → ℕ) → M) :
    ∑ k ∈ range N, ∑ m ∈ Nat.antidiagonalTuple 5 k, f m =
      ∑ m ∈ (Fintype.piFinset fun _ : Fin 5 ↦ range (N + 1)).filter
        (fun m ↦ ¬ N ≤ ∑ i, m i), f m := by
  have hmaps : ∀ m ∈ (Fintype.piFinset fun _ : Fin 5 ↦ range (N + 1)).filter
      (fun m ↦ ¬ N ≤ ∑ i, m i), (fun m : Fin 5 → ℕ ↦ ∑ i, m i) m ∈ range N := by
    intro m hm
    simp only [mem_filter, not_le] at hm
    exact mem_range.2 hm.2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext m
  simp only [Nat.mem_antidiagonalTuple, mem_filter, Fintype.mem_piFinset, mem_range, not_le]
  rw [mem_range] at hk
  constructor
  · intro hm
    refine ⟨⟨fun i ↦ ?_, by omega⟩, hm⟩
    have := Finset.single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
    omega
  · exact fun hm ↦ hm.2

theorem flowerForcing_eq_sum (N : ℕ) (t : ℝ) (η : Fin 2) :
    flowerForcing ε Q fIni N t η = ∫ τ in (0 : ℝ)..t,
      ∑ m ∈ (Fintype.piFinset fun _ : Fin 5 ↦ range (N + 1)).filter (fun m ↦ N ≤ ∑ i, m i),
        signedOperator ε Q η 1 τ
          ![dysonCoeff ε Q fIni (m 0) η τ, conjugate (dysonCoeff ε Q fIni (m 1) η τ),
            conjugate (dysonCoeff ε Q fIni (m 2) η τ), dysonCoeff ε Q fIni (m 3) (1 - η) τ,
            dysonCoeff ε Q fIni (m 4) (1 - η) τ] := by
  set X : (Fin 5 → ℕ) → ℝ → WienerAlgebra d L := fun m τ ↦ signedOperator ε Q η 1 τ
    ![dysonCoeff ε Q fIni (m 0) η τ, conjugate (dysonCoeff ε Q fIni (m 1) η τ),
      conjugate (dysonCoeff ε Q fIni (m 2) η τ), dysonCoeff ε Q fIni (m 3) (1 - η) τ,
      dysonCoeff ε Q fIni (m 4) (1 - η) τ] with hX
  have hXc : ∀ m, Continuous (X m) := flowerAux_continuous_dysonTerm ε Q fIni η
  have hsumc : ∀ s : Finset (Fin 5 → ℕ), IntervalIntegrable (fun τ ↦ ∑ m ∈ s, X m τ) volume 0 t :=
    fun s ↦ (continuous_finsetSum s fun m _ ↦ hXc m).intervalIntegrable 0 t
  set S := Fintype.piFinset fun _ : Fin 5 ↦ range (N + 1) with hS
  -- `F_{≤N}(t) - F_0(t) = ∫ ∑_{m ∈ S, ∑ m < N} X_m`.
  have hlow : dysonPartialSum ε Q fIni N t η - dysonCoeff ε Q fIni 0 η t =
      ∫ τ in (0 : ℝ)..t, ∑ m ∈ S.filter (fun m ↦ ¬ N ≤ ∑ i, m i), X m τ := by
    rw [dysonPartialSum, Finset.sum_range_succ', add_sub_cancel_right]
    simp_rw [dysonCoeff_succ]
    rw [← intervalIntegral.integral_finsetSum fun k _ ↦ hsumc _]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    exact flowerAux_sum_lower N (fun m ↦ X m τ)
  -- `C^+(F_{≤N}, …) = ∑_{m ∈ S} X_m`.
  have hfull : (∫ τ in (0 : ℝ)..t, signedOperator ε Q η 1 τ
      ![dysonPartialSum ε Q fIni N τ η, conjugate (dysonPartialSum ε Q fIni N τ η),
        conjugate (dysonPartialSum ε Q fIni N τ η), dysonPartialSum ε Q fIni N τ (1 - η),
        dysonPartialSum ε Q fIni N τ (1 - η)]) =
      (∫ τ in (0 : ℝ)..t, ∑ m ∈ S.filter (fun m ↦ N ≤ ∑ i, m i), X m τ) +
        ∫ τ in (0 : ℝ)..t, ∑ m ∈ S.filter (fun m ↦ ¬ N ≤ ∑ i, m i), X m τ := by
    rw [← intervalIntegral.integral_add (hsumc _) (hsumc _)]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [Finset.sum_filter_add_sum_filter_not]
    exact flowerAux_signedOperator_dysonPartialSum ε Q fIni N η τ
  rw [flowerForcing, hfull, ← hlow]
  abel

end WaveTurbulence
