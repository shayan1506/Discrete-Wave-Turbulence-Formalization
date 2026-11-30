/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.FlowerXBridge
public import WaveTurbulence.FlowerXSolution
public import WaveTurbulence.FlowerFourier

/-!
# The Schur step: the operator powers from the time-integrated flower kernels

The deterministic part of the library's proof of the operator-power bound (Proposition 3.25): on
the event `FlowerKernelNormBound` and the event `hz` that the modes vanish outside `B_R`, the
Fourier representation of `𝓛^m` (eq. (3.55), in microscopic time) and Schur's test on weighted
`ℓ²` bound `‖𝓛^m‖_{𝒳² → 𝒳²}` by the time integrals `∫_0^t sup_{k,z} |𝒴_{m,n}| dτ`, as
eqs. (3.70)–(3.72) do in the paper (where the convolution bound (3.71) takes the place of Schur's
test).

* `schurAux_lintegral_cs`, `schurAux_tsum_cs`: Cauchy–Schwarz in `[0,∞]` (no integrability side
  conditions);
* `schurAux_schur`: the Schur test in the integrated form used here (time integral inside, the
  kernel bounded by `χ_j(k,z) Y_j(τ)`), all in `[0,∞]`.

Helpers carry the prefix `schurAux_`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal ComplexConjugate
open MeasureTheory Set

set_option autoImplicit false

namespace WaveTurbulence

open Torus Sobolev WienerAlgebra

/-! ## Cauchy–Schwarz and the Schur test in `[0,∞]` -/

section SchurAbstract

theorem schurAux_sqrt_sq (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

theorem schurAux_sqrt_mul_self (a : ℝ≥0∞) : a ^ (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ) = a := by
  rw [← sq, schurAux_sqrt_sq]

/-- **Cauchy–Schwarz** for lower Lebesgue integrals. -/
theorem schurAux_lintegral_cs {α : Type*} [MeasurableSpace α] (μ : Measure α) {f g : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ x, f x * g x ∂μ) ^ 2 ≤ (∫⁻ x, f x ^ 2 ∂μ) * ∫⁻ x, g x ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hg
  simp only [Pi.mul_apply] at h
  have e : ∀ u : α → ℝ≥0∞, (∫⁻ x, u x ^ (2 : ℝ) ∂μ) = ∫⁻ x, u x ^ 2 ∂μ := fun u ↦
    lintegral_congr fun x ↦ by rw [← ENNReal.rpow_natCast]; norm_num
  rw [e f, e g] at h
  calc (∫⁻ x, f x * g x ∂μ) ^ 2
      ≤ ((∫⁻ x, f x ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, g x ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left' h 2
    _ = (∫⁻ x, f x ^ 2 ∂μ) * ∫⁻ x, g x ^ 2 ∂μ := by
        rw [mul_pow, schurAux_sqrt_sq, schurAux_sqrt_sq]

/-- **Cauchy–Schwarz** for sums in `[0,∞]`. -/
theorem schurAux_tsum_cs {I : Type*} (x y : I → ℝ≥0∞) :
    (∑' i, x i * y i) ^ 2 ≤ (∑' i, x i ^ 2) * ∑' i, y i ^ 2 := by
  let : MeasurableSpace I := ⊤
  have := schurAux_lintegral_cs (Measure.count : Measure I) (f := x) (g := y)
    measurable_from_top.aemeasurable measurable_from_top.aemeasurable
  simpa only [lintegral_count] using this

/-- `(∑ √(p_i q_i))² ≤ (∑ p_i)(∑ q_i)`. -/
theorem schurAux_tsum_sqrt_le {I : Type*} (p q : I → ℝ≥0∞) :
    (∑' i, (p i * q i) ^ (1 / 2 : ℝ)) ^ 2 ≤ (∑' i, p i) * ∑' i, q i := by
  have h := schurAux_tsum_cs (fun i ↦ p i ^ (1 / 2 : ℝ)) (fun i ↦ q i ^ (1 / 2 : ℝ))
  simp only [schurAux_sqrt_sq] at h
  refine le_of_eq_of_le ?_ h
  congr 2
  funext i
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]

/-- Cauchy–Schwarz in time: `∫ Y g ≤ (∫ Y · ∫ Y g²)^{1/2}`. -/
theorem schurAux_lintegral_weighted_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {Y g : α → ℝ≥0∞} (hY : AEMeasurable Y μ) (hg : AEMeasurable g μ) :
    ∫⁻ x, Y x * g x ∂μ ≤ ((∫⁻ x, Y x ∂μ) * ∫⁻ x, Y x * g x ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  have h := schurAux_lintegral_cs μ (f := fun x ↦ Y x ^ (1 / 2 : ℝ))
    (g := fun x ↦ Y x ^ (1 / 2 : ℝ) * g x) (hY.pow_const _) ((hY.pow_const _).mul hg)
  simp only [mul_pow, schurAux_sqrt_sq, ← mul_assoc, schurAux_sqrt_mul_self] at h
  rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, ENNReal.le_rpow_inv_iff (by norm_num)]
  rw [← ENNReal.rpow_natCast] at h
  exact_mod_cast h

theorem schurAux_sq_sqrt (a : ℝ≥0∞) : (a ^ 2) ^ (1 / 2 : ℝ) = a := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

theorem schurAux_mul_sqrt (χ A B : ℝ≥0∞) :
    χ * (A * B) ^ (1 / 2 : ℝ) = ((χ * A) * (χ * B)) ^ (1 / 2 : ℝ) := by
  rw [show (χ * A) * (χ * B) = χ ^ 2 * (A * B) by ring,
    ENNReal.mul_rpow_of_nonneg (χ ^ 2) (A * B) (by norm_num : (0 : ℝ) ≤ 1 / 2), schurAux_sq_sqrt]

/-- **Schur's test** in the integrated form: if `a_k ≤ ∑_{j ∈ S} ∑_z χ_j(k,z) ∫ Y_j g_j(·,z)`, the
rows and columns of `χ_j` sum to at most `c_j`, and `∑_z g_j(τ,z)² ≤ G²` a.e., then
`∑_k a_k² ≤ (∑_j c_j ∫ Y_j)² G²`. -/
theorem schurAux_schur {J K Z : Type*} [Countable Z] (S : Finset J) (μ : Measure ℝ)
    (Y : J → ℝ → ℝ≥0∞) (hY : ∀ j, AEMeasurable (Y j) μ)
    (g : J → ℝ → Z → ℝ≥0∞) (hg : ∀ j z, AEMeasurable (fun s ↦ g j s z) μ)
    (χ : J → K → Z → ℝ≥0∞) (c : J → ℝ≥0∞) (G : ℝ≥0∞)
    (hrow : ∀ j k, ∑' z, χ j k z ≤ c j) (hcol : ∀ j z, ∑' k, χ j k z ≤ c j)
    (hG : ∀ j, ∀ᵐ s ∂μ, ∑' z, g j s z ^ 2 ≤ G ^ 2)
    (a : K → ℝ≥0∞) (ha : ∀ k, a k ≤ ∑ j ∈ S, ∑' z, χ j k z * ∫⁻ s, Y j s * g j s z ∂μ) :
    ∑' k, a k ^ 2 ≤ (∑ j ∈ S, c j * ∫⁻ s, Y j s ∂μ) ^ 2 * G ^ 2 := by
  set A : J → ℝ≥0∞ := fun j ↦ ∫⁻ s, Y j s ∂μ with hA
  set B : J → Z → ℝ≥0∞ := fun j z ↦ ∫⁻ s, Y j s * g j s z ^ 2 ∂μ with hB
  set S₁ : ℝ≥0∞ := ∑ j ∈ S, c j * A j with hS₁
  have hconv : ∀ F : J → Z → ℝ≥0∞, ∑' p : S × Z, F p.1 p.2 = ∑ j ∈ S, ∑' z, F j z :=
    fun F ↦ (ENNReal.tsum_prod (f := fun (a : S) (b : Z) ↦ F a b)).trans
      (Finset.tsum_subtype S (fun j ↦ ∑' z, F j z))
  -- the pointwise bound
  have hak : ∀ k, a k ^ 2 ≤ S₁ * ∑ j ∈ S, ∑' z, χ j k z * B j z := by
    intro k
    have h1 : a k ≤ ∑ j ∈ S, ∑' z, ((χ j k z * A j) * (χ j k z * B j z)) ^ (1 / 2 : ℝ) := by
      refine (ha k).trans (Finset.sum_le_sum fun j _ ↦ ENNReal.tsum_le_tsum fun z ↦ ?_)
      rw [← schurAux_mul_sqrt]
      gcongr
      exact schurAux_lintegral_weighted_le μ (hY j) (hg j z)
    have e0 : ∑' p : S × Z, ((χ p.1 k p.2 * A p.1) * (χ p.1 k p.2 * B p.1 p.2)) ^ (1 / 2 : ℝ) =
        ∑ j ∈ S, ∑' z, ((χ j k z * A j) * (χ j k z * B j z)) ^ (1 / 2 : ℝ) :=
      hconv (fun j z ↦ ((χ j k z * A j) * (χ j k z * B j z)) ^ (1 / 2 : ℝ))
    have e1 : ∑' p : S × Z, χ p.1 k p.2 * A p.1 = ∑ j ∈ S, ∑' z, χ j k z * A j :=
      hconv (fun j z ↦ χ j k z * A j)
    have e2 : ∑' p : S × Z, χ p.1 k p.2 * B p.1 p.2 = ∑ j ∈ S, ∑' z, χ j k z * B j z :=
      hconv (fun j z ↦ χ j k z * B j z)
    have h2 := (pow_le_pow_left' (h1.trans_eq e0.symm) 2).trans (schurAux_tsum_sqrt_le
      (fun p : S × Z ↦ χ p.1 k p.2 * A p.1) (fun p : S × Z ↦ χ p.1 k p.2 * B p.1 p.2))
    rw [e1, e2] at h2
    refine h2.trans ?_
    gcongr
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [ENNReal.tsum_mul_right]
    gcongr
    exact hrow j k
  -- the column sums and the time integral
  have hBz : ∀ j, ∑' z, B j z ≤ A j * G ^ 2 := by
    intro j
    refine le_of_eq_of_le (lintegral_tsum (f := fun z s ↦ Y j s * g j s z ^ 2)
      fun z ↦ (hY j).mul ((hg j z).pow_const 2)).symm ?_
    calc ∫⁻ s, ∑' z, Y j s * g j s z ^ 2 ∂μ = ∫⁻ s, Y j s * ∑' z, g j s z ^ 2 ∂μ :=
          lintegral_congr fun s ↦ ENNReal.tsum_mul_left
      _ ≤ ∫⁻ s, Y j s * G ^ 2 ∂μ :=
          lintegral_mono_ae ((hG j).mono fun s hs ↦ by gcongr)
      _ = A j * G ^ 2 := lintegral_mul_const'' _ (hY j)
  calc ∑' k, a k ^ 2 ≤ ∑' k, S₁ * ∑ j ∈ S, ∑' z, χ j k z * B j z := ENNReal.tsum_le_tsum hak
    _ = S₁ * ∑ j ∈ S, ∑' z, (∑' k, χ j k z) * B j z := by
        rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum fun j _ ↦ ENNReal.summable]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [ENNReal.tsum_comm]
        exact tsum_congr fun z ↦ ENNReal.tsum_mul_right
    _ ≤ S₁ * ∑ j ∈ S, c j * (A j * G ^ 2) := by
        gcongr with j hj
        calc ∑' z, (∑' k, χ j k z) * B j z ≤ ∑' z, c j * B j z :=
              ENNReal.tsum_le_tsum fun z ↦ by gcongr; exact hcol j z
          _ = c j * ∑' z, B j z := ENNReal.tsum_mul_left
          _ ≤ c j * (A j * G ^ 2) := by gcongr; exact hBz j
    _ = S₁ ^ 2 * G ^ 2 := by
        have e : ∑ j ∈ S, c j * (A j * G ^ 2) = S₁ * G ^ 2 := by
          rw [hS₁, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [e]; ring

end SchurAbstract

/-! ## Support of `𝒴`, counting, weights -/

section Support

variable {d : ℕ} {L : ℝ} [Fact (0 < L)]
variable (ε : ℝ) (Q : Fin 2 → Multiplier d) (fIni : Fin 2 → WienerAlgebra d L)

theorem schurAux_waveNumber_root (T : LabelledTree) (κ : Decoration d T) :
    waveNumber T [] κ = ∑ l, κ l := by
  unfold waveNumber
  rw [Finset.filter_true_of_mem fun l _ ↦ List.nil_prefix]

theorem schurAux_sqNorm_sum_le {ι' : Type*} (s : Finset ι') (x : ι' → Fin d → ℝ) :
    sqNorm (∑ l ∈ s, x l) ≤ s.card * ∑ l ∈ s, sqNorm (x l) := by
  unfold sqNorm
  calc ∑ i, (∑ l ∈ s, x l) i ^ 2 = ∑ i, (∑ l ∈ s, x l i) ^ 2 := by simp [Finset.sum_apply]
    _ ≤ ∑ i, (s.card : ℝ) * ∑ l ∈ s, x l i ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ sq_sum_le_card_mul_sum_sq
    _ = s.card * ∑ l ∈ s, ∑ i, x l i ^ 2 := by rw [← Finset.mul_sum, Finset.sum_comm]

set_option linter.unusedSectionVars false in
theorem schurAux_freq_sum {ι' : Type*} (s : Finset ι') (x : ι' → Fin d → ℤ) :
    freq L (∑ l ∈ s, x l) = ∑ l ∈ s, freq L (x l) := by
  funext j
  simp [freq, Finset.sum_apply, Finset.sum_div]

/-- **Support of the flower kernel** (as recalled in the proof of Proposition 3.25): under `hz`,
`𝒢_T(t,t_𝔣,k,z) = 0` unless `|k - z| ≤ (|ℒ(T)| - 1) R`. -/
theorem schurAux_kernel_eq_zero {R : ℝ} (hR : 0 ≤ R)
    (hz : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode fIni η ι k = 0)
    {N m : ℕ} {ι : ℤˣ} {η : Fin 2} (F : FlowerTree N m ι η) (hm : 1 ≤ m) (t s : ℝ)
    (k z : Fin d → ℤ) (h : k - z ∉ ballFinset L ((F.toTree.leafSet.card - 1 : ℕ) * R) d) :
    F.kernel ε Q fIni hm t s k z = 0 := by
  have hL : (0 : ℝ) < L := Fact.out
  rw [FlowerTree.kernel]
  refine mul_eq_zero_of_right _ ((tsum_congr fun κ ↦ ?_).trans tsum_zero)
  obtain ⟨⟨κ', hk'⟩, hz'⟩ := κ
  obtain ⟨l, hl, hb⟩ : ∃ l, l ≠ F.flowerLeaf ∧ κ' l ∉ ballFinset L R d := by
    by_contra hcon
    push Not at hcon
    apply h
    set s' := Finset.univ.erase F.flowerLeaf
    have hk : k - z = ∑ l ∈ s', κ' l := by
      rw [← hk', ← hz', schurAux_waveNumber_root,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ F.flowerLeaf)]
      abel
    have hcard : s'.card = F.toTree.leafSet.card - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_coe]
    rw [mem_ballFinset hL (by positivity), hk, schurAux_freq_sum]
    refine (schurAux_sqNorm_sum_le _ _).trans ?_
    have hle : ∑ l ∈ s', sqNorm (freq L (κ' l)) ≤ s'.card * R ^ 2 := by
      refine (Finset.sum_le_card_nsmul _ _ (R ^ 2) fun l hl' ↦ ?_).trans_eq (nsmul_eq_mul _ _)
      exact (mem_ballFinset hL hR).1 (hcon l (Finset.mem_erase.1 hl').1)
    rw [← hcard]
    calc (s'.card : ℝ) * ∑ l ∈ s', sqNorm (freq L (κ' l)) ≤ s'.card * (s'.card * R ^ 2) :=
          mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
      _ = ((s'.card : ℕ) * R) ^ 2 := by ring
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ ⟨l, hl⟩) (hz _ _ _ hb))

/-- **Support of `𝒴_{m,n}`**: under `hz`, `𝒴_{m,n}(t,t_𝔣,k,z) = 0` unless `|k - z| ≤ nR`. -/
theorem schurAux_flowerKernelSum_eq_zero {R : ℝ} (hR : 0 ≤ R)
    (hz : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode fIni η ι k = 0)
    (N m n : ℕ) (hm : 1 ≤ m) (η : Fin 2) (ι : ℤˣ) (η𝔣 : Fin 2) (ι𝔣 : ℤˣ) (t s : ℝ)
    (k z : Fin d → ℤ) (h : k - z ∉ ballFinset L (n * R) d) :
    flowerKernelSum ε Q fIni N m n hm η ι η𝔣 ι𝔣 t s k z = 0 := by
  refine Finset.sum_eq_zero fun F hF ↦ schurAux_kernel_eq_zero ε Q fIni hR hz F hm t s k z ?_
  simp only [flowerTreesLeavesSC, flowerTreesLeaves, Finset.mem_filter] at hF
  rw [hF.1.2, Nat.add_sub_cancel]
  exact h

/-- `𝒴_{m,n} = 0` unless `4 ∣ n` (the number of ordinary leaves is `4 n(T)`). -/
theorem schurAux_flowerKernelSum_eq_zero_of_not_dvd (N m n : ℕ) (hm : 1 ≤ m) (η : Fin 2)
    (ι : ℤˣ) (η𝔣 : Fin 2) (ι𝔣 : ℤˣ) (t s : ℝ) (k z : Fin d → ℤ) (hn : ¬ 4 ∣ n) :
    flowerKernelSum ε Q fIni N m n hm η ι η𝔣 ι𝔣 t s k z = 0 := by
  refine Finset.sum_eq_zero fun F hF ↦ absurd ?_ hn
  simp only [flowerTreesLeavesSC, flowerTreesLeaves, Finset.mem_filter] at hF
  have := F.card_leafSet_toTree
  exact ⟨F.toTree.numNodes, by omega⟩

set_option linter.unusedSectionVars false in
/-- The number of `z` with `|k - z| ≤ r` (and of `k` with the same property). -/
theorem schurAux_tsum_indicator_ball (r : ℝ) (k : Fin d → ℤ) :
    ∑' z : Fin d → ℤ, (if k - z ∈ ballFinset L r d then (1 : ℝ≥0∞) else 0) =
      (ballFinset L r d).card := by
  have e : ∑' z : Fin d → ℤ, (if k - z ∈ ballFinset L r d then (1 : ℝ≥0∞) else 0) =
      ∑' x : Fin d → ℤ, (if x ∈ ballFinset L r d then (1 : ℝ≥0∞) else 0) :=
    (Equiv.subLeft k).tsum_eq (fun x ↦ if x ∈ ballFinset L r d then (1 : ℝ≥0∞) else 0)
  rw [e, tsum_eq_sum (s := ballFinset L r d) fun x hx ↦ ite_eq_right hx, Finset.sum_ite_mem,
    Finset.inter_self, Finset.sum_const, nsmul_eq_mul, mul_one]

set_option linter.unusedSectionVars false in
theorem schurAux_tsum_indicator_ball' (r : ℝ) (z : Fin d → ℤ) :
    ∑' k : Fin d → ℤ, (if k - z ∈ ballFinset L r d then (1 : ℝ≥0∞) else 0) =
      (ballFinset L r d).card := by
  have e : ∑' k : Fin d → ℤ, (if k - z ∈ ballFinset L r d then (1 : ℝ≥0∞) else 0) =
      ∑' x : Fin d → ℤ, (if x ∈ ballFinset L r d then (1 : ℝ≥0∞) else 0) := by
    refine ((Equiv.addRight z).tsum_eq (fun k ↦ if k - z ∈ ballFinset L r d then
      (1 : ℝ≥0∞) else 0)).symm.trans (tsum_congr fun x ↦ ?_)
    simp
  rw [e, tsum_eq_sum (s := ballFinset L r d) fun x hx ↦ ite_eq_right hx, Finset.sum_ite_mem,
    Finset.inter_self, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- **Peetre on the support** (as in the proof of Proposition 3.25):
`⟨k⟩^s ≤ 2^{s/2} (1 + r²)^{s/2} ⟨z⟩^s` for `|k - z| ≤ r`, with `⟨k⟩^s = (1 + |k|²)^{s/2}`. -/
theorem schurAux_weight_le {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) {k z : Fin d → ℤ}
    (h : k - z ∈ ballFinset L r d) :
    (1 + sqNorm (freq L k)) ^ (s / 2) ≤
      2 ^ (s / 2) * (1 + r ^ 2) ^ (s / 2) * (1 + sqNorm (freq L z)) ^ (s / 2) := by
  have hL : (0 : ℝ) < L := Fact.out
  have h1 := one_add_sqNorm_rpow_le_mul (by positivity : 0 ≤ s / 2) (freq L k) (freq L z)
  have h2 : freq L k - freq L z = freq L (k - z) := by
    funext j; simp [freq, sub_div]
  rw [h2] at h1
  refine h1.trans ?_
  have h3 : sqNorm (freq L (k - z)) ≤ r ^ 2 := (mem_ballFinset hL hr).1 h
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (one_add_sqNorm_pos _).le (by linarith) (by positivity)) (by positivity))
    (Real.rpow_nonneg (one_add_sqNorm_pos _).le _)

end Support

/-! ## The operator bound on the event -/

section OperatorBound

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {s : ℝ} {hs : (d : ℝ) / 2 < s}
variable (ε : ℝ) (Q : Fin 2 → Multiplier d) (fIni : Fin 2 → WienerAlgebra d L)

/-- `‖u‖²_{H^s} = ∑_k (⟨k⟩^s |û(k)|)²` in `[0,∞]`. -/
theorem schurAux_tsum_weight_sq (u : Sobolev d L s hs) :
    ∑' k, (ENNReal.ofReal ((1 + sqNorm (freq L k)) ^ (s / 2)) * ‖fourierHat u k‖ₑ) ^ 2 =
      ENNReal.ofReal (‖u‖ ^ 2) := by
  have h := ENNReal.ofReal_tsum_of_nonneg
    (f := fun n ↦ (1 + sqNorm (freq L n)) ^ s * ‖fourierHat u n‖ ^ 2)
    (fun n ↦ mul_nonneg (Real.rpow_pos_of_pos (one_add_sqNorm_pos _) _).le (sq_nonneg _))
    u.summable_weighted_sq
  rw [Sobolev.norm_sq_eq_tsum, h]
  refine tsum_congr fun k ↦ ?_
  have hw : 0 ≤ (1 + sqNorm (freq L k)) ^ (s / 2) :=
    (Real.rpow_pos_of_pos (one_add_sqNorm_pos _) _).le
  rw [← ofReal_norm, ← ENNReal.ofReal_mul hw, ← ENNReal.ofReal_pow
    (mul_nonneg hw (norm_nonneg _)), mul_pow, one_add_sqNorm_rpow_half_sq]

/-- The signed modes of an `H^s` element have the same weighted `ℓ²` norm. -/
theorem schurAux_exists_signConjugate (ι : ℤˣ) (u : Sobolev d L s hs) :
    ∃ U : Sobolev d L s hs, signConjugate ι u.toWiener = U.toWiener ∧ ‖U‖ = ‖u‖ := by
  rcases Int.units_eq_one_or ι with rfl | rfl
  · exact ⟨u, signConjugate_one _, rfl⟩
  · exact ⟨conjugate u, by rw [signConjugate_neg_one, toWiener_conjugate], norm_conjugate u⟩

/-- **Eq. (3.55) on `𝒳²`** (in microscopic time, as used in eq. (3.70)). -/
theorem schurAux_hasSum_fourierHat_pow {R : ℝ}
    (hz : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode fIni η ι k = 0) (N : ℕ) {m : ℕ} (hm : 1 ≤ m) {T : ℝ} (hT : 0 ≤ T)
    (v : PathPair d L s hs T) (η : Fin 2) (t : Icc (0 : ℝ) T) (k : Fin d → ℤ) :
    HasSum (fun z : Fin d → ℤ ↦ ∑ ι𝔣 : ℤˣ, ∑ η𝔣 : Fin 2,
        ∑ n ∈ Finset.Icc (4 * m) (4 * m * (4 * N + 1)), ((L : ℂ) ^ d)⁻¹ * ∫ τ in (0 : ℝ)..t,
          fourierHat (signConjugate ι𝔣 (ContinuousMap.IccExtend hT (v η𝔣) τ).toWiener) z *
            flowerKernelSum ε Q fIni N m n hm η 1 η𝔣 ι𝔣 t τ k z)
      (fourierHat ((flowerLinearX ε Q (dysonPartialSumX hs ε Q fIni hz N T) ^ m) v η t) k) := by
  set w : ℝ → Fin 2 → WienerAlgebra d L :=
    fun τ e ↦ (ContinuousMap.IccExtend hT (v e) τ).toWiener with hwdef
  have hw : ∀ (e : Fin 2) (τ : Icc (0 : ℝ) T), w τ e = (v e τ).toWiener := fun e τ ↦ by
    simp only [hwdef, ContinuousMap.coe_IccExtend, Set.IccExtend_val]
  have hwc : ContinuousOn w (Icc 0 T) :=
    (continuous_pi fun e ↦ continuous_toWiener.comp
      (ContinuousMap.IccExtend hT (v e)).continuous).continuousOn
  have h := hasSum_fourierHat_signedFlowerIterate ε Q fIni N hm η 1 hwc t.2 k
  rw [← fourierHat_toWiener, toWiener_flowerLinearX_pow ε Q fIni hz N m v w hw η t]
  simpa only [signedFlowerIterate, signConjugate_one] using h

/-- The index set `(ι_𝔣, η_𝔣, n)` of eq. (3.55). -/
def schurAux_S (N m : ℕ) : Finset (ℤˣ × Fin 2 × ℕ) :=
  Finset.univ ×ˢ Finset.univ ×ˢ Finset.Icc (4 * m) (4 * m * (4 * N + 1))

theorem schurAux_sum_S {M : Type*} [AddCommMonoid M] (N m : ℕ) (f : ℤˣ → Fin 2 → ℕ → M) :
    ∑ ι𝔣 : ℤˣ, ∑ η𝔣 : Fin 2, ∑ n ∈ Finset.Icc (4 * m) (4 * m * (4 * N + 1)), f ι𝔣 η𝔣 n =
      ∑ j ∈ schurAux_S N m, f j.1 j.2.1 j.2.2 := by
  rw [schurAux_S, Finset.sum_product]
  exact Finset.sum_congr rfl fun ι𝔣 _ ↦
    (Finset.sum_product (s := Finset.univ) (t := Finset.Icc (4 * m) (4 * m * (4 * N + 1)))
      (f := fun y : Fin 2 × ℕ ↦ f ι𝔣 y.1 y.2)).symm

/-- The Schur constant `2^{s/2} (1 + (nR)²)^{s/2}` (Peetre's inequality on the support). -/
def schurAux_C (s R : ℝ) (n : ℕ) : ℝ := 2 ^ (s / 2) * (1 + (n * R) ^ 2) ^ (s / 2)

theorem schurAux_C_nonneg (s R : ℝ) (n : ℕ) : 0 ≤ schurAux_C s R n := by
  unfold schurAux_C; positivity

/-- **The pointwise Schur input**: `⟨k⟩^s |\widehat{𝓛^m(v)^η}(t,k)|` is bounded by
`∑_j ∑_z χ_j(k,z) ∫ Y_j g_j(·,z)` with `χ_j(k,z) = L^{-d} C_n 1_{|k-z| ≤ nR}`,
`Y_j(τ) = sup_{k,z} |𝒴_j(t,τ,k,z)|` and `g_j(τ,z) = ⟨z⟩^s |\widehat{v^{η_𝔣,ι_𝔣}}(τ,z)|`. -/
theorem schurAux_pointwise {R : ℝ} (hR : 0 ≤ R) (hs0 : 0 ≤ s)
    (hz : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode fIni η ι k = 0) (N : ℕ) {m : ℕ} (hm : 1 ≤ m) {T : ℝ} (hT : 0 ≤ T)
    (v : PathPair d L s hs T) (η : Fin 2) (t : Icc (0 : ℝ) T) (k : Fin d → ℤ) :
    ENNReal.ofReal ((1 + sqNorm (freq L k)) ^ (s / 2)) *
        ‖fourierHat ((flowerLinearX ε Q (dysonPartialSumX hs ε Q fIni hz N T) ^ m) v η t) k‖ₑ ≤
      ∑ j ∈ schurAux_S N m, ∑' z : Fin d → ℤ,
        (ENNReal.ofReal ((L ^ d)⁻¹ * schurAux_C s R j.2.2) *
          (if k - z ∈ ballFinset L (j.2.2 * R) d then 1 else 0)) *
        ∫⁻ τ in Ioc (0 : ℝ) t, (⨆ (k' : Fin d → ℤ) (z' : Fin d → ℤ),
          ‖flowerKernelSum ε Q fIni N m j.2.2 hm η 1 j.2.1 j.1 t τ k' z'‖ₑ) *
          (ENNReal.ofReal ((1 + sqNorm (freq L z)) ^ (s / 2)) *
            ‖fourierHat (signConjugate j.1
              (ContinuousMap.IccExtend hT (v j.2.1) τ).toWiener) z‖ₑ) := by
  have hL : (0 : ℝ) < L := Fact.out
  have hsum := schurAux_hasSum_fourierHat_pow ε Q fIni hz N hm hT v η t k
  rw [← hsum.tsum_eq]
  set ωk := ENNReal.ofReal ((1 + sqNorm (freq L k)) ^ (s / 2)) with hωk
  -- the term `(j, z)`
  have hterm : ∀ j : ℤˣ × Fin 2 × ℕ, ∀ z : Fin d → ℤ,
      ωk * ‖((L : ℂ) ^ d)⁻¹ * ∫ τ in (0 : ℝ)..t,
        fourierHat (signConjugate j.1 (ContinuousMap.IccExtend hT (v j.2.1) τ).toWiener) z *
          flowerKernelSum ε Q fIni N m j.2.2 hm η 1 j.2.1 j.1 t τ k z‖ₑ ≤
      (ENNReal.ofReal ((L ^ d)⁻¹ * schurAux_C s R j.2.2) *
          (if k - z ∈ ballFinset L (j.2.2 * R) d then 1 else 0)) *
        ∫⁻ τ in Ioc (0 : ℝ) t, (⨆ (k' : Fin d → ℤ) (z' : Fin d → ℤ),
          ‖flowerKernelSum ε Q fIni N m j.2.2 hm η 1 j.2.1 j.1 t τ k' z'‖ₑ) *
          (ENNReal.ofReal ((1 + sqNorm (freq L z)) ^ (s / 2)) *
            ‖fourierHat (signConjugate j.1
              (ContinuousMap.IccExtend hT (v j.2.1) τ).toWiener) z‖ₑ) := by
    intro j z
    have hLd : ‖((L : ℂ) ^ d)⁻¹‖ₑ = ENNReal.ofReal ((L ^ d)⁻¹) := by
      rw [← ofReal_norm, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hL.le]
    rw [enorm_mul, hLd, intervalIntegral.integral_of_le t.2.1]
    refine (mul_le_mul_right (mul_le_mul_right (enorm_integral_le_lintegral_enorm _) _) _).trans ?_
    rw [← mul_assoc]
    refine (lintegral_const_mul_le _ _).trans ?_
    by_cases hb : k - z ∈ ballFinset L (j.2.2 * R) d
    · rw [ite_eq_left hb, mul_one, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun τ ↦ ?_
      have hωz : 0 ≤ (1 + sqNorm (freq L z)) ^ (s / 2) :=
        (Real.rpow_pos_of_pos (one_add_sqNorm_pos _) _).le
      have hw := schurAux_weight_le (L := L) hs0 (by positivity) hb
      have hY : ‖flowerKernelSum ε Q fIni N m j.2.2 hm η 1 j.2.1 j.1 t τ k z‖ₑ ≤
          ⨆ (k' : Fin d → ℤ) (z' : Fin d → ℤ),
            ‖flowerKernelSum ε Q fIni N m j.2.2 hm η 1 j.2.1 j.1 t τ k' z'‖ₑ :=
        le_iSup₂ (f := fun k' z' ↦
          ‖flowerKernelSum ε Q fIni N m j.2.2 hm η 1 j.2.1 j.1 t τ k' z'‖ₑ) k z
      rw [enorm_mul]
      calc ωk * ENNReal.ofReal (L ^ d)⁻¹ * (‖fourierHat (signConjugate j.1
            (ContinuousMap.IccExtend hT (v j.2.1) τ).toWiener) z‖ₑ *
            ‖flowerKernelSum ε Q fIni N m j.2.2 hm η 1 j.2.1 j.1 t τ k z‖ₑ)
          ≤ ENNReal.ofReal (schurAux_C s R j.2.2 * (1 + sqNorm (freq L z)) ^ (s / 2)) *
              ENNReal.ofReal (L ^ d)⁻¹ * (‖fourierHat (signConjugate j.1
              (ContinuousMap.IccExtend hT (v j.2.1) τ).toWiener) z‖ₑ *
              ⨆ (k' : Fin d → ℤ) (z' : Fin d → ℤ),
                ‖flowerKernelSum ε Q fIni N m j.2.2 hm η 1 j.2.1 j.1 t τ k' z'‖ₑ) := by
            gcongr
            exact ENNReal.ofReal_le_ofReal (hw.trans_eq (by rw [schurAux_C]))
        _ = _ := by
            rw [ENNReal.ofReal_mul (schurAux_C_nonneg s R _), ENNReal.ofReal_mul (by positivity)]
            ring
    · rw [ite_eq_right hb, mul_zero, zero_mul]
      have h0 : ∀ τ, flowerKernelSum ε Q fIni N m j.2.2 hm η 1 j.2.1 j.1 t τ k z = 0 := fun τ ↦
        schurAux_flowerKernelSum_eq_zero ε Q fIni hR hz N m j.2.2 hm η 1 j.2.1 j.1 t τ k z hb
      simp [h0]
  calc ωk * ‖∑' z : Fin d → ℤ, ∑ ι𝔣 : ℤˣ, ∑ η𝔣 : Fin 2,
        ∑ n ∈ Finset.Icc (4 * m) (4 * m * (4 * N + 1)), ((L : ℂ) ^ d)⁻¹ * ∫ τ in (0 : ℝ)..t,
          fourierHat (signConjugate ι𝔣 (ContinuousMap.IccExtend hT (v η𝔣) τ).toWiener) z *
            flowerKernelSum ε Q fIni N m n hm η 1 η𝔣 ι𝔣 t τ k z‖ₑ
      ≤ ωk * ∑' z : Fin d → ℤ, ∑ j ∈ schurAux_S N m, ‖((L : ℂ) ^ d)⁻¹ * ∫ τ in (0 : ℝ)..t,
          fourierHat (signConjugate j.1 (ContinuousMap.IccExtend hT (v j.2.1) τ).toWiener) z *
            flowerKernelSum ε Q fIni N m j.2.2 hm η 1 j.2.1 j.1 t τ k z‖ₑ := by
        gcongr
        refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun z ↦ ?_)
        rw [schurAux_sum_S]
        exact enorm_sum_le _ _
    _ = ∑' z : Fin d → ℤ, ∑ j ∈ schurAux_S N m, ωk * ‖((L : ℂ) ^ d)⁻¹ * ∫ τ in (0 : ℝ)..t,
          fourierHat (signConjugate j.1 (ContinuousMap.IccExtend hT (v j.2.1) τ).toWiener) z *
            flowerKernelSum ε Q fIni N m j.2.2 hm η 1 j.2.1 j.1 t τ k z‖ₑ := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun z ↦ Finset.mul_sum _ _ _
    _ ≤ _ := ENNReal.tsum_le_tsum fun z ↦ Finset.sum_le_sum fun j _ ↦ hterm j z
    _ = _ := Summable.tsum_finsetSum fun j _ ↦ ENNReal.summable

theorem schurAux_card_units_int : Fintype.card ℤˣ = 2 := by decide

set_option linter.unusedSectionVars false in
/-- The row/column sum of `χ_j`: `L^{-d} C_n |B_{nR}| ≤ C_n (2nR + 3)^d` (`L ≥ 1`). -/
theorem schurAux_row_le {s R : ℝ} (hL1 : 1 ≤ L) (hR : 0 ≤ R) (n : ℕ) :
    ENNReal.ofReal ((L ^ d)⁻¹ * schurAux_C s R n) * ((ballFinset L (n * R) d).card : ℝ≥0∞) ≤
      ENNReal.ofReal (schurAux_C s R n * (2 * (n * R) + 3) ^ d) := by
  have hL : (0 : ℝ) < L := by linarith
  have hC := schurAux_C_nonneg s R n
  calc ENNReal.ofReal ((L ^ d)⁻¹ * schurAux_C s R n) * ((ballFinset L (n * R) d).card : ℝ≥0∞)
      ≤ ENNReal.ofReal ((L ^ d)⁻¹ * schurAux_C s R n) *
          ENNReal.ofReal (((2 * (n * R) + 3) * L) ^ d) := by
        gcongr
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (card_ballFinset_le hL1 (by positivity))
    _ = ENNReal.ofReal (schurAux_C s R n * (2 * (n * R) + 3) ^ d) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [mul_pow]
        field_simp

/-- **The operator bound from the time-integrated kernels** (the analogue of eq. (3.72)),
deterministic: if for every `4 ∣ n ∈ I_m^N` and `t ∈ [0,T]`,
`∫_0^t sup_{k,z} |𝒴_{m,n}^{η,+,η_𝔣,ι_𝔣}(t,τ,k,z)| dτ ≤ b_n`, then
`‖𝓛^m‖_{𝒳² → 𝒳²} ≤ ∑_{n ∈ I_m^N} 4 C_n (2nR + 3)^d b_n` (under `hz`, `L ≥ 1`). -/
theorem schurAux_norm_flowerLinearX_pow_le {R : ℝ} (hR : 0 ≤ R) (hs0 : 0 ≤ s) (hL1 : 1 ≤ L)
    (hz : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode fIni η ι k = 0) (N : ℕ) {m : ℕ} (hm : 1 ≤ m) {T : ℝ} (hT : 0 ≤ T)
    (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (hY : ∀ (η η𝔣 : Fin 2) (ι𝔣 : ℤˣ) (n : ℕ), 4 ∣ n → 4 * m ≤ n → n ≤ 4 * m * (4 * N + 1) →
      ∀ t ∈ Icc (0 : ℝ) T, ∫⁻ τ in Icc (0 : ℝ) t, ⨆ (k : Fin d → ℤ) (z : Fin d → ℤ),
        ‖flowerKernelSum ε Q fIni N m n hm η 1 η𝔣 ι𝔣 t τ k z‖ₑ ≤ ENNReal.ofReal (b n)) :
    ‖flowerLinearX ε Q (dysonPartialSumX hs ε Q fIni hz N T) ^ m‖ ≤
      ∑ n ∈ Finset.Icc (4 * m) (4 * m * (4 * N + 1)),
        4 * (schurAux_C s R n * (2 * (n * R) + 3) ^ d * b n) := by
  have hL : (0 : ℝ) < L := Fact.out
  set M : ℝ := ∑ n ∈ Finset.Icc (4 * m) (4 * m * (4 * N + 1)),
    4 * (schurAux_C s R n * (2 * (n * R) + 3) ^ d * b n) with hMdef
  have hc0 : ∀ n : ℕ, 0 ≤ schurAux_C s R n * (2 * (n * R) + 3) ^ d := fun n ↦
    mul_nonneg (schurAux_C_nonneg s R n) (by positivity)
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun n _ ↦ by have := hc0 n; have := hb n; positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun η ↦
    (ContinuousMap.norm_le _ (by positivity)).2 fun t ↦ ?_
  set u := (flowerLinearX ε Q (dysonPartialSumX hs ε Q fIni hz N T) ^ m) v η t with hu
  set μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) t)
  have hS := schurAux_schur (J := ℤˣ × Fin 2 × ℕ) (K := Fin d → ℤ) (Z := Fin d → ℤ)
    (schurAux_S N m) μ
    (fun j τ ↦ ⨆ (k' : Fin d → ℤ) (z' : Fin d → ℤ),
      ‖flowerKernelSum ε Q fIni N m j.2.2 hm η 1 j.2.1 j.1 t τ k' z'‖ₑ)
    (fun j ↦ (measurable_iSup_flowerKernelSum ε Q fIni N m j.2.2 hm η 1 j.2.1 j.1 t).aemeasurable)
    (fun j τ z ↦ ENNReal.ofReal ((1 + sqNorm (freq L z)) ^ (s / 2)) *
      ‖fourierHat (signConjugate j.1 (ContinuousMap.IccExtend hT (v j.2.1) τ).toWiener) z‖ₑ)
    (fun j z ↦ by
      have hc : Continuous fun τ ↦
          fourierHat (signConjugate j.1 (ContinuousMap.IccExtend hT (v j.2.1) τ).toWiener) z := by
        have := (WienerAlgebra.fourierHatCLM (d := d) (L := L) z).continuous.comp
          ((continuous_signConjugate j.1).comp
            (continuous_toWiener.comp (ContinuousMap.IccExtend hT (v j.2.1)).continuous))
        simpa only [Function.comp_def, WienerAlgebra.fourierHatCLM_apply] using this
      exact ((continuous_enorm.comp hc).measurable.const_mul _).aemeasurable)
    (fun j k z ↦ ENNReal.ofReal ((L ^ d)⁻¹ * schurAux_C s R j.2.2) *
      (if k - z ∈ ballFinset L (j.2.2 * R) d then 1 else 0))
    (fun j ↦ ENNReal.ofReal (schurAux_C s R j.2.2 * (2 * (j.2.2 * R) + 3) ^ d))
    (ENNReal.ofReal ‖v‖)
    (fun j k ↦ ?_) (fun j z ↦ ?_) (fun j ↦ ?_)
    (fun k ↦ ENNReal.ofReal ((1 + sqNorm (freq L k)) ^ (s / 2)) * ‖fourierHat u k‖ₑ)
    (fun k ↦ schurAux_pointwise ε Q fIni hR hs0 hz N hm hT v η t k)
  rotate_left
  · -- row sums
    rw [ENNReal.tsum_mul_left, schurAux_tsum_indicator_ball]
    exact schurAux_row_le hL1 hR j.2.2
  · -- column sums
    rw [ENNReal.tsum_mul_left, schurAux_tsum_indicator_ball']
    exact schurAux_row_le hL1 hR j.2.2
  · -- `∑_z g² ≤ ‖v‖²`
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun τ hτ ↦ ?_)
    have hτT : τ ∈ Icc (0 : ℝ) T := ⟨hτ.1.le, hτ.2.trans t.2.2⟩
    obtain ⟨U, hU, hUn⟩ := schurAux_exists_signConjugate j.1 (v j.2.1 ⟨τ, hτT⟩)
    have e : (ContinuousMap.IccExtend hT (v j.2.1) τ).toWiener = (v j.2.1 ⟨τ, hτT⟩).toWiener := by
      rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ hτT]
    simp only [e, hU, fourierHat_toWiener]
    rw [schurAux_tsum_weight_sq, ← ENNReal.ofReal_pow (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    rw [hUn]
    exact ((v j.2.1).norm_coe_le_norm _).trans (norm_le_pi_norm v _)
  -- the time integrals
  have hYj : ∀ j ∈ schurAux_S N m, ∫⁻ τ, (⨆ (k' : Fin d → ℤ) (z' : Fin d → ℤ),
      ‖flowerKernelSum ε Q fIni N m j.2.2 hm η 1 j.2.1 j.1 t τ k' z'‖ₑ) ∂μ ≤
      ENNReal.ofReal (b j.2.2) := by
    intro j hj
    have hn : j.2.2 ∈ Finset.Icc (4 * m) (4 * m * (4 * N + 1)) := by
      simp only [schurAux_S, Finset.mem_product] at hj
      exact hj.2.2
    rw [Finset.mem_Icc] at hn
    by_cases h4 : 4 ∣ j.2.2
    · exact (lintegral_mono_set Ioc_subset_Icc_self).trans
        (hY η j.2.1 j.1 j.2.2 h4 hn.1 hn.2 t t.2)
    · have h0 : ∀ τ, (⨆ (k' : Fin d → ℤ) (z' : Fin d → ℤ),
          ‖flowerKernelSum ε Q fIni N m j.2.2 hm η 1 j.2.1 j.1 t τ k' z'‖ₑ) = 0 := fun τ ↦ by
        simp [schurAux_flowerKernelSum_eq_zero_of_not_dvd ε Q fIni N m j.2.2 hm η 1 j.2.1 j.1 t τ
          _ _ h4]
      simp only [h0, lintegral_zero, zero_le]
  have hsumY : ∑ j ∈ schurAux_S N m,
      ENNReal.ofReal (schurAux_C s R j.2.2 * (2 * (j.2.2 * R) + 3) ^ d) *
      ∫⁻ τ, (⨆ (k' : Fin d → ℤ) (z' : Fin d → ℤ),
        ‖flowerKernelSum ε Q fIni N m j.2.2 hm η 1 j.2.1 j.1 t τ k' z'‖ₑ) ∂μ ≤
      ENNReal.ofReal M := by
    refine (Finset.sum_le_sum fun j hj ↦ mul_le_mul_right (hYj j hj) _).trans (le_of_eq ?_)
    rw [← schurAux_sum_S N m (fun _ _ n ↦
      ENNReal.ofReal (schurAux_C s R n * (2 * (n * R) + 3) ^ d) * ENNReal.ofReal (b n))]
    simp only [Finset.sum_const, Finset.card_univ, schurAux_card_units_int, Fintype.card_fin,
      nsmul_eq_mul]
    rw [hMdef, ENNReal.ofReal_sum_of_nonneg fun n _ ↦ by have := hc0 n; have := hb n; positivity,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← ENNReal.ofReal_mul (hc0 n), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    simp only [Nat.cast_ofNat, ENNReal.ofReal_ofNat]
    ring
  have hfin : ENNReal.ofReal (‖u‖ ^ 2) ≤ ENNReal.ofReal ((M * ‖v‖) ^ 2) := by
    rw [← schurAux_tsum_weight_sq u]
    refine hS.trans ?_
    rw [mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hM0,
      ENNReal.ofReal_pow (norm_nonneg _)]
    gcongr
  have h2 : ‖u‖ ^ 2 ≤ (M * ‖v‖) ^ 2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hfin
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

end OperatorBound

end WaveTurbulence

