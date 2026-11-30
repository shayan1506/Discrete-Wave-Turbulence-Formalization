/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.HyperGaussMoments

/-!
# Cube moments of block sums converge to Gaussian moments

A step in the proof of Gaussian hypercontractivity (Lemma A.2 of the paper), which passes from the
discrete cube to the Gaussian measure by a central limit argument.

On the cube `{±1}^{N×K}` put `Y_i = K^{-1/2} ∑_j x_{ij}`. For a word `ι : Fin k → Fin N` both the
cube moment `avg ∏_l Y_{ι l}` and the Gaussian moment `∫ ∏_l y_{ι l} dγ_N` (written through
`map_blockSum` as a moment of `γ_{N×K}`) expand as `K^{-k/2} ∑_J ∏_{i,j} μ(n_{ij}(J))`, where
`n_{ij}(J) = #{l : ι l = i, J l = j}`, with `μ = rMom` (Rademacher) resp. `μ = gMom`. The two
agree unless every `n_{ij}` is even and some `n_{ij} ≥ 4`; there are `O(K^{k/2-1})` such `J`.

* `abs_cubeMoment_sub_le`: `|cube moment - Gaussian moment| ≤ C_k / K`;
* `tendsto_cubeMoment`: the cube moments converge to the Gaussian moments.
-/

@[expose] public section

noncomputable section

namespace WaveTurbulence.Hyper

open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology

variable {N K k : ℕ}

/-- The multiplicities `n_{ij}(J) = #{l : ι l = i, J l = j}`. -/
def cnt (ι : Fin k → Fin N) (J : Fin k → Fin K) (i : Fin N) (j : Fin K) : ℕ :=
  (univ.filter fun l ↦ ι l = i ∧ J l = j).card

theorem prod_eq_prod_pow {R : Type*} [CommMonoid R] (ι : Fin k → Fin N) (J : Fin k → Fin K)
    (F : Fin N → Fin K → R) :
    ∏ l, F (ι l) (J l) = ∏ i, ∏ j, F i j ^ cnt ι J i j := by
  rw [← Finset.prod_fiberwise univ (fun l ↦ (ι l, J l)) (fun l ↦ F (ι l) (J l)),
    Fintype.prod_prod_type]
  refine prod_congr rfl fun i _ ↦ prod_congr rfl fun j _ ↦ ?_
  rw [prod_congr rfl (g := fun _ ↦ F i j) fun l hl ↦ ?_, prod_const]
  · congr 1
  · have h := (mem_filter.mp hl).2
    simp only [Prod.mk.injEq] at h
    rw [h.1, h.2]

theorem sum_cnt (ι : Fin k → Fin N) (J : Fin k → Fin K) : ∑ i, ∑ j, cnt ι J i j = k := by
  have h := Finset.card_eq_sum_card_fiberwise (s := univ) (t := univ)
    (f := fun l : Fin k ↦ (ι l, J l)) (fun l _ ↦ mem_univ _)
  have hk : (univ : Finset (Fin k)).card = k := by simp
  calc ∑ i, ∑ j, cnt ι J i j
      = ∑ c ∈ (univ : Finset (Fin N × Fin K)),
          (univ.filter fun l : Fin k ↦ (ι l, J l) = c).card := by
        rw [← univ_product_univ, sum_product]
        refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
        unfold cnt
        congr 1
    _ = k := h.symm.trans hk

/-- Rademacher moments: `avg_b sgn(b)^n = [n even]`. -/
def rMom (n : ℕ) : ℝ := if Even n then 1 else 0

/-- The cube embedding into `ℝ^{N×K}`. -/
def cubeZ (x : Fin N → Fin K → Bool) : Fin N → Fin K → ℝ := fun i j ↦ sgn (x i j)

theorem avg_prod_pow (n : Fin N → Fin K → ℕ) :
    (avg fun x : Fin N → Fin K → Bool ↦ ∏ i, ∏ j, cubeZ x i j ^ n i j) =
      ∏ i, ∏ j, rMom (n i j) := by
  unfold avg cubeZ
  have h1 : ∑ x : Fin N → Fin K → Bool, ∏ i, ∏ j, sgn (x i j) ^ n i j =
      ∏ i, ∏ j, ∑ b : Bool, sgn b ^ n i j := by
    rw [← Fintype.prod_sum (fun i (y : Fin K → Bool) ↦ ∏ j, sgn (y j) ^ n i j)]
    exact prod_congr rfl fun i _ ↦ (Fintype.prod_sum (fun j (b : Bool) ↦ sgn b ^ n i j)).symm
  have hc : (Fintype.card (Fin N → Fin K → Bool) : ℝ) = ∏ _i : Fin N, ∏ _j : Fin K, (2 : ℝ) := by
    simp [Fintype.card_pi]
  rw [h1, hc, ← prod_inv_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [← prod_inv_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_bool, sgn_true, sgn_false, one_pow, rMom]
  rcases Nat.even_or_odd (n i j) with h | h
  · rw [h.neg_one_pow, ite_eq_left h]
    norm_num
  · rw [h.neg_one_pow, ite_eq_right (Nat.not_even_iff_odd.mpr h)]
    norm_num

theorem integrable_prod_pow (n : Fin N → Fin K → ℕ) :
    Integrable (fun z : Fin N → Fin K → ℝ ↦ ∏ i, ∏ j, z i j ^ n i j) (gZ N K) :=
  Integrable.fintype_prod (f := fun i (w : Fin K → ℝ) ↦ ∏ j, w j ^ n i j)
    fun i ↦ Integrable.fintype_prod (f := fun j (t : ℝ) ↦ t ^ n i j)
      fun _ ↦ integrable_pow_g1 _

theorem integral_prod_pow (n : Fin N → Fin K → ℕ) :
    ∫ z, ∏ i, ∏ j, z i j ^ n i j ∂(gZ N K) = ∏ i, ∏ j, gMom (n i j) := by
  rw [integral_fintype_prod_eq_prod (f := fun i (w : Fin K → ℝ) ↦ ∏ j, w j ^ n i j)]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [integral_fintype_prod_eq_prod (f := fun j (t : ℝ) ↦ t ^ n i j)]
  rfl

/-- Expansion of a product of block sums. -/
theorem prod_blockSum (ι : Fin k → Fin N) (z : Fin N → Fin K → ℝ) :
    ∏ l, blockSum N K z (ι l) =
      (Real.sqrt K)⁻¹ ^ k * ∑ J : Fin k → Fin K, ∏ i, ∏ j, z i j ^ cnt ι J i j := by
  simp only [blockSum_apply]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    Fintype.prod_sum (fun l j ↦ z (ι l) j)]
  congr 1
  exact sum_congr rfl fun J _ ↦ prod_eq_prod_pow ι J z

/-- The cube moment. -/
def cubeMoment (N K k : ℕ) (ι : Fin k → Fin N) : ℝ :=
  avg fun x : Fin N → Fin K → Bool ↦ ∏ l, blockSum N K (cubeZ x) (ι l)

theorem cubeMoment_eq (ι : Fin k → Fin N) :
    cubeMoment N K k ι =
      (Real.sqrt K)⁻¹ ^ k * ∑ J : Fin k → Fin K, ∏ i, ∏ j, rMom (cnt ι J i j) := by
  unfold cubeMoment
  simp_rw [prod_blockSum]
  simp_rw [← avg_prod_pow]
  unfold avg
  set c := (Real.sqrt K)⁻¹ ^ k
  set P : (Fin N → Fin K → Bool) → (Fin k → Fin K) → ℝ :=
    fun x J ↦ ∏ i, ∏ j, cubeZ x i j ^ cnt ι J i j
  calc (Fintype.card (Fin N → Fin K → Bool) : ℝ)⁻¹ * ∑ x, c * ∑ J, P x J
      = c * ∑ J, (Fintype.card (Fin N → Fin K → Bool) : ℝ)⁻¹ * ∑ x, P x J := by
        simp_rw [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun J _ ↦ sum_congr rfl fun x _ ↦ by ring
    _ = _ := rfl

/-- The Gaussian moment, through the block sums. -/
theorem integral_prod_eq (hK : 1 ≤ K) (ι : Fin k → Fin N) :
    ∫ y, ∏ l, y (ι l) ∂(gN N) =
      (Real.sqrt K)⁻¹ ^ k * ∑ J : Fin k → Fin K, ∏ i, ∏ j, gMom (cnt ι J i j) := by
  rw [← map_blockSum N hK, integral_map (by fun_prop)
    (Continuous.aestronglyMeasurable (by fun_prop))]
  simp_rw [prod_blockSum]
  rw [integral_const_mul, integral_finsetSum _ fun J _ ↦ integrable_prod_pow _]
  simp_rw [integral_prod_pow]

/-! ### Comparison of the two moment sums -/

/-- `B_k = 1 + ∑_{n ≤ k} |gMom n|`. -/
def gBound (k : ℕ) : ℝ := 1 + ∑ n ∈ range (k + 1), |gMom n|

theorem one_le_gBound (k : ℕ) : 1 ≤ gBound k :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ abs_nonneg _)

theorem abs_gMom_le {k n : ℕ} (hn : n ≤ k) : |gMom n| ≤ gBound k :=
  (single_le_sum (f := fun n ↦ |gMom n|) (fun _ _ ↦ abs_nonneg _)
    (mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_add_of_nonneg_left zero_le_one)

theorem cnt_le (ι : Fin k → Fin N) (J : Fin k → Fin K) (i : Fin N) (j : Fin K) :
    cnt ι J i j ≤ k := by
  have h := sum_cnt ι J
  calc cnt ι J i j ≤ ∑ j', cnt ι J i j' := single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
    _ ≤ ∑ i', ∑ j', cnt ι J i' j' :=
        single_le_sum (f := fun i' ↦ ∑ j', cnt ι J i' j') (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
    _ = k := h

theorem abs_prod_gMom_le (ι : Fin k → Fin N) (J : Fin k → Fin K) :
    |∏ i, ∏ j, gMom (cnt ι J i j)| ≤ gBound k ^ k := by
  have hB := one_le_gBound k
  have h1 : ∀ i j, |gMom (cnt ι J i j)| ≤ gBound k ^ cnt ι J i j := by
    intro i j
    rcases Nat.eq_zero_or_pos (cnt ι J i j) with h0 | hpos
    · rw [h0, gMom_zero, pow_zero, abs_one]
    · exact (abs_gMom_le (cnt_le ι J i j)).trans (le_self_pow₀ hB hpos.ne')
  rw [abs_prod]
  calc ∏ i, |∏ j, gMom (cnt ι J i j)| ≤ ∏ i, ∏ j, gBound k ^ cnt ι J i j := by
        refine prod_le_prod₀ (fun i _ ↦ abs_nonneg _) fun i _ ↦ ?_
        rw [abs_prod]
        exact prod_le_prod₀ (fun j _ ↦ abs_nonneg _) fun j _ ↦ h1 i j
    _ = gBound k ^ k := by
        simp_rw [prod_pow_eq_pow_sum]
        rw [sum_cnt]

theorem abs_prod_rMom_le (ι : Fin k → Fin N) (J : Fin k → Fin K) :
    |∏ i, ∏ j, rMom (cnt ι J i j)| ≤ 1 := by
  rw [abs_prod]
  refine prod_le_one₀ (fun i _ ↦ abs_nonneg _) fun i _ ↦ ?_
  rw [abs_prod]
  refine prod_le_one₀ (fun j _ ↦ abs_nonneg _) fun j _ ↦ ?_
  unfold rMom
  split_ifs <;> simp

/-- The "bad" index maps: all multiplicities even, one of them `> 2`. -/
def IsBad (ι : Fin k → Fin N) (J : Fin k → Fin K) : Prop :=
  (∀ i j, Even (cnt ι J i j)) ∧ ∃ i j, 2 < cnt ι J i j

theorem prod_rMom_eq_of_not_bad (ι : Fin k → Fin N) (J : Fin k → Fin K) (h : ¬ IsBad ι J) :
    ∏ i, ∏ j, rMom (cnt ι J i j) = ∏ i, ∏ j, gMom (cnt ι J i j) := by
  unfold IsBad at h
  push Not at h
  by_cases hodd : ∃ i j, ¬ Even (cnt ι J i j)
  · obtain ⟨i, j, hij⟩ := hodd
    have ho : Odd (cnt ι J i j) := Nat.not_even_iff_odd.mp hij
    rw [prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ j) (by rw [rMom, ite_eq_right hij])),
      prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ j) (gMom_odd ho))]
  · push Not at hodd
    have hle := h hodd
    refine prod_congr rfl fun i _ ↦ prod_congr rfl fun j _ ↦ ?_
    have h2 := hle i j
    have he := hodd i j
    interval_cases hc : cnt ι J i j
    · rw [gMom_zero]; simp [rMom]
    · exact absurd he (by decide)
    · rw [gMom_two]; simp [rMom]

/-- A bad index map takes at most `k/2 - 1` values. -/
theorem card_image_of_bad {ι : Fin k → Fin N} {J : Fin k → Fin K} (h : IsBad ι J) :
    2 * (univ.image J).card + 2 ≤ k := by
  obtain ⟨heven, i₀, j₀, h₀⟩ := h
  set S := (univ : Finset (Fin N × Fin K)).filter fun c ↦ cnt ι J c.1 c.2 ≠ 0 with hS
  have hc₀ : (i₀, j₀) ∈ S := mem_filter.mpr ⟨mem_univ _, show cnt ι J i₀ j₀ ≠ 0 by omega⟩
  have h2 : ∀ c ∈ S, 2 ≤ cnt ι J c.1 c.2 := by
    intro c hc
    have hne := (mem_filter.mp hc).2
    have := Nat.even_iff.mp (heven c.1 c.2)
    omega
  have h4 : 4 ≤ cnt ι J (i₀, j₀).1 (i₀, j₀).2 := by
    have := Nat.even_iff.mp (heven i₀ j₀)
    dsimp only
    omega
  have hsumS : 2 * S.card + 2 ≤ ∑ c ∈ S, cnt ι J c.1 c.2 := by
    rw [← add_sum_erase S _ hc₀]
    have : 2 * (S.erase (i₀, j₀)).card ≤ ∑ c ∈ S.erase (i₀, j₀), cnt ι J c.1 c.2 := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun c hc ↦ h2 c (mem_of_mem_erase hc)
    have hcard := card_erase_add_one hc₀
    omega
  have hsum : ∑ c ∈ S, cnt ι J c.1 c.2 ≤ k := by
    calc ∑ c ∈ S, cnt ι J c.1 c.2 ≤ ∑ c : Fin N × Fin K, cnt ι J c.1 c.2 :=
          sum_le_sum_of_subset (subset_univ _)
      _ = k := by rw [Fintype.sum_prod_type]; exact sum_cnt ι J
  have himg : univ.image J ⊆ S.image Prod.snd := by
    intro j hj
    obtain ⟨l, -, rfl⟩ := mem_image.mp hj
    refine mem_image.mpr ⟨(ι l, J l), mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    unfold cnt
    exact (card_pos.mpr ⟨l, mem_filter.mpr ⟨mem_univ _, rfl, rfl⟩⟩).ne'
  have := (card_le_card himg).trans card_image_le
  omega

/-- Maps taking at most `r` values: at most `r^k K^r` of them. -/
theorem card_filter_image_le (hK : 1 ≤ K) (r : ℕ) :
    (univ.filter fun J : Fin k → Fin K ↦ (univ.image J).card ≤ r).card ≤ r ^ k * K ^ r := by
  classical
  set Φ : (Fin k → Fin r) × (Fin r → Fin K) → (Fin k → Fin K) := fun p ↦ p.2 ∘ p.1
  have hsub : (univ.filter fun J : Fin k → Fin K ↦ (univ.image J).card ≤ r) ⊆ univ.image Φ := by
    intro J hJ
    have hT := (mem_filter.mp hJ).2
    set T := univ.image J
    let e := T.equivFin
    have hmem : ∀ l, J l ∈ T := fun l ↦ mem_image_of_mem J (mem_univ l)
    let g : Fin k → Fin r := fun l ↦ Fin.castLE hT (e ⟨J l, hmem l⟩)
    let h : Fin r → Fin K := fun t ↦
      if ht : t.val < T.card then (e.symm ⟨t.val, ht⟩).val else ⟨0, hK⟩
    refine mem_image.mpr ⟨(g, h), mem_univ _, funext fun l ↦ ?_⟩
    simp only [Φ, Function.comp_apply, g, h, Fin.val_castLE, Fin.is_lt, dite_true]
    rw [show (⟨(e ⟨J l, hmem l⟩).val, (e ⟨J l, hmem l⟩).is_lt⟩ : Fin T.card) = e ⟨J l, hmem l⟩
      from Fin.ext rfl, Equiv.symm_apply_apply]
  calc (univ.filter fun J : Fin k → Fin K ↦ (univ.image J).card ≤ r).card
      ≤ (univ.image Φ).card := card_le_card hsub
    _ ≤ (univ : Finset ((Fin k → Fin r) × (Fin r → Fin K))).card := card_image_le
    _ = r ^ k * K ^ r := by simp [Fintype.card_prod]

/-- **The cube moments are close to the Gaussian moments.** -/
theorem abs_cubeMoment_sub_le (hK : 1 ≤ K) (ι : Fin k → Fin N) :
    |cubeMoment N K k ι - ∫ y, ∏ l, y (ι l) ∂(gN N)| ≤ (gBound k ^ k + 1) * (k : ℝ) ^ k / K := by
  classical
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  rw [cubeMoment_eq, integral_prod_eq hK, ← mul_sub, ← sum_sub_distrib]
  set c : ℝ := (Real.sqrt K)⁻¹ ^ k with hc
  have hc0 : 0 ≤ c := by positivity
  set D : (Fin k → Fin K) → ℝ := fun J ↦
    ∏ i, ∏ j, rMom (cnt ι J i j) - ∏ i, ∏ j, gMom (cnt ι J i j) with hD
  have hDle : ∀ J, |D J| ≤ if IsBad ι J then gBound k ^ k + 1 else 0 := by
    intro J
    split_ifs with hb
    · exact (abs_sub _ _).trans (add_comm (gBound k ^ k) 1 ▸
        add_le_add (abs_prod_rMom_le ι J) (abs_prod_gMom_le ι J))
    · have := prod_rMom_eq_of_not_bad ι J hb
      simp only [hD, this, sub_self, abs_zero, le_refl]
  have hsum : |∑ J, D J| ≤
      (gBound k ^ k + 1) * (univ.filter fun J : Fin k → Fin K ↦ IsBad ι J).card := by
    calc |∑ J, D J| ≤ ∑ J, |D J| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ J, (if IsBad ι J then gBound k ^ k + 1 else 0) := sum_le_sum fun J _ ↦ hDle J
      _ = (gBound k ^ k + 1) * (univ.filter fun J : Fin k → Fin K ↦ IsBad ι J).card := by
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have hB0 : 0 ≤ gBound k ^ k + 1 := by have := one_le_gBound k; positivity
  rw [abs_mul, abs_of_nonneg hc0]
  -- the number of bad maps times `c` is at most `k^k / K`
  have hbad : c * (univ.filter fun J : Fin k → Fin K ↦ IsBad ι J).card ≤ (k : ℝ) ^ k / K := by
    by_cases hne : (univ.filter fun J : Fin k → Fin K ↦ IsBad ι J).Nonempty
    · obtain ⟨J₀, hJ₀⟩ := hne
      have h₀ := card_image_of_bad (mem_filter.mp hJ₀).2
      obtain ⟨r, hr⟩ : ∃ r, k = 2 * r + 2 := by
        obtain ⟨heven, -⟩ := (mem_filter.mp hJ₀).2
        have hk := sum_cnt ι J₀
        have hev : Even k := by
          rw [← hk]
          exact Finset.even_sum _ fun i _ ↦ Finset.even_sum _ fun j _ ↦ heven i j
        obtain ⟨t, ht⟩ := hev
        exact ⟨t - 1, by omega⟩
      have hsub : (univ.filter fun J : Fin k → Fin K ↦ IsBad ι J) ⊆
          univ.filter fun J : Fin k → Fin K ↦ (univ.image J).card ≤ r := by
        intro J hJ
        have := card_image_of_bad (mem_filter.mp hJ).2
        exact mem_filter.mpr ⟨mem_univ _, by omega⟩
      have hcnt : ((univ.filter fun J : Fin k → Fin K ↦ IsBad ι J).card : ℝ) ≤
          (r : ℝ) ^ k * (K : ℝ) ^ r := by
        exact_mod_cast (card_le_card hsub).trans (card_filter_image_le hK r)
      have hcK : c * (K : ℝ) ^ r = (K : ℝ)⁻¹ := by
        rw [hc, hr, inv_pow, pow_add, pow_mul, Real.sq_sqrt hK0.le]
        field_simp
      have hrk : (r : ℝ) ^ k ≤ (k : ℝ) ^ k := by
        gcongr
        exact_mod_cast (show r ≤ k by omega)
      calc c * ((univ.filter fun J : Fin k → Fin K ↦ IsBad ι J).card : ℝ)
          ≤ c * ((r : ℝ) ^ k * (K : ℝ) ^ r) := mul_le_mul_of_nonneg_left hcnt hc0
        _ = (r : ℝ) ^ k * (c * (K : ℝ) ^ r) := by ring
        _ = (r : ℝ) ^ k / K := by rw [hcK, div_eq_mul_inv]
        _ ≤ (k : ℝ) ^ k / K := by gcongr
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero, mul_zero]
      positivity
  calc c * |∑ J, D J|
        ≤ c * ((gBound k ^ k + 1) * (univ.filter fun J : Fin k → Fin K ↦ IsBad ι J).card) :=
        mul_le_mul_of_nonneg_left hsum hc0
    _ = (gBound k ^ k + 1) * (c * (univ.filter fun J : Fin k → Fin K ↦ IsBad ι J).card) := by ring
    _ ≤ (gBound k ^ k + 1) * ((k : ℝ) ^ k / K) := mul_le_mul_of_nonneg_left hbad hB0
    _ = (gBound k ^ k + 1) * (k : ℝ) ^ k / K := by ring

/-- **The cube moments converge to the Gaussian moments.** -/
theorem tendsto_cubeMoment (ι : Fin k → Fin N) :
    Tendsto (fun K ↦ cubeMoment N K k ι) atTop (𝓝 (∫ y, ∏ l, y (ι l) ∂(gN N))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun K ↦ norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat ((gBound k ^ k + 1) * (k : ℝ) ^ k))
  filter_upwards [eventually_ge_atTop 1] with K hK
  rw [Real.norm_eq_abs]
  exact abs_cubeMoment_sub_le hK ι

end WaveTurbulence.Hyper
