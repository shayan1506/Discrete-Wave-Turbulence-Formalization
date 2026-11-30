/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.ResonantSplit
public import WaveTurbulence.FlowerConj

/-!
# The reflection identities of the resonant coefficients (eq. (5.8))

Proof of `resonant_signed_covariance_symmetries`: the identities eq. (5.8) and the realness of
`ρ_{L,n}^{(η,η),+}` (Section 5.2), with the two involutions on couples used in their derivation:

* `Couple.reflect` (`𝖱C`): all vertex signs reversed (`LabelledTree.mulSign (-1)` on both trees),
  same coupling map. Decorations correspond by `κ'(σ(𝔩)) = κ(𝔩)` (all momenta reflected), and
  `J_{𝖱C}(t, k) = \overline{J_C(t, -k)}` (`coupleTerm_reflect`), using
  `Q_{-ι}(-p) = \overline{Q_ι(p)}` and the lattice Hermitian property of `M`.
* `Couple.swap` (`𝖲C`, from `ResonantSplit`): the two trees exchanged, same pairing;
  `J_{𝖲C}(t, k) = J_C(t, -k)` (`coupleTerm_swap`).
* Both preserve full resonance and map `Res_n` to `Res_n` (`mem_resonantFinset_reflect`,
  `mem_resonantFinset_swap_of`), and are involutions (`reflect_reflect`, `Couple.swap_swap`).

The sums `ρ = ∑_{C ∈ Res_n} J_C` range over `resonantFinset`, i.e. over couples of signed trees
`C ∈ 𝒞_{n₁,n-n₁}^{η,η',ι,-ι}`; the only hypothesis on `M` is the lattice Hermitian property
`M^{η',η}(k) = \overline{M^{η,η'}(k)}` on `ℤ_L^d`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Finset

set_option autoImplicit false

namespace WaveTurbulence

open LabelledTree Torus

namespace Couple

/-- A coupling map from involutivity and sign reversal. -/
theorem isCouplingMap_of {T T' : LabelledTree} {σ : CoupleLeaf T T' → CoupleLeaf T T'}
    (h1 : Function.Involutive σ) (h2 : ∀ l, coupleLeafSign (σ l) = -coupleLeafSign l) :
    IsCouplingMap σ := by
  refine ⟨h1, ?_⟩
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [h2, hx]
  · intro hy
    refine ⟨σ y, ?_, h1 y⟩
    rw [h2, hy, neg_neg]

/-! ## The sign reversal `𝖱` -/

section Reflect

variable (C : Couple)

/-- The leaves of the reflected trees are those of `C` (before `𝖱C` is formed). -/
def reflLeafEquiv₀ :
    CoupleLeaf (C.T.mulSign (-1)) (C.T'.mulSign (-1)) ≃ CoupleLeaf C.T C.T' :=
  Equiv.sumCongr (conjAux_leafEquiv C.T) (conjAux_leafEquiv C.T')

theorem coupleLeafSign_reflLeafEquiv₀ (x : CoupleLeaf (C.T.mulSign (-1)) (C.T'.mulSign (-1))) :
    coupleLeafSign (C.reflLeafEquiv₀ x) = -coupleLeafSign x := by
  rcases x with l | l <;>
    simp [reflLeafEquiv₀, coupleLeafSign, conjAux_signAt_mulSign]

theorem coupleLeafSign_reflLeafEquiv₀_symm (x : CoupleLeaf C.T C.T') :
    coupleLeafSign (C.reflLeafEquiv₀.symm x) = -coupleLeafSign x := by
  rw [← neg_neg (coupleLeafSign (C.reflLeafEquiv₀.symm x)), ← coupleLeafSign_reflLeafEquiv₀,
    Equiv.apply_symm_apply]

/-- **`𝖱C`**: every vertex sign reversed, colours, shapes and the pairing unchanged. -/
def reflect : Couple where
  T := C.T.mulSign (-1)
  T' := C.T'.mulSign (-1)
  σ x := C.reflLeafEquiv₀.symm (C.σ (C.reflLeafEquiv₀ x))
  isCouplingMap := isCouplingMap_of
    (fun x ↦ by simp only [Equiv.apply_symm_apply, C.σ_involutive _, Equiv.symm_apply_apply])
    fun x ↦ by
      rw [coupleLeafSign_reflLeafEquiv₀_symm, C.sign_σ, coupleLeafSign_reflLeafEquiv₀, neg_neg]

/-- The leaves of `𝖱C` are those of `C`. -/
def reflLeafEquiv : CoupleLeaf C.reflect.T C.reflect.T' ≃ CoupleLeaf C.T C.T' :=
  C.reflLeafEquiv₀

theorem coupleLeafSign_reflLeafEquiv (x : CoupleLeaf C.reflect.T C.reflect.T') :
    coupleLeafSign (C.reflLeafEquiv x) = -coupleLeafSign x :=
  C.coupleLeafSign_reflLeafEquiv₀ x

theorem coupleLeafSign_reflLeafEquiv_symm (x : CoupleLeaf C.T C.T') :
    coupleLeafSign (C.reflLeafEquiv.symm x) = -coupleLeafSign x :=
  C.coupleLeafSign_reflLeafEquiv₀_symm x

theorem reflect_σ (x : CoupleLeaf C.reflect.T C.reflect.T') :
    C.reflect.σ x = C.reflLeafEquiv.symm (C.σ (C.reflLeafEquiv x)) := rfl

/-- The positive leaves of `C` and of `𝖱C` correspond by `𝔩 ↦ σ(𝔩)`. -/
def reflPosEquiv : C.PosLeaf ≃ C.reflect.PosLeaf where
  toFun m := ⟨C.reflLeafEquiv.symm (C.σ m.1), by
    rw [coupleLeafSign_reflLeafEquiv_symm, C.sign_σ, m.2, neg_neg]⟩
  invFun l := ⟨C.σ (C.reflLeafEquiv l.1), by
    rw [C.sign_σ, coupleLeafSign_reflLeafEquiv]
    have : coupleLeafSign l.1 = 1 := l.2
    rw [this, neg_neg]⟩
  left_inv m := by
    apply Subtype.ext
    simp only [Equiv.apply_symm_apply, C.σ_involutive _]
  right_inv l := by
    apply Subtype.ext
    simp only [C.σ_involutive _, Equiv.symm_apply_apply]

theorem reflPosEquiv_symm_val (l : C.reflect.PosLeaf) :
    (C.reflPosEquiv.symm l).1 = C.σ (C.reflLeafEquiv l.1) := rfl

/-- The decoration of `C` attached to a decoration of `𝖱C`. -/
def reflDeco {d : ℕ} (κ' : C.reflect.Decoration d) : C.Decoration d :=
  fun m ↦ κ' (C.reflPosEquiv m)

theorem leafWave_reflect {d : ℕ} (κ' : C.reflect.Decoration d)
    (x : CoupleLeaf C.reflect.T C.reflect.T') :
    C.reflect.leafWave κ' x = -C.leafWave (C.reflDeco κ') (C.reflLeafEquiv x) := by
  unfold leafWave
  by_cases h : coupleLeafSign x = 1
  · have h' : ¬coupleLeafSign (C.reflLeafEquiv x) = 1 := by
      rw [coupleLeafSign_reflLeafEquiv, h]; decide
    simp only [h, h', ↓reduceDIte, neg_neg]
    simp only [reflDeco]
    congr 1
    apply Subtype.ext
    simp only [reflPosEquiv, Equiv.coe_fn_mk, C.σ_involutive _, Equiv.symm_apply_apply]
  · have h' : coupleLeafSign (C.reflLeafEquiv x) = 1 := by
      rw [coupleLeafSign_reflLeafEquiv]
      rcases C.reflect.sign_eq_one_or_neg_one x with h1 | h1
      · exact absurd h1 h
      · change coupleLeafSign x = -1 at h1
        rw [h1, neg_neg]
    simp only [h, h', ↓reduceDIte]
    rfl

theorem nodeWaveLeft_reflect {d : ℕ} (κ' : C.reflect.Decoration d) (q : List (Fin 5)) :
    C.reflect.nodeWaveLeft κ' q = -C.nodeWaveLeft (C.reflDeco κ') q := by
  unfold nodeWaveLeft
  rw [sum_filter, sum_filter, ← sum_neg_distrib]
  refine Fintype.sum_equiv (conjAux_leafEquiv C.T) _ _ fun l ↦ ?_
  have : C.reflLeafEquiv (Sum.inl l) = Sum.inl (conjAux_leafEquiv C.T l) := rfl
  by_cases h : q <+: l.1
  · have h' : q <+: (conjAux_leafEquiv _ l).1 := by simpa using h
    simp only [h, h', ↓reduceIte, leafWave_reflect, this]
  · have h' : ¬q <+: (conjAux_leafEquiv _ l).1 := by simpa using h
    simp only [h, h', ↓reduceIte, neg_zero]

theorem nodeWaveRight_reflect {d : ℕ} (κ' : C.reflect.Decoration d) (q : List (Fin 5)) :
    C.reflect.nodeWaveRight κ' q = -C.nodeWaveRight (C.reflDeco κ') q := by
  unfold nodeWaveRight
  rw [sum_filter, sum_filter, ← sum_neg_distrib]
  refine Fintype.sum_equiv (conjAux_leafEquiv C.T') _ _ fun l ↦ ?_
  have : C.reflLeafEquiv (Sum.inr l) = Sum.inr (conjAux_leafEquiv C.T' l) := rfl
  by_cases h : q <+: l.1
  · have h' : q <+: (conjAux_leafEquiv _ l).1 := by simpa using h
    simp only [h, h', ↓reduceIte, leafWave_reflect, this]
  · have h' : ¬q <+: (conjAux_leafEquiv _ l).1 := by simpa using h
    simp only [h, h', ↓reduceIte, neg_zero]

/-- `𝒟_k(𝖱C) ≃ 𝒟_{-k}(C)`. -/
def reflDecoEquiv {d : ℕ} (k : Fin d → ℤ) : C.reflect.Decorations d k ≃ C.Decorations d (-k) where
  toFun κ' := ⟨C.reflDeco κ'.1, by
    have h := C.nodeWaveLeft_reflect κ'.1 []
    rw [κ'.2] at h
    exact neg_eq_iff_eq_neg.mp h.symm⟩
  invFun κ := ⟨fun l ↦ κ.1 (C.reflPosEquiv.symm l), by
    have e : C.reflDeco (fun l ↦ κ.1 (C.reflPosEquiv.symm l)) = κ.1 :=
      funext fun m ↦ by simp [reflDeco]
    rw [nodeWaveLeft_reflect, e, κ.2, neg_neg]⟩
  left_inv κ' := by
    apply Subtype.ext
    funext l
    simp [reflDeco]
  right_inv κ := by
    apply Subtype.ext
    funext m
    simp [reflDeco]

/-! ### Nodes, signs, colours, weights and phases of `𝖱C` -/

/-- The nodes of `𝖱C` are those of `C`. -/
def reflNodeEquiv : C.reflect.Node ≃ C.Node :=
  Equiv.sumCongr (conjAux_nodeEquiv C.T) (conjAux_nodeEquiv C.T')

theorem reflNodeEquiv_inl (v : ↥C.reflect.T.nodeSet) :
    C.reflNodeEquiv (Sum.inl v) = Sum.inl (conjAux_nodeEquiv C.T v) := rfl

theorem reflNodeEquiv_inr (v : ↥C.reflect.T'.nodeSet) :
    C.reflNodeEquiv (Sum.inr v) = Sum.inr (conjAux_nodeEquiv C.T' v) := rfl

theorem signAt_reflect_T (p : List (Fin 5)) : C.reflect.T.signAt p = -C.T.signAt p := by
  change (C.T.mulSign (-1)).signAt p = _
  rw [conjAux_signAt_mulSign, neg_one_mul]

theorem signAt_reflect_T' (p : List (Fin 5)) : C.reflect.T'.signAt p = -C.T'.signAt p := by
  change (C.T'.mulSign (-1)).signAt p = _
  rw [conjAux_signAt_mulSign, neg_one_mul]

theorem colourAt_reflect_T (p : List (Fin 5)) : C.reflect.T.colourAt p = C.T.colourAt p :=
  conjAux_colourAt_mulSign _ _ _

theorem colourAt_reflect_T' (p : List (Fin 5)) : C.reflect.T'.colourAt p = C.T'.colourAt p :=
  conjAux_colourAt_mulSign _ _ _

theorem nodeSign_reflect (v : C.reflect.Node) :
    C.reflect.nodeSign v = -C.nodeSign (C.reflNodeEquiv v) := by
  rcases v with v | v
  · exact C.signAt_reflect_T v.1
  · exact C.signAt_reflect_T' v.1

theorem leafColour_reflect (x : CoupleLeaf C.reflect.T C.reflect.T') :
    C.reflect.leafColour x = C.leafColour (C.reflLeafEquiv x) := by
  rcases x with l | l
  · exact C.colourAt_reflect_T l.1
  · exact C.colourAt_reflect_T' l.1

theorem nodeResonance_reflect {d : ℕ} (L : ℝ) (κ' : C.reflect.Decoration d)
    (v : C.reflect.Node) :
    C.reflect.nodeResonance L κ' v = C.nodeResonance L (C.reflDeco κ') (C.reflNodeEquiv v) := by
  rcases v with v | v
  · simp only [nodeResonance, Sum.elim_inl, nodeWaveLeft_reflect, freq_neg, sqNorm_neg,
      signAt_reflect_T, Units.val_neg, Int.cast_neg, neg_mul, sum_neg_distrib, mul_neg, neg_neg,
      reflNodeEquiv_inl]
    rfl
  · simp only [nodeResonance, Sum.elim_inr, nodeWaveRight_reflect, freq_neg, sqNorm_neg,
      signAt_reflect_T', Units.val_neg, Int.cast_neg, neg_mul, sum_neg_distrib, mul_neg, neg_neg,
      reflNodeEquiv_inr]
    rfl

theorem nodeWeight_reflect {d : ℕ} (L : ℝ) (Q : Fin 2 → Multiplier d)
    (κ' : C.reflect.Decoration d) (v : C.reflect.Node) :
    C.reflect.nodeWeight L Q κ' v =
      conj (C.nodeWeight L Q (C.reflDeco κ') (C.reflNodeEquiv v)) := by
  rcases v with v | v
  · simp only [nodeWeight, Sum.elim_inl, nodeWaveLeft_reflect, freq_neg, colourAt_reflect_T,
      signAt_reflect_T, reflNodeEquiv_inl]
    exact conjAux_signedMultiplier_neg _ _ _
  · simp only [nodeWeight, Sum.elim_inr, nodeWaveRight_reflect, freq_neg, colourAt_reflect_T',
      signAt_reflect_T', reflNodeEquiv_inr]
    exact conjAux_signedMultiplier_neg _ _ _

end Reflect

/-! ### Time integrals depend only on the node positions -/

theorem _root_.WaveTurbulence.LabelledTree.setIntegral_timeDomain_mulSign (T : LabelledTree)
    (t : ℝ) (g : List (Fin 5) → ℝ → ℂ) :
    ∫ τ in (T.mulSign (-1)).timeDomain t, ∏ v : ↥(T.mulSign (-1)).nodeSet, g v.1 (τ v) =
      ∫ τ in T.timeDomain t, ∏ v : ↥T.nodeSet, g v.1 (τ v) := by
  have key : ∀ S₁ S₂ : Finset (List (Fin 5)), S₁ = S₂ →
      (∫ τ in {τ : ↥S₁ → ℝ | (∀ v, τ v ∈ Set.Icc 0 t) ∧ ∀ v w : ↥S₁, w.1 <+: v.1 → τ v ≤ τ w},
        ∏ v : ↥S₁, g v.1 (τ v)) =
      ∫ τ in {τ : ↥S₂ → ℝ | (∀ v, τ v ∈ Set.Icc 0 t) ∧ ∀ v w : ↥S₂, w.1 <+: v.1 → τ v ≤ τ w},
        ∏ v : ↥S₂, g v.1 (τ v) := by
    rintro _ _ rfl
    rfl
  exact key _ _ (conjAux_nodeSet_mulSign (-1) T)

/-- The couple time integral of `𝖱C` with position-determined conjugated phases. -/
theorem setIntegral_timeDomain_reflect (C : Couple) (t : ℝ) (g : C.reflect.Node → ℝ → ℂ)
    (g₀ : C.Node → ℝ → ℂ) (gl gr : List (Fin 5) → ℝ → ℂ)
    (hL : ∀ v s, g (Sum.inl v) s = conj (gl v.1 s)) (hR : ∀ v s, g (Sum.inr v) s = conj (gr v.1 s))
    (hL₀ : ∀ v s, g₀ (Sum.inl v) s = gl v.1 s) (hR₀ : ∀ v s, g₀ (Sum.inr v) s = gr v.1 s) :
    ∫ τ in C.reflect.timeDomain t, ∏ v, g v (τ v) =
      conj (∫ τ in C.timeDomain t, ∏ v, g₀ v (τ v)) := by
  rw [setIntegral_timeDomain_prod, setIntegral_timeDomain_prod, map_mul]
  simp only [hL, hR, hL₀, hR₀]
  congr 1
  · refine (LabelledTree.setIntegral_timeDomain_mulSign C.T t fun p s ↦ conj (gl p s)).trans ?_
    rw [← integral_conj]
    simp only [map_prod]
  · refine (LabelledTree.setIntegral_timeDomain_mulSign C.T' t fun p s ↦ conj (gr p s)).trans ?_
    rw [← integral_conj]
    simp only [map_prod]

theorem exp_neg_phase (a : ℤˣ) (x y : ℂ) (s : ℝ) (hx : conj x = x) (hy : conj y = y) :
    Complex.exp (Complex.I * (((-a : ℤˣ) : ℤ) : ℂ) * x * y * s) =
      conj (Complex.exp (Complex.I * ((a : ℤ) : ℂ) * x * y * s)) := by
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, hx, hy, Complex.conj_ofReal, map_intCast, Units.val_neg,
    Int.cast_neg]
  ring

/-- **`J_{𝖱C}(t, k) = \overline{J_C(t, -k)}`** (the reversal of all vertex signs in the derivation
of eq. (5.8)). -/
theorem coupleTerm_reflect (C : Couple) {d : ℕ} {L : ℝ} (ε : ℝ) (Q : Fin 2 → Multiplier d)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ)
    (hMherm : ∀ (η η' : Fin 2) (k : Fin d → ℤ), M η' η (freq L k) = conj (M η η' (freq L k)))
    (t : ℝ) (k : Fin d → ℤ) :
    C.reflect.coupleTerm ε L Q M t k = conj (C.coupleTerm ε L Q M t (-k)) := by
  unfold coupleTerm
  have hcard : Fintype.card C.reflect.Node = Fintype.card C.Node :=
    Fintype.card_congr C.reflNodeEquiv
  have hsign : ∏ v : C.reflect.Node, ((C.reflect.nodeSign v : ℤ) : ℂ) =
      (-1) ^ Fintype.card C.Node * ∏ v : C.Node, ((C.nodeSign v : ℤ) : ℂ) := by
    rw [Fintype.prod_equiv C.reflNodeEquiv _ (fun v ↦ -((C.nodeSign v : ℤ) : ℂ)) fun v ↦ by
      rw [nodeSign_reflect, Units.val_neg, Int.cast_neg], conjAux_prod_neg, card_univ]
  have hpre : (-Complex.I / (L : ℂ) ^ (2 * d)) ^ Fintype.card C.reflect.Node *
        ∏ v : C.reflect.Node, ((C.reflect.nodeSign v : ℤ) : ℂ) =
      conj ((-Complex.I / (L : ℂ) ^ (2 * d)) ^ Fintype.card C.Node *
        ∏ v : C.Node, ((C.nodeSign v : ℤ) : ℂ)) := by
    rw [hcard, hsign, map_mul, map_pow, map_prod]
    simp only [map_intCast, map_div₀, map_neg, Complex.conj_I, map_pow, Complex.conj_ofReal]
    rw [← mul_assoc, ← mul_pow]
    congr 2
    ring
  rw [map_mul, ← hpre, Complex.conj_tsum, ← (C.reflDecoEquiv k).tsum_eq]
  congr 1
  refine tsum_congr fun κ' ↦ ?_
  have hw : ∏ v : C.reflect.Node, C.reflect.nodeWeight L Q κ'.1 v =
      conj (∏ v : C.Node, C.nodeWeight L Q (C.reflDeco κ'.1) v) := by
    rw [map_prod]
    exact Fintype.prod_equiv C.reflNodeEquiv _ _ fun v ↦ C.nodeWeight_reflect L Q κ'.1 v
  have hi : ∫ τ in C.reflect.timeDomain t, ∏ v : C.reflect.Node,
        Complex.exp (Complex.I * ((C.reflect.nodeSign v : ℤ) : ℂ) * (ε⁻¹ : ℂ) *
          (C.reflect.nodeResonance L κ'.1 v : ℂ) * τ v) =
      conj (∫ τ in C.timeDomain t, ∏ v : C.Node,
        Complex.exp (Complex.I * ((C.nodeSign v : ℤ) : ℂ) * (ε⁻¹ : ℂ) *
          (C.nodeResonance L (C.reflDeco κ'.1) v : ℂ) * τ v)) := by
    refine C.setIntegral_timeDomain_reflect t
      (fun v s ↦ Complex.exp (Complex.I * ((C.reflect.nodeSign v : ℤ) : ℂ) * (ε⁻¹ : ℂ) *
        (C.reflect.nodeResonance L κ'.1 v : ℂ) * s))
      (fun v s ↦ Complex.exp (Complex.I * ((C.nodeSign v : ℤ) : ℂ) * (ε⁻¹ : ℂ) *
        (C.nodeResonance L (C.reflDeco κ'.1) v : ℂ) * s))
      (fun p s ↦ Complex.exp (Complex.I * ((C.T.signAt p : ℤ) : ℂ) * (ε⁻¹ : ℂ) *
        ((sqNorm (freq L (C.nodeWaveLeft (C.reflDeco κ'.1) p)) - ((C.T.signAt p : ℤ) : ℝ) *
          ∑ i : Fin 5, ((C.T.signAt (p ++ [i]) : ℤ) : ℝ) *
            sqNorm (freq L (C.nodeWaveLeft (C.reflDeco κ'.1) (p ++ [i])))) : ℝ) * s))
      (fun p s ↦ Complex.exp (Complex.I * ((C.T'.signAt p : ℤ) : ℂ) * (ε⁻¹ : ℂ) *
        ((sqNorm (freq L (C.nodeWaveRight (C.reflDeco κ'.1) p)) - ((C.T'.signAt p : ℤ) : ℝ) *
          ∑ i : Fin 5, ((C.T'.signAt (p ++ [i]) : ℤ) : ℝ) *
            sqNorm (freq L (C.nodeWaveRight (C.reflDeco κ'.1) (p ++ [i])))) : ℝ) * s))
      (fun v s ↦ ?_) (fun v s ↦ ?_) (fun v s ↦ ?_) (fun v s ↦ ?_)
    · rw [nodeSign_reflect, nodeResonance_reflect, exp_neg_phase]
      · rfl
      · simp
      · simp
    · rw [nodeSign_reflect, nodeResonance_reflect, exp_neg_phase]
      · rfl
      · simp
      · simp
    · rfl
    · rfl
  have hm : ∏ l : C.reflect.PosLeaf, M (C.reflect.leafColour l.1)
        (C.reflect.leafColour (C.reflect.σ l.1)) (freq L (κ'.1 l)) =
      conj (∏ l : C.PosLeaf, M (C.leafColour l.1) (C.leafColour (C.σ l.1))
        (freq L (C.reflDeco κ'.1 l))) := by
    rw [map_prod]
    refine Fintype.prod_equiv C.reflPosEquiv.symm _ _ fun l ↦ ?_
    rw [← hMherm]
    simp only [leafColour_reflect, reflect_σ, Equiv.apply_symm_apply, reflDeco,
      reflPosEquiv_symm_val, C.σ_involutive _]
  rw [map_mul, map_mul]
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) hw hi) hm

/-! ## The exchange of the two trees `𝖲` -/

section Swap

variable (C : Couple)

/-! `𝖲C` is `Couple.swap` (`ResonantSplit`): the two trees exchanged, with their signs, colours
and the same pairing. -/

theorem swap_σ_apply (x : CoupleLeaf C.swap.T C.swap.T') :
    C.swap.σ x = Sum.swap (C.σ (Sum.swap x)) := rfl

/-- The positive leaves of `C` and of `𝖲C`. -/
def swapPosEquiv : C.PosLeaf ≃ C.swap.PosLeaf where
  toFun m := ⟨m.1.swap, (coupleLeafSign_swap m.1).trans m.2⟩
  invFun l := ⟨l.1.swap, (coupleLeafSign_swap l.1).trans l.2⟩
  left_inv _ := Subtype.ext (Sum.swap_swap _)
  right_inv _ := Subtype.ext (Sum.swap_swap _)

theorem swapPosEquiv_symm_val (l : C.swap.PosLeaf) : (C.swapPosEquiv.symm l).1 = l.1.swap := rfl

/-- The decoration of `C` attached to a decoration of `𝖲C`. -/
def swapDeco {d : ℕ} (κ : C.swap.Decoration d) : C.Decoration d :=
  fun m ↦ κ (C.swapPosEquiv m)

theorem leafWave_swap {d : ℕ} (κ : C.swap.Decoration d) (x : CoupleLeaf C.swap.T C.swap.T') :
    C.swap.leafWave κ x = C.leafWave (C.swapDeco κ) x.swap := by
  unfold leafWave
  split_ifs with h1 h2 h2
  · refine congrArg κ (Subtype.ext ?_)
    exact (Sum.swap_swap x).symm
  · exact absurd ((coupleLeafSign_swap x).trans h1) h2
  · exact absurd ((coupleLeafSign_swap x).symm.trans h2) h1
  · rfl

theorem nodeWaveLeft_swap {d : ℕ} (κ : C.swap.Decoration d) (q : List (Fin 5)) :
    C.swap.nodeWaveLeft κ q = C.nodeWaveRight (C.swapDeco κ) q :=
  sum_congr rfl fun l _ ↦ C.leafWave_swap κ (Sum.inl l)

theorem nodeWaveRight_swap {d : ℕ} (κ : C.swap.Decoration d) (q : List (Fin 5)) :
    C.swap.nodeWaveRight κ q = C.nodeWaveLeft (C.swapDeco κ) q :=
  sum_congr rfl fun l _ ↦ C.leafWave_swap κ (Sum.inr l)

/-- `𝒟_k(𝖲C) ≃ 𝒟_{-k}(C)`: the left root of `𝖲C` is the right root of `C`. -/
def swapDecoEquiv {d : ℕ} (k : Fin d → ℤ) : C.swap.Decorations d k ≃ C.Decorations d (-k) where
  toFun κ := ⟨C.swapDeco κ.1, by
    rw [eq_neg_of_add_eq_zero_left (C.nodeWaveLeft_add_nodeWaveRight_root _),
      ← nodeWaveLeft_swap, κ.2]⟩
  invFun κ := ⟨fun l ↦ κ.1 (C.swapPosEquiv.symm l), by
    have e : C.swapDeco (fun l ↦ κ.1 (C.swapPosEquiv.symm l)) = κ.1 :=
      funext fun m ↦ by simp [swapDeco]
    rw [nodeWaveLeft_swap, e, eq_neg_of_add_eq_zero_right (C.nodeWaveLeft_add_nodeWaveRight_root _),
      κ.2, neg_neg]⟩
  left_inv κ := by
    apply Subtype.ext
    funext l
    simp [swapDeco]
  right_inv κ := by
    apply Subtype.ext
    funext m
    simp [swapDeco]

/-- The nodes of `𝖲C`. -/
def swapNodeEquiv : C.swap.Node ≃ C.Node := Equiv.sumComm _ _

theorem nodeSign_swap (v : C.swap.Node) : C.swap.nodeSign v = C.nodeSign (C.swapNodeEquiv v) := by
  rcases v with v | v <;> rfl

theorem leafColour_swap (x : CoupleLeaf C.swap.T C.swap.T') :
    C.swap.leafColour x = C.leafColour x.swap := by
  rcases x with l | l <;> rfl

theorem leafColour_swap_swap (z : CoupleLeaf C.T C.T') :
    C.swap.leafColour (Sum.swap z) = C.leafColour z := by
  rcases z with l | l <;> rfl

theorem nodeWeight_swap {d : ℕ} (L : ℝ) (Q : Fin 2 → Multiplier d) (κ : C.swap.Decoration d)
    (v : C.swap.Node) :
    C.swap.nodeWeight L Q κ v = C.nodeWeight L Q (C.swapDeco κ) (C.swapNodeEquiv v) := by
  rcases v with v | v
  · simp only [nodeWeight, Sum.elim_inl, nodeWaveLeft_swap]
    rfl
  · simp only [nodeWeight, Sum.elim_inr, nodeWaveRight_swap]
    rfl

theorem nodeResonance_swap {d : ℕ} (L : ℝ) (κ : C.swap.Decoration d) (v : C.swap.Node) :
    C.swap.nodeResonance L κ v = C.nodeResonance L (C.swapDeco κ) (C.swapNodeEquiv v) := by
  rcases v with v | v
  · simp only [nodeResonance, Sum.elim_inl, nodeWaveLeft_swap]
    rfl
  · simp only [nodeResonance, Sum.elim_inr, nodeWaveRight_swap]
    rfl

theorem setIntegral_timeDomain_swap (t : ℝ) (g : C.swap.Node → ℝ → ℂ) (g₀ : C.Node → ℝ → ℂ)
    (h : ∀ v s, g v s = g₀ (C.swapNodeEquiv v) s) :
    ∫ τ in C.swap.timeDomain t, ∏ v, g v (τ v) = ∫ τ in C.timeDomain t, ∏ v, g₀ v (τ v) := by
  rw [setIntegral_timeDomain_prod, setIntegral_timeDomain_prod]
  simp only [h]
  exact mul_comm _ _

/-- **`J_{𝖲C}(t, k) = J_C(t, -k)`** (the exchange of the two trees in the derivation of
eq. (5.8)). -/
theorem coupleTerm_swap {d : ℕ} {L : ℝ} (ε : ℝ) (Q : Fin 2 → Multiplier d)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) (t : ℝ) (k : Fin d → ℤ) :
    C.swap.coupleTerm ε L Q M t k = C.coupleTerm ε L Q M t (-k) := by
  unfold coupleTerm
  have hcard : Fintype.card C.swap.Node = Fintype.card C.Node :=
    Fintype.card_congr C.swapNodeEquiv
  have hsign : ∏ v : C.swap.Node, ((C.swap.nodeSign v : ℤ) : ℂ) =
      ∏ v : C.Node, ((C.nodeSign v : ℤ) : ℂ) :=
    Fintype.prod_equiv C.swapNodeEquiv _ _ fun v ↦ by rw [nodeSign_swap]
  rw [hcard, hsign, ← (C.swapDecoEquiv k).tsum_eq]
  congr 1
  refine tsum_congr fun κ ↦ ?_
  have hw : ∏ v : C.swap.Node, C.swap.nodeWeight L Q κ.1 v =
      ∏ v : C.Node, C.nodeWeight L Q (C.swapDeco κ.1) v :=
    Fintype.prod_equiv C.swapNodeEquiv _ _ fun v ↦ C.nodeWeight_swap L Q κ.1 v
  have hi : ∫ τ in C.swap.timeDomain t, ∏ v : C.swap.Node,
        Complex.exp (Complex.I * ((C.swap.nodeSign v : ℤ) : ℂ) * (ε⁻¹ : ℂ) *
          (C.swap.nodeResonance L κ.1 v : ℂ) * τ v) =
      ∫ τ in C.timeDomain t, ∏ v : C.Node,
        Complex.exp (Complex.I * ((C.nodeSign v : ℤ) : ℂ) * (ε⁻¹ : ℂ) *
          (C.nodeResonance L (C.swapDeco κ.1) v : ℂ) * τ v) :=
    C.setIntegral_timeDomain_swap t
      (fun v s ↦ Complex.exp (Complex.I * ((C.swap.nodeSign v : ℤ) : ℂ) * (ε⁻¹ : ℂ) *
        (C.swap.nodeResonance L κ.1 v : ℂ) * s))
      (fun v s ↦ Complex.exp (Complex.I * ((C.nodeSign v : ℤ) : ℂ) * (ε⁻¹ : ℂ) *
        (C.nodeResonance L (C.swapDeco κ.1) v : ℂ) * s))
      fun v s ↦ by rw [nodeSign_swap, nodeResonance_swap]
  have hm : ∏ l : C.swap.PosLeaf, M (C.swap.leafColour l.1)
        (C.swap.leafColour (C.swap.σ l.1)) (freq L (κ.1 l)) =
      ∏ l : C.PosLeaf, M (C.leafColour l.1) (C.leafColour (C.σ l.1))
        (freq L (C.swapDeco κ.1 l)) := by
    refine Fintype.prod_equiv C.swapPosEquiv.symm _ _ fun l ↦ ?_
    simp only [leafColour_swap, swap_σ_apply, swapDeco, Equiv.apply_symm_apply,
      swapPosEquiv_symm_val]
    congr 1
    exact C.leafColour_swap_swap _
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) hw hi) hm

end Swap

/-! ## Full resonance, `Res_n` and the involutions -/

section Res

variable (C : Couple)

/-- Resonance of a node transported along a linear map, with sign pairs transported. -/
theorem isResonant_of_transport' {d : ℕ} {G C' : Couple}
    (r : (G.PosLeaf → Fin d → ℝ) →ₗ[ℝ] (C'.PosLeaf → Fin d → ℝ)) {v : G.Node} {w : C'.Node}
    (hs : ∀ a b, ((C'.vtxSign (C'.child w a) : ℤ) + C'.vtxSign (C'.child w b) = 0) →
      ((G.vtxSign (G.child v a) : ℤ) + G.vtxSign (G.child v b) = 0))
    (hm : ∀ a, G.momentum d (G.child v a) = (C'.momentum d (C'.child w a)).comp r)
    (hw : C'.IsResonant d w) : G.IsResonant d v := by
  obtain ⟨π, ⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hw
  refine ⟨π, ⟨hs _ _ h1, ?_⟩, ⟨hs _ _ h3, ?_⟩⟩
  · rw [hm, hm, ← LinearMap.add_comp, h2, LinearMap.zero_comp]
  · rw [hm, hm, ← LinearMap.add_comp, h4, LinearMap.zero_comp]

/-- The real decorations of `𝖱C` mapped to those of `C`: `κ' ↦ -κ' ∘ (𝔩 ↦ σ(𝔩))`. -/
def reflLin (d : ℕ) : (C.reflect.PosLeaf → Fin d → ℝ) →ₗ[ℝ] (C.PosLeaf → Fin d → ℝ) :=
  -LinearMap.funLeft ℝ (Fin d → ℝ) C.reflPosEquiv

theorem leafMomentum_reflect (d : ℕ) (x : CoupleLeaf C.reflect.T C.reflect.T') :
    C.reflect.leafMomentum d x = (C.leafMomentum d (C.reflLeafEquiv x)).comp (C.reflLin d) := by
  refine LinearMap.ext fun κ' ↦ ?_
  unfold leafMomentum
  by_cases h : coupleLeafSign x = 1
  · have h' : ¬coupleLeafSign (C.reflLeafEquiv x) = 1 := by
      rw [coupleLeafSign_reflLeafEquiv, h]; decide
    simp only [h, h', ↓reduceDIte, LinearMap.comp_apply, LinearMap.neg_apply,
      LinearMap.proj_apply, reflLin, LinearMap.funLeft_apply, Pi.neg_apply, neg_neg]
    congr 1
    apply Subtype.ext
    simp only [reflPosEquiv, Equiv.coe_fn_mk, C.σ_involutive _, Equiv.symm_apply_apply]
  · have h' : coupleLeafSign (C.reflLeafEquiv x) = 1 := by
      rw [coupleLeafSign_reflLeafEquiv]
      rcases C.reflect.sign_eq_one_or_neg_one x with h1 | h1
      · exact absurd h1 h
      · change coupleLeafSign x = -1 at h1
        rw [h1, neg_neg]
    simp only [h, h', ↓reduceDIte, LinearMap.comp_apply, LinearMap.neg_apply,
      LinearMap.proj_apply, reflLin, LinearMap.funLeft_apply, Pi.neg_apply]
    rfl

theorem momentum_reflect_inl (d : ℕ) (p' : ↥C.reflect.T.vtxSet) (p : ↥C.T.vtxSet)
    (hp : p'.1 = p.1) :
    C.reflect.momentum d (Sum.inl p') = (C.momentum d (Sum.inl p)).comp (C.reflLin d) := by
  simp only [momentum, leavesBelow, sum_map, Function.Embedding.inl_apply, ResGlue.comp_sum_lin]
  rw [sum_filter, sum_filter]
  refine Fintype.sum_equiv (conjAux_leafEquiv C.T) _ _ fun l ↦ ?_
  have e : C.reflLeafEquiv (Sum.inl l) = Sum.inl (conjAux_leafEquiv C.T l) := rfl
  by_cases h : p'.1 <+: l.1
  · have h' : p.1 <+: (conjAux_leafEquiv _ l).1 := by rw [← hp]; simpa using h
    simp only [h, h', ↓reduceIte, leafMomentum_reflect, e]
  · have h' : ¬p.1 <+: (conjAux_leafEquiv _ l).1 := by rw [← hp]; simpa using h
    simp only [h, h', ↓reduceIte]

theorem momentum_reflect_inr (d : ℕ) (p' : ↥C.reflect.T'.vtxSet) (p : ↥C.T'.vtxSet)
    (hp : p'.1 = p.1) :
    C.reflect.momentum d (Sum.inr p') = (C.momentum d (Sum.inr p)).comp (C.reflLin d) := by
  simp only [momentum, leavesBelow, sum_map, Function.Embedding.inr_apply, ResGlue.comp_sum_lin]
  rw [sum_filter, sum_filter]
  refine Fintype.sum_equiv (conjAux_leafEquiv C.T') _ _ fun l ↦ ?_
  have e : C.reflLeafEquiv (Sum.inr l) = Sum.inr (conjAux_leafEquiv C.T' l) := rfl
  by_cases h : p'.1 <+: l.1
  · have h' : p.1 <+: (conjAux_leafEquiv _ l).1 := by rw [← hp]; simpa using h
    simp only [h, h', ↓reduceIte, leafMomentum_reflect, e]
  · have h' : ¬p.1 <+: (conjAux_leafEquiv _ l).1 := by rw [← hp]; simpa using h
    simp only [h, h', ↓reduceIte]

theorem isFullyResonant_reflect {d : ℕ} (h : C.IsFullyResonant d) :
    C.reflect.IsFullyResonant d := by
  intro v'
  refine isResonant_of_transport' (C.reflLin d) (w := C.reflNodeEquiv v') ?_ ?_
    (h (C.reflNodeEquiv v'))
  · intro a b hab
    rcases v' with v | v
    · change ((C.reflect.T.signAt (v.1 ++ [a]) : ℤˣ) : ℤ) + (C.reflect.T.signAt (v.1 ++ [b]) : ℤˣ)
        = 0
      change ((C.T.signAt (v.1 ++ [a]) : ℤˣ) : ℤ) + (C.T.signAt (v.1 ++ [b]) : ℤˣ) = 0 at hab
      rw [signAt_reflect_T, signAt_reflect_T, Units.val_neg, Units.val_neg]
      omega
    · change ((C.reflect.T'.signAt (v.1 ++ [a]) : ℤˣ) : ℤ) +
        (C.reflect.T'.signAt (v.1 ++ [b]) : ℤˣ) = 0
      change ((C.T'.signAt (v.1 ++ [a]) : ℤˣ) : ℤ) + (C.T'.signAt (v.1 ++ [b]) : ℤˣ) = 0 at hab
      rw [signAt_reflect_T', signAt_reflect_T', Units.val_neg, Units.val_neg]
      omega
  · intro a
    rcases v' with v | v
    · exact C.momentum_reflect_inl d _ _ rfl
    · exact C.momentum_reflect_inr d _ _ rfl

theorem mem_resonantFinset_reflect {d n : ℕ} {ι ι' : ℤˣ} {η η' : Fin 2}
    (hC : C ∈ resonantFinset d n ι ι' η η') : C.reflect ∈ resonantFinset d n (-ι) (-ι') η η' := by
  rw [mem_resonantFinset] at hC ⊢
  obtain ⟨⟨n₁, hn₁, hT, hT'⟩, hf⟩ := hC
  refine ⟨⟨n₁, hn₁, ?_, ?_⟩, C.isFullyResonant_reflect hf⟩
  · have := mulSign_mem_trees (-1) hT
    rwa [neg_one_mul] at this
  · have := mulSign_mem_trees (-1) hT'
    rwa [neg_one_mul] at this

/-- `𝖲` maps `Res_n(ι, ι', η, η')` to `Res_n(ι', ι, η', η)` (all `n`, `ι`, `ι'`). -/
theorem mem_resonantFinset_swap_of {d n : ℕ} {ι ι' : ℤˣ} {η η' : Fin 2}
    (hC : C ∈ resonantFinset d n ι ι' η η') : C.swap ∈ resonantFinset d n ι' ι η' η := by
  rw [mem_resonantFinset] at hC ⊢
  obtain ⟨⟨n₁, hn₁, hT, hT'⟩, hf⟩ := hC
  refine ⟨⟨n - n₁, Nat.sub_le n n₁, hT', ?_⟩, isFullyResonant_swap hf⟩
  change C.T ∈ trees (n - (n - n₁)) ι η
  rw [Nat.sub_sub_self hn₁]
  exact hT

theorem leafPos_reflLeafEquiv (x : CoupleLeaf C.reflect.T C.reflect.T') :
    leafPos (C.reflLeafEquiv x) = leafPos x := by
  rcases x with l | l <;> rfl

theorem leafPos_reflLeafEquiv_symm (x : CoupleLeaf C.T C.T') :
    leafPos (C.reflLeafEquiv.symm x) = leafPos x := by
  rw [← leafPos_reflLeafEquiv, Equiv.apply_symm_apply]

theorem reflect_reflect : C.reflect.reflect = C := by
  have hT : C.reflect.reflect.T = C.T := by
    change (C.T.mulSign (-1)).mulSign (-1) = C.T
    rw [mulSign_mulSign, show ((-1 : ℤˣ) * -1) = 1 by decide, mulSign_one]
  have hT' : C.reflect.reflect.T' = C.T' := by
    change (C.T'.mulSign (-1)).mulSign (-1) = C.T'
    rw [mulSign_mulSign, show ((-1 : ℤˣ) * -1) = 1 by decide, mulSign_one]
  refine ext_of_σPos hT hT' (σPos_eq_of hT hT' fun x ↦ ?_)
  have hx : leafPos (C.reflLeafEquiv (C.reflect.reflLeafEquiv x)) = leafPos x := by
    rw [leafPos_reflLeafEquiv, leafPos_reflLeafEquiv]
  rw [← hx, σPos_leafPos, reflect_σ, leafPos_reflLeafEquiv_symm, reflect_σ,
    leafPos_reflLeafEquiv_symm]

end Res

end Couple

/-! ## The identities eq. (5.8) -/

/-- The reflection identity `ρ^{(η,η'),-ι}(t,k) = \overline{ρ^{(η,η'),ι}(t,-k)}`. -/
theorem resonantCoeff_neg_sign {d : ℕ} {L : ℝ} (ε : ℝ) (Q : Fin 2 → Multiplier d)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ)
    (hMherm : ∀ (η η' : Fin 2) (k : Fin d → ℤ), M η' η (freq L k) = conj (M η η' (freq L k)))
    (n : ℕ) (t : ℝ) (k : Fin d → ℤ) (η η' : Fin 2) (ι : ℤˣ) :
    resonantCoeff d ε L Q M n (-ι) η η' t k = conj (resonantCoeff d ε L Q M n ι η η' t (-k)) := by
  unfold resonantCoeff
  rw [map_sum]
  symm
  refine Finset.sum_nbij' (fun C ↦ C.reflect) (fun C ↦ C.reflect) (fun C hC ↦ ?_)
    (fun C hC ↦ ?_) (fun C _ ↦ C.reflect_reflect) (fun C _ ↦ C.reflect_reflect)
    (fun C _ ↦ (C.coupleTerm_reflect ε Q M hMherm t k).symm)
  · exact C.mem_resonantFinset_reflect hC
  · simpa only [neg_neg] using C.mem_resonantFinset_reflect hC

/-- The exchange identity `ρ^{(η',η),ι}(t,k) = ρ^{(η,η'),-ι}(t,-k)`. -/
theorem resonantCoeff_swap {d : ℕ} {L : ℝ} (ε : ℝ) (Q : Fin 2 → Multiplier d)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) (n : ℕ) (t : ℝ) (k : Fin d → ℤ) (η η' : Fin 2)
    (ι : ℤˣ) :
    resonantCoeff d ε L Q M n ι η' η t k = resonantCoeff d ε L Q M n (-ι) η η' t (-k) := by
  unfold resonantCoeff
  symm
  refine Finset.sum_nbij' (fun C ↦ C.swap) (fun C ↦ C.swap) (fun C hC ↦ ?_) (fun C hC ↦ ?_)
    (fun C _ ↦ C.swap_swap) (fun C _ ↦ C.swap_swap)
    (fun C _ ↦ (C.coupleTerm_swap ε Q M t k).symm)
  · simpa only [neg_neg] using C.mem_resonantFinset_swap_of hC
  · simpa only [neg_neg] using C.mem_resonantFinset_swap_of hC

/-- **The reflection identities eq. (5.8)** and the realness of `ρ_{L,n}^{(η,η),+}`, for all `n`,
`t`, `k`, `η, η'`, `ι`. The second identity is stated as
`ρ^{(η',η),ι}(t,k) = \overline{ρ^{(η,η'),ι}(t,k)}`; together with the first it is equivalent to the
second identity of eq. (5.8). The hypothesis `M^{η',η} = \overline{M^{η,η'}}` on `ℤ_L^d` follows
from eq. (1.6), see `hermitian_of_isGaussianInitialData`. -/
theorem resonant_signed_covariance_symmetries {d : ℕ} {L : ℝ} (ε : ℝ)
    (Q : Fin 2 → Multiplier d) (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ)
    (hMherm : ∀ (η η' : Fin 2) (k : Fin d → ℤ), M η' η (freq L k) = conj (M η η' (freq L k)))
    (n : ℕ) (t : ℝ) (k : Fin d → ℤ) (η η' : Fin 2) (ι : ℤˣ) :
    resonantCoeff d ε L Q M n (-ι) η η' t k = conj (resonantCoeff d ε L Q M n ι η η' t (-k)) ∧
    resonantCoeff d ε L Q M n ι η' η t k = conj (resonantCoeff d ε L Q M n ι η η' t k) ∧
    (resonantCoeff d ε L Q M n 1 η η t k).im = 0 := by
  have h2 : ∀ (η η' : Fin 2) (ι : ℤˣ),
      resonantCoeff d ε L Q M n ι η' η t k = conj (resonantCoeff d ε L Q M n ι η η' t k) := by
    intro η η' ι
    rw [resonantCoeff_swap, resonantCoeff_neg_sign ε Q M hMherm, neg_neg]
  refine ⟨resonantCoeff_neg_sign ε Q M hMherm n t k η η' ι, h2 η η' ι, ?_⟩
  exact Complex.conj_eq_iff_im.mp (h2 η η 1).symm

end WaveTurbulence
