# The statements

This page sets out what the Lean proves. The main result, Theorem 1.1 of the paper, is the theorem
`WaveTurbulence.Frozen.main_theorem` in [WaveTurbulence/Frozen/MainTheorem.lean](../WaveTurbulence/Frozen/MainTheorem.lean).
Its statement and the definitions it uses are what a reader has to check to know what has been proved; everything
else in the repository is proof. The same statement and definitions, with the supporting lemmas the definitions
need, are repeated in
[WaveTurbulenceChallenge.lean](../WaveTurbulenceChallenge.lean), a single file that imports only Mathlib, and the
comparator checks that the library proves exactly that statement.

Statement and equation numbers are those of the paper, S. Zahedi, *Discrete wave turbulence for a coupled system
of quintic Schrödinger equations*, as included in this repository, [paper.pdf](paper.pdf)
([arXiv:2603.02393v2](https://arxiv.org/abs/2603.02393v2)).

1. [The main result](#1-the-main-result)
2. [The definitions](#2-the-definitions)
3. [The statements that make the definitions meaningful](#3-the-statements-that-make-the-definitions-meaningful)
4. [Every statement of the paper](#4-every-statement-of-the-paper)

## 1. The main result

### Theorem 1.1

In words (a paraphrase, with the standing assumptions of Section 1.2 included):

> Let $d\ge1$, $s\gt d/2$ and $\beta\in(0,\infty)$. Let $Q^0,Q^1\in L^1\cap W^{1,\infty}((\mathbb R^d)^5;\mathbb C)$,
> let $M^{\eta,\eta'}\in W^{1,\infty}\cap W^{1,1}(\mathbb R^d;\mathbb C)$ be supported in the ball $B_R(0)$, with
> $M=(M^{0,0},M^{1,1},M^{0,1})\in\mathcal X_{\mathrm{eff}}$, and let $\epsilon=L^{-1/\beta}$. There are $\delta\gt0$
> and $\Lambda\lt\infty$ such that for every $A\gt2d$ there are $\nu=\nu(d,\beta,A)\gt0$ and $L_0=L_0(A)\ge1$
> such that for every $L\ge L_0$ and all Gaussian initial data with covariance $M$:
> - (i) there is an event $\mathcal E_{L,A}$ of probability at least $1-L^{-A}$ on which (qNLS) has a unique
>   solution $(f^0,f^1)\in C([0,\delta L^{1/\beta}],H^s(\mathbb T_L^d))^2$;
> - (ii) (MS) has a unique solution $\rho\in C([0,\delta],\mathcal X_{\mathrm{eff}})$;
> - (iii) for $\eta\in\lbrace0,1\rbrace$, uniformly in $t\in[0,\delta]$ and $k\in\mathbb Z_L^d$,
>   $\langle k\rangle^{2s}\bigl|\mathbb E\bigl(\mathbf 1_{\mathcal E_{L,A}}|\hat f^\eta(L^{1/\beta}t,k)|^2\bigr)-\rho^\eta(t,k)\bigr|\le\Lambda L^{-\nu}$
>   and $\langle k\rangle^{2s}\bigl|\mathbb E\bigl(\mathbf 1_{\mathcal E_{L,A}}\hat f^0(L^{1/\beta}t,k)\overline{\hat f^1(L^{1/\beta}t,k)}\bigr)-\rho^\times(t,k)\bigr|\le\Lambda L^{-\nu}$,
>   eqs. (1.10) and (1.11).

```lean
theorem main_theorem {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β) :
    ∃ ν : ℝ → ℝ, (∀ A : ℝ, 2 * (d : ℝ) < A → 0 < ν A) ∧
    ∀ (s : ℝ) (hs : (d : ℝ) / 2 < s) (Q : Fin 2 → Multiplier d),
      (∀ η, Integrable fun p ↦ Q η p) → (∀ η, ∃ K, LipschitzWith K fun p ↦ Q η p) →
    ∀ M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ, (∀ η η', MemW1InfW11 (M η η')) →
      (∀ η ξ, (M η η ξ).im = 0) →
    ∀ R : ℝ, 0 < R → (∀ η η' ξ, R ^ 2 < sqNorm ξ → M η η' ξ = 0) →
    ∃ δ > (0 : ℝ), ∃ Λ : ℝ,
    ∃ ρ : ℝ → EffTriple d,
      -- (ii)
      (IsMSSolution Q M δ ρ ∧ ∀ ρ', IsMSSolution Q M δ ρ' → ∀ t ∈ Icc 0 δ, ρ' t = ρ t) ∧
      ∀ A : ℝ, 2 * (d : ℝ) < A → ∃ L₀ ≥ (1 : ℝ), ∀ L ≥ L₀,
      ∀ [Fact (0 < L)] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        (fIni : Ω → Fin 2 → WienerAlgebra d (L / (2 * π))),
        IsGaussianInitialData P (L / (2 * π)) (fun k η ω ↦ fourierHatL L (fIni ω η) k) M →
        ∃ (E : Set Ω) (f : Ω → Fin 2 → ℝ → Sobolev d (L / (2 * π)) s hs),
          -- (i)
          MeasurableSet E ∧ ENNReal.ofReal (1 - L ^ (-A)) ≤ P E ∧
          (∀ ω ∈ E, IsQNLSSolution (L ^ (-1 / β)) Q (δ * L ^ (1 / β)) (fIni ω) (f ω) ∧
            ∀ g, IsQNLSSolution (L ^ (-1 / β)) Q (δ * L ^ (1 / β)) (fIni ω) g →
              ∀ η, EqOn (g η) (f ω η) (Icc 0 (δ * L ^ (1 / β)))) ∧
          -- (iii), eqs. (1.10) and (1.11)
          ∀ t ∈ Icc 0 δ, ∀ n : Fin d → ℤ,
            (∀ η,
              Integrable
                (E.indicator fun ω ↦ ‖fourierHatL L (f ω η (L ^ (1 / β) * t)) n‖ ^ 2) P ∧
              (1 + sqNorm (freq (L / (2 * π)) n)) ^ s *
                |(∫ ω, E.indicator
                    (fun ω ↦ ‖fourierHatL L (f ω η (L ^ (1 / β) * t)) n‖ ^ 2) ω ∂P)
                  - (ρ t).diag η (freq (L / (2 * π)) n)| ≤ Λ * L ^ (-ν A)) ∧
            Integrable (E.indicator fun ω ↦ fourierHatL L (f ω 0 (L ^ (1 / β) * t)) n *
              conj (fourierHatL L (f ω 1 (L ^ (1 / β) * t)) n)) P ∧
            (1 + sqNorm (freq (L / (2 * π)) n)) ^ s *
              ‖(∫ ω, E.indicator (fun ω ↦ fourierHatL L (f ω 0 (L ^ (1 / β) * t)) n *
                  conj (fourierHatL L (f ω 1 (L ^ (1 / β) * t)) n)) ω ∂P)
                - (ρ t).cross (freq (L / (2 * π)) n)‖ ≤ Λ * L ^ (-ν A)
```

How the Lean statement reads the paper:
- The data $Q$, $M$, $R$ are quantified inside the theorem, in the order of the paper's standing assumptions, after
  $\nu$: the rate $\nu(A)$ depends only on $d$, $\beta$ and $A$. The time $\delta$, the constant $\Lambda$ and the
  solution $\rho$ of (MS) are chosen after $s$, $Q$, $M$, $R$ and before $A$; the threshold $L_0\ge1$ after $A$.
- (i) and (iii) hold for every probability space and every random initial datum `fIni` whose Fourier modes satisfy
  the paper's assumptions (1.6) on the box of size $L$ (`IsGaussianInitialData`).
- The theorem also asserts that the event is measurable and that the expectations in (iii) exist.
- The covariance hypotheses are those of Section 1.2.1: `MemW1InfW11 (M η η')`, real diagonal entries (which is
  $M\in\mathcal X_{\mathrm{eff}}$), and $M=0$ outside the closed ball of radius $R$. Hermitian symmetry and positive
  semidefiniteness of $M(k)$, which the paper derives from (1.6), are not assumed.

[docs/ERRATA-AND-DEVIATIONS.md](ERRATA-AND-DEVIATIONS.md) records each of these readings.

### The key steps of the paper's proof

After the proof was complete, the author also approved the exact statements of thirteen results on which the
paper's proof of Theorem 1.1 rests. Each is in its own file in [WaveTurbulence/Frozen/](../WaveTurbulence/Frozen), and
the theorem `WaveTurbulence.Frozen.X` is proved by the library theorem `WaveTurbulence.X` with the same statement.
Their conventions and their notes are in the rows of [section 4](#4-every-statement-of-the-paper). The approval
covers the text of the statements, not the library definitions they refer to (couples, resolvent factors, flower
kernels, the cubic map `effTri`), which the comparator challenge does not restate. The Lean proof of Theorem 1.1
does not cite these thirteen declarations: it uses the library's own versions of the same steps, and in Section 5
it takes another route ([ERRATA-AND-DEVIATIONS.md](ERRATA-AND-DEVIATIONS.md), last sections).

| Paper | `X` | File |
|---|---|---|
| Lemma 3.2, eq. (3.1) | `elementary_couple_bound` | [Frozen/ElementaryCoupleBound.lean](../WaveTurbulence/Frozen/ElementaryCoupleBound.lean) |
| Lemma 3.12, eq. (3.19) | `local_resolvent_bounds` | [Frozen/LocalResolventBounds.lean](../WaveTurbulence/Frozen/LocalResolventBounds.lean) |
| Lemma 3.13, eq. (3.24) | `weighted_cut_rank_estimate` | [Frozen/WeightedCutRankEstimate.lean](../WaveTurbulence/Frozen/WeightedCutRankEstimate.lean) |
| Lemma 3.14, eq. (3.27) | `pairing_count_by_rank` | [Frozen/PairingCountByRank.lean](../WaveTurbulence/Frozen/PairingCountByRank.lean) |
| Corollary 3.15 | `fully_resonant_criterion` | [Frozen/FullyResonantCriterion.lean](../WaveTurbulence/Frozen/FullyResonantCriterion.lean) |
| Proposition 3.16, eqs. (3.31)–(3.33) | `summed_ordinary_couple_estimate` | [Frozen/SummedOrdinaryCoupleEstimate.lean](../WaveTurbulence/Frozen/SummedOrdinaryCoupleEstimate.lean) |
| Corollary 3.17, eq. (3.43) | `dyson_sobolev_bounds` | [Frozen/DysonSobolevBounds.lean](../WaveTurbulence/Frozen/DysonSobolevBounds.lean) |
| Proposition 3.24, eq. (3.63) | `flower_kernel_estimate` | [Frozen/FlowerKernelEstimate.lean](../WaveTurbulence/Frozen/FlowerKernelEstimate.lean) |
| Proposition 3.25, eq. (3.69) | `linear_operator_power_estimates` | [Frozen/LinearOperatorPowerEstimates.lean](../WaveTurbulence/Frozen/LinearOperatorPowerEstimates.lean) |
| Proposition 3.26, eq. (3.76) | `microscopic_contraction_proposition` | [Frozen/MicroscopicContractionProposition.lean](../WaveTurbulence/Frozen/MicroscopicContractionProposition.lean) |
| Proposition 4.1, eqs. (4.5)–(4.6) | `effective_well_posedness_and_taylor_expansion` | [Frozen/EffectiveWellPosednessAndTaylorExpansion.lean](../WaveTurbulence/Frozen/EffectiveWellPosednessAndTaylorExpansion.lean) |
| Proposition 5.4, eqs. (5.9)–(5.10) | `resonant_discrete_cubic_recursion` | [Frozen/ResonantDiscreteCubicRecursion.lean](../WaveTurbulence/Frozen/ResonantDiscreteCubicRecursion.lean) |
| Proposition 5.5, eqs. (5.12)–(5.13) | `order_by_order_convergence` | [Frozen/OrderByOrderConvergence.lean](../WaveTurbulence/Frozen/OrderByOrderConvergence.lean) |

## 2. The definitions

Each Lean block is copied from the library, without docstrings. The full text of every definition of the
statement is in [WaveTurbulenceChallenge.lean](../WaveTurbulenceChallenge.lean). The definitions of the paper's own
objects are in
[Paper/Statement.lean](../WaveTurbulence/Paper/Statement.lean); the others are the library's, which works on the
torus $(\mathbb R/2\pi L\mathbb Z)^d$. The theorem uses them at the box size `L / (2 * π)`, where they are the paper's
objects on $\mathbb T_L^d=(\mathbb R/L\mathbb Z)^d$.

### The torus, its lattice and Fourier coefficients

```lean
abbrev Torus (d : ℕ) (L : ℝ) := Fin d → AddCircle (2 * π * L)

def mFourier : C(Torus d L, ℂ) where
  toFun x := ∏ i, fourier (n i) (x i)

def freq (L : ℝ) (n : Fin d → ℤ) : Fin d → ℝ := fun j ↦ (n j : ℝ) / L

def fourierHatL (L : ℝ) [Fact (0 < L)] {F : Type*} [FunLike F (Torus d (L / (2 * π))) ℂ]
    [ContinuousMapClass F (Torus d (L / (2 * π))) ℂ] (f : F) (n : Fin d → ℤ) : ℂ :=
  ((L : ℂ) ^ ((d : ℂ) / 2))⁻¹ * ∫ x, f x * mFourier n x
```

`Torus d (L / (2 * π))` is $(\mathbb R/L\mathbb Z)^d$. `mFourier n` is $x\mapsto e^{ik\cdot x}$ with $k$ =
`freq (L / (2 * π)) n` $=\frac{2\pi}{L}n$, so `n : Fin d → ℤ` runs over $\mathbb Z_L^d=\frac{2\pi}{L}\mathbb Z^d$.
`fourierHatL L f n` is $\hat f(k)=L^{-d/2}\int_{\mathbb T_L^d}f(x)e^{ik\cdot x}\thinspace dx$ with Lebesgue measure: eq. (1.1).
The library's own Fourier coefficient `fourierHat` uses the measure $(2\pi)^{-d}dx$ and equals
$(2\pi)^{-d/2}$ `fourierHatL` at this box size (`fourierHatL_eq` in [Paper/Bridge.lean](../WaveTurbulence/Paper/Bridge.lean)).

### Function spaces on the torus

```lean
structure WienerAlgebra (d : ℕ) (L : ℝ) [Fact (0 < L)] where
  toContinuousMap : C(Torus d L, ℂ)
  summable_mFourierCoeff : Summable (mFourierCoeff toContinuousMap)

structure Sobolev (d : ℕ) (L s : ℝ) [Fact (0 < L)] (hs : (d : ℝ) / 2 < s) where
  toWiener : WienerAlgebra d L
  summable_weighted_sq :
    Summable fun n : Fin d → ℤ ↦ (1 + sqNorm (freq L n)) ^ s * ‖fourierHat toWiener n‖ ^ 2
```

`WienerAlgebra d L` is the Wiener algebra of continuous functions with summable Fourier coefficients; the random
initial data are random elements of it. For $s\gt d/2$, `Sobolev d L s hs` is $H^s(\mathbb T_L^d)$: since
$H^s\subset A$ for $s\gt d/2$, its elements are the functions of the Wiener algebra with
$\sum_k\langle k\rangle^{2s}|\hat f(k)|^2\lt\infty$, where $\langle k\rangle^{2s}=(1+|k|^2)^s$. Its norm is that
sum's square root with the library's coefficients, $(2\pi)^{-d/2}$ times the paper's; only its topology enters the
theorem. That $H^s$ is complete is part of the comparator (Section 3).

### The coefficients and the quintic operator

```lean
abbrev Multiplier (d : ℕ) := (Fin 5 → Fin d → ℝ) →ᵇ ℂ

def sqNorm (k : Fin d → ℝ) : ℝ := ∑ j, k j ^ 2

def resonanceFactor (k : Fin d → ℝ) (p : Fin 5 → Fin d → ℝ) : ℝ :=
  sqNorm k - sqNorm (p 0) + sqNorm (p 1) + sqNorm (p 2) - sqNorm (p 3) - sqNorm (p 4)

def signedMultiplier (Q : Multiplier d) (ι : ℤˣ) (p : Fin 5 → Fin d → ℝ) : ℂ :=
  if ι = 1 then Q p else conj (Q (-p))

def signedOperatorSummand (Q : Fin 2 → Multiplier d) (η : Fin 2) (ι : ℤˣ) (t : ℝ)
    (f : Fin 5 → WienerAlgebra d L) (n : Fin d → ℤ) (p : Fin 5 → Fin d → ℤ) : ℂ :=
  Complex.exp (Complex.I * ((ι : ℤ) : ℂ) * t *
      resonanceFactor (freq L n) (fun i ↦ freq L (p i))) *
    signedMultiplier (Q η) ι (fun i ↦ freq L (p i)) * ∏ i, fourierHat (f i) (p i)

def signedOperatorCoeff (ε : ℝ) (Q : Fin 2 → Multiplier d) (η : Fin 2) (ι : ℤˣ) (t : ℝ)
    (f : Fin 5 → WienerAlgebra d L) (n : Fin d → ℤ) : ℂ :=
  -(Complex.I * ((ι : ℤ) : ℂ) * ε) / (L : ℂ) ^ (2 * d) *
    ∑' p : {p : Fin 5 → Fin d → ℤ // ∑ i, p i = n}, signedOperatorSummand Q η ι t f n p
```

`Q η` is a bounded continuous function on $(\mathbb R^d)^5$; the theorem adds that it is integrable and Lipschitz,
which for a continuous function is $Q^\eta\in L^1\cap W^{1,\infty}$. `sqNorm k` is $|k|^2$, `resonanceFactor` is
$\Omega$ of eq. (1.5), and `signedMultiplier (Q η) ι` is $Q^\eta_\iota$ (Section 1.2.1). `signedOperatorCoeff` is
the $k$-th Fourier coefficient of the right-hand side of eq. (1.4), the equation for $\hat F^\eta$ with
$F^\eta=e^{-it\Delta}f^\eta$. The Wiener-algebra element `signedOperator ε Q η ι t f` with these coefficients is the
unique one, by `existsUnique_fourierHat_eq_signedOperatorCoeff` (Section 3). In the library's normalization at the
box size $L/(2\pi)$ this is the paper's quintic operator (1.3): the factors $(2\pi)^{d/2}$ of the two Fourier
conventions cancel.

### The microscopic system (qNLS)

```lean
def quinticArgs (F : Fin 2 → ℝ → Sobolev d L s hs) (η : Fin 2) (τ : ℝ) :
    Fin 5 → Sobolev d L s hs :=
  ![F η τ, Sobolev.conjugate (F η τ), Sobolev.conjugate (F η τ), F (1 - η) τ, F (1 - η) τ]

def IsQNLSSolution (ε : ℝ) (Q : Fin 2 → Multiplier d) (T : ℝ) (fIni : Fin 2 → WienerAlgebra d L)
    (f : Fin 2 → ℝ → Sobolev d L s hs) : Prop :=
  (∀ η, ContinuousOn (f η) (Icc 0 T)) ∧
  ∀ η, ∀ t ∈ Icc 0 T,
    (Sobolev.expILaplacian (-t) (f η t)).toWiener =
      fIni η + (∫ τ in (0 : ℝ)..t, Sobolev.signedOperatorHs ε Q η 1 τ
        (quinticArgs (fun η' τ' ↦ Sobolev.expILaplacian (-τ') (f η' τ')) η τ)).toWiener
```

`IsQNLSSolution ε Q T fIni f` says that $f=(f^0,f^1)\in C([0,T],H^s)^2$ is a mild solution of (qNLS) with initial
datum `fIni`: $F^\eta=e^{-it\Delta}f^\eta$ satisfies $F^\eta(t)=f^\eta_{\mathrm{ini}}+\int_0^t C^{\eta}(\tau,F^\eta,\overline{F^\eta},\overline{F^\eta},F^{\bar\eta},F^{\bar\eta})\thinspace d\tau$,
the integrated form of eq. (1.4). `expILaplacian t` multiplies the $k$-th coefficient by $e^{-it|k|^2}$ and
`signedOperatorHs` is the quintic operator on $H^s$. The paper does not define a notion of solution; the library
proves that this one is equivalent to the system (1.4) for the Fourier modes (`isQNLSSolution_iff_modewise` in
[MainCharacterizations.lean](../WaveTurbulence/MainCharacterizations.lean)).

### The Gaussian initial data

```lean
def signedMode (μ : (Fin d → ℤ) → Fin 2 → Ω → ℂ) (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ)
    (ω : Ω) : ℂ :=
  if ι = 1 then μ k η ω else conj (μ (-k) η ω)

structure IsGaussianInitialData (P : Measure Ω) (L : ℝ) (μ : (Fin d → ℤ) → Fin 2 → Ω → ℂ)
    (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ) : Prop where
  hasGaussianLaw : ∀ k, HasGaussianLaw (fun ω η ↦ μ k η ω) P
  indep : iIndepFun (fun k ω η ↦ μ k η ω) P
  integral_eq_zero : ∀ k η, ∫ ω, μ k η ω ∂P = 0
  integral_signedMode_mul : ∀ (k k' : Fin d → ℤ) (η η' : Fin 2) (ι ι' : ℤˣ),
    ∫ ω, signedMode μ η ι k ω * signedMode μ η' ι' k' ω ∂P =
      if ι' = -ι ∧ k + k' = 0 then signConj ι (M η η' (freq L ((ι : ℤ) • k))) else 0
```

`signedMode μ η ι k` is $\mu^{\eta,\iota}_k$. `IsGaussianInitialData P L μ M` says that each vector
$(\mu_k^0,\mu_k^1)$ is Gaussian, that the vectors are mutually independent across $k$, that they are centred, and
that their second moments are those of eq. (1.6). In the theorem, $\mu_k^\eta$ is `fourierHatL L (fIni ω η) k` and the
frequencies are those of the box of size $L$.

### The space $W^{1,\infty}\cap W^{1,1}$

```lean
def IsWeakPartialDeriv (u g : (Fin d → ℝ) → ℂ) (j : Fin d) : Prop :=
  ∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
    ∫ x, fderiv ℝ φ x (Pi.single j 1) • u x = -∫ x, φ x • g x

structure IsW1InfW11Grad (u : (Fin d → ℝ) → ℂ) (g : Fin d → (Fin d → ℝ) → ℂ) : Prop where
  continuous : Continuous u
  memLp_top : MemLp u ⊤ volume
  memLp_one : MemLp u 1 volume
  grad_memLp_top : ∀ j, MemLp (g j) ⊤ volume
  grad_memLp_one : ∀ j, MemLp (g j) 1 volume
  isWeakPartialDeriv : ∀ j, IsWeakPartialDeriv u (g j) j

def MemW1InfW11 (u : (Fin d → ℝ) → ℂ) : Prop :=
  ∃ g, IsW1InfW11Grad u g

def w1InfW11Norm (u : (Fin d → ℝ) → ℂ) (g : Fin d → (Fin d → ℝ) → ℂ) : ℝ≥0∞ :=
  eLpNorm u ⊤ volume + eLpNorm u 1 volume +
    ∑ j, (eLpNorm (g j) ⊤ volume + eLpNorm (g j) 1 volume)

def IsContinuousW1InfW11Path (δ : ℝ) (ρ : ℝ → (Fin d → ℝ) → ℂ) : Prop :=
  ∃ g : ℝ → Fin d → (Fin d → ℝ) → ℂ,
    (∀ t ∈ Icc 0 δ, IsW1InfW11Grad (ρ t) (g t)) ∧
    ∀ t₀ ∈ Icc 0 δ,
      Tendsto (fun t ↦ w1InfW11Norm (ρ t - ρ t₀) (g t - g t₀)) (𝓝[Icc 0 δ] t₀) (𝓝 0)
```

`MemW1InfW11 u` says that $u$ is a continuous function in $L^\infty\cap L^1$ whose weak gradient lies in
$L^\infty\cap L^1$: it is $u\in W^{1,\infty}\cap W^{1,1}(\mathbb R^d;\mathbb C)$, through its continuous
representative. `IsContinuousW1InfW11Path δ ρ` says that $\rho\in C([0,\delta],W^{1,\infty}\cap W^{1,1})$ for the
norm $\lVert u\rVert_\infty+\lVert u\rVert_1+\sum_j(\lVert\partial_ju\rVert_\infty+\lVert\partial_ju\rVert_1)$.

### The macroscopic system (MS)

```lean
def msSlice (l : Fin 6) (ξ₁ ξ₂ ξ : Fin d → ℝ) : Fin 5 → Fin d → ℝ :=
  ![![ξ, ξ₁, ξ₂, -ξ₁, -ξ₂], ![ξ, ξ₁, ξ₂, -ξ₂, -ξ₁], ![ξ₁, -ξ₁, ξ₂, ξ, -ξ₂],
    ![ξ₁, ξ₂, -ξ₁, ξ, -ξ₂], ![ξ₁, -ξ₁, ξ₂, -ξ₂, ξ], ![ξ₁, ξ₂, -ξ₁, -ξ₂, ξ]] l

def crossOrient (η : Fin 2) (ρx : (Fin d → ℝ) → ℂ) : (Fin d → ℝ) → ℂ :=
  if η = 0 then ρx else fun ξ ↦ conj (ρx ξ)

structure EffTriple (d : ℕ) where
  diag : Fin 2 → (Fin d → ℝ) → ℝ
  cross : (Fin d → ℝ) → ℂ

def effB (Q : Fin 2 → Multiplier d) (η : Fin 2) (u v w : EffTriple d) (ξ : Fin d → ℝ) : ℝ :=
  2 / (2 * π) ^ (2 * d) * ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
    (w.diag η ξ * (crossOrient (1 - η) u.cross (-p.1) * crossOrient (1 - η) v.cross (-p.2) *
        ∑ l ∈ ({0, 1} : Finset (Fin 6)), Q η (msSlice l p.1 p.2 ξ)).im +
      u.diag η p.1 * (crossOrient (1 - η) w.cross ξ * crossOrient (1 - η) v.cross (-p.2) *
        ∑ l ∈ ({2, 3, 4, 5} : Finset (Fin 6)), Q η (msSlice l p.1 p.2 ξ)).im)

def effBx (Q : Fin 2 → Multiplier d) (u v w : EffTriple d) (ξ : Fin d → ℝ) : ℂ :=
  -Complex.I / (((2 * π) ^ (2 * d) : ℝ) : ℂ) * ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
    conj (v.cross (-p.2)) *
      (w.cross ξ * conj (u.cross (-p.1)) *
          ∑ l ∈ ({0, 1} : Finset (Fin 6)),
            (Q 0 (msSlice l p.1 p.2 ξ) - conj (Q 1 (msSlice l p.1 p.2 ξ))) +
        (w.diag 1 ξ : ℂ) * (u.diag 0 p.1 : ℂ) *
          ∑ l ∈ ({2, 3, 4, 5} : Finset (Fin 6)), Q 0 (msSlice l p.1 p.2 ξ) -
        (w.diag 0 ξ : ℂ) * (u.diag 1 p.1 : ℂ) *
          ∑ l ∈ ({2, 3, 4, 5} : Finset (Fin 6)), conj (Q 1 (msSlice l p.1 p.2 ξ)))

structure IsMSSolution (Q : Fin 2 → Multiplier d) (M : Fin 2 → Fin 2 → (Fin d → ℝ) → ℂ)
    (δ : ℝ) (ρ : ℝ → EffTriple d) : Prop where
  continuous_diag : ∀ η, IsContinuousW1InfW11Path δ (fun t ξ ↦ ((ρ t).diag η ξ : ℂ))
  continuous_cross : IsContinuousW1InfW11Path δ (fun t ↦ (ρ t).cross)
  initial_diag : ∀ η ξ, ((ρ 0).diag η ξ : ℂ) = M η η ξ
  initial_cross : (ρ 0).cross = M 0 1
  hasDerivWithinAt_diag : ∀ η ξ, ∀ t ∈ Icc 0 δ,
    HasDerivWithinAt (fun τ ↦ (ρ τ).diag η ξ) (effB Q η (ρ t) (ρ t) (ρ t) ξ) (Icc 0 δ) t
  hasDerivWithinAt_cross : ∀ ξ, ∀ t ∈ Icc 0 δ,
    HasDerivWithinAt (fun τ ↦ (ρ τ).cross ξ) (effBx Q (ρ t) (ρ t) (ρ t) ξ) (Icc 0 δ) t
```

`msSlice l` lists the six arguments of $\zeta^\eta_{l+1,\iota}$ in eq. (1.8), so that
$\zeta^\eta_{l+1,+}(\xi_1,\xi_2,\xi)$ = `Q η (msSlice l ξ₁ ξ₂ ξ)`. `crossOrient η u` is $u^{\times,\eta}$
($u^\times$ for $\eta=0$, $\overline{u^\times}$ for $\eta=1$). `EffTriple d` is the carrier of
$\mathcal X_{\mathrm{eff}}$: two real components $u^0,u^1$ and a complex component $u^\times$. `effB Q η` and
`effBx Q` are the components $\mathcal B^\eta$ and $\mathcal B^\times$ of the real-trilinear map of eq. (1.9), term by
term, with the prefactors $2(2\pi)^{-2d}$ and $-i(2\pi)^{-2d}$. `IsMSSolution Q M δ ρ` says that each component of
$\rho$ is a continuous path in $W^{1,\infty}\cap W^{1,1}$ on $[0,\delta]$, that $\rho(0)=M$, and that
$\partial_t\rho=\mathcal B(\rho,\rho,\rho)$ at every $\xi\in\mathbb R^d$ and $t\in[0,\delta]$, with one-sided derivatives at
the endpoints. This is a solution of (MS) in $C([0,\delta],\mathcal X_{\mathrm{eff}})$; the library proves that it
is equivalent to the integral form of (MS) (`isMSSolutionLib_iff_integral`, through the translation of
[Paper/Bridge.lean](../WaveTurbulence/Paper/Bridge.lean)).

## 3. The statements that make the definitions meaningful

Some definitions contain a choice or a proof obligation. The statements they rely on are further comparator
targets: [WaveTurbulenceChallenge.lean](../WaveTurbulenceChallenge.lean) states them with `sorry`, and
[WaveTurbulenceSolution.lean](../WaveTurbulenceSolution.lean) proves them from the library. All sixteen targets,
Theorem 1.1 and the fifteen below, are listed in [comparator.json](../comparator.json).
- **Choices made by unique existence.** `existsUnique_fourierHat_eq_signedOperatorCoeff`: the quintic operator
  `signedOperator` is the unique element of the Wiener algebra with the prescribed Fourier coefficients.
  `WienerAlgebra.existsUnique_fourierHat_eq`: an absolutely summable family of coefficients is the coefficient
  family of exactly one element of the Wiener algebra (used by `Sobolev.ofCoeff`).
- **Algebraic structure.** `Torus.mFourierCoeff_add`, `Torus.mFourierCoeff_smul`, `Torus.mFourierCoeff_star`,
  `WienerAlgebra.fourierHat_conj`, `WienerAlgebra.fourierHat_add`, `WienerAlgebra.fourierHat_sub`,
  `WienerAlgebra.fourierHat_smul`: the Fourier coefficients are linear and commute with conjugation, which defines
  the vector-space structure and the conjugation of the Wiener algebra and of $H^s$.
- **Summability.** `summable_norm_and_tsum_norm_le`: coefficients with $\sum_k\langle k\rangle^{2s}|c_k|^2\lt\infty$ are
  absolutely summable, so $H^s$ lies in the Wiener algebra; `summable_and_tsum_signedOperator_le`: the
  coefficients of the quintic operator applied to elements of $H^s$ are summable, with a bound.
- **The norm of $H^s$.** `Sobolev.memℓp_weighted_iff`, `Sobolev.toEll2ₗ_injective`: the weighted $\ell^2$
  criterion, and the injectivity of the map that induces the norm.
- **Certificates.** `Sobolev.completeSpace`: $H^s$ is complete, so the integral in `IsQNLSSolution` is a genuine
  Bochner integral and not Lean's default value; `summable_signedOperatorSummand`: the convolution sums in
  `signedOperatorCoeff` converge.

## 4. Every statement of the paper

This section lists every statement of S. Zahedi, *Discrete wave turbulence for a coupled system of
quintic Schrödinger equations*, in the order of the paper, with the Lean declarations that formalize
it. Numbers are the printed numbers of the paper; an unnumbered item is cited through its enclosing
result or section, with a short description. A display inside a proof is listed with the declaration
that covers it: a lemma for that step, or the theorem whose proof contains it. "Another route" marks a
step that the Lean proof of the enclosing result replaces by a different argument.

**Conventions.** The paper works on the torus 𝕋_L^d = (ℝ/Lℤ)^d, with the lattice ℤ_L^d = (2π/L)ℤ^d, Lebesgue measure and Fourier coefficients normalized by L^{-d/2}. Statements whose note says *paper's convention* use this normalization: the torus `Torus d (L / (2 * π))`, the lattice `freq (L / (2 * π))` and the coefficients `fourierHatL`. Combinatorial statements (trees, couples, pairings, counting) and definitions on ℝ^d do not depend on the convention, with one exception: the library's cubic map `effTri` of the macroscopic system omits the factor (2π)^{-2d} of eq. (1.9), and so do the objects built from it, such as `msDiagField`, `IsMSSolutionLib` and `effCoeff`; the rescaling of [Paper/Bridge.lean](../WaveTurbulence/Paper/Bridge.lean) accounts for this factor. The other statements use the library's convention, the torus `Torus d L` = (ℝ/2πLℤ)^d with frequencies n/L and spatial measure (2π)^{-d} times Lebesgue measure: a statement about the library's box of size L is the paper's statement about the box of size 2πL, with the coefficients rescaled as in [Paper/Bridge.lean](../WaveTurbulence/Paper/Bridge.lean), and a printed condition L ≥ 1 appears as `1 ≤ 2 * π * L`, or as `1 ≤ L` at the box `L / (2 * π)` (Lemma 3.2). Declarations whose names end in `Lib`, such as `IsMSSolutionLib` and `mainTheoremLib`, are the library's forms of the paper's objects and results. When a Lean statement adds a hypothesis, proves more than the paper, or fixes a reading of the notation, the note says so briefly; [ERRATA-AND-DEVIATIONS.md](ERRATA-AND-DEVIATIONS.md) gives the details.

### Section 1. Introduction

| Paper | Lean | File | Note |
|---|---|---|---|
| Section 1.1, summary of the results (every d ≥ 1 and β > 0, well-posedness on [0, δε⁻¹], convergence rate, blow-up or decay) | `WaveTurbulence.mainTheorem`, `WaveTurbulence.example_mainTheorem_convergence` | [Paper/MainTheorem.lean](../WaveTurbulence/Paper/MainTheorem.lean), [Paper/ExampleWitness.lean](../WaveTurbulence/Paper/ExampleWitness.lean) | paper's convention; the content of Theorem 1.1 and Example 1.2 |
| Section 1.1, no symmetry, reality or zero-mode assumption on the vertex coefficients Q^η | `WaveTurbulence.mainTheorem` | [Paper/MainTheorem.lean](../WaveTurbulence/Paper/MainTheorem.lean) | paper's convention; Theorem 1.1 has no symmetry, reality or zero-mode hypothesis on Q |
| Section 1.2.1, the torus 𝕋_L^d, the lattice ℤ_L^d, Lebesgue measure | `WaveTurbulence.Torus`, `WaveTurbulence.Torus.freq`, `WaveTurbulence.fact_div_two_pi_pos` | [Torus.lean](../WaveTurbulence/Torus.lean), [Fourier.lean](../WaveTurbulence/Fourier.lean), [Paper/Statement.lean](../WaveTurbulence/Paper/Statement.lean) | definitions; 𝕋_L^d is `Torus d (L / (2 * π))`, ℤ_L^d is `freq (L / (2 * π))` |
| (qNLS), the microscopic system, d ≥ 1 | `WaveTurbulence.IsQNLSSolution` | [QNLSSystem.lean](../WaveTurbulence/QNLSSystem.lean) | definition, solutions in mild (Duhamel) form; at box L/(2π) it is the paper's system |
| eq. (1.1) (Fourier convention) | `WaveTurbulence.fourierHatL`, `WaveTurbulence.fourierHatL_eq`, `WaveTurbulence.Torus.hasSum_fourier_inversion` | [Paper/Statement.lean](../WaveTurbulence/Paper/Statement.lean), [Paper/Bridge.lean](../WaveTurbulence/Paper/Bridge.lean), [Fourier.lean](../WaveTurbulence/Fourier.lean) | paper's normalization L^{-d/2}; inversion through the library's formula |
| eq. (1.2) (Fourier coefficients of a product) | `WaveTurbulence.Torus.fourierHat_prod` | [FourierIdentities.lean](../WaveTurbulence/FourierIdentities.lean) | library convention at box L/(2π) |
| eq. (1.3) (the quintic nonlinearity in Fourier variables) | `WaveTurbulence.quinticCoeff`, `WaveTurbulence.signedOperatorCoeff` | [QNLSSystem.lean](../WaveTurbulence/QNLSSystem.lean), [SignedOperator.lean](../WaveTurbulence/SignedOperator.lean) | definitions; the same operator in both conventions |
| Section 1.2.1, Q^η ∈ L¹ ∩ W^{1,∞} | `WaveTurbulence.Multiplier`, `WaveTurbulence.mainTheorem` | [SignedOperator.lean](../WaveTurbulence/SignedOperator.lean), [Paper/MainTheorem.lean](../WaveTurbulence/Paper/MainTheorem.lean) | paper's convention; read as: bounded and continuous (`Multiplier`), integrable and Lipschitz (hypotheses of Theorem 1.1) |
| Section 1.2.1, μ_k^η, F^η = e^{-itΔ}f^η, η̄, correlations restricted to the event | `WaveTurbulence.Sobolev.expILaplacian`, `WaveTurbulence.fourierHatL` | [QNLSSystem.lean](../WaveTurbulence/QNLSSystem.lean), [Paper/Statement.lean](../WaveTurbulence/Paper/Statement.lean) | definitions; the expectations on the event are part (iii) of Theorem 1.1 |
| eq. (1.4) (the system in momentum space) | `WaveTurbulence.isQNLSSolution_iff_modewise` | [MainCharacterizations.lean](../WaveTurbulence/MainCharacterizations.lean) | library convention at box L/(2π); equivalent to (qNLS) |
| eq. (1.5) (resonance factor Ω) | `WaveTurbulence.resonanceFactor` | [SignedOperator.lean](../WaveTurbulence/SignedOperator.lean) | definition; library convention |
| eq. (1.6) (Gaussian initial data) and the assumptions on M | `WaveTurbulence.IsGaussianInitialData`, `WaveTurbulence.MemW1InfW11`, `WaveTurbulence.posSemidef_of_isGaussianInitialData`, `WaveTurbulence.hermitian_of_isGaussianInitialData` | [SignedIsserlis.lean](../WaveTurbulence/SignedIsserlis.lean), [SobolevW11.lean](../WaveTurbulence/SobolevW11.lean), [CovariancePSD.lean](../WaveTurbulence/CovariancePSD.lean), [LBAnalysis.lean](../WaveTurbulence/LBAnalysis.lean) | definitions; independence across k is mutual independence; Hermitian symmetry and positive semidefiniteness at lattice points are proved |
| eq. (1.7) (time scale T = ε⁻¹ with ε = L^{-1/β}) | `WaveTurbulence.mainTheorem` | [Paper/MainTheorem.lean](../WaveTurbulence/Paper/MainTheorem.lean) | paper's convention; in Theorem 1.1, for every β > 0, with δ independent of L |
| eq. (1.8) (coefficient slices ζ_{l,ι}^η) | `WaveTurbulence.msSlice`, `WaveTurbulence.signedMultiplier` | [MacroSystem.lean](../WaveTurbulence/MacroSystem.lean), [SignedOperator.lean](../WaveTurbulence/SignedOperator.lean) | definitions |
| Section 1.2.2, the space X_eff and u^{×,η} | `WaveTurbulence.EffTriple`, `WaveTurbulence.MemW1InfW11`, `WaveTurbulence.crossOrient` | [Paper/Statement.lean](../WaveTurbulence/Paper/Statement.lean), [SobolevW11.lean](../WaveTurbulence/SobolevW11.lean), [MacroSystem.lean](../WaveTurbulence/MacroSystem.lean) | definitions; membership in W^{1,∞} ∩ W^{1,1} is `MemW1InfW11` |
| eq. (1.9) (the cubic map 𝓑) | `WaveTurbulence.effB`, `WaveTurbulence.effBx`, `WaveTurbulence.effB_self_eq`, `WaveTurbulence.effBx_self_eq` | [Paper/Statement.lean](../WaveTurbulence/Paper/Statement.lean), [Paper/Bridge.lean](../WaveTurbulence/Paper/Bridge.lean) | definitions, paper's convention; they agree with the library's map on real diagonals |
| Section 1.2.2, supp 𝓑(u,v,w) ⊆ supp w | `WaveTurbulence.tsupport_effBTriple_subset`, `WaveTurbulence.support_effBTriple_subset` | [Paper/Support.lean](../WaveTurbulence/Paper/Support.lean) | paper's convention; for the closed and for the open support |
| Section 1.2.2, M = (M^{0,0}, M^{1,1}, M^{0,1}) ∈ X_eff | `WaveTurbulence.mainTheorem` | [Paper/MainTheorem.lean](../WaveTurbulence/Paper/MainTheorem.lean) | paper's convention; read as the hypothesis of Theorem 1.1 that M^{η,η} is real-valued |
| (MS), the macroscopic system | `WaveTurbulence.IsMSSolution`, `WaveTurbulence.isMSSolution_of_isMSSolutionLib`, `WaveTurbulence.isMSSolutionLib_of_isMSSolution` | [Paper/Statement.lean](../WaveTurbulence/Paper/Statement.lean), [Paper/Bridge.lean](../WaveTurbulence/Paper/Bridge.lean) | definition, paper's convention (pointwise in ξ); equivalent to the library's form |
| Section 1.2.2, unique local solution of (MS) in C([0,δ], X_eff) | `WaveTurbulence.mainTheorem`, `WaveTurbulence.IsMSSolution.unique` | [Paper/MainTheorem.lean](../WaveTurbulence/Paper/MainTheorem.lean), [Paper/Example.lean](../WaveTurbulence/Paper/Example.lean) | paper's convention; part (ii) of Theorem 1.1; uniqueness holds on every [0,δ] |
| Section 1.2.2, the lattice map 𝓑_L | `WaveTurbulence.latTri` | [ResonantDefs.lean](../WaveTurbulence/ResonantDefs.lean) | definition; library convention |
| Theorem 1.1 (main result), with eqs. (1.10)–(1.11) | `WaveTurbulence.Frozen.main_theorem`, `WaveTurbulence.mainTheorem`, `WaveTurbulence.mainTheoremLib` | [Frozen/MainTheorem.lean](../WaveTurbulence/Frozen/MainTheorem.lean), [Paper/MainTheorem.lean](../WaveTurbulence/Paper/MainTheorem.lean), [Paper/MainTheoremLib.lean](../WaveTurbulence/Paper/MainTheoremLib.lean) | paper's convention; `mainTheorem` proves `Frozen.main_theorem`, `mainTheoremLib` is the library-convention form; also proves that the event is measurable and the expectations exist |
| Example 1.2 (nonstationary effective dynamics) | `WaveTurbulence.example_effBTriple`, `WaveTurbulence.example_solution`, `WaveTurbulence.example_not_isMSSolution_one`, `WaveTurbulence.example_decay_neg_one`, `WaveTurbulence.example_mainTheorem_convergence` | [Paper/Example.lean](../WaveTurbulence/Paper/Example.lean), [Paper/ExampleWitness.lean](../WaveTurbulence/Paper/ExampleWitness.lean) | paper's convention; χ may be complex-valued; blow-up: no solution on [0,δ] for δ ≥ 1/24; decay: uniform convergence to 0; the last declaration applies Theorem 1.1 |
| eqs. (1.12)–(1.13) (finite-L correlations Γ_L) | `WaveTurbulence.heuristic_correlations` | [HeuristicCorrelations.lean](../WaveTurbulence/HeuristicCorrelations.lean) | library convention at box L/(2π); the correlations of G and of f agree |
| eq. (1.14) (rescaled interaction equation) | `WaveTurbulence.rescaled_interaction_equation` | [RescaledInteraction.lean](../WaveTurbulence/RescaledInteraction.lean) | library convention at box L/(2π) |

Not formal statements (heuristics and remarks without a claim; no Lean counterpart):

- Section 1.1, the remark on interactions of degree 2p+1
- eq. (1.15) (heuristic resonant dynamics)
- Section 1.2.4, the six resonant configurations and their intersections
- eq. (1.16) (the six resonant modes, heuristic)
- eq. (1.17) (heuristic equation for Γ_L^η)
- eq. (1.18) (heuristic equation for Γ_L^×)
- Section 1.2.4, the formal replacement of lattice sums by integrals
- Section 1.3 (ingredients of the proof)
- Section 1.3, the convention for the constant Λ (each Lean statement fixes its own order of quantifiers)
- Section 1.3, the paragraph "Lean formalization"

### Section 2. Feynman diagrams and couples

| Paper | Lean | File | Note |
|---|---|---|---|
| eq. (2.1) (Dyson series) | `WaveTurbulence.dysonCoeff`, `WaveTurbulence.existsUnique_isDysonSeries`, `WaveTurbulence.eq_dysonCoeff_iff` | [DysonSeries.lean](../WaveTurbulence/DysonSeries.lean) | definition, with existence, uniqueness and a characterization of the recursion |
| eq. (2.2) (Dyson ansatz F = F_{≤N} + v) | `WaveTurbulence.dysonTrunc` | [ResonantDefs.lean](../WaveTurbulence/ResonantDefs.lean) | definition of F_{≤N}; the remainder v is constructed in Proposition 3.26 |
| Section 2, the convention h^{η,+} = h^η, h^{η,−} = conj(h^η) | `WaveTurbulence.WienerAlgebra.signConjugate`, `WaveTurbulence.signedInitialDatum`, `WaveTurbulence.signedDysonCoeff` | [TreeExpansion.lean](../WaveTurbulence/TreeExpansion.lean), [DysonSeries.lean](../WaveTurbulence/DysonSeries.lean) | definitions |
| Definition 2.1 (the operators C_η^ι) | `WaveTurbulence.signedOperator`, `WaveTurbulence.signedOperatorCoeff`, `WaveTurbulence.fourierHat_signedOperator` | [SignedOperator.lean](../WaveTurbulence/SignedOperator.lean) | definition |
| eq. (2.3) (conjugation relation) | `WaveTurbulence.signedOperator_neg` | [SignedOperator.lean](../WaveTurbulence/SignedOperator.lean) |  |
| Definition 2.2 (signed and coloured 5-ary trees), eq. (2.4) | `WaveTurbulence.LabelledTree`, `WaveTurbulence.IsTree`, `WaveTurbulence.trees`, `WaveTurbulence.mem_trees_succ` | [Trees.lean](../WaveTurbulence/Trees.lean) | definition; ordered (plane) trees |
| Figure 2.1 (branching rule) | `WaveTurbulence.childSign`, `WaveTurbulence.childColour`, `WaveTurbulence.IsTree.sum_signAt_leaves` | [TreeFinset.lean](../WaveTurbulence/TreeFinset.lean), [SignRule.lean](../WaveTurbulence/SignRule.lean) | definitions; with the sign rule: the signs of the leaves below a vertex sum to its sign |
| Section 2.1, a tree with n nodes has 4n+1 leaves and 5n+1 vertices | `WaveTurbulence.IsTree.numLeaves_eq`, `WaveTurbulence.IsTree.numNodes_eq` | [Trees.lean](../WaveTurbulence/Trees.lean) |  |
| Section 2.1, the number of trees is at most 4·binom(5n+1, n) ≤ (40e)^{n+1} | `WaveTurbulence.card_trees_le` | [TreeCounting.lean](../WaveTurbulence/TreeCounting.lean) |  |
| Definition 2.3 (children, parent, parentality order) | `WaveTurbulence.LabelledTree.nodeLE`, `WaveTurbulence.Couple.nodeLE`, `WaveTurbulence.Couple.vtxLE`, `WaveTurbulence.Couple.children` | [CoupleTimeVolume.lean](../WaveTurbulence/CoupleTimeVolume.lean), [DegreeIdentities.lean](../WaveTurbulence/DegreeIdentities.lean) | definitions |
| Definition 2.4 (tree functionals 𝒥_T), eq. (2.5) | `WaveTurbulence.treeTerm`, `WaveTurbulence.treeTerm_node` | [TreeExpansion.lean](../WaveTurbulence/TreeExpansion.lean) | definition |
| Lemma 2.5 (Dyson tree representation), eq. (2.6) | `WaveTurbulence.signedDysonCoeff_eq_sum_treeTerm` | [DysonSeries.lean](../WaveTurbulence/DysonSeries.lean) |  |
| Definition 2.6 (decorations, momentum map K_T, 𝒟_k(T), Ω_𝔫^T, Q_𝔫^T), eq. (2.7) | `WaveTurbulence.Decoration`, `WaveTurbulence.Decorations`, `WaveTurbulence.nodeResonance`, `WaveTurbulence.nodeWeight` | [TreeDecorations.lean](../WaveTurbulence/TreeDecorations.lean) | definitions |
| Proposition 2.7 (Fourier representation of tree functionals), eq. (2.8); eq. (2.9) in its proof | `WaveTurbulence.fourierHat_treeTerm` | [FourierTreeFormula.lean](../WaveTurbulence/FourierTreeFormula.lean) |  |
| Remark 2.8, the initial modes vanish outside B_R(0) almost surely | `WaveTurbulence.elementary_properties_of_dyson_iterates` | [Paper/Section2.lean](../WaveTurbulence/Paper/Section2.lean) | balls read as closed, as in the support hypothesis on M |
| Remark 2.8, F̂_n is a polynomial of degree at most 4n+1 in the Gaussian data | `WaveTurbulence.ae_fourierHat_signedDysonCoeff_eq`, `WaveTurbulence.polyF_mem` | [DysonGaussianPoly.lean](../WaveTurbulence/DysonGaussianPoly.lean) | almost surely |
| Remark 2.8, supp F̂_n(t,·) ⊆ B_{(4n+1)R}(0) almost surely | `WaveTurbulence.elementary_properties_of_dyson_iterates`, `WaveTurbulence.fourierHat_signedDysonCoeff_eq_zero_of_lt` | [Paper/Section2.lean](../WaveTurbulence/Paper/Section2.lean) | closed balls |
| Remark 2.8, F_n^η(0) = 0 for n ≥ 1 | `WaveTurbulence.elementary_properties_of_dyson_iterates`, `WaveTurbulence.dysonCoeff_zero_time` | [Paper/Section2.lean](../WaveTurbulence/Paper/Section2.lean) | for every sample |
| Definition 2.9 (pairings, couples, 𝒞_{n,n'}) | `WaveTurbulence.Couple`, `WaveTurbulence.IsCouplingMap`, `WaveTurbulence.couples` | [Couples.lean](../WaveTurbulence/Couples.lean) | definitions |
| Definition 2.10 (couple decorations and momentum maps), eq. (2.10) | `WaveTurbulence.Couple.Decoration`, `WaveTurbulence.Couple.Decorations`, `WaveTurbulence.Couple.momentum`, `WaveTurbulence.Couple.momentumSpace` | [Couples.lean](../WaveTurbulence/Couples.lean), [CoupleObjects.lean](../WaveTurbulence/CoupleObjects.lean), [ChangeOfVariables.lean](../WaveTurbulence/ChangeOfVariables.lean) | definitions |
| Remark 2.11, K_C(ℓ) + K_C(σ(ℓ)) = 0 for every leaf ℓ | `WaveTurbulence.Couple.leafWave_add_leafWave_σ` | [Couples.lean](../WaveTurbulence/Couples.lean) |  |
| Remark 2.11, the momentum maps of the two roots add to zero | `WaveTurbulence.Couple.nodeWaveLeft_add_nodeWaveRight_root` | [Couples.lean](../WaveTurbulence/Couples.lean) |  |
| eq. (2.11) (a set of leaves has zero total momentum if and only if it is self-coupled) | `WaveTurbulence.Couple.sum_leafWave_eq_zero_iff` | [Couples.lean](../WaveTurbulence/Couples.lean) |  |
| Proposition 2.12 (couple representation of Dyson correlations), eqs. (2.12)–(2.14); eq. (2.15) in its proof | `WaveTurbulence.couple_expectation_identity` | [CoupleExpectation.lean](../WaveTurbulence/CoupleExpectation.lean) |  |
| eq. (2.16) (proof of Proposition 2.12: Wick's formula for the leaf product) | `WaveTurbulence.IsGaussianInitialData.integral_leafProd_mul`, `WaveTurbulence.wickWeight` | [CoupleExpectation.lean](../WaveTurbulence/CoupleExpectation.lean) |  |
| eq. (2.17) (proof of Proposition 2.12: decorations and pairings) | `WaveTurbulence.Couple.sum_decoFinset_wickWeight`, `WaveTurbulence.sum_trees_sum_signedCouplings_eq` | [CoupleExpectation.lean](../WaveTurbulence/CoupleExpectation.lean) |  |

### Section 3. Microscopic estimates and well-posedness

| Paper | Lean | File | Note |
|---|---|---|---|
| Definition 3.1 (compatible total orders 𝕄(𝒮)) | `WaveTurbulence.linExt`, `WaveTurbulence.Couple.compatibleOrders` | [OrderSimplex.lean](../WaveTurbulence/OrderSimplex.lean), [CoupleTimeVolume.lean](../WaveTurbulence/CoupleTimeVolume.lean) | definitions |
| Lemma 3.2 (elementary couple bound), eq. (3.1); eq. (3.2) in its proof | `WaveTurbulence.Frozen.elementary_couple_bound`, `WaveTurbulence.elementary_couple_bound` | [Frozen/ElementaryCoupleBound.lean](../WaveTurbulence/Frozen/ElementaryCoupleBound.lean), [ElementaryCoupleBound.lean](../WaveTurbulence/ElementaryCoupleBound.lean) | the paper's box size L ≥ 1, as `1 ≤ L` with the library's box `L / (2 * π)` |
| Lemma 3.2, proof: \|I_C(t)\| = \|𝕄(𝒩(C))\| tⁿ/n! | `WaveTurbulence.Couple.volume_timeDomain`, `WaveTurbulence.Couple.volume_real_timeDomain` | [CoupleTimeVolume.lean](../WaveTurbulence/CoupleTimeVolume.lean), [ElementaryCoupleBound.lean](../WaveTurbulence/ElementaryCoupleBound.lean) |  |
| Lemma 3.3 (resolvent identity); eq. (3.3) in its proof | `WaveTurbulence.resolvent_identity`, `WaveTurbulence.laplace_simplexRec` | [SimplexIntegral.lean](../WaveTurbulence/SimplexIntegral.lean), [SimplexLaplace.lean](../WaveTurbulence/SimplexLaplace.lean) | the second declaration is eq. (3.3) |
| Corollary 3.4 (contour representation), eqs. (3.4)–(3.5); eq. (3.6) in its proof | `WaveTurbulence.Couple.contour_representation` | [ContourRepresentation.lean](../WaveTurbulence/ContourRepresentation.lean) |  |
| eqs. (3.7)–(3.8) (decomposition over compatible orders, coefficients 𝒥_C^{<'}) | `WaveTurbulence.Couple.coupleTerm_eq_sum_orderedCoupleTerm`, `WaveTurbulence.Couple.orderedCoupleTerm` | [OrderedCoupleTerm.lean](../WaveTurbulence/OrderedCoupleTerm.lean) |  |
| eq. (3.9) (bound on 𝒥_C^{<'}) | `WaveTurbulence.Couple.norm_orderedCoupleTerm_le` | [CoupleMajorant.lean](../WaveTurbulence/CoupleMajorant.lean) |  |
| Proposition 3.5 (unimodular momentum coordinates): a basis 𝒩\_{<\_f}(C) of 2n(C)+1 vertices, every momentum map a signed combination of later basis maps | `WaveTurbulence.unimodular_momentum_coordinates` | [Paper/Section3Nodes.lean](../WaveTurbulence/Paper/Section3Nodes.lean) | the construction, which the paper cites, is formalized in full |
| Proposition 3.5: the change of coordinates is unimodular | `WaveTurbulence.unimodular_momentum_coordinates` | [Paper/Section3Nodes.lean](../WaveTurbulence/Paper/Section3Nodes.lean) |  |
| Proposition 3.5: exactly one root of C lies in 𝒩\_{<\_f}(C) | `WaveTurbulence.unimodular_momentum_coordinates` | [Paper/Section3Nodes.lean](../WaveTurbulence/Paper/Section3Nodes.lean) |  |
| Proposition 3.5: 0 ≤ j_𝔫 ≤ 4 | `WaveTurbulence.unimodular_momentum_coordinates` | [Paper/Section3Nodes.lean](../WaveTurbulence/Paper/Section3Nodes.lean) |  |
| eq. (3.10) (degree counting identity Σ j_𝔫 = 2n(C)) | `WaveTurbulence.unimodular_momentum_coordinates` | [Paper/Section3Nodes.lean](../WaveTurbulence/Paper/Section3Nodes.lean) |  |
| Definition 3.6 (resonant nodes), eq. (3.11) | `WaveTurbulence.IsResonantNode`, `WaveTurbulence.IsJResonantNode`, `WaveTurbulence.resonant_node_definition` | [Paper/Section3Nodes.lean](../WaveTurbulence/Paper/Section3Nodes.lean) | definitions; `resonant_node_definition` relates them to the library's resonant nodes |
| Remark 3.7 (resonance and self-coupling) | `WaveTurbulence.Couple.isResonant_iff_selfCoupled`, `WaveTurbulence.Couple.vtxSign_child_add_child_eq_zero` | [ResonantEquivalent.lean](../WaveTurbulence/ResonantEquivalent.lean) |  |
| Remark 3.8 (couple cardinality), eq. (3.12) | `WaveTurbulence.crude_couple_count`, `WaveTurbulence.natCard_couplingMaps_eq_factorial`, `WaveTurbulence.card_treePairs_le`, `WaveTurbulence.Couple.card_leaves` | [CouplingMapCount.lean](../WaveTurbulence/CouplingMapCount.lean) |  |
| Section 3.2, the order <\_f, the basis 𝒩\_{<\_f}(C) and the coordinate map I | `WaveTurbulence.Couple.edgeEnum`, `WaveTurbulence.Couple.freeSet`, `WaveTurbulence.Couple.coordMap_bijective`, `WaveTurbulence.Couple.coordMatrix_unimodular` | [CutRankCoordinates.lean](../WaveTurbulence/CutRankCoordinates.lean), [ChangeOfVariables.lean](../WaveTurbulence/ChangeOfVariables.lean), [CutRankExactCoords.lean](../WaveTurbulence/CutRankExactCoords.lean) | the library lists the left root before the right root; nothing below depends on this order |
| eq. (3.13) (node resolvent factor A_𝔫) | `WaveTurbulence.Couple.resolventFactor` | [CutRankExactDichotomy.lean](../WaveTurbulence/CutRankExactDichotomy.lean) | definition |
| eq. (3.14) (image of 𝒟_{k,R}(C) under I) | `WaveTurbulence.Couple.coordMapI_mem_fixed_output`, `WaveTurbulence.Couple.decCoords_mem_groupSet` | [PreambleCoordinates.lean](../WaveTurbulence/PreambleCoordinates.lean), [CutRankGroups.lean](../WaveTurbulence/CutRankGroups.lean) |  |
| eqs. (3.15)–(3.16) (expansion of the phase ω_𝔫, child momenta) | `WaveTurbulence.Couple.tailPhase_eq_quad`, `WaveTurbulence.Couple.signedNodeResonance_eq_quad`, `WaveTurbulence.Couple.phaseH_isSymm`, `WaveTurbulence.Couple.later_independent` | [CutRankExactStatement.lean](../WaveTurbulence/CutRankExactStatement.lean), [CutRankExactCoords.lean](../WaveTurbulence/CutRankExactCoords.lean) |  |
| Definition 3.9 (good and neutral nodes) | `WaveTurbulence.Couple.IsGoodAt`, `WaveTurbulence.Couple.IsNeutralAt` | [CutRankExactNeutral.lean](../WaveTurbulence/CutRankExactNeutral.lean) | definitions |
| Definition 3.10 (retained partner, selected neutral pairs) | `WaveTurbulence.Couple.partner`, `WaveTurbulence.Couple.partner_spec`, `WaveTurbulence.selectedPairs` | [CutRankLines.lean](../WaveTurbulence/CutRankLines.lean), [Paper/Section3Nodes.lean](../WaveTurbulence/Paper/Section3Nodes.lean) | definitions; the partner is defined through the coefficients of the coordinate change |
| eq. (3.17) (classifications b and the partition of 𝒟_{k,R}(C)) | `WaveTurbulence.Couple.pieceE` | [CutRankExactPiece.lean](../WaveTurbulence/CutRankExactPiece.lean) | definition |
| Lemma 3.11 (properties of neutral nodes) | `WaveTurbulence.properties_of_neutral_nodes` | [Paper/Section3Nodes.lean](../WaveTurbulence/Paper/Section3Nodes.lean) | a neutral node is one labelled neutral by b, with 𝒟^b_{k,R}(C) nonempty |
| eq. (3.18) (offspring Off(v), good degree g, cut rank r) | `WaveTurbulence.Couple.goodDeg`, `WaveTurbulence.Couple.realCutRank`, `WaveTurbulence.Couple.realCutRank_eq_cutRank` | [CutRankExactDichotomy.lean](../WaveTurbulence/CutRankExactDichotomy.lean), [CutRankRealRank.lean](../WaveTurbulence/CutRankRealRank.lean) | definitions |
| Lemma 3.12 (local resolvent bounds), eq. (3.19) | `WaveTurbulence.Frozen.local_resolvent_bounds`, `WaveTurbulence.local_resolvent_bounds` | [Frozen/LocalResolventBounds.lean](../WaveTurbulence/Frozen/LocalResolventBounds.lean), [Paper/Section3Resolvent.lean](../WaveTurbulence/Paper/Section3Resolvent.lean) | balls of radius ρn for every ρ > 0; sums over every finite set of lattice points |
| eq. (3.20) (proof of Lemma 3.12: uniform local bound) | `WaveTurbulence.local_resolvent_bounds`, `WaveTurbulence.Couple.neutral_node_bound_of_le` | [Paper/Section3Resolvent.lean](../WaveTurbulence/Paper/Section3Resolvent.lean), [CutRankNodeBounds.lean](../WaveTurbulence/CutRankNodeBounds.lean) | the first bound of Lemma 3.12 |
| eq. (3.21) (proof of Lemma 3.12: quadratic sublevel count) | `WaveTurbulence.card_quadratic_sublevel_le` | [SublevelCount.lean](../WaveTurbulence/SublevelCount.lean) |  |
| Lemma 3.12, proof: linear sublevel count | `WaveTurbulence.card_linear_sublevel_le` | [SublevelCount.lean](../WaveTurbulence/SublevelCount.lean) |  |
| eq. (3.22) (proof of Lemma 3.12: phase sublevel count) | `WaveTurbulence.good_node_bound_at`, `WaveTurbulence.good_node_boundE_at`, `WaveTurbulence.Couple.card_filter_le_lines` | [Paper/Section3Resolvent.lean](../WaveTurbulence/Paper/Section3Resolvent.lean), [CutRankCounting.lean](../WaveTurbulence/CutRankCounting.lean) | for balls with arbitrary centres |
| eq. (3.23) (proof of Lemma 3.12: dyadic estimate at good nodes) | `WaveTurbulence.local_resolvent_bounds`, `WaveTurbulence.sum_inv_norm_resolvent_pow_le` | [Paper/Section3Resolvent.lean](../WaveTurbulence/Paper/Section3Resolvent.lean), [DyadicResolvent.lean](../WaveTurbulence/DyadicResolvent.lean) | the second bound of Lemma 3.12 |
| Lemma 3.13 (global resolvent bound), eq. (3.24) | `WaveTurbulence.Frozen.weighted_cut_rank_estimate`, `WaveTurbulence.weighted_cut_rank_estimate` | [Frozen/WeightedCutRankEstimate.lean](../WaveTurbulence/Frozen/WeightedCutRankEstimate.lean), [Paper/Section3Resolvent.lean](../WaveTurbulence/Paper/Section3Resolvent.lean) | for every δ > 0 and L ≥ L₀(δ), where the paper asks for small δ |
| eq. (3.25) (proof of Lemma 3.13: classification indicator) | `WaveTurbulence.Couple.pieceFactorE` | [CutRankExactPiece.lean](../WaveTurbulence/CutRankExactPiece.lean) | definition |
| Lemma 3.13, proof: the iterated sums over the coordinates of the nodes | `WaveTurbulence.Couple.pieceE_sum_le_box`, `WaveTurbulence.Couple.pieceE_sum_pow_le`, `WaveTurbulence.sum_prod_le_of_triangular` | [CutRankExactPiece.lean](../WaveTurbulence/CutRankExactPiece.lean), [TriangularSum.lean](../WaveTurbulence/TriangularSum.lean) |  |
| eq. (3.26) (proof of Lemma 3.13: bound from the good nodes) | `WaveTurbulence.Couple.pieceE_holder`, `WaveTurbulence.Couple.good_boundE_le` | [CutRankExactPiece.lean](../WaveTurbulence/CutRankExactPiece.lean) |  |
| Lemma 3.13, proof: the maps G_S and K_C(𝔯_C) are linearly independent | `WaveTurbulence.Couple.sum_kcoeff`, `WaveTurbulence.Couple.sum_selRow`, `WaveTurbulence.Couple.mismatchRank_le` | [SignRule.lean](../WaveTurbulence/SignRule.lean), [CutRankMismatch.lean](../WaveTurbulence/CutRankMismatch.lean) |  |
| Lemma 3.13, proof: the volume bound in terms of the rank r | `WaveTurbulence.Couple.card_pieceE_le`, `WaveTurbulence.Couple.pieceE_le_mismatch` | [CutRankExactPiece.lean](../WaveTurbulence/CutRankExactPiece.lean) |  |
| Lemma 3.13, proof: combination of the two bounds | `WaveTurbulence.Couple.combine_bounds32` | [CutRankExactPiece.lean](../WaveTurbulence/CutRankExactPiece.lean) |  |
| Lemma 3.14 (counting of pairings), eq. (3.27) | `WaveTurbulence.Frozen.pairing_count_by_rank`, `WaveTurbulence.pairing_count_by_rank` | [Frozen/PairingCountByRank.lean](../WaveTurbulence/Frozen/PairingCountByRank.lean), [Paper/Section3Resolvent.lean](../WaveTurbulence/Paper/Section3Resolvent.lean) |  |
| Lemma 3.14, proof: laminarity and the class counts, eqs. (3.28)–(3.30) | `WaveTurbulence.Couple.card_patRank_eq_le'`, `WaveTurbulence.Couple.patRank_add_card_fixed`, `WaveTurbulence.card_few_nonfixed_le'`, `WaveTurbulence.Couple.card_repFun_eq_le` | [CutRankExactCount.lean](../WaveTurbulence/CutRankExactCount.lean), [PairingRank.lean](../WaveTurbulence/PairingRank.lean), [PairingCount.lean](../WaveTurbulence/PairingCount.lean) |  |
| Corollary 3.15 (characterization of fully resonant couples) | `WaveTurbulence.Frozen.fully_resonant_criterion`, `WaveTurbulence.fully_resonant_criterion` | [Frozen/FullyResonantCriterion.lean](../WaveTurbulence/Frozen/FullyResonantCriterion.lean), [Paper/Section3Resolvent.lean](../WaveTurbulence/Paper/Section3Resolvent.lean) |  |
| Section 3.2, the sets 𝒞_n and ℛ_n | `WaveTurbulence.coupleFinset`, `WaveTurbulence.Couple.resCount` | [CoupleObjects.lean](../WaveTurbulence/CoupleObjects.lean), [ResonantCount.lean](../WaveTurbulence/ResonantCount.lean) | definitions |
| Proposition 3.16 (summed couple estimate) | `WaveTurbulence.Frozen.summed_ordinary_couple_estimate`, `WaveTurbulence.summed_ordinary_couple_estimate` | [Frozen/SummedOrdinaryCoupleEstimate.lean](../WaveTurbulence/Frozen/SummedOrdinaryCoupleEstimate.lean), [Paper/Section3Dyson.lean](../WaveTurbulence/Paper/Section3Dyson.lean) | ν depends only on d and β |
| Proposition 3.16, eq. (3.31) (couples with a nonresonant node) | `WaveTurbulence.summed_ordinary_couple_estimate` | [Paper/Section3Dyson.lean](../WaveTurbulence/Paper/Section3Dyson.lean) | first conjunct |
| Proposition 3.16, eq. (3.32) (all couples) | `WaveTurbulence.summed_ordinary_couple_estimate` | [Paper/Section3Dyson.lean](../WaveTurbulence/Paper/Section3Dyson.lean) | second conjunct |
| Proposition 3.16, eq. (3.33) (second moments of the Dyson iterates) | `WaveTurbulence.summed_ordinary_couple_estimate` | [Paper/Section3Dyson.lean](../WaveTurbulence/Paper/Section3Dyson.lean) | third conjunct; also integrability |
| eqs. (3.34)–(3.35) (proof of Proposition 3.16: contour majorant) | `WaveTurbulence.Couple.norm_orderedCoupleTerm_le`, `WaveTurbulence.Couple.norm_orderedCoupleTerm_le_split` | [CoupleMajorant.lean](../WaveTurbulence/CoupleMajorant.lean), [CoupleSplit.lean](../WaveTurbulence/CoupleSplit.lean) |  |
| eq. (3.36) (proof of Proposition 3.16: small contour bound) | `WaveTurbulence.sum_class_nonres_le`, `WaveTurbulence.Couple.sum_couplingMaps_pattern_le`, `WaveTurbulence.series_small` | [SummedCoupleTrees.lean](../WaveTurbulence/SummedCoupleTrees.lean), [SummedCoupleCount.lean](../WaveTurbulence/SummedCoupleCount.lean), [SummedCoupleAsymptotics.lean](../WaveTurbulence/SummedCoupleAsymptotics.lean) | another route: the pairing count is applied after fixing the pattern of selected pairs |
| eq. (3.37) (proof of Proposition 3.16: large contour bound) | `WaveTurbulence.tailH_small`, `WaveTurbulence.lintegral_tail_le` | [SummedCoupleAsymptotics.lean](../WaveTurbulence/SummedCoupleAsymptotics.lean), [XiIntegrals.lean](../WaveTurbulence/XiIntegrals.lean) |  |
| eq. (3.38) (proof of Proposition 3.16: fully resonant couples) | `WaveTurbulence.Couple.norm_orderedCoupleTerm_le_resonant` | [CoupleCentral.lean](../WaveTurbulence/CoupleCentral.lean) |  |
| Proposition 3.16, proof: \|ℛ_n\| ≤ Λⁿ | `WaveTurbulence.resonant_couple_count` | [ResonantCount.lean](../WaveTurbulence/ResonantCount.lean) |  |
| eq. (3.39) (proof of Proposition 3.16: second moments as a sum over couples) | `WaveTurbulence.couple_expectation_identity`, `WaveTurbulence.dyson_second_moment_le` | [CoupleExpectation.lean](../WaveTurbulence/CoupleExpectation.lean), [SummedCoupleDyson.lean](../WaveTurbulence/SummedCoupleDyson.lean) |  |
| eq. (3.40) (the operator C̃^η) | `WaveTurbulence.Sobolev.tildeCX`, `WaveTurbulence.Sobolev.signedOperatorHs` | [HsSpaceOperators.lean](../WaveTurbulence/HsSpaceOperators.lean), [HsSpace.lean](../WaveTurbulence/HsSpace.lean) | definitions |
| eq. (3.41) (ℓ¹ norm of the Fourier coefficients bounded by the H^s norm) | `WaveTurbulence.Sobolev.exists_tsum_norm_fourierHat_le` | [HsSpace.lean](../WaveTurbulence/HsSpace.lean) | adds L ≥ 1 |
| eq. (3.42) (H^s bound on C̃^η) | `WaveTurbulence.Sobolev.exists_norm_signedOperatorHs_le` | [HsSpace.lean](../WaveTurbulence/HsSpace.lean) | adds L ≥ 1 |
| Corollary 3.17 (Dyson Sobolev bounds), eq. (3.43) | `WaveTurbulence.Frozen.dyson_sobolev_bounds`, `WaveTurbulence.dyson_sobolev_bounds` | [Frozen/DysonSobolevBounds.lean](../WaveTurbulence/Frozen/DysonSobolevBounds.lean), [Paper/Section3Dyson.lean](../WaveTurbulence/Paper/Section3Dyson.lean) | δ₀ independent of s and A |
| eq. (3.44) (proof of Corollary 3.17: moments at fixed time) | `WaveTurbulence.dyson_fixed_time_sobolev_moment` | [Paper/Section3Dyson.lean](../WaveTurbulence/Paper/Section3Dyson.lean) | for 2 ≤ p ≤ 8 and every s |
| Corollary 3.17, proof: the case n = 0 | `WaveTurbulence.measure_bad_zero_le` | [DysonSobolev.lean](../WaveTurbulence/DysonSobolev.lean) |  |
| eq. (3.45) (proof of Corollary 3.17: moments uniform in time) | `WaveTurbulence.measure_bad_succ_le`, `WaveTurbulence.exists_sup_mode_bound`, `WaveTurbulence.dysonHighProbabilityEstimate` | [DysonSobolev.lean](../WaveTurbulence/DysonSobolev.lean), [DysonModeSup.lean](../WaveTurbulence/DysonModeSup.lean) | another route: moments of the time derivatives of the Dyson iterates |
| Corollary 3.17, proof: the union bound | `WaveTurbulence.union_count_le`, `WaveTurbulence.measure_exists_le` | [DysonSobolev.lean](../WaveTurbulence/DysonSobolev.lean) |  |
| eq. (3.46) (equation for the remainder v) | `WaveTurbulence.flower_decomposition_iff`, `WaveTurbulence.isIPSolutionX_add_iff` | [FlowerDecomposition.lean](../WaveTurbulence/FlowerDecomposition.lean), [FlowerXBridge.lean](../WaveTurbulence/FlowerXBridge.lean) | proved as an equivalence |
| eq. (3.47) (the terms 𝒲, 𝓛, 𝓡) | `WaveTurbulence.flowerForcingX`, `WaveTurbulence.flowerLinearX`, `WaveTurbulence.flowerRemainderX` | [FlowerX.lean](../WaveTurbulence/FlowerX.lean) | definitions |
| Definition 3.18 (flower trees), eq. (3.48) | `WaveTurbulence.FlowerTree` | [FlowerTrees.lean](../WaveTurbulence/FlowerTrees.lean) | definition |
| Definition 3.19 (flower tree functionals 𝒥_T^𝔣), eq. (3.49) | `WaveTurbulence.flowerTerm` | [FlowerTrees.lean](../WaveTurbulence/FlowerTrees.lean) | definition |
| Proposition 3.20 (flower tree operator representation), eq. (3.50); eq. (3.51) in its proof | `WaveTurbulence.signedFlowerIterate_eq_sum` | [FlowerExpansion.lean](../WaveTurbulence/FlowerExpansion.lean) |  |
| Section 3.4, n(T), 𝒟_{k,k_𝔣}(T) and I_T(t,t_𝔣) | `WaveTurbulence.FlowerTree.decorationsEquivSigma`, `WaveTurbulence.LabelledTree.pinnedTimeDomain` | [FlowerTrees.lean](../WaveTurbulence/FlowerTrees.lean) | definitions |
| Proposition 3.21 (flower kernel representation), eqs. (3.52)–(3.53) | `WaveTurbulence.fourierHat_flowerTerm`, `WaveTurbulence.FlowerTree.kernel` | [FlowerFourier.lean](../WaveTurbulence/FlowerFourier.lean), [FlowerTrees.lean](../WaveTurbulence/FlowerTrees.lean) |  |
| eq. (3.54) (flower trees by number of leaves) | `WaveTurbulence.flowerTreesLeaves`, `WaveTurbulence.flowerTreesLeavesSC` | [FlowerTrees.lean](../WaveTurbulence/FlowerTrees.lean) | definitions |
| eqs. (3.55)–(3.56) (kernel expansion of 𝓛^m, kernel sums 𝒴) | `WaveTurbulence.fourierHat_signedFlowerIterate_macro`, `WaveTurbulence.flowerKernelSum` | [FlowerFourier.lean](../WaveTurbulence/FlowerFourier.lean), [FlowerTrees.lean](../WaveTurbulence/FlowerTrees.lean) |  |
| Definition 3.22 (flower couples), eq. (3.57) | `WaveTurbulence.FlowerCouple`, `WaveTurbulence.flowerCoupleFinset` | [FlowerTrees.lean](../WaveTurbulence/FlowerTrees.lean) | definitions |
| Proposition 3.23 (flower couple representation), eqs. (3.58)–(3.59) | `WaveTurbulence.flowerCoupleDecomposition`, `WaveTurbulence.FlowerCouple.kernel` | [FlowerCoupleRepresentation.lean](../WaveTurbulence/FlowerCoupleRepresentation.lean), [FlowerCouples.lean](../WaveTurbulence/FlowerCouples.lean) | also integrability |
| eqs. (3.60)–(3.61) (proof of Proposition 3.23: Wick expansion, decorations) | `WaveTurbulence.flowerCoupleDecomposition` | [FlowerCoupleRepresentation.lean](../WaveTurbulence/FlowerCoupleRepresentation.lean) |  |
| eq. (3.62) (the envelope 𝔮) | `WaveTurbulence.flowerEnv` | [FlowerEnvelope.lean](../WaveTurbulence/FlowerEnvelope.lean) | definition |
| Proposition 3.24 (flower-kernel estimate), eq. (3.63) | `WaveTurbulence.Frozen.flower_kernel_estimate`, `WaveTurbulence.flower_kernel_estimate` | [Frozen/FlowerKernelEstimate.lean](../WaveTurbulence/Frozen/FlowerKernelEstimate.lean), [Paper/Section3Operator.lean](../WaveTurbulence/Paper/Section3Operator.lean) | uniform in N |
| Proposition 3.24, proof: eqs. (3.64)–(3.68) | `WaveTurbulence.flowerKernel_pinned_bound`, `WaveTurbulence.flowerKernel_envelope_bound`, `WaveTurbulence.flowerKernelSum_second_moments` | [FlowerKernelEstimates.lean](../WaveTurbulence/FlowerKernelEstimates.lean), [FlowerMoments.lean](../WaveTurbulence/FlowerMoments.lean) | another route: weighted bounds on the flower-couple kernels and their second moments |
| Proposition 3.24, proof: L^{-d} Σ_z 𝔮(z)^P ≤ Λ with P = 6d+2 | `WaveTurbulence.lattice_flowerEnv_bound` | [FlowerEnvelope.lean](../WaveTurbulence/FlowerEnvelope.lean) | stated with the exponent 5d+2; 6d+2 follows since 𝔮 is bounded |
| Proposition 3.24, proof: the P-th moment bound, using that 𝒴 vanishes for \|k − k_𝔣\| > nR | `WaveTurbulence.flowerKernel_lintegral_rpow_iSup_le`, `WaveTurbulence.flowerKernel_majorant_moment` | [FlowerHigherMoments.lean](../WaveTurbulence/FlowerHigherMoments.lean), [FlowerMajorantMoments.lean](../WaveTurbulence/FlowerMajorantMoments.lean) | general moment lemmas used for this step |
| Section 3.5, 𝒳 = C([0,δε⁻¹], H^s), I_m^N, the maximum norm on 𝒳² | `WaveTurbulence.PathPair`, `WaveTurbulence.Sobolev` | [HsSpaceOperators.lean](../WaveTurbulence/HsSpaceOperators.lean), [HsSpace.lean](../WaveTurbulence/HsSpace.lean) | definitions |
| Proposition 3.25 (bounds on the powers of the linear operator), eq. (3.69) | `WaveTurbulence.Frozen.linear_operator_power_estimates`, `WaveTurbulence.linear_operator_power_estimates` | [Frozen/LinearOperatorPowerEstimates.lean](../WaveTurbulence/Frozen/LinearOperatorPowerEstimates.lean), [Paper/Section3Operator.lean](../WaveTurbulence/Paper/Section3Operator.lean) | δ₀ independent of A and N |
| Proposition 3.25, proof: eqs. (3.70)–(3.75) | `WaveTurbulence.normEstimatesOnOperator` | [Paper/Flower.lean](../WaveTurbulence/Paper/Flower.lean) | another route (Schur test); it gives the smaller power L^{d+(2d+A+2)/(5d+2)} |
| Proposition 3.26 (microscopic well-posedness), eq. (3.76) | `WaveTurbulence.Frozen.microscopic_contraction_proposition`, `WaveTurbulence.microscopic_contraction_proposition` | [Frozen/MicroscopicContractionProposition.lean](../WaveTurbulence/Frozen/MicroscopicContractionProposition.lean), [Paper/Section3Operator.lean](../WaveTurbulence/Paper/Section3Operator.lean) | N and α̃ = 8d+4A+14 explicit; δ₀ independent of A; the event is measurable; the paper's constant Λ, unused in the statement, is omitted |
| Proposition 3.26, proof: the choice α̃ = 8d+4A+14 and N | `WaveTurbulence.microscopic_contraction_proposition` | [Paper/Section3Operator.lean](../WaveTurbulence/Paper/Section3Operator.lean) | part of the statement |
| eq. (3.77) (proof of Proposition 3.26: input estimates) | `WaveTurbulence.microscopic_contraction_proposition`, `WaveTurbulence.flowerContraction_good_event` | [Paper/Section3Operator.lean](../WaveTurbulence/Paper/Section3Operator.lean), [FlowerContractionProof.lean](../WaveTurbulence/FlowerContractionProof.lean) | the event of Corollary 3.17 and Proposition 3.25 with A+2 in place of A |
| eq. (3.78) (proof of Proposition 3.26: inverse of Id − 𝓛) | `WaveTurbulence.isUnit_one_sub_of_norm_pow_lt_one` | [NeumannInverse.lean](../WaveTurbulence/NeumannInverse.lean) |  |
| eq. (3.79) (proof of Proposition 3.26: source bound) | `WaveTurbulence.norm_flowerForcingX_le` | [FlowerContraction.lean](../WaveTurbulence/FlowerContraction.lean) |  |
| eq. (3.80) (proof of Proposition 3.26: truncated Dyson series) | `WaveTurbulence.norm_dysonPartialSumX_le` | [FlowerContraction.lean](../WaveTurbulence/FlowerContraction.lean) |  |
| Proposition 3.26, proof: Lipschitz bound for 𝓡 | `WaveTurbulence.norm_flowerRemainderX_sub_le` | [FlowerContraction.lean](../WaveTurbulence/FlowerContraction.lean) |  |
| eqs. (3.81)–(3.82) (proof of Proposition 3.26: contraction and invariance of the ball) | `WaveTurbulence.flowerContraction_numerics`, `WaveTurbulence.flowerContraction_core` | [FlowerContractionProof.lean](../WaveTurbulence/FlowerContractionProof.lean), [FlowerContraction.lean](../WaveTurbulence/FlowerContraction.lean) |  |
| Proposition 3.26, proof: uniqueness by Grönwall's inequality | `WaveTurbulence.isIPSolutionX_add_iff`, `WaveTurbulence.le_mul_exp_of_le_add_integral` | [FlowerXBridge.lean](../WaveTurbulence/FlowerXBridge.lean), [IntegralGronwall.lean](../WaveTurbulence/IntegralGronwall.lean) |  |

Not formal statements (heuristics and remarks without a claim; no Lean counterpart):

- Figure 3.1 (an example of a flower tree)

### Section 4. Well-posedness of the effective system

| Paper | Lean | File | Note |
|---|---|---|---|
| eq. (4.1) (cubic bound on 𝓑) | `WaveTurbulence.effective_cubic_norm_bound`, `WaveTurbulence.effL1Norm`, `WaveTurbulence.exists_norm_effTri_le` | [Paper/Section4CubicNorm.lean](../WaveTurbulence/Paper/Section4CubicNorm.lean), [EffectiveTrilinear.lean](../WaveTurbulence/EffectiveTrilinear.lean) | ‖u‖_{(L¹)³} is the maximum of the three L¹ norms; Λ = 12(B_Q + dK) for a bound B_Q on \|Q^η\| and a Lipschitz constant K; proved on B³, the space X_eff without the reality of u⁰, u¹ |
| eq. (4.2) (fixed-point form of (MS)) | `WaveTurbulence.isMSSolutionLib_iff_integral` | [MainCharacterizations.lean](../WaveTurbulence/MainCharacterizations.lean) | equivalent to (MS) in the library's form |
| eq. (4.3) (Taylor coefficients ρ_n) | `WaveTurbulence.effCoeff` | [EffectiveCoeff.lean](../WaveTurbulence/EffectiveCoeff.lean) | definition |
| eq. (4.4) (ternary Catalan numbers c_n) | `WaveTurbulence.ternCatalan_eq_choose`, `WaveTurbulence.ternary_catalan_recursion`, `WaveTurbulence.ternCatalan_le` | [TernaryCatalanClosed.lean](../WaveTurbulence/TernaryCatalanClosed.lean), [TernaryCatalan.lean](../WaveTurbulence/TernaryCatalan.lean) |  |
| Proposition 4.1 (effective well-posedness and Taylor expansion), eqs. (4.5)–(4.6) | `WaveTurbulence.Frozen.effective_well_posedness_and_taylor_expansion`, `WaveTurbulence.effective_well_posedness_and_taylor_expansion` | [Frozen/EffectiveWellPosednessAndTaylorExpansion.lean](../WaveTurbulence/Frozen/EffectiveWellPosednessAndTaylorExpansion.lean), [Paper/Section4.lean](../WaveTurbulence/Paper/Section4.lean) | supports in the closed ball |

### Section 5. Resonant couples and the large-box limit

| Paper | Lean | File | Note |
|---|---|---|---|
| Lemma 5.1 (properties of resonant nodes) | `WaveTurbulence.properties_of_resonant_nodes` | [Paper/Section5Resonant.lean](../WaveTurbulence/Paper/Section5Resonant.lean) |  |
| Section 5.1, the sets Res_n(ι,η,η') of fully resonant couples | `WaveTurbulence.resonantFinset`, `WaveTurbulence.mem_resonantFinset_iff` | [ResonantDefs.lean](../WaveTurbulence/ResonantDefs.lean), [Paper/Section3Nodes.lean](../WaveTurbulence/Paper/Section3Nodes.lean) | definition |
| Lemma 5.2 (decomposition into resonant subcouples), eq. (5.1), Figure 5.1 | `WaveTurbulence.resonant_subcouple_decomposition` | [Paper/Section5Resonant.lean](../WaveTurbulence/Paper/Section5Resonant.lean) | also: the configuration and the three subcouples are unique, and gluing them gives C |
| Section 5.1, the choice of 𝔫_* as the last node for <' | `WaveTurbulence.Couple.SideIsNode` | [ResonantDefs.lean](../WaveTurbulence/ResonantDefs.lean) | definition |
| eq. (5.2) (time-independent coefficient 𝒥̃_C) | `WaveTurbulence.Couple.resCoeff` | [ResonantDefs.lean](../WaveTurbulence/ResonantDefs.lean) | definition |
| Lemma 5.3 (resonant decoration factorization), eqs. (5.3)–(5.5) | `WaveTurbulence.resonant_decoration_factorization` | [Paper/Section5Resonant.lean](../WaveTurbulence/Paper/Section5Resonant.lean) |  |
| eq. (5.6) (proof of Lemma 5.3: splitting of the decorations) | `WaveTurbulence.resonant_decoration_factorization_core` | [ResonantVolume.lean](../WaveTurbulence/ResonantVolume.lean) |  |
| eq. (5.7) (resonant coefficient sums ρ_{L,n}) | `WaveTurbulence.resonantCoeff` | [ResonantDefs.lean](../WaveTurbulence/ResonantDefs.lean) | definition |
| Section 5.2, reversal of all signs and exchange of the two trees | `WaveTurbulence.Couple.coupleTerm_reflect`, `WaveTurbulence.Couple.coupleTerm_swap`, `WaveTurbulence.Couple.mem_resonantFinset_reflect`, `WaveTurbulence.Couple.mem_resonantFinset_swap_of` | [ResonantSymmetry.lean](../WaveTurbulence/ResonantSymmetry.lean) |  |
| eq. (5.8) (reflection identities) and the realness of ρ_{L,n}^{(η,η),+} | `WaveTurbulence.resonant_signed_reflection_identities` | [Paper/Section5Resonant.lean](../WaveTurbulence/Paper/Section5Resonant.lean) | assumes M Hermitian at the lattice points, which follows from (1.6) |
| Section 5.2, the triple ρ_{L,n} and the map 𝓑_L | `WaveTurbulence.resTriple`, `WaveTurbulence.latTri` | [ResonantDefs.lean](../WaveTurbulence/ResonantDefs.lean) | definitions |
| Proposition 5.4 (discrete cubic recursion), eqs. (5.9)–(5.10) | `WaveTurbulence.Frozen.resonant_discrete_cubic_recursion`, `WaveTurbulence.resonant_discrete_cubic_recursion` | [Frozen/ResonantDiscreteCubicRecursion.lean](../WaveTurbulence/Frozen/ResonantDiscreteCubicRecursion.lean), [Paper/Section5Resonant.lean](../WaveTurbulence/Paper/Section5Resonant.lean) | assumes M Hermitian at the lattice points, which follows from (1.6) |
| eq. (5.11) and its converse (proof of Proposition 5.4) | `WaveTurbulence.sum_side_resonantFinset`, `WaveTurbulence.signed_resonant_recursion`, `WaveTurbulence.all_types_of_resonant_nodes_glue` | [ResonantRecursion.lean](../WaveTurbulence/ResonantRecursion.lean), [ResonantGlue.lean](../WaveTurbulence/ResonantGlue.lean) |  |
| Proposition 5.5 (order-by-order convergence), eqs. (5.12)–(5.13) | `WaveTurbulence.Frozen.order_by_order_convergence`, `WaveTurbulence.order_by_order_convergence` | [Frozen/OrderByOrderConvergence.lean](../WaveTurbulence/Frozen/OrderByOrderConvergence.lean), [Paper/Section5Convergence.lean](../WaveTurbulence/Paper/Section5Convergence.lean) | ν depends only on d and β; (5.12) assumes M Hermitian at the lattice points |
| eq. (5.14) (proof of Proposition 5.5: bound on 𝓑_L) | `WaveTurbulence.latBound_latTri_of_le` | [ResonantDiscreteC.lean](../WaveTurbulence/ResonantDiscreteC.lean) | every box size L ≥ L₀ > 0, so every L ≥ 1 of the paper |
| Proposition 5.5, proof: gradient bound on the slices ζ and eq. (5.15) | `WaveTurbulence.order_by_order_cubic_quadrature_error`, `WaveTurbulence.effRestrict` | [Paper/Section5Quadrature.lean](../WaveTurbulence/Paper/Section5Quadrature.lean) | adds L ≥ 1 |
| eq. (5.16) (proof of Theorem 1.1: the contribution of the remainder v on the event) | `WaveTurbulence.mainTheoremLib`, `WaveTurbulence.weighted_mode_error_le`, `WaveTurbulence.lb_cov_error` | [Paper/MainTheoremLib.lean](../WaveTurbulence/Paper/MainTheoremLib.lean), [LBAnalysis.lean](../WaveTurbulence/LBAnalysis.lean) | another route: an estimate at each mode |
| eq. (5.17) (proof of Theorem 1.1: the exceptional event) | `WaveTurbulence.mainTheoremLib`, `WaveTurbulence.lb_cov_error`, `WaveTurbulence.lb_L4_truncated` | [Paper/MainTheoremLib.lean](../WaveTurbulence/Paper/MainTheoremLib.lean), [LBAnalysis.lean](../WaveTurbulence/LBAnalysis.lean) | another route: fourth moments at each mode |
| eq. (5.18) (proof of Theorem 1.1: truncation of the Dyson series) | `WaveTurbulence.mainTheoremLib`, `WaveTurbulence.lb_nonresonant_reduction_exp` | [Paper/MainTheoremLib.lean](../WaveTurbulence/Paper/MainTheoremLib.lean), [LBAnalysis.lean](../WaveTurbulence/LBAnalysis.lean) |  |
| eq. (5.19) (proof of Theorem 1.1: the summed correlations) | `WaveTurbulence.mainTheoremLib`, `WaveTurbulence.lb_discrete_continuum`, `WaveTurbulence.order_by_order_convergence` | [Paper/MainTheoremLib.lean](../WaveTurbulence/Paper/MainTheoremLib.lean), [LBContinuumLimit.lean](../WaveTurbulence/LBContinuumLimit.lean), [Paper/Section5Convergence.lean](../WaveTurbulence/Paper/Section5Convergence.lean) | another route: the truncated resonant sums are compared directly with the solution of (MS) |
| eq. (5.20) (proof of Theorem 1.1: truncation of the Taylor expansion) | `WaveTurbulence.effective_well_posedness_and_taylor_expansion`, `WaveTurbulence.hasSum_effCoeff` | [Paper/Section4.lean](../WaveTurbulence/Paper/Section4.lean), [EffectiveCoeff.lean](../WaveTurbulence/EffectiveCoeff.lean) | from the tail bound (4.6) |
| Section 5.4, conclusion: the rate L^{-ν_A} | `WaveTurbulence.mainTheorem`, `WaveTurbulence.mainTheoremLib` | [Paper/MainTheorem.lean](../WaveTurbulence/Paper/MainTheorem.lean), [Paper/MainTheoremLib.lean](../WaveTurbulence/Paper/MainTheoremLib.lean) | `mainTheorem` in the paper's convention, `mainTheoremLib` in the library's; ν depends on d, β and A |

Not formal statements (heuristics and remarks without a claim; no Lean counterpart):

- Section 5.1, opening remark: couples with a nonresonant node are negligible (made quantitative by eq. (3.31))
- Section 5.2, the ternary-tree picture and Figure 5.2

### Appendix A. Preliminary lemmas

| Paper | Lean | File | Note |
|---|---|---|---|
| Lemma A.1 (Isserlis' theorem), eq. (A.1) | `WaveTurbulence.IsGaussianInitialData.isserlis_signed`, `WaveTurbulence.isserlis_odd` | [SignedIsserlis.lean](../WaveTurbulence/SignedIsserlis.lean), [Paper/Appendix.lean](../WaveTurbulence/Paper/Appendix.lean) | paper's convention: stated for every box size, with the data of (1.6); the odd case is `isserlis_odd` |
| Lemma A.2 (Gaussian hypercontractivity), eqs. (A.2)–(A.3) | `WaveTurbulence.gaussian_hypercontractivity` | [Paper/Appendix.lean](../WaveTurbulence/Paper/Appendix.lean) | jointly Gaussian centred family; real p ≥ 2; also proves E\|X\|^p < ∞ |
| Lemma A.3 (uniform coordinate-slice sampling), eq. (A.4) | `WaveTurbulence.uniform_coordinate_slice_sampling`, `WaveTurbulence.slicePoint` | [Paper/Appendix.lean](../WaveTurbulence/Paper/Appendix.lean) | paper's lattice; ‖F‖_{W^{1,∞}} is a common bound on F and its Lipschitz constant; also proves summability |
| Lemma A.4, eq. (A.5) (large-box quadrature estimate) | `WaveTurbulence.large_box_quadrature` | [Paper/Appendix.lean](../WaveTurbulence/Paper/Appendix.lean) | paper's lattice; f vanishes outside the product of closed balls; ‖∇f‖_∞ is the Lipschitz constant; also proves summability |
