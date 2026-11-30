# Discrete wave turbulence for a coupled system of quintic Schrödinger equations, in Lean

[![Build and verify](https://github.com/shayan1506/Discrete-Wave-Turbulence-Formalization/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/shayan1506/Discrete-Wave-Turbulence-Formalization/actions/workflows/build.yml)
[![Comparators](https://github.com/shayan1506/Discrete-Wave-Turbulence-Formalization/actions/workflows/comparators.yml/badge.svg?branch=main)](https://github.com/shayan1506/Discrete-Wave-Turbulence-Formalization/actions/workflows/comparators.yml)

A complete Lean 4 and Mathlib formalization of

> S. Zahedi, *Discrete wave turbulence for a coupled system of quintic Schrödinger equations*, 2026
> ([docs/paper.pdf](docs/paper.pdf); [arXiv:2603.02393v2](https://arxiv.org/abs/2603.02393v2)).

Statement and equation numbers are those of the paper as included in this repository,
[docs/paper.pdf](docs/paper.pdf).

The paper studies a pair of quintic Schrödinger equations on the periodic box
$\mathbb T_L^d=(\mathbb R/L\mathbb Z)^d$, in every dimension $d\ge1$,

$$(i\partial_t+\Delta)f^0=\epsilon\thinspace Q^0\bigl(f^0,\overline{f^0},\overline{f^0},f^1,f^1\bigr),\qquad
(i\partial_t+\Delta)f^1=\epsilon\thinspace Q^1\bigl(f^1,\overline{f^1},\overline{f^1},f^0,f^0\bigr),$$

where $Q^0,Q^1$ are quintic Fourier multipliers. The initial data are Gaussian: their Fourier modes are
independent across frequencies, with a $2\times2$ covariance $M$ that may correlate the two colours. In the
scaling $\epsilon=L^{-1/\beta}$ with $\beta\in(0,\infty)$, the paper proves that up to times of order
$\delta\epsilon^{-1}$ the second moments of the Fourier modes converge, as $L\to\infty$ and at a polynomial
rate, to the solution of a cubic macroscopic system (MS) driven by exact resonances. This repository proves the
paper's theorem in Lean, from Mathlib alone:

- **Theorem 1.1** (`main_theorem`). There is $\delta\gt0$, independent of $L$, such that (MS) has a unique
  solution $\rho\in C([0,\delta],\mathcal X_{\mathrm{eff}})$; for every $A\gt2d$ and every large $L$, the
  microscopic system has a unique solution in $C([0,\delta\epsilon^{-1}],H^s)^2$ on an event of probability at
  least $1-L^{-A}$; and the weighted covariance errors are at most $\Lambda L^{-\nu(A)}$, uniformly in time and
  frequency.
- **Every other result of the paper** (Sections 2–5 and the appendix), including Example 1.2, in which the
  macroscopic system is solved explicitly and its solution blows up in finite time or decays to zero.

No result is assumed from the literature. The library contains no `sorry` and uses only Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`). It has about 73,000 lines of Lean in 232 files. It builds on Mathlib
alone, and the author knows of no other formalization of the paper's results.

## Mathematical context

Wave turbulence theory describes the statistics of many weakly interacting waves in a large box; S. Nazarenko's
*Wave Turbulence* (Springer, 2011) is a general account. A central mathematical question is when a macroscopic
system for the correlations can be derived rigorously from a nonlinear dispersive equation with random initial
data. For the cubic nonlinear Schrödinger equation it has been studied extensively, from the work of Lukkarinen and
Spohn (Invent. Math., 2011) to the derivations of the wave kinetic equation by Buckmaster, Germain, Hani and Shatah
(Invent. Math., 2021), Collot and Germain (Comm. Pure Appl. Math., 2025) and Deng and Hani (Invent. Math., 2023).
The paper works in the regime of discrete wave turbulence, in which exact resonances dominate quasi-resonances
(Kartashova, Phys. Rev. Lett., 2007; L'vov and Nazarenko, Phys. Rev. E, 2010), for a coupled quintic system that
need not conserve mass, and it takes the limits $L\to\infty$ and $\epsilon\to0$ simultaneously. Its introduction
surveys the literature. The result is addressed to researchers in mathematical physics, nonlinear dispersive
equations and wave turbulence.

## Acknowledgments

The author thanks his supervisor, Scott Armstrong, for helpful suggestions on the forthcoming revision of this work. Armstrong’s publicly available [skill files](https://github.com/scottnarmstrong/LeanAutoformalizationSkills) facilitated an efficient and interactive Lean formalization process; see also his [accompanying blog post](https://www.scottnarmstrong.com/2026/10/autoformalization-is-now-very-easy/) for further instructions.

## Main result

The theorem is in its own file, [`WaveTurbulence/Frozen/MainTheorem.lean`](WaveTurbulence/Frozen/MainTheorem.lean),
in the namespace `WaveTurbulence.Frozen`. Its statement and the definitions it uses were drafted from the paper and
reviewed before the proof was written, and the author approved the exact text. It reads:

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

Here is what the statement means.
- **The box.** The paper's box $\mathbb T_L^d=(\mathbb R/L\mathbb Z)^d$ is `Torus d (L / (2 * π))`, and its
  Fourier lattice $\mathbb Z_L^d=\frac{2\pi}{L}\mathbb Z^d$ is parametrized by `n : Fin d → ℤ` through
  `freq (L / (2 * π)) n` $=\frac{2\pi}{L}n$. `fourierHatL L f n` is the paper's Fourier coefficient
  $\hat f(k)=L^{-d/2}\int_{\mathbb T_L^d}f(x)e^{ik\cdot x}\thinspace dx$, eq. (1.1), with Lebesgue measure.
- **The coefficients.** `Q : Fin 2 → Multiplier d` are bounded continuous functions on $(\mathbb R^d)^5$; with
  the integrability and Lipschitz hypotheses they are the paper's $Q^\eta\in L^1\cap W^{1,\infty}$.
- **The covariance.** `M η η'` lies in $B=W^{1,\infty}\cap W^{1,1}(\mathbb R^d;\mathbb C)$ (`MemW1InfW11`),
  vanishes outside the ball of radius $R$, and has real diagonal entries: this is $M\in\mathcal X_{\mathrm{eff}}$.
- **Part (ii).** `EffTriple d` is the carrier of $\mathcal X_{\mathrm{eff}}$: two real components and one complex
  component. `IsMSSolution Q M δ ρ` says that $\rho$ is a continuous path in $\mathcal X_{\mathrm{eff}}$ on
  $[0,\delta]$ that starts at $M$ and solves (MS), with the cubic map $\mathcal B$ of eq. (1.9) (`effB`,
  `effBx`). The solution exists and is unique.
- **The data.** `IsGaussianInitialData` says that the modes $\hat f^\eta_{\mathrm{ini}}(k)$ are centred complex
  Gaussian variables, mutually independent across distinct $k$, with covariance $M(k)$. The initial data are
  random elements of the Wiener algebra (`WienerAlgebra`).
- **Part (i).** On an event `E` of probability at least $1-L^{-A}$, the system (qNLS) with $\epsilon=L^{-1/\beta}$
  has a unique mild solution `f ω` on $[0,\delta L^{1/\beta}]$ with values in $H^s$ (`Sobolev`, $s\gt d/2$).
- **Part (iii).** The expectations over `E` exist, and the errors in eqs. (1.10) and (1.11), weighted by
  $\langle k\rangle^{2s}=(1+|k|^2)^s$, are at most $\Lambda L^{-\nu(A)}$ for all $t\in[0,\delta]$ and all $k$,
  where $\nu(A)\gt0$ depends only on $d$, $\beta$ and $A$.

**[docs/STATEMENTS.md](docs/STATEMENTS.md)** writes out the definitions of the statement in ordinary mathematics,
compares them with the paper, and lists every statement of the paper with the Lean theorem that proves it. The
comparator challenge (below) contains the full text of every definition the statement uses.

### The key steps of the paper's proof

After the proof was complete, the author also approved the exact statements of thirteen results on which the
paper's proof of Theorem 1.1 rests. Each is in its own file in [`WaveTurbulence/Frozen/`](WaveTurbulence/Frozen), in
the namespace `WaveTurbulence.Frozen`, and is proved by the library theorem of the same name in the namespace
`WaveTurbulence`. Most of them use the library's convention, explained under
[What is formalized](#what-is-formalized).

| Paper | What it says | Lean |
|---|---|---|
| Lemma 3.2 | the elementary bound on a couple | [`elementary_couple_bound`](WaveTurbulence/Frozen/ElementaryCoupleBound.lean) |
| Lemma 3.12 | the local resolvent bounds, with the gain $\epsilon^{(j/16)\min(1,2\beta)}$ at good nodes | [`local_resolvent_bounds`](WaveTurbulence/Frozen/LocalResolventBounds.lean) |
| Lemma 3.13 | the global resolvent bound, with the gain $\epsilon^{\theta(g+r)}$ in the good degree $g$ and the cut rank $r$ | [`weighted_cut_rank_estimate`](WaveTurbulence/Frozen/WeightedCutRankEstimate.lean) |
| Lemma 3.14 | the number of pairings of a given rank | [`pairing_count_by_rank`](WaveTurbulence/Frozen/PairingCountByRank.lean) |
| Corollary 3.15 | $g=r=0$ exactly when the couple is fully resonant | [`fully_resonant_criterion`](WaveTurbulence/Frozen/FullyResonantCriterion.lean) |
| Proposition 3.16 | the summed couple estimate: couples with a nonresonant node gain $\epsilon^{\nu}$ | [`summed_ordinary_couple_estimate`](WaveTurbulence/Frozen/SummedOrdinaryCoupleEstimate.lean) |
| Corollary 3.17 | Sobolev bounds on the Dyson iterates | [`dyson_sobolev_bounds`](WaveTurbulence/Frozen/DysonSobolevBounds.lean) |
| Proposition 3.24 | the flower-kernel estimate | [`flower_kernel_estimate`](WaveTurbulence/Frozen/FlowerKernelEstimate.lean) |
| Proposition 3.25 | bounds on the powers of the linear operator | [`linear_operator_power_estimates`](WaveTurbulence/Frozen/LinearOperatorPowerEstimates.lean) |
| Proposition 3.26 | microscopic well-posedness, by a contraction | [`microscopic_contraction_proposition`](WaveTurbulence/Frozen/MicroscopicContractionProposition.lean) |
| Proposition 4.1 | well-posedness of (MS) and its Taylor expansion | [`effective_well_posedness_and_taylor_expansion`](WaveTurbulence/Frozen/EffectiveWellPosednessAndTaylorExpansion.lean) |
| Proposition 5.4 | the discrete cubic recursion of the fully resonant coefficients | [`resonant_discrete_cubic_recursion`](WaveTurbulence/Frozen/ResonantDiscreteCubicRecursion.lean) |
| Proposition 5.5 | order-by-order convergence to the Taylor coefficients of the solution of (MS) | [`order_by_order_convergence`](WaveTurbulence/Frozen/OrderByOrderConvergence.lean) |

The approval covers the text of these statements. The library definitions they refer to, such as couples,
resolvent factors, flower kernels and the cubic map `effTri`, are documented in the source but, unlike the
definitions of Theorem 1.1, are not restated in the comparator challenge. Like the rest of the library, the
thirteen results are checked by the Lean kernel and covered by the axiom audit. The Lean proof of Theorem 1.1
does not cite these thirteen declarations: it uses the library's own versions of the same steps, and in Section 5
it takes another route, described in [docs/ERRATA-AND-DEVIATIONS.md](docs/ERRATA-AND-DEVIATIONS.md).

## What is formalized

Every numbered result of the paper and the displayed estimates its proofs rely on. The main steps:
- **Section 2, Feynman diagrams and couples.** The Dyson series (2.1) and its tree expansion (Lemma 2.5,
  Proposition 2.7), signed and coloured 5-ary trees, couples, and the couple representation of the Dyson
  correlations (Proposition 2.12) through Isserlis' theorem.
- **Section 3, microscopic estimates.** The elementary couple bound (Lemma 3.2), the resolvent identity and
  the contour representation (Lemma 3.3, Corollary 3.4), unimodular momentum coordinates (Proposition 3.5),
  the local and global resolvent bounds (Lemmas 3.12, 3.13), the pairing count
  (Lemma 3.14), the summed couple estimate (Proposition 3.16), the Sobolev bounds on the Dyson iterates
  (Corollary 3.17), flower trees and the flower-kernel estimate (Propositions 3.20–3.24), the operator power
  estimates (Proposition 3.25) and the microscopic contraction (Proposition 3.26), which gives the unique
  solution of (qNLS) on the good event.
- **Section 4, effective dynamics.** Well-posedness of (MS) and its Taylor expansion (Proposition 4.1).
- **Section 5, resonant couples.** The structure of fully resonant couples (Lemmas 5.1–5.3), the discrete
  cubic recursion (Proposition 5.4), the order-by-order convergence (Proposition 5.5) and the assembly of
  Theorem 1.1.
- **The appendix.** Isserlis' theorem (Lemma A.1), Gaussian hypercontractivity for correlated families and
  real exponents (Lemma A.2), uniform coordinate slice sampling (Lemma A.3) and the large-box quadrature
  estimate (Lemma A.4).
- **Example 1.2**, the explicit solution of (MS), and a family of data that satisfies every hypothesis of
  Theorem 1.1, so that the theorem is not vacuous.

The statements of the paper are collected in [`WaveTurbulence/Paper/`](WaveTurbulence/Paper), section by section.
Theorem 1.1, Example 1.2 and the appendix are stated in the paper's convention, on the box
$(\mathbb R/L\mathbb Z)^d$; the other statements, like the rest of the library, use the torus
$(\mathbb R/2\pi L\mathbb Z)^d$, whose box of size $L$ is the paper's box of size $2\pi L$.
[`Paper/Bridge.lean`](WaveTurbulence/Paper/Bridge.lean) translates between the two.

## Errata and deviations

The formalization found no error in the printed text. The formal statements follow the paper, with ten
deviations: conventions, readings, and statements made stronger or more explicit. The headline items:
- **Conventions.** The library works on the torus $(\mathbb R/2\pi L\mathbb Z)^d$. Theorem 1.1 and the definitions it
  uses are stated in the paper's convention, on $(\mathbb R/L\mathbb Z)^d$.
- **$M\in\mathcal X_{\mathrm{eff}}$.** The sentence of Section 1.2.2 is read as the assumption that the diagonal
  entries of $M$ are real-valued, which part (ii) of Theorem 1.1 needs.
- **Constants.** The rate $\nu$ depends only on $d$, $\beta$ and $A$; the time $\delta$ and the constant $\Lambda$
  may depend on $Q$ and $M$.

[docs/ERRATA-AND-DEVIATIONS.md](docs/ERRATA-AND-DEVIATIONS.md) lists each deviation, and describes where the formal
proof takes another route than the paper's.

| Source | Errata | Deviations |
|---|---:|---:|
| Zahedi, *Discrete wave turbulence for a coupled system of quintic Schrödinger equations* | 0 | 10 |

## Verification

- **Axiom audit.** `scripts/check_axioms.py` reads the output of
  [`scripts/AxiomsAudit.lean`](scripts/AxiomsAudit.lean), which runs `#print axioms` on Theorem 1.1, on the
  thirteen key steps, and on every statement listed in [docs/STATEMENTS.md](docs/STATEMENTS.md). It checks that each depends only on
  `propext`, `Classical.choice` and `Quot.sound`.
- **Comparator.** [`WaveTurbulenceChallenge.lean`](WaveTurbulenceChallenge.lean) states Theorem 1.1 from
  Mathlib alone, together with every definition it uses and the supporting lemmas those definitions need, with one
  `sorry` per comparator target.
  [`WaveTurbulenceSolution.lean`](WaveTurbulenceSolution.lean) proves the same statements from the library.
  [leanprover/comparator](https://github.com/leanprover/comparator), configured by
  [`comparator.json`](comparator.json), checks that the two files state the same theorems about the same
  definitions and that the solution uses only the standard axioms, and replays the solution's proofs in the
  Lean kernel and in the independent NanoDa kernel.
- **Source rules.** `scripts/check_lean_modules.py` checks that every `.lean` file is a Lean module of at most
  10,000 lines. The library contains no `sorry`, `admit`, `axiom`, `native_decide` or heartbeat override.
- **Palomar preflight.** [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml),
  started by hand, runs the [Palomar registry](https://palomar-registry.org)'s own mechanical verifier, pinned to
  an exact commit, on this repository.

**Trust base.** The Lean kernel and Mathlib are trusted, and nothing else. A reader has to check that the
statement of Theorem 1.1 and the definitions it uses say what is intended: a wrong definition, hypothesis or
quantifier could make the theorem say less than intended without Lean noticing.
[docs/STATEMENTS.md](docs/STATEMENTS.md) presents them for that purpose.

## Building

Requirements: [elan](https://github.com/leanprover/elan). The toolchain `leanprover/lean4:v4.35.0` is selected by
`lean-toolchain`, and Mathlib v4.35.0 is pinned in `lake-manifest.json`.

```bash
lake exe cache get                                       # Mathlib's compiled files
lake build                                               # the library and Theorem 1.1
lake build WaveTurbulenceChallenge WaveTurbulenceSolution  # the comparator files
```

Then the checks:

```bash
lake env lean scripts/AxiomsAudit.lean > axioms.log 2>&1
python3 scripts/check_axioms.py axioms.log scripts/AxiomsAudit.lean
python3 scripts/check_lean_modules.py --root .
scripts/verify_comparator.sh   # a local comparator run (Linux); see the script header
```

On a 12-core machine, from a fresh checkout, `lake exe cache get` takes about a minute and `lake build` about
4 minutes; a comparator run (`lake comparator --inadvisably-no-sandbox --paranoid`, which replays the whole
dependency closure in six kernels) takes about 10 minutes.

## Repository layout

- `WaveTurbulence/Frozen/`: Theorem 1.1 and thirteen key steps of the paper's proof, each in its own file.
- `WaveTurbulence/Paper/`: the definitions of the statement in the paper's convention
  (`Statement.lean`), the translation to the library's convention (`Bridge.lean`), the proof of Theorem 1.1
  (`MainTheorem.lean`), the statements of Sections 2–5 and of the appendix, and Example 1.2.
- `WaveTurbulence/`: the library, in the convention of the torus $(\mathbb R/2\pi L\mathbb Z)^d$:
  - foundations: the torus, Fourier series, the Wiener algebra, $H^s$, the space
    $W^{1,\infty}\cap W^{1,1}$, Gaussian moments and Isserlis' theorem;
  - Section 2: trees, the Dyson series, couples and their expectations;
  - Section 3: the cut-rank counting (`CutRank*`), the summed couple estimates (`SummedCouple*`), the
    Sobolev bounds on the Dyson iterates (`DysonSobolev*`, `DysonDerivative*`), Gaussian hypercontractivity
    (`Hyper*`), and flower trees, their kernels and the contraction (`Flower*`);
  - Section 4: the effective system (`Effective*`);
  - Section 5: resonant couples and the discrete cubic recursion (`Resonant*`, `Ternary*`) and the large-box
    comparison (`LB*`).
- `WaveTurbulenceChallenge.lean`, `WaveTurbulenceSolution.lean`, `comparator.json`: the comparator files.
- `scripts/`: the axiom audit, the module check and the local comparator run.
- `docs/`: the paper (`paper.pdf`), the statements, and the errata and deviations.

## Authors and AI use

The formalization is by **Shayan Zahedi**, the author of the paper. The Lean code was written by AI agents
(Claude Opus 5.5 in Claude Code) under his supervision, following Scott Armstrong's Lean autoformalization
skills:
- each statement was drafted from the paper and compared with it by an independent agent review;
- the statement of Theorem 1.1 and the definitions it uses were drafted and reviewed before their proof was
  written, and the author approved the exact Lean text;
- after the proof was complete, the author approved the exact Lean text of thirteen key steps of the paper's
  proof, in `WaveTurbulence/Frozen/`;
- the author decided every difference between the paper and the formalization recorded in
  [docs/ERRATA-AND-DEVIATIONS.md](docs/ERRATA-AND-DEVIATIONS.md).

This is not external peer review. The Lean kernel checks every proof; see
[`formalization.yaml`](formalization.yaml) for details. To cite this formalization, use
[`CITATION.cff`](CITATION.cff), and please also cite the paper.

## License

The Lean development is licensed under the Apache License 2.0; see [`LICENSE`](LICENSE). The paper
[docs/paper.pdf](docs/paper.pdf) is © the author and is included for reference; it is not covered by this license.
