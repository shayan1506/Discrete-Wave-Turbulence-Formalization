# Errata and deviations

This record lists every place where the Lean formalization departs from the printed text of
S. Zahedi, *Discrete wave turbulence for a coupled system of quintic Schrödinger equations*,
[arXiv:2603.02393v2](https://arxiv.org/abs/2603.02393v2), as included in this repository, [paper.pdf](paper.pdf). Locations
are the printed numbers of that text. An **erratum** is a printed claim that is false as stated. A **deviation** is a deliberate
difference that is not an error of the paper: a convention, the reading of an informal phrase, a statement made
stronger or more explicit, or a detail the paper leaves open. A display in the running text or inside a proof is read with the range of the
parameters of the results it serves. A printed step whose claim is true but whose argument
is incomplete is not an erratum: the formal proof supplies the argument, and the last sections describe where the
formal proof follows another route. Each entry is counted once, even when it concerns several places.

The formalization found no erratum in this text. Theorem 1.1, whose Lean statement is
`WaveTurbulence.Frozen.main_theorem`, depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

| Source | Errata | Deviations |
|---|---:|---:|
| Zahedi, *Discrete wave turbulence for a coupled system of quintic Schrödinger equations* | 0 | 10 |

## Zahedi, *Discrete wave turbulence for a coupled system of quintic Schrödinger equations*

### Errata

None.

### Deviations

| # | Location | Kind | Lean statement |
|---|---|---|---|
| 1 | Section 1.2.1 | convention: the box and the Fourier normalization | `Torus`, `freq`, `fourierHatL`, `Sobolev` |
| 2 | Sections 1.2.1–1.2.2 | the notions of solution of (qNLS) and (MS) | `IsQNLSSolution`, `IsMSSolution` |
| 3 | Section 1.2.1 | reading of the assumptions on the data and the coefficients | `main_theorem` |
| 4 | Section 1.2.2 | $M\in\mathcal X_{\mathrm{eff}}$ read as an assumption | `main_theorem` |
| 5 | Theorem 1.1, Section 1.3 | order of the constants; measurability and integrability stated | `main_theorem` |
| 6 | Sections 2 and 3 | readings, and stronger statements | Section 2 and 3 statements |
| 7 | Section 5 | Hermitian symmetry of $M$ at lattice points as a hypothesis | (5.8), Proposition 5.4, (5.12) |
| 8 | (4.1) | the norm of $(L^1)^3$ | `effective_cubic_norm_bound` |
| 9 | Example 1.2 | readings | `example_*` |
| 10 | Appendix A | readings | Lemmas A.1–A.4 |

1. **Section 1.2.1, the box and the Fourier normalization.** Convention. The paper works on
   $\mathbb T_L^d=(\mathbb R/L\mathbb Z)^d$, with the lattice $\mathbb Z_L^d=\frac{2\pi}{L}\mathbb Z^d$, Lebesgue measure and the
   factor $L^{-d/2}$ of (1.1). Theorem 1.1, the definitions of Section 1.2.2 other than the lattice map $\mathcal B_L$, Example 1.2,
   the support property stated after (1.9), and Lemmas A.1–A.4 are formalized in this convention, through
   `Torus d (L / (2 * π))` ([Torus.lean](../WaveTurbulence/Torus.lean)), `freq (L / (2 * π))`
   ([Fourier.lean](../WaveTurbulence/Fourier.lean)) and `fourierHatL`
   ([Paper/Statement.lean](../WaveTurbulence/Paper/Statement.lean)). The other statements, and $\mathcal B_L$, are
   formalized in the library's convention: the torus $(\mathbb R/2\pi L\mathbb Z)^d$ (`Torus d L`), the
   frequencies $n/L$ and the spatial measure $(2\pi)^{-d}dx$. A statement about the library's box of size $L$ is the
   paper's statement about the box of size $2\pi L$, with $Q^\eta$, $M$ and the times rescaled by $(2\pi)^{-1/\beta}$,
   $(2\pi)^{-d}$ and $(2\pi)^{1/\beta}$ ([Paper/Bridge.lean](../WaveTurbulence/Paper/Bridge.lean)). On $\mathbb R^d$, the library's cubic map `effTri` of (MS)
   omits the factor $(2\pi)^{-2d}$ of (1.9), and so do the objects built from it, among them the coefficients `effCoeff`
   of Proposition 4.1; the same rescaling accounts for this factor. Declarations whose names end in `Lib`, such as `IsMSSolutionLib` and
   `mainTheoremLib`, are the library's forms of the paper's objects and results. The rescaling changes
   only constants, and every statement covers the paper's range of box sizes: a printed condition $L\ge1$ appears as
   `1 ≤ 2 * π * L` at the library's box `L`, or as `1 ≤ L` at the box `L / (2 * π)` (Lemma 3.2). The paper writes $\langle k\rangle$ without defining it; the formalization
   uses $\langle k\rangle^{2s}=(1+|k|^2)^s$. The paper does not define the norm of $H^s(\mathbb T_L^d)$ either; the norm of
   `Sobolev d (L / (2 * π)) s hs` is $(2\pi)^{-d/2}\bigl(\sum_k\langle k\rangle^{2s}|\hat f(k)|^2\bigr)^{1/2}$, with the
   coefficients $\hat f(k)$ of (1.1), and only its topology enters Theorem 1.1. Effect: none.

2. **Sections 1.2.1–1.2.2, the notions of solution.** The paper does not define them. A solution of (qNLS) on
   $[0,T]$ is a mild solution in the interaction picture, continuous with values in $H^s$ (`IsQNLSSolution`); the
   library proves that it is equivalent to (qNLS) holding classically for each Fourier mode, with
   $f(0)=f_{\mathrm{ini}}$, the differential form of (1.4) (`isQNLSSolution_iff_modewise` in
   [MainCharacterizations.lean](../WaveTurbulence/MainCharacterizations.lean)). A solution of (MS) on $[0,\delta]$ is a
   continuous path in $\mathcal X_{\mathrm{eff}}$ that starts at $M$ and satisfies $\partial_t\rho=\mathcal B(\rho,\rho,\rho)$
   at every $\xi\in\mathbb R^d$, with one-sided derivatives at the endpoints (`IsMSSolution`); the library proves the
   equivalence with the integral equation (`isMSSolutionLib_iff_integral` in
   [MainCharacterizations.lean](../WaveTurbulence/MainCharacterizations.lean), transferred by the rescaling
   `isMSSolution_of_isMSSolutionLib`, `isMSSolutionLib_of_isMSSolution` of
   [Paper/Bridge.lean](../WaveTurbulence/Paper/Bridge.lean)). Effect: these are the notions in parts (i) and (ii) of
   Theorem 1.1.

3. **Section 1.2.1, the assumptions on the data and the coefficients.** Readings. The random initial data are random
   elements of the Wiener algebra of continuous functions with summable Fourier coefficients. "Independent for
   distinct $k$" is read as mutual independence of the family $(\mu_k^0,\mu_k^1)_{k}$, and "centred complex Gaussian
   vectors" as: the vector $(\mu_k^0,\mu_k^1)$ has a Gaussian law on $\mathbb C^2=\mathbb R^4$ (Mathlib's
   `HasGaussianLaw`); with the second moments of (1.6) this is the circularly symmetric complex Gaussian law.
   The assumption $Q^\eta\in L^1\cap W^{1,\infty}$ is read as: $Q^\eta$ is bounded, continuous, integrable and Lipschitz, which is
   the continuous representative of such a function. "Supported in a ball of fixed radius $R\gt0$
   around the origin" is read as: $M^{\eta,\eta'}$ vanishes outside the closed ball of radius $R$. Accordingly, balls
   are closed throughout, for instance in Remark 2.8, Lemma 3.12 and the supports in Propositions 4.1 and 5.4, except
   in Example 1.2, where $C_c^\infty(B_R(0))$ requires the open ball. Hermitian symmetry and positive semidefiniteness of $M(k)$, which
   the paper derives from (1.6), are proved and not assumed. Effect: the hypotheses of Theorem 1.1, and the balls of the other
   statements.

4. **Section 1.2.2, "Set $M:=(M^{0,0},M^{1,1},M^{0,1})\in\mathcal X_{\mathrm{eff}}$".** Reading. The sentence is
   read as an assumption: the diagonal entries $M^{\eta,\eta}$ are real-valued on $\mathbb R^d$, as membership in
   $\mathcal X_{\mathrm{eff}}$ requires. The other assumptions give this only at the lattice points. Effect: Theorem 1.1
   has the hypothesis `(M η η ξ).im = 0`, which part (ii) needs.

5. **Theorem 1.1 and Section 1.3, the constants.** Reading and strengthening. The rate $\nu=\nu(d,\beta,A)$ is chosen
   before $s$, $Q$, $M$ and $R$. The time $\delta$, the constant $\Lambda$ and the solution $\rho$ of (MS) are chosen
   after $s$, $Q$, $M$, $R$ and before $A$; the threshold $L_0(A)\ge1$ after $A$. The convention of Section 1.3, that
   $\Lambda$ depends only on $d,s,\beta,R$ and the $L^1\cap W^{1,\infty}$ bounds of $Q^\eta$ and $M^{\eta,\eta'}$, is
   read as a convention of the proofs: the theorem's $\delta$ and $\Lambda$ may depend on $Q$ and $M$. Read literally,
   the convention also omits the $L^1$ norm of $\nabla M$, part of the norm of $\mathcal X_{\mathrm{eff}}$, which the
   estimates of Section 4 use. The same reading applies to the other statements: each Lean statement fixes its own
   order of quantifiers, and a constant chosen after $Q$ and $M$, as in Propositions 4.1, 5.4 and 5.5, may depend on
   them. The theorem also
   states that the event $\mathcal E_{L,A}$ is measurable and that the expectations in (iii) exist. Effect: the
   quantifier order of `main_theorem` and of the other statements.

6. **Sections 2 and 3, readings and stronger statements.**
   - Lemma 3.12: the balls are taken with radius $\rho n$ for every $\rho\gt0$ (the printed radius $\Lambda n$ reuses the letter $\Lambda$), and the
     lattice sums are bounded over every finite set of lattice points, which is equivalent for nonnegative summands.
   - Section 3.2: the paper's order $\lt_f$ lists the right root before the left root; the library's enumeration lists
     the left root first. The objects defined from the order (the free children, $B_{\mathfrak n}$, $j_{\mathfrak n}$, $H_{\mathfrak n}$, $\ell_{\mathfrak n}$,
     the retained partners and the classification into good and neutral nodes) do not depend on this choice.
   - Definition 3.10: the retained partner of $v\in B_{\mathfrak n}$ is defined as the child $w\notin B_{\mathfrak n}$ of $\mathfrak n$ whose
     momentum map has coefficient $-1$ on $K_C(v)$ in the coordinates of Proposition 3.5; the library proves that
     exactly one such child exists and that the other children of $\mathfrak n$ have coefficient $0$ on $K_C(v)$. The
     description through the fundamental cycle of $e_v$ is not formalized.
   - Lemma 3.11: "neutral" is read as labelled neutral, with a non-empty set of restricted decorations.
   - Lemma 3.13 is proved for every $\delta\gt0$, where the paper asks for $\delta$ small. Proposition 3.24 holds
     uniformly in $N$, which the paper leaves unquantified. Proposition 3.16 for (3.33) and Proposition 3.23 also
     state that the expectations exist, (3.44) holds for every $s$, and Proposition 3.26 states that its event is
     measurable.
   - Corollary 3.17 and Propositions 3.25 and 3.26: the time $\delta_0$ is independent of $A$ and $L$ (in Corollary
     3.17 also of $s$, in Proposition 3.25 also of $N$), which the proof of Theorem 1.1 needs, since it fixes $\delta$
     before $A$; the printed statements choose $\delta$ after $s$ and $A$. In Proposition 3.26 the constant $\Lambda$ of
     "There exist $\Lambda\lt\infty$ and $\tilde\alpha=\tilde\alpha(d,A)\gt0$", which the conclusion does not use, is
     omitted, and $\tilde\alpha$ is the value $8d+4A+14$ chosen in the proof.
   - (3.41) and (3.42) are stated for boxes of size at least $1$: they are estimates in the text of Section 3.3,
     before Corollary 3.17, used only in the proofs of Corollary 3.17 and Propositions 3.25 and 3.26, which assume $L$
     large.

   Effect: none on Theorem 1.1.

7. **Section 5, Hermitian symmetry of $M$.** Reading. The reflection identities (5.8), Proposition 5.4 and the first
   display (5.12) of Proposition 5.5 are stated for a general $M$ and assume $M^{\eta',\eta}(k)=\overline{M^{\eta,\eta'}(k)}$
   at the lattice points. In the paper $M$ is the covariance of the data, for which this follows from (1.6). The
   quadrature error (5.15), a display inside the proof of Proposition 5.5, is stated for boxes of size at least $1$.
   Effect: none on Theorem 1.1, which derives the symmetry from the data.

8. **(4.1), the norm of $(L^1)^3$.** Reading. The paper does not define it; the formalization takes the maximum of the
   three $L^1$ norms, which matches the norm of $\mathcal X_{\mathrm{eff}}$ and gives the stronger first inequality. In the
   library's convention the constant is explicit, $\Lambda=12(B_Q+dK)$ for a bound $B_Q$ on $|Q^\eta|$ and a common
   Lipschitz constant $K$, and the bound holds without the reality of $u^0,u^1$
   (`effective_cubic_norm_bound` in [Paper/Section4CubicNorm.lean](../WaveTurbulence/Paper/Section4CubicNorm.lean)).
   Effect: none.

9. **Example 1.2.** Readings. $C^\infty$ means infinitely differentiable; $m\in C_c^\infty(B_R(0))$ means a
   $C^\infty$ function $m$ with closed support inside the open ball; $\lVert m\rVert_{L^1}=\int|m|$; $\chi$ may be complex-valued; $Q$ is any pair with
   $Q^0=\prod_j\chi(k_j)=-Q^1$. The paper gives $M$ as a triple; the full covariance matrix takes
   $M^{1,0}=\overline{M^{0,1}}$. "the solution to (MS) is given by $\rho(t)=M/\sqrt{1-24\sigma t}$" holds on every $[0,\delta]$ with
   $24\sigma\delta\lt1$, as the unique solution. "Blows up in finite time" ($\sigma=1$) is stated as: there is no solution on
   $[0,\delta]$ for any $\delta\ge1/24$, and the explicit solution tends to $+\infty$ where $m\gt0$. "Decays to zero"
   ($\sigma=-1$) is stated as uniform convergence to $0$. Evenness of $m$ and $\chi$ is not used. Effect: none
   ([Paper/Example.lean](../WaveTurbulence/Paper/Example.lean)).

10. **Appendix A.** Readings ([Paper/Appendix.lean](../WaveTurbulence/Paper/Appendix.lean)).
    - Lemma A.1 is stated on the box of size $L$ with the data of (1.6); the clause "with the sum equal to zero if $n$ is odd" is
      a separate theorem, `isserlis_odd`.
    - Lemma A.2: the expression $\mathbb E(|X|^2)^{p/2}$ means $(\mathbb E|X|^2)^{p/2}$; the polynomial $X$ has finitely many coefficients;
      "jointly centred complex Gaussian" means that every finite subfamily has a centred Gaussian law; $p\ge2$ is real;
      the conclusion adds $\mathbb E|X|^p\lt\infty$.
    - Lemma A.3: $W^{1,\infty}$ through the Lipschitz representative; $\lVert F\rVert_{W^{1,\infty}}$ is any $N$ with
      $\lVert F\rVert_\infty\le N$ and $\lVert\nabla F\rVert_\infty\le N$, with the Euclidean norm of the gradient; $(z,w)$ puts $z$ in the
      first $q$ coordinates; the conclusion adds summability.
    - Lemma A.4: the condition $\mathrm{supp}\thinspace f\subseteq B_R(0)^i$ is read as $f=0$ outside the product of the closed balls;
      $\lVert\nabla f\rVert_\infty\le K$ is the Euclidean Lipschitz bound; $f$ is complex-valued; the conclusion adds
      summability, and $\Lambda=\pi\sqrt{id}\thinspace(R/\pi+5)^{id}$.

    Effect: none.

## How the formal proof differs from the paper's proof

The printed claims hold; in these places the formal proof supplies an argument or takes another route.
- **Proposition 3.5.** The spanning-tree construction behind the unimodular momentum coordinates, which the paper
  takes from the literature, is formalized in full.
- **Lemma A.3.** The proof uses boxes in place of the balls $C_z$ and gives $C=2D^D$.
- **Proposition 3.16.** The pairing count is applied after fixing the pattern of selected pairs, with at most
  $\Lambda^n$ patterns, and only for non-empty sets of restricted decorations; the bound $|\mathcal R_n|\le\Lambda^n$ is
  a separate statement.
- **Corollary 3.15.** The converse direction uses the sign rule of the trees.
- **Corollary 3.17.** The supremum in time is controlled by a temporal Sobolev inequality and moment bounds for the
  time derivatives of the Dyson iterates, where the paper argues pathwise; this gives (3.45).
- **Lemma 3.13** is derived from the same bound with $P=5d+2$, which implies the printed one since $\epsilon\le1$.
- **Propositions 3.24 and 3.25.** The flower-kernel estimate goes through weighted bounds on the flower-couple
  kernels; the operator bound goes through a Schur test and gives the smaller power $L^{d+(2d+A+2)/(5d+2)}$, which
  implies the printed $L^{2d+A}$.
- **Proposition 3.26 and Section 5.4.** Bounds that the paper uses from inside other proofs are proved as separate
  statements: the eighth moment of the Dyson iterates, $\lVert F_{\le N}\rVert\le\Lambda L^{2d+A+3}$ and the higher moments
  and supports of the flower kernels; the exponent $\tilde\alpha=8d+4A+14$ is part of the statement of
  Proposition 3.26. The remainder equation (3.46) is proved
  as an equivalence, since the proof uses both directions.
- **Lemma 5.2.** The converse, gluing direction of the decomposition of fully resonant couples, which the proof of
  Proposition 5.4 uses, is proved.
- **Section 5.4.** The errors (5.16) and (5.17) are estimated mode by mode, with fourth moments of single Fourier
  modes, where the paper bounds the $H^s$ norm pathwise. In place of the order-by-order comparison (5.19) with
  Proposition 5.5 and of the Taylor tail (5.20), the truncated sums of the fully resonant coefficients are compared
  directly with the solution of (MS), through the recursion of Proposition 5.4. The proof also uses Proposition 3.26
  in a version with the truncation order $N=\lfloor c_A\ln L\rfloor$ and the ball radius $L^{-\alpha}$, for some
  $c_A,\alpha\ge1$.
- **Measurability.** The measurability of the good event and of the solution, which the paper does not address, is
  proved.

## Outside the scope

Passages that make no precise claim are not formalized: the remark on interactions of degree $2p+1$ in Section 1.1,
the heuristic resonant dynamics (1.15)–(1.18) and the formal replacement of lattice sums by integrals in
Section 1.2.4, the outline of the proof in Section 1.3, the opening remark of Section 5.1, the ternary-tree picture of
Section 5.2, and Figures 3.1 and 5.2. The precise parts of the heuristic derivation, (1.12)–(1.14), are formalized.
Every numbered result, every display that a proof uses, Example 1.2 and the four lemmas of the appendix are
formalized; [STATEMENTS.md](STATEMENTS.md) gives the Lean theorem for each.
