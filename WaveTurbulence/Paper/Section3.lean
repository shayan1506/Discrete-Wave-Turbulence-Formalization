/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.Paper.Section3Resolvent
public import WaveTurbulence.Paper.Section3Dyson
public import WaveTurbulence.Paper.Section3Operator

/-!
# Section 3: microscopic estimates and well-posedness

Ten statements of Section 3 of the paper, in the library's convention (the torus `(ℝ/2πLℤ)^d`,
frequencies `n/L`, spatial measure `(2π)^{-d}` times Lebesgue measure), with the paper's formulas
verbatim (`ε = L^{-1/β}`, windows `n ≤ |ln ε|³`, probabilities `1 − L^{-A}`, powers of `L`):

1. Lemma 3.12 (local resolvent bounds): `local_resolvent_bounds`;
2. Lemma 3.13 (global resolvent bound): `weighted_cut_rank_estimate`;
3. Lemma 3.14 (counting of pairings): `pairing_count_by_rank`;
4. Corollary 3.15 (characterization of fully resonant couples): `fully_resonant_criterion`;
5. Proposition 3.16 (summed couple estimate): `summed_ordinary_couple_estimate`;
6. Corollary 3.17 (Sobolev bounds for the Dyson iterates): `dyson_sobolev_bounds`;
7. the moment bound (3.44): `dyson_fixed_time_sobolev_moment`;
8. Proposition 3.24 (flower-kernel estimate): `flower_kernel_estimate`;
9. Proposition 3.25 (bounds on the powers of the linear operator):
   `linear_operator_power_estimates`;
10. Proposition 3.26 (microscopic well-posedness): `microscopic_contraction_proposition`.

Items 1–4 are in `WaveTurbulence.Paper.Section3Resolvent`, items 5–7 in
`WaveTurbulence.Paper.Section3Dyson`, items 8–10 in `WaveTurbulence.Paper.Section3Operator`.
Definition 3.6 (resonant nodes; `IsResonantNode`, used by items 4 and 5) is in
`WaveTurbulence.Paper.Section3Nodes`.
-/

@[expose] public section
