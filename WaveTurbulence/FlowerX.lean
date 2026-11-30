/-
Copyright (c) 2026 Shayan Zahedi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shayan Zahedi
-/
module

public import WaveTurbulence.HsSpaceOperators
public import WaveTurbulence.FlowerFourierMacro
public import WaveTurbulence.QNLSSystem

/-!
# The objects of Sections 3.5 and 3.6 on `𝒳²`

With `𝒳 = C([0, δε⁻¹], H^s)` as in Section 3.5: `F_n`, `F_{≤N}` in `𝒳²` (on the event `hzero`),
`𝓛` (`flowerLinearX`, a bounded `ℝ`-linear operator), `𝒲` (`flowerForcingX`), `𝓡 = ∑_j 𝓡^j`
(`flowerRemainderX`), `Ψ` (`microPsi`), the interaction-picture equation in `𝒳²`
(`IsIPSolutionX`), and the event of the high-probability bound on the flower kernel sums
(`FlowerKernelNormBound`, used in the library's proof of Proposition 3.25). These objects land in
`𝒳²` by construction. The bridges to the operators on paths in the Wiener algebra are in
`FlowerXBridge.lean` and `FlowerXSolution.lean`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal ComplexConjugate
open MeasureTheory Set

set_option autoImplicit false

namespace WaveTurbulence

open Torus Sobolev

section Objects

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {s : ℝ} {hs : (d : ℝ) / 2 < s}

/-! ### `F_n`, `F_{≤N}` in `𝒳²` (on the event `hzero`) -/

/-- `F_n = (F_n^0, F_n^1) ∈ 𝒳²` on the event that the initial modes vanish outside `B_R`. -/
def dysonX (hs : (d : ℝ) / 2 < s) (ε : ℝ) (Q : Fin 2 → Multiplier d) {R : ℝ}
    (fIni : Fin 2 → WienerAlgebra d L)
    (hzero : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode fIni η ι k = 0)
    (n : ℕ) (T : ℝ) : PathPair d L s hs T :=
  fun η ↦ dysonPath hs ε Q fIni hzero n η T

/-- `F_{≤N} = (F_{≤N}^0, F_{≤N}^1) ∈ 𝒳²` on the event that the initial modes vanish outside
`B_R`. -/
def dysonPartialSumX (hs : (d : ℝ) / 2 < s) (ε : ℝ) (Q : Fin 2 → Multiplier d) {R : ℝ}
    (fIni : Fin 2 → WienerAlgebra d L)
    (hzero : ∀ (η : Fin 2) (ι : ℤˣ) (k : Fin d → ℤ), k ∉ ballFinset L R d →
      initialMode fIni η ι k = 0)
    (N : ℕ) (T : ℝ) : PathPair d L s hs T :=
  fun η ↦ dysonPartialSumPath hs ε Q fIni hzero N η T

/-! ### The remainder terms of eq. (3.47) on `𝒳²`, with background `F = F_{≤N}` -/

/-- **`𝓛`** (eq. (3.47)):
`𝓛(v)^η(t) = ∫_0^t ∑_{i=1}^5 \tilde C^η(τ, f₁,…,f₅) dτ` with `f_i = v`, `f_j = F` (`j ≠ i`),
a bounded real-linear operator on `𝒳²`. In the paper `F = F_{≤N}`. -/
def flowerLinearX (ε : ℝ) (Q : Fin 2 → Multiplier d) {T : ℝ} (F : PathPair d L s hs T) :
    PathPair d L s hs T →L[ℝ] PathPair d L s hs T :=
  (duhamelX T).comp (∑ i : Fin 5, (tildeCX ε Q T).toContinuousLinearMap (fun _ ↦ F) i)

/-- **`𝒲`**: `𝒲^η = -F^η + F_0^η + ∫_0^t \tilde C^η(τ, F, F, F, F, F) dτ`. For `F = F_{≤N}` and
`F₀ = F_0` this is the `𝒲` of eq. (3.47) (`contrAux_flowerForcingX_eq`). -/
def flowerForcingX (ε : ℝ) (Q : Fin 2 → Multiplier d) {T : ℝ} (F F₀ : PathPair d L s hs T) :
    PathPair d L s hs T :=
  -F + F₀ + duhamelX T (tildeCX ε Q T fun _ ↦ F)

/-- `𝓡^1(v)`: `∑_{i<j}`, `f_i = f_j = v`, `f_k = F` otherwise. -/
def flowerRemainder1X (ε : ℝ) (Q : Fin 2 → Multiplier d) {T : ℝ} (F v : PathPair d L s hs T) :
    PathPair d L s hs T :=
  duhamelX T (∑ i : Fin 5, ∑ j ∈ Finset.Ioi i,
    tildeCX ε Q T fun l ↦ if l = i ∨ l = j then v else F)

/-- `𝓡^2(v)`: `∑_{i<j<k}`, `f_i = f_j = f_k = v`, `f_l = F` otherwise. -/
def flowerRemainder2X (ε : ℝ) (Q : Fin 2 → Multiplier d) {T : ℝ} (F v : PathPair d L s hs T) :
    PathPair d L s hs T :=
  duhamelX T (∑ i : Fin 5, ∑ j ∈ Finset.Ioi i, ∑ k ∈ Finset.Ioi j,
    tildeCX ε Q T fun l ↦ if l = i ∨ l = j ∨ l = k then v else F)

/-- `𝓡^3(v)`: `∑_i`, `f_i = F`, `f_j = v` otherwise. -/
def flowerRemainder3X (ε : ℝ) (Q : Fin 2 → Multiplier d) {T : ℝ} (F v : PathPair d L s hs T) :
    PathPair d L s hs T :=
  duhamelX T (∑ i : Fin 5, tildeCX ε Q T (Function.update (fun _ ↦ v) i F))

/-- `𝓡^4(v)^η = ∫_0^t C^+(τ, v^η, \bar v^η, \bar v^η, v^{\bar η}, v^{\bar η}) dτ`. -/
def flowerRemainder4X (ε : ℝ) (Q : Fin 2 → Multiplier d) {T : ℝ} (v : PathPair d L s hs T) :
    PathPair d L s hs T :=
  duhamelX T (tildeCX ε Q T fun _ ↦ v)

/-- **`𝓡(v) = ∑_{j=1}^4 𝓡^j(v)`** (eq. (3.47)). -/
def flowerRemainderX (ε : ℝ) (Q : Fin 2 → Multiplier d) {T : ℝ} (F v : PathPair d L s hs T) :
    PathPair d L s hs T :=
  flowerRemainder1X ε Q F v + flowerRemainder2X ε Q F v + flowerRemainder3X ε Q F v +
    flowerRemainder4X ε Q v

/-- **`Ψ(v) = (Id - 𝓛)^{-1}(𝒲 + 𝓡(v))`** (eq. (3.76)), formed only
from a proof that `Id - 𝓛` is invertible in `𝓑(𝒳²)`. -/
def microPsi (ε : ℝ) (Q : Fin 2 → Multiplier d) {T : ℝ} (F F₀ : PathPair d L s hs T)
    (hU : IsUnit (1 - flowerLinearX ε Q F)) (v : PathPair d L s hs T) : PathPair d L s hs T :=
  (↑hU.unit⁻¹ : PathPair d L s hs T →L[ℝ] PathPair d L s hs T)
    (flowerForcingX ε Q F F₀ + flowerRemainderX ε Q F v)

/-- **The interaction-picture equation in `𝒳²`** (eq. (1.4)):
`G^η(t) = f_ini^η + ∫_0^t C^+(τ, G^η, \bar G^η, \bar G^η, G^{\bar η}, G^{\bar η}) dτ` for all
`t ∈ [0,T]`, `η` (read in `A(𝕋_L^d) ⊇ H^s`, as in `IsQNLSSolution`). -/
def IsIPSolutionX (ε : ℝ) (Q : Fin 2 → Multiplier d) (fIni : Fin 2 → WienerAlgebra d L) {T : ℝ}
    (G : PathPair d L s hs T) : Prop :=
  ∀ (η : Fin 2) (t : Icc (0 : ℝ) T),
    (G η t).toWiener = fIni η + (duhamelX T (tildeCX ε Q T fun _ ↦ G) η t).toWiener

end Objects

section Sanity

variable {d : ℕ} {L : ℝ} [Fact (0 < L)] {s : ℝ} {hs : (d : ℝ) / 2 < s}
variable (ε : ℝ) (Q : Fin 2 → Multiplier d) (fIni : Fin 2 → WienerAlgebra d L)

open Sobolev

end Sanity

/-! ## The event of the high-probability bound on the flower kernel sums -/

/-- **The event of the high-probability bound on the flower kernel sums** (used in the library's
proof of Proposition 3.25), for the data `fIni`, the truncation `N`, the constant `Λ`, `δ` and
`A`, with `ε` given and `P = 5d+2`: for all `η, η_𝔣 ∈ {0,1}`, `ι, ι_𝔣 ∈ {±}`, `1 ≤ m ≤ N`,
`n ∈ 4ℕ`, `4m ≤ n ≤ 4m(4N+1)`,
`sup_{0≤t≤δε⁻¹} ∫_0^t sup_{k,k_𝔣 ∈ ℤ_L^d} |𝒴_{m,n}^{η,ι,η_𝔣,ι_𝔣}(t,t_𝔣,k,k_𝔣)| dt_𝔣
  ≤ Λ (Λδ)^{n/4} L^{d+(2d+A+2)/P}`.
Suprema and the integral are taken in `[0,∞]` (no integrability or boundedness side condition). -/
def FlowerKernelNormBound {d : ℕ} {L : ℝ} [Fact (0 < L)] (ε : ℝ) (Q : Fin 2 → Multiplier d)
    (fIni : Fin 2 → WienerAlgebra d L) (N : ℕ) (Λ δ A : ℝ) : Prop :=
  ∀ (η η𝔣 : Fin 2) (ι ι𝔣 : ℤˣ) (m : ℕ) (hm : 1 ≤ m), m ≤ N →
    ∀ n : ℕ, 4 ∣ n → 4 * m ≤ n → n ≤ 4 * m * (4 * N + 1) →
      ⨆ t ∈ Icc (0 : ℝ) (δ * ε⁻¹), ∫⁻ t𝔣 in Icc (0 : ℝ) t,
          ⨆ (k : Fin d → ℤ) (k𝔣 : Fin d → ℤ),
            ‖flowerKernelSum ε Q fIni N m n hm η ι η𝔣 ι𝔣 t t𝔣 k k𝔣‖ₑ ≤
        ENNReal.ofReal (Λ * (Λ * δ) ^ (n / 4) * L ^ ((d : ℝ) + (2 * d + A + 2) / (5 * d + 2)))

end WaveTurbulence
