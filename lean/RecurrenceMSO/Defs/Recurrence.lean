/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.Topology.Basic

/-!
# Definitions for linear recurrence sequences, dominant groups, and value sets

Pure term-mode definitions for Proposition 1.4, Remark 7.1, and Section 8 of
"The monadic theory of non-degenerate simple linear recurrence values is decidable for three
dominant roots" (v1.06):

* `domEval α z`: real part of the dominant exponential sum `∑_j α_j z_j`.
* `domOrbitCoset γ q0 a`: closure in `ℂʳ` of `{γ^{q0 m + a} : m ∈ ℕ}` (the `a`-th component of
  the dominant group `G_γ` when `q0 = [G_γ : T_0]`).
* `IsPosComponent`, `IsZeroReachingComponent`: positive (`F > 0` everywhere on the component) and
  zero-reaching (`F` takes both `≤ 0` and `> 0` values on the component).
* `NonDegenerateDom`, `ConjClosedDom`: non-degeneracy and real conjugate closure of dominant roots.
* `gaussPow`, `uOrder5`, `uOrder8D2`, `uOrder8D1`: exact integer recurrences of Examples 8.1, 8.3,
  and 8.4 (Proposition 1.4).
* `valueSetNat u` (`P_u = {u_n : n ∈ ℕ} ∩ ℕ`) and `HasBlock111Mod4 u` (occurrence of consecutive
  residues `(1, 1, 1)` modulo `4` in the increasing enumeration `Nat.nth (· ∈ P_u)`).
-/

@[expose] public section

namespace RecurrenceMSO

/-- Real part of the dominant exponential sum `F(z) = Re(∑_j α_j z_j)`. -/
def domEval {r : ℕ} (α z : Fin r → ℂ) : ℝ :=
  (∑ j : Fin r, α j * z j).re

/-- Closure in `ℂʳ` of the orbit coset `{γ^{q0 * m + a} : m ∈ ℕ}`. -/
def domOrbitCoset {r : ℕ} (γ : Fin r → ℂ) (q0 a : ℕ) : Set (Fin r → ℂ) :=
  closure (Set.range fun m : ℕ => fun j : Fin r => (γ j) ^ (q0 * m + a))

/-- A component `C` is positive if `domEval α z > 0` for every `z ∈ C`. -/
def IsPosComponent {r : ℕ} (α : Fin r → ℂ) (C : Set (Fin r → ℂ)) : Prop :=
  ∀ z ∈ C, 0 < domEval α z

/-- A component `C` is zero-reaching if `domEval α` takes both `≤ 0` and `> 0` values on `C`. -/
def IsZeroReachingComponent {r : ℕ} (α : Fin r → ℂ) (C : Set (Fin r → ℂ)) : Prop :=
  (∃ z ∈ C, domEval α z ≤ 0) ∧ (∃ z ∈ C, 0 < domEval α z)

/-- Normalized dominant roots `γ : Fin r → ℂ`: unit modulus, pairwise non-degenerate
(`(γ_i / γ_j)^m ≠ 1` for `i ≠ j` and `m ≥ 1`). -/
def NonDegenerateDom {r : ℕ} (γ : Fin r → ℂ) : Prop :=
  (∀ j, ‖γ j‖ = 1) ∧
    ∀ i j : Fin r, i ≠ j → ∀ m : ℕ, 0 < m → (γ i / γ j) ^ m ≠ 1

/-- Real-valued dominant data: nonzero coefficients `α_j ≠ 0` and closed under complex
conjugation `(γ_j, α_j) ↦ (conj γ_j, conj α_j)`. -/
def ConjClosedDom {r : ℕ} (γ α : Fin r → ℂ) : Prop :=
  (∀ j, α j ≠ 0) ∧
    ∀ j : Fin r, ∃ j' : Fin r, γ j' = starRingEnd ℂ (γ j) ∧ α j' = starRingEnd ℂ (α j)

/-- Exact real and imaginary parts of `(a + b i)^n` in `ℤ[i]`. -/
def gaussPow (a b : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
    let p := gaussPow a b n
    (a * p.1 - b * p.2, a * p.2 + b * p.1)

/-- Order-5 mixed witness (Example 8.1, Proposition 1.4(1)):
`u_n = 5(-25)^n + 4 Re((15 + 20i)^n) + 2 Re((-7 + 24i)^n)`. -/
def uOrder5 (n : ℕ) : ℤ :=
  5 * (-25) ^ n + 4 * (gaussPow 15 20 n).1 + 2 * (gaussPow (-7) 24 n).1

/-- Order-8 non-prodisjunctive recurrence at `D = 2` (Example 8.3, Proposition 1.4(2)):
`R = 6500`, `λ_1 = 3900 + 5200i`, `λ_2 = 2500 + 6000i`, `λ_3 = 3300 + 5600i`. -/
def uOrder8D2 (n : ℕ) : ℤ :=
  599 * 6500 ^ n +
    200 * ((gaussPow 3900 5200 n).1 + (gaussPow 2500 6000 n).1 + (gaussPow 3300 5600 n).1) +
    (-1) ^ n

/-- Order-8 non-prodisjunctive recurrence at `D = 1` (Example 8.4, Proposition 1.4(2)):
`R = 5000`, `λ_1 = 3000 + 4000i`, `λ_2 = -1400 + 4800i`, `λ_3 = 4680 - 1760i`. -/
def uOrder8D1 (n : ℕ) : ℤ :=
  203 * 5000 ^ n +
    100 * ((gaussPow 3000 4000 n).1 + (gaussPow (-1400) 4800 n).1 + (gaussPow 4680 (-1760) n).1) +
    (-1) ^ n

/-- Non-negative value set `P_u = {u_n : n ∈ ℕ} ∩ ℕ`. -/
def valueSetNat (u : ℕ → ℤ) : Set ℕ :=
  {k : ℕ | ∃ n : ℕ, u n = (k : ℤ)}

/-- Occurrence of the consecutive residue block `(1, 1, 1)` modulo `4` in the strictly increasing
enumeration `p_m = Nat.nth (· ∈ P_u) m`. -/
def HasBlock111Mod4 (u : ℕ → ℤ) : Prop :=
  ∃ m : ℕ,
    Nat.nth (· ∈ valueSetNat u) m % 4 = 1 ∧
    Nat.nth (· ∈ valueSetNat u) (m + 1) % 4 = 1 ∧
    Nat.nth (· ∈ valueSetNat u) (m + 2) % 4 = 1

end RecurrenceMSO
