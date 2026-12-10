/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Refereed Matveev Linear-Forms-in-Logarithms Hypothesis (`Defs/Matveev.lean`)

Explicit named `Prop` hypothesis encapsulating the refereed `M = 3` linear-forms-in-logarithms
estimate of E. M. Matveev (*Izv. Math.* 64 (2000), 1217–1269) in the exact one-angle form used
in Section 3 (`lem:oneangle`, `prop:classical`, `body_B.tex:309–359`).

This module is strictly a **companion** definition — it is **never** imported by
`RegistryChallenge.lean` or `RegistrySolution.lean`, and all three Palomar Comparator targets
remain 100% unconditional over Lean's three standard kernel foundations.
-/

@[expose] public section

namespace RecurrenceMSO

/-- **Named refereed hypothesis (`Matveev 2000`, `Izv. Math.` 64):**
Uniform `M = 3` lower bound on `|ξ ζ^n - 1|` for a fixed non-root-of-unity algebraic unit `ζ ∈ S¹`
and varying unit `ξ ∈ S¹` of bounded degree and height parameter `H ≥ 1`. -/
def MatveevUnitBound (ζ : ℂ) (heightOf : ℂ → ℝ) : Prop :=
  ∃ (cM CM : ℝ), 0 < cM ∧ 0 < CM ∧
    ∀ (ξ : ℂ), ‖ξ‖ = 1 → ∀ (H : ℝ), 1 ≤ H → heightOf ξ ≤ H →
      ∀ (n : ℕ), 2 ≤ n → cM * H ≤ (n : ℝ) →
        Real.exp (-CM * H * Real.log (n : ℝ)) ≤ ‖ξ * ζ ^ n - 1‖

/-- **Named one-angle consequence (`lem:oneangle`, `body_B.tex:315–320`):**
Uniform Diophantine lower bound `|Re(η ζ^n) - t| ≥ exp(-C_A H log n)` for `n ≥ max 2 (c_A H)`. -/
def OneAngleLowerBound (ζ : ℂ) (heightPair : ℂ → ℝ → ℝ) : Prop :=
  ∃ (cA CA : ℝ), 0 < cA ∧ 0 < CA ∧
    ∀ (η : ℂ) (t H : ℝ), ‖η‖ = 1 → 1 ≤ H → heightPair η t ≤ H →
      ∀ (n : ℕ), 2 ≤ n → cA * H ≤ (n : ℝ) →
        Real.exp (-CA * H * Real.log (n : ℝ)) ≤ |(η * ζ ^ n).re - t|

end RecurrenceMSO
