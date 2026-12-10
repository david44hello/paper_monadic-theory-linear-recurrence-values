/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import RecurrenceMSO.Limits.Order5
public import RecurrenceMSO.Limits.MinimalOrder
public import RecurrenceMSO.Limits.Order8D2
public import RecurrenceMSO.Limits.Order8D1

/-!
# Proposition 1.4: Limits of the prodisjunctivity method

Combines Examples 8.1, 8.3, 8.4 and Lemma 8.2 into the complete statement of Proposition 1.4
(Parts (1) and (2)).
-/

@[expose] public section

namespace RecurrenceMSO

/-- **Proposition 1.4 (Parts (1) and (2), complete).** -/
theorem prop_1_4_limits_of_method :
    ((∃ (γ α : Fin 5 → ℂ),
        NonDegenerateDom γ ∧ ConjClosedDom γ α ∧
        (∀ n : ℕ, (uOrder5 n : ℝ) = (25 : ℝ) ^ n * domEval α (fun j => (γ j) ^ n)) ∧
        IsConnected (domOrbitCoset γ 2 0) ∧
        IsPosComponent α (domOrbitCoset γ 2 0) ∧
        IsZeroReachingComponent α (domOrbitCoset γ 2 1)) ∧
      (∀ (r : ℕ), r ≤ 4 → ∀ (γ α : Fin r → ℂ),
        NonDegenerateDom γ → ConjClosedDom γ α →
        ∀ (q0 : ℕ), 0 < q0 → ∀ (a b : ℕ),
          ¬ (IsPosComponent α (domOrbitCoset γ q0 a) ∧
             IsZeroReachingComponent α (domOrbitCoset γ q0 b)))) ∧
    (((∃ (γ α : Fin 7 → ℂ),
        NonDegenerateDom γ ∧ ConjClosedDom γ α ∧
        (∀ n : ℕ, (uOrder8D2 n : ℝ) =
          (6500 : ℝ) ^ n * domEval α (fun j => (γ j) ^ n) + (-1 : ℝ) ^ n) ∧
        IsConnected (domOrbitCoset γ 2 0) ∧
        (∀ w1 w2 : ℂ, ‖w1‖ = 1 → ‖w2‖ = 1 →
          ∃ z ∈ domOrbitCoset γ 2 0, z 1 = w1 ∧ z 3 = w2) ∧
        IsPosComponent α (domOrbitCoset γ 2 0) ∧
        IsZeroReachingComponent α (domOrbitCoset γ 2 1)) ∧
      Set.Infinite (valueSetNat uOrder8D2) ∧
      Set.Infinite {m : ℕ | Nat.nth (· ∈ valueSetNat uOrder8D2) m % 4 = 1} ∧
      Set.Infinite {m : ℕ | Nat.nth (· ∈ valueSetNat uOrder8D2) m % 4 = 3} ∧
      ¬ HasBlock111Mod4 uOrder8D2) ∧
     ((∃ (γ α : Fin 7 → ℂ),
        NonDegenerateDom γ ∧ ConjClosedDom γ α ∧
        (∀ n : ℕ, (uOrder8D1 n : ℝ) =
          (5000 : ℝ) ^ n * domEval α (fun j => (γ j) ^ n) + (-1 : ℝ) ^ n) ∧
        IsConnected (domOrbitCoset γ 2 0) ∧
        IsPosComponent α (domOrbitCoset γ 2 0) ∧
        IsZeroReachingComponent α (domOrbitCoset γ 2 1)) ∧
      Set.Infinite (valueSetNat uOrder8D1) ∧
      Set.Infinite {m : ℕ | Nat.nth (· ∈ valueSetNat uOrder8D1) m % 4 = 1} ∧
      Set.Infinite {m : ℕ | Nat.nth (· ∈ valueSetNat uOrder8D1) m % 4 = 3} ∧
      ¬ HasBlock111Mod4 uOrder8D1)) :=
  ⟨⟨example_8_1_order5, lemma_8_2_minimal_order⟩,
   ⟨example_8_3_order8_D2, example_8_4_order8_D1⟩⟩

end RecurrenceMSO
