/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Group.Basic
import RecurrenceMSO.Limits
import RecurrenceMSO.Torus.Averaging
import RecurrenceMSO.Analytic.Sublevel

/-!
# Palomar Comparator Solution

Complete kernel-checked proofs of all three standalone challenge theorems declared in
`RegistryChallenge.lean`, bridged directly to the library proofs in `RecurrenceMSO`.
-/

@[expose] public section

namespace RecurrenceMSORegistry

open MeasureTheory

/-! ### Definitions for Proposition 1.4 (limits of the method) -/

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

/-- Normalized dominant roots `γ : Fin r → ℂ`: unit modulus, pairwise non-degenerate. -/
def NonDegenerateDom {r : ℕ} (γ : Fin r → ℂ) : Prop :=
  (∀ j, ‖γ j‖ = 1) ∧
    ∀ i j : Fin r, i ≠ j → ∀ m : ℕ, 0 < m → (γ i / γ j) ^ m ≠ 1

/-- Real-valued dominant data: nonzero coefficients and conjugate closure. -/
def ConjClosedDom {r : ℕ} (γ α : Fin r → ℂ) : Prop :=
  (∀ j, α j ≠ 0) ∧
    ∀ j : Fin r, ∃ j' : Fin r, γ j' = starRingEnd ℂ (γ j) ∧ α j' = starRingEnd ℂ (α j)

/-- Exact real and imaginary parts of `(a + b i)^n` in `ℤ[i]`. -/
def gaussPow (a b : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
    let p := gaussPow a b n
    (a * p.1 - b * p.2, a * p.2 + b * p.1)

/-- Order-5 mixed witness (Example 8.1, Proposition 1.4(1)). -/
def uOrder5 (n : ℕ) : ℤ :=
  5 * (-25) ^ n + 4 * (gaussPow 15 20 n).1 + 2 * (gaussPow (-7) 24 n).1

/-- Order-8 non-prodisjunctive recurrence at `D = 2` (Example 8.3, Proposition 1.4(2)). -/
def uOrder8D2 (n : ℕ) : ℤ :=
  599 * 6500 ^ n +
    200 * ((gaussPow 3900 5200 n).1 + (gaussPow 2500 6000 n).1 + (gaussPow 3300 5600 n).1) +
    (-1) ^ n

/-- Order-8 non-prodisjunctive recurrence at `D = 1` (Example 8.4, Proposition 1.4(2)). -/
def uOrder8D1 (n : ℕ) : ℤ :=
  203 * 5000 ^ n +
    100 * ((gaussPow 3000 4000 n).1 + (gaussPow (-1400) 4800 n).1 + (gaussPow 4680 (-1760) n).1) +
    (-1) ^ n

/-- Non-negative value set `P_u = {u_n : n ∈ ℕ} ∩ ℕ`. -/
def valueSetNat (u : ℕ → ℤ) : Set ℕ :=
  {k : ℕ | ∃ n : ℕ, u n = (k : ℤ)}

/-- Occurrence of the consecutive residue block `(1, 1, 1)` modulo `4` in `Nat.nth (· ∈ P_u)`. -/
def HasBlock111Mod4 (u : ℕ → ℤ) : Prop :=
  ∃ m : ℕ,
    Nat.nth (· ∈ valueSetNat u) m % 4 = 1 ∧
    Nat.nth (· ∈ valueSetNat u) (m + 1) % 4 = 1 ∧
    Nat.nth (· ∈ valueSetNat u) (m + 2) % 4 = 1

/-! ### Definitions for Theorem 5.3 (torus averaging principle) -/

/-- The `D`-dimensional torus `(ℝ / ℤ)^D` with normalized Haar probability measure `volume`. -/
abbrev Torus (D : ℕ) : Type := Fin D → UnitAddCircle

/-- `θ : Torus D` is totally irrational (`∑ m_i θ_i ≠ 0` in `ℝ / ℤ` for all `m ∈ ℤ^D \ {0}`). -/
def IsIrrationalRotation {D : ℕ} (θ : Torus D) : Prop :=
  ∀ m : Fin D → ℤ, m ≠ 0 → ∑ i : Fin D, m i • θ i ≠ 0

/-- Component index `n mod q0` in `Fin q0`. -/
def modFin {q0 : ℕ} (hq0 : 0 < q0) (n : ℕ) : Fin q0 :=
  ⟨n % q0, Nat.mod_lt n hq0⟩

/-- Shifted component index `(a + d) mod q0` in `Fin q0`. -/
def shiftModFin {q0 : ℕ} (hq0 : 0 < q0) (a : Fin q0) (d : ℤ) : Fin q0 :=
  ⟨Int.toNat (((a.1 : ℤ) + d) % (q0 : ℤ)),
    (Int.toNat_lt (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hq0.ne'))).mpr
      (Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hq0))⟩

/-- Dominant part `v_n = R^n F_{n mod q0}(n θ₀)`. -/
noncomputable def domPart {D q0 : ℕ} (hq0 : 0 < q0) (R : ℝ) (θ₀ : Torus D)
    (F : Fin q0 → Torus D → ℝ) (n : ℕ) : ℝ :=
  R ^ n * F (modFin hq0 n) ((n : ℤ) • θ₀)

/-- Open slice set `𝒥_d(α, β)`. -/
def sliceSet {D q0 : ℕ} (hq0 : 0 < q0) (R : ℝ) (θ₀ : Torus D)
    (F : Fin q0 → Torus D → ℝ) (a1 : Fin q0) (d : ℤ) (α β : ℝ) : Set (Torus D) :=
  {x : Torus D |
    0 < F a1 x ∧
    α * F a1 x < R ^ d * F (shiftModFin hq0 a1 d) (x + d • θ₀) ∧
    R ^ d * F (shiftModFin hq0 a1 d) (x + d • θ₀) < β * F a1 x}

/-- Target `(DPR)` (conditions (P1)–(P4)). -/
def SatisfiesDPR {D q0 : ℕ} (hq0 : 0 < q0) (R : ℝ) (θ₀ : Torus D)
    (F : Fin q0 → Torus D → ℝ) (ℓ N T : ℕ) (t ns : Fin ℓ → ℕ) : Prop :=
  (∀ j : Fin ℓ, N ≤ ns j) ∧
  (∀ j : Fin ℓ, ns j % T = t j % T) ∧
  (∀ j : Fin ℓ, 0 < domPart hq0 R θ₀ F (ns j)) ∧
  StrictMono (fun j : Fin ℓ => domPart hq0 R θ₀ F (ns j)) ∧
  (∀ (hℓ : 0 < ℓ) (m : ℕ),
    domPart hq0 R θ₀ F (ns ⟨0, hℓ⟩) < domPart hq0 R θ₀ F m →
    domPart hq0 R θ₀ F m < domPart hq0 R θ₀ F (ns ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩) →
    ∃ j : Fin ℓ, ns j = m)

/-! ### Private bridge lemmas linking standalone recursive `gaussPow` to `RecurrenceMSO` -/

private lemma gaussPow_eq_lib (a b : ℤ) (n : ℕ) :
    gaussPow a b n = RecurrenceMSO.gaussPow a b n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [gaussPow, RecurrenceMSO.gaussPow, ih]

private lemma uOrder5_eq_lib : uOrder5 = RecurrenceMSO.uOrder5 := by
  funext n; simp [uOrder5, RecurrenceMSO.uOrder5, gaussPow_eq_lib]

private lemma uOrder8D2_eq_lib : uOrder8D2 = RecurrenceMSO.uOrder8D2 := by
  funext n; simp [uOrder8D2, RecurrenceMSO.uOrder8D2, gaussPow_eq_lib]

private lemma uOrder8D1_eq_lib : uOrder8D1 = RecurrenceMSO.uOrder8D1 := by
  funext n; simp [uOrder8D1, RecurrenceMSO.uOrder8D1, gaussPow_eq_lib]

/-! ### Compared theorems -/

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
      ¬ HasBlock111Mod4 uOrder8D1)) := by
  rw [uOrder5_eq_lib, uOrder8D2_eq_lib, uOrder8D1_eq_lib]
  exact RecurrenceMSO.prop_1_4_limits_of_method

theorem thm_5_3_averaging_principle {D q0 ℓ T D0 N0 : ℕ}
    (hq0 : 0 < q0) (hℓ : 2 ≤ ℓ) (hT : 2 ≤ T) (hqT : q0 ∣ T) (hD0 : 1 ≤ D0)
    (R : ℝ) (hR : 1 < R) (θ₀ : Torus D) (hθ : IsIrrationalRotation ((q0 : ℤ) • θ₀))
    (F : Fin q0 → Torus D → ℝ) (hF_cont : ∀ a, Continuous (F a))
    (hF_zero : ∀ a, volume {x : Torus D | F a x = 0} = 0)
    (hF_bdry : ∀ a (c : ℝ), 0 < c → volume (frontier {x : Torus D | 0 ≤ F a x ∧ F a x ≤ c}) = 0)
    (hGrow : ∀ m : ℕ, N0 ≤ m → R ^ ((2 : ℝ) / 3 * m) ≤ |domPart hq0 R θ₀ F m|)
    (t : Fin ℓ → ℕ) (I : Set (Torus D))
    (hI_open : IsOpen I) (hI_bdry : volume (frontier I) = 0) (hI_pos : 0 < (volume I).toReal)
    (cmin : ℝ) (hcmin : 0 < cmin)
    (hFcmin : ∀ x ∈ I, cmin ≤ F (modFin hq0 (t ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hℓ⟩)) x)
    (b : Fin ℓ → ℕ) (hb0 : b ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hℓ⟩ = 0)
    (hb_pos : ∀ j : Fin ℓ, 0 < j.1 → 1 ≤ b j)
    (hb_mod : ∀ j : Fin ℓ,
      ((b j : ℤ) - ((t j : ℤ) - (t ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hℓ⟩ : ℤ))) % (T : ℤ) = 0)
    (δ : Fin ℓ → ℝ) (hδ0 : δ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hℓ⟩ = 1)
    (hδ_mono : StrictMono δ) (hδ_lt : ∀ j : Fin ℓ, δ j < Real.sqrt R)
    (hWin : ∀ x ∈ I, ∀ (j : Fin ℓ) (hj : 0 < j.1),
      δ ⟨j.1 - 1, Nat.lt_trans (Nat.sub_lt hj Nat.one_pos) j.2⟩ *
        F (modFin hq0 (t ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hℓ⟩)) x <
        R ^ (b j) * F (modFin hq0 (t j)) (x + (b j : ℤ) • θ₀) ∧
      R ^ (b j) * F (modFin hq0 (t j)) (x + (b j : ℤ) • θ₀) <
        δ j * F (modFin hq0 (t ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hℓ⟩)) x)
    (hShort : ∀ d : ℤ, d < (D0 : ℤ) → (∀ j : Fin ℓ, (b j : ℤ) ≠ d) →
      Disjoint I (sliceSet hq0 R θ₀ F
        (modFin hq0 (t ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hℓ⟩)) d 1
        (δ ⟨ℓ - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hℓ) Nat.one_pos⟩)))
    (hSliceBdry : ∀ d : ℕ, D0 ≤ d →
      volume (frontier (sliceSet hq0 R θ₀ F
        (modFin hq0 (t ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hℓ⟩)) d 1
        (δ ⟨ℓ - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hℓ) Nat.one_pos⟩))) = 0)
    (hTail : ∑' d : {d : ℕ // D0 ≤ d ∧ ∀ j : Fin ℓ, b j ≠ d},
      volume (sliceSet hq0 R θ₀ F
        (modFin hq0 (t ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hℓ⟩)) d.1 1
        (δ ⟨ℓ - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hℓ) Nat.one_pos⟩)) <
      volume I / 10) :
    (∃ N1 : ℕ, ∀ N : ℕ, N1 ≤ N →
      ((4 : ℝ) / 5) * ((volume I).toReal / (T : ℝ)) * (N : ℝ) ≤
        (({n : ℕ | N ≤ n ∧ n ≤ 2 * N ∧
          n % T = t ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hℓ⟩ % T ∧
          SatisfiesDPR hq0 R θ₀ F ℓ N T t (fun j => n + b j)}.ncard) : ℝ)) ∧
    (∀ N : ℕ, 1 ≤ N → ∃ ns : Fin ℓ → ℕ, SatisfiesDPR hq0 R θ₀ F ℓ N T t ns) :=
  RecurrenceMSO.thm_5_3_averaging_principle hq0 hℓ hT hqT hD0 R hR θ₀ hθ F hF_cont hF_zero
    hF_bdry hGrow t I hI_open hI_bdry hI_pos cmin hcmin hFcmin b hb0 hb_pos hb_mod δ hδ0
    hδ_mono hδ_lt hWin hShort hSliceBdry hTail

theorem lem_5_4_analytic_sublevel {k0 : ℕ} (hk0 : 1 ≤ k0)
    (x0 : Fin k0 → ℝ) (r : ℝ) (hr : 0 < r)
    (V : Submodule ℝ ((Fin k0 → ℝ) → ℝ)) [Module.Finite ℝ V]
    (hAnalytic : ∀ g ∈ V, ∀ x ∈ Metric.closedBall x0 r, AnalyticAt ℝ g x) :
    ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, 1 ≤ M ∧
      ∀ g ∈ V, (∃ x ∈ Metric.closedBall x0 r, g x ≠ 0) →
      ∀ ζ : ℝ, 0 < ζ →
        (volume {x ∈ Metric.closedBall x0 r | |g x| ≤ ζ}).toReal ≤
          C * (ζ / ⨆ x : Metric.closedBall x0 r, |g x.1|) ^ ((1 : ℝ) / (M : ℝ)) :=
  RecurrenceMSO.lem_5_4_analytic_sublevel hk0 x0 r hr V hAnalytic

end RecurrenceMSORegistry
