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

/-!
# Standalone Palomar challenge statements

Standalone Mathlib-only challenge statements for three unconditional core engines from
"The monadic theory of non-degenerate simple linear recurrence values is decidable for three
dominant roots" (Dave Goel, v1.06):

1. `prop_1_4_limits_of_method` (**Proposition 1.4, Parts (1) and (2)**): complete resolution of
   the limits of the prodisjunctivity method — (1) explicit order-5 mixed witness (`uOrder5`) with
   one positive and one zero-reaching component, together with sharp minimality showing no
   non-degenerate real dominant group with `r ≤ 4` roots admits both kinds of component; and (2)
   both explicit order-8 recurrences (`uOrder8D2` at `D = 2`, `uOrder8D1` at `D = 1`) whose
   non-negative value sets take residues `1` and `3 mod 4` infinitely often while never realizing
   the consecutive block `(1, 1, 1)`.
2. `thm_5_3_averaging_principle` (**Theorem 5.3, discrete-to-continuous averaging principle**):
   on a `D`-dimensional torus `𝕋^D` (`D ≥ 1`), under an irrational rotation and sequence growth
   bound, any continuous pattern `(I, b, δ, D_0)` satisfying conditions (a)–(d) yields at least
   `(4/5) (μ(I) / T) N` realizations of `(DPR)` in `[N, 2N]` for all large `N`.
3. `lem_5_4_analytic_sublevel` (**Lemma 5.4, uniform sublevel-set measure decay**): for any
   finite-dimensional real vector space `V` of functions real-analytic on a neighborhood of a
   compact ball `U_0 ⊂ ℝ^{k_0}` (`k_0 ≥ 1`), there exist uniform constants `C > 0` and `M ≥ 1`
   such that `vol({ξ ∈ U_0 : |g(ξ)| ≤ ζ}) ≤ C (ζ / ‖g‖_{L^∞(U_0)})^{1/M}` for all nonzero
   `g ∈ V` and `ζ > 0`.

This file is Comparator statement-side scaffolding carrying 3 deliberate open-proof placeholders;
the complete proofs live in `lean/RecurrenceMSO/` and `lean/RegistrySolution.lean` (complete
proofs with zero open placeholders, strictly Lean's three standard kernel foundations). The
paper's MSO decidability theorems (Theorems 1.1–1.3) and all decidability / computability claims
are not formalized in Lean.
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

/-! ### Compared theorems -/

/-- **Proposition 1.4 (Parts (1) and (2), limits of the prodisjunctivity method).**
1. The order-5 integer recurrence `uOrder5` has a non-degenerate simple real dominant system of
   5 roots of modulus 25 with `q0 = 2`, one positive component (`a = 0`) and one zero-reaching
   component (`a = 1`), and no non-degenerate conjugate-closed dominant system with `r ≤ 4` roots
   (hence no simple non-degenerate integer LRS of order `k ≤ 4`) has both a positive and a
   zero-reaching component.
2. Both order-8 integer recurrences `uOrder8D2` (`D = 2`, `R = 6500`) and `uOrder8D1` (`D = 1`,
   `R = 5000`) have infinite non-negative value sets whose increasing enumerations take both
   residues `1` and `3 mod 4` infinitely often, yet neither realizes the consecutive block
   `(1, 1, 1)` modulo `4` (in particular, neither increasing enumeration is prodisjunctive). -/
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
  sorry

/-- **Theorem 5.3 (discrete-to-continuous averaging principle on `𝕋^D`).**
Given a `D`-dimensional torus with irrational rotation `q0 • θ₀`, continuous component functions
`F : Fin q0 → Torus D → ℝ` whose zero sets and level boundaries have Haar measure zero, sequence
growth `|v_m| ≥ R^{(2/3) m}` for `m ≥ N0`, and continuous pattern data `(I, b, δ, D0)` meeting
conditions (a)–(d), for all sufficiently large `N` at least `(4/5) (μ(I) / T) N` integers
`n ∈ [N, 2N]` with `n ≡ t 0 (mod T)` realize `(DPR)` via `n_j = n + b_j`. -/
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
  sorry

/-- **Lemma 5.4 (uniform sublevel-set measure decay for real-analytic function spaces).**
Let `U_0 = closedBall x_0 r ⊂ ℝ^{k_0}` (`k_0 ≥ 1`, `r > 0`) and let `V` be a finite-dimensional
real vector space of functions that are real-analytic on a neighborhood of `U_0`. Then there exist
uniform constants `C > 0` and `M ≥ 1` such that for every `g ∈ V` not identically zero on `U_0`
and every `ζ > 0`, `vol({ξ ∈ U_0 : |g(ξ)| ≤ ζ}) ≤ C (ζ / sup_{U_0} |g|)^{1/M}`. -/
theorem lem_5_4_analytic_sublevel {k0 : ℕ} (hk0 : 1 ≤ k0)
    (x0 : Fin k0 → ℝ) (r : ℝ) (hr : 0 < r)
    (V : Submodule ℝ ((Fin k0 → ℝ) → ℝ)) [Module.Finite ℝ V]
    (hAnalytic : ∀ g ∈ V, ∀ x ∈ Metric.closedBall x0 r, AnalyticAt ℝ g x) :
    ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, 1 ≤ M ∧
      ∀ g ∈ V, (∃ x ∈ Metric.closedBall x0 r, g x ≠ 0) →
      ∀ ζ : ℝ, 0 < ζ →
        (volume {x ∈ Metric.closedBall x0 r | |g x| ≤ ζ}).toReal ≤
          C * (ζ / ⨆ x : Metric.closedBall x0 r, |g x.1|) ^ ((1 : ℝ) / (M : ℝ)) :=
  sorry

end RecurrenceMSORegistry
