/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# Definitions for torus dynamics, slice sets, and discrete pattern realization (DPR)

Pure term-mode definitions for Section 5 (Theorem 5.3, Lemma 5.4, Corollary 5.5) of
"The monadic theory of non-degenerate simple linear recurrence values is decidable for three
dominant roots" (v1.06).

We model the `D`-dimensional torus `𝕋^D = (ℝ / 2πℤ)^D` via `Fin D → UnitAddCircle` (`(ℝ / ℤ)^D`),
on which Mathlib's product Lebesgue measure `MeasureTheory.volume` is already the normalized
Haar probability measure `μ`.
-/

@[expose] public section

namespace RecurrenceMSO

open MeasureTheory

/-- The `D`-dimensional torus `(ℝ / ℤ)^D`, carrying normalized Haar probability measure `volume`. -/
abbrev Torus (D : ℕ) : Type := Fin D → UnitAddCircle

/-- Normalized Haar probability measure `μ` on `Torus D`. -/
noncomputable abbrev torusHaar (D : ℕ) : Measure (Torus D) := volume

/-- `θ : Torus D` is totally irrational (`1, θ_1, …, θ_D` are `ℚ`-linearly independent, so
`⟨θ⟩` is dense and equidistributed in `Torus D`). -/
def IsIrrationalRotation {D : ℕ} (θ : Torus D) : Prop :=
  ∀ m : Fin D → ℤ, m ≠ 0 → ∑ i : Fin D, m i • θ i ≠ 0

/-- Component index `n mod q0` in `Fin q0`. -/
def modFin {q0 : ℕ} (hq0 : 0 < q0) (n : ℕ) : Fin q0 :=
  ⟨n % q0, Nat.mod_lt n hq0⟩

/-- Shifted component index `(a + d) mod q0` in `Fin q0` for an integer shift `d : ℤ`. -/
def shiftModFin {q0 : ℕ} (hq0 : 0 < q0) (a : Fin q0) (d : ℤ) : Fin q0 :=
  ⟨Int.toNat (((a.1 : ℤ) + d) % (q0 : ℤ)),
    (Int.toNat_lt (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hq0.ne'))).mpr
      (Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hq0))⟩

/-- Dominant part `v_n = R^n F_{n mod q0}(n θ₀)`. -/
noncomputable def domPart {D q0 : ℕ} (hq0 : 0 < q0) (R : ℝ) (θ₀ : Torus D)
    (F : Fin q0 → Torus D → ℝ) (n : ℕ) : ℝ :=
  R ^ n * F (modFin hq0 n) ((n : ℤ) • θ₀)

/-- Open slice set `𝒥_d(α, β) = {x ∈ 𝕋^D : F_{a_1}(x) > 0 ∧ α F_{a_1}(x) < R^d F_{a_1+d}(x + d θ₀) < β F_{a_1}(x)}`. -/
def sliceSet {D q0 : ℕ} (hq0 : 0 < q0) (R : ℝ) (θ₀ : Torus D)
    (F : Fin q0 → Torus D → ℝ) (a1 : Fin q0) (d : ℤ) (α β : ℝ) : Set (Torus D) :=
  {x : Torus D |
    0 < F a1 x ∧
    α * F a1 x < R ^ d * F (shiftModFin hq0 a1 d) (x + d • θ₀) ∧
    R ^ d * F (shiftModFin hq0 a1 d) (x + d • θ₀) < β * F a1 x}

/-- Target `(DPR)` (conditions (P1)–(P4)): indices `ns : Fin ℓ → ℕ` all `≥ N`, congruent to `t j`
modulo `T`, with `0 < v_{ns 0} < v_{ns 1} < … < v_{ns (ℓ-1)}` and no other `v_m` strictly between
`v_{ns 0}` and `v_{ns (ℓ-1)}`. -/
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

end RecurrenceMSO
