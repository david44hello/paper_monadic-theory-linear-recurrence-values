/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Section 7: Automatic no-lower-resonant-partner property for disconnected `r = 3`

Formalizes the structural analysis of Section 7 (`sec:r3`, `body_B.tex:786–795`) for a
non-degenerate simple real linear recurrence with `r = 3` dominant roots and disconnected dominant
group (`q_0 = 2`, `D = 1`), where the two component functions on `ℝ` (periodic mod `2π`) take the
normal form
`F_a(x) = (-1)^a α_1 + 2 β cos(x + c_a)` (`a ∈ Fin 2`, `α_1 ≠ 0`, `β = |α_2| > 0`):

1. **Separated regime (`|α_1| > 2 β`):** one component is strictly positive and the other is
   strictly negative (no zero-reaching component).
2. **Transverse regime (`|α_1| < 2 β`):** every zero `x` of either component `F_b` is simple with
   the *exact same* positive derivative magnitude `|F_b'(x)| = √(4 β^2 - α_1^2) > 0`; therefore,
   for any `R > 1` and any nonzero integer shift `h ≠ 0`, the shifted partner
   `G_h(x) = R^h F_{(a+h) mod 2}(x + h θ)` cannot match the leading derivative magnitude of `F_a`
   at a resonant zero (`R^h s ≠ s`).
3. **Tangent regime (`|α_1| = 2 β`):** one component `b` is everywhere `≤ 0` (negative component,
   so `G_h ≤ 0` for all odd `h`), while the other component `a` is everywhere `≥ 0` and has a
   unique zero modulo `2π` (a double zero with `F_a' = 0` and `F_a'' = 2 β > 0`), so for any
   irrational rotation `θ / (2π) ∉ ℚ` no nonzero even shift `h` maps that zero back into `Z(F_a)`.
-/

@[expose] public section

namespace RecurrenceMSO

/-- Component function `F_a(x) = (-1)^a α_1 + 2 β cos(x + c_a)` for disconnected `r = 3`. -/
noncomputable def r3Comp (α₁ β : ℝ) (c : Fin 2 → ℝ) (a : Fin 2) (x : ℝ) : ℝ :=
  ((-1 : ℝ) ^ a.1) * α₁ + 2 * β * Real.cos (x + c a)

/-- First derivative of `r3Comp`. -/
lemma hasDerivAt_r3Comp (α₁ β : ℝ) (c : Fin 2 → ℝ) (a : Fin 2) (x : ℝ) :
    HasDerivAt (r3Comp α₁ β c a) (-2 * β * Real.sin (x + c a)) x := by
  unfold r3Comp
  have h1 : HasDerivAt (fun t : ℝ => t + c a) 1 x := (hasDerivAt_id x).add_const (c a)
  have h2 : HasDerivAt (fun t : ℝ => Real.cos (t + c a)) (-Real.sin (x + c a) * 1) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (x + c a)).comp x h1
  have h3 : HasDerivAt (fun t : ℝ => 2 * β * Real.cos (t + c a))
      (2 * β * (-Real.sin (x + c a) * 1)) x := h2.const_mul (2 * β)
  have h4 := h3.const_add (((-1 : ℝ) ^ a.1) * α₁)
  convert h4 using 1
  ring

/-- Second derivative of `r3Comp`. -/
lemma hasDerivAt_r3Comp_deriv (_α₁ β : ℝ) (c : Fin 2 → ℝ) (a : Fin 2) (x : ℝ) :
    HasDerivAt (fun t : ℝ => -2 * β * Real.sin (t + c a)) (-2 * β * Real.cos (x + c a)) x := by
  have h1 : HasDerivAt (fun t : ℝ => t + c a) 1 x := (hasDerivAt_id x).add_const (c a)
  have h2 : HasDerivAt (fun t : ℝ => Real.sin (t + c a)) (Real.cos (x + c a) * 1) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (x + c a)).comp x h1
  have h3 := h2.const_mul (-2 * β)
  convert h3 using 1
  ring

/-- **Case 1 (`|α₁| > 2 β`):** One component is strictly positive everywhere and the other is
strictly negative everywhere. -/
theorem r3_separated_dichotomy {α₁ β : ℝ} (hβ : 0 < β) (hgt : 2 * β < |α₁|) (c : Fin 2 → ℝ) :
    ∃ aPos aNeg : Fin 2, aPos ≠ aNeg ∧
      (∀ x : ℝ, 0 < r3Comp α₁ β c aPos x) ∧
      (∀ x : ℝ, r3Comp α₁ β c aNeg x < 0) := by
  rcases lt_or_gt_of_ne (show α₁ ≠ 0 by intro h; rw [h, abs_zero] at hgt; linarith) with hneg | hpos
  · refine ⟨1, 0, by decide, fun x => ?_, fun x => ?_⟩
    · unfold r3Comp
      have hab : |α₁| = -α₁ := abs_of_neg hneg
      have hcos := Real.neg_one_le_cos (x + c 1)
      simp only [Fin.val_one, pow_one]; nlinarith
    · unfold r3Comp
      have hab : |α₁| = -α₁ := abs_of_neg hneg
      have hcos := Real.cos_le_one (x + c 0)
      simp only [Fin.val_zero, pow_zero, one_mul]; nlinarith
  · refine ⟨0, 1, by decide, fun x => ?_, fun x => ?_⟩
    · unfold r3Comp
      have hab : |α₁| = α₁ := abs_of_pos hpos
      have hcos := Real.neg_one_le_cos (x + c 0)
      simp only [Fin.val_zero, pow_zero, one_mul]; nlinarith
    · unfold r3Comp
      have hab : |α₁| = α₁ := abs_of_pos hpos
      have hcos := Real.cos_le_one (x + c 1)
      simp only [Fin.val_one, pow_one]; nlinarith

/-- **Case 2 (`|α₁| < 2 β`, Section 7 bullet 1):** At every zero `x` of `F_b` (`b ∈ Fin 2`), the
derivative magnitude equals the component-independent positive constant `√(4 β^2 - α₁^2)`. -/
theorem r3_transverse_same_slope {α₁ β : ℝ}
    (c : Fin 2 → ℝ) (b : Fin 2) {x : ℝ} (hz : r3Comp α₁ β c b x = 0) :
    |deriv (r3Comp α₁ β c b) x| = Real.sqrt (4 * β ^ 2 - α₁ ^ 2) := by
  have hd : deriv (r3Comp α₁ β c b) x = -2 * β * Real.sin (x + c b) :=
    (hasDerivAt_r3Comp α₁ β c b x).deriv
  rw [hd]
  have hcos_eq : 2 * β * Real.cos (x + c b) = -(((-1 : ℝ) ^ b.1) * α₁) := by
    unfold r3Comp at hz; linarith
  have hsign_sq : ((-1 : ℝ) ^ b.1) ^ 2 = 1 := by
    fin_cases b <;> norm_num
  have htrig : Real.sin (x + c b) ^ 2 + Real.cos (x + c b) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (x + c b)
  have hsq : (-2 * β * Real.sin (x + c b)) ^ 2 = 4 * β ^ 2 - α₁ ^ 2 := by
    have h1 : (2 * β * Real.cos (x + c b)) ^ 2 = α₁ ^ 2 := by
      rw [hcos_eq]; nlinarith [hsign_sq]
    nlinarith [htrig]
  rw [← Real.sqrt_sq_eq_abs, hsq]

/-- **Case 2 consequence:** For `R > 1` and any nonzero integer shift `h ≠ 0`, a shifted partner
`G_h(x) = R^h F_b(x + h θ)` at a resonant zero cannot have the same leading derivative magnitude
as `F_a` at `z₀` (`R^h s ≠ s`). -/
theorem r3_transverse_no_same_leading_part {α₁ β R : ℝ} (hβ : 0 < β) (hlt : |α₁| < 2 * β)
    (hR : 1 < R) (c : Fin 2 → ℝ) (a b : Fin 2) {z₀ θ : ℝ} {h : ℤ} (hh : h ≠ 0)
    (hz0 : r3Comp α₁ β c a z₀ = 0) (hz1 : r3Comp α₁ β c b (z₀ + (h : ℝ) * θ) = 0) :
    |deriv (fun x : ℝ => R ^ h * r3Comp α₁ β c b (x + (h : ℝ) * θ)) z₀| ≠
      |deriv (r3Comp α₁ β c a) z₀| := by
  have hd_shift : HasDerivAt (fun x : ℝ => R ^ h * r3Comp α₁ β c b (x + (h : ℝ) * θ))
      (R ^ h * (-2 * β * Real.sin (z₀ + (h : ℝ) * θ + c b))) z₀ := by
    have h1 : HasDerivAt (fun x : ℝ => x + (h : ℝ) * θ) 1 z₀ := (hasDerivAt_id z₀).add_const _
    have h2 := (hasDerivAt_r3Comp α₁ β c b (z₀ + (h : ℝ) * θ)).comp z₀ h1
    simpa [mul_one] using h2.const_mul (R ^ h)
  rw [hd_shift.deriv, abs_mul, abs_of_pos (zpow_pos (by linarith) h)]
  have hdb : deriv (r3Comp α₁ β c b) (z₀ + (h : ℝ) * θ) =
      -2 * β * Real.sin (z₀ + (h : ℝ) * θ + c b) :=
    (hasDerivAt_r3Comp α₁ β c b _).deriv
  rw [← hdb, r3_transverse_same_slope c b hz1, r3_transverse_same_slope c a hz0]
  have hs_pos : 0 < Real.sqrt (4 * β ^ 2 - α₁ ^ 2) := by
    apply Real.sqrt_pos.mpr
    have hab : α₁ ^ 2 = |α₁| ^ 2 := (sq_abs α₁).symm
    nlinarith [abs_nonneg α₁]
  have hRh_ne : R ^ h ≠ 1 := by
    intro h1
    rcases lt_or_gt_of_ne hh with hneg | hpos
    · have : R ^ h < 1 := zpow_lt_one_of_neg₀ hR hneg
      linarith
    · have : 1 < R ^ h := one_lt_zpow₀ hR hpos
      linarith
  intro heq
  apply hRh_ne
  exact mul_right_cancel₀ hs_pos.ne' (heq.trans (one_mul _).symm)

/-- **Case 3 (`|α₁| = 2 β`, Section 7 bullet 2):** One component `aNeg` is everywhere `≤ 0`,
while the other component `aPos` is everywhere `≥ 0`, has a double zero (derivative `0`, second
derivative `2 β > 0`), and any two zeros of `aPos` differ by an integer multiple of `2π`.
Consequently, under an irrational rotation (`∀ m : ℤ, m ≠ 0 → ∀ k : ℤ, m * θ ≠ k * (2 * π)`),
no nonzero even shift maps a zero of `aPos` back into `Z(aPos)`. -/
theorem r3_tangent_no_resonant_partner {α₁ β : ℝ} (hβ : 0 < β) (heq : |α₁| = 2 * β)
    (c : Fin 2 → ℝ) {θ : ℝ}
    (hirr : ∀ m : ℤ, m ≠ 0 → ∀ k : ℤ, (m : ℝ) * θ ≠ (k : ℝ) * (2 * Real.pi)) :
    ∃ aPos aNeg : Fin 2, aPos ≠ aNeg ∧
      (∀ x : ℝ, r3Comp α₁ β c aNeg x ≤ 0) ∧
      (∀ x : ℝ, 0 ≤ r3Comp α₁ β c aPos x) ∧
      (∀ x : ℝ, r3Comp α₁ β c aPos x = 0 →
        deriv (r3Comp α₁ β c aPos) x = 0 ∧
        deriv (deriv (r3Comp α₁ β c aPos)) x = 2 * β) ∧
      (∀ x : ℝ, r3Comp α₁ β c aPos x = 0 →
        ∀ h : ℤ, h ≠ 0 → Even h → r3Comp α₁ β c aPos (x + (h : ℝ) * θ) ≠ 0) := by
  have hzero_unique : ∀ (a : Fin 2) (hsign : ((-1 : ℝ) ^ a.1) * α₁ = 2 * β),
      (∀ x : ℝ, 0 ≤ r3Comp α₁ β c a x) ∧
      (∀ x : ℝ, r3Comp α₁ β c a x = 0 →
        deriv (r3Comp α₁ β c a) x = 0 ∧
        deriv (deriv (r3Comp α₁ β c a)) x = 2 * β) ∧
      (∀ x : ℝ, r3Comp α₁ β c a x = 0 →
        ∀ h : ℤ, h ≠ 0 → Even h → r3Comp α₁ β c a (x + (h : ℝ) * θ) ≠ 0) := by
    intro a hsign
    have hcos_neg1 : ∀ x : ℝ, r3Comp α₁ β c a x = 0 → Real.cos (x + c a) = -1 := by
      intro x hx; unfold r3Comp at hx; rw [hsign] at hx; nlinarith
    refine ⟨fun x => ?_, fun x hx => ?_, fun x hx h hh _heven hx' => ?_⟩
    · unfold r3Comp; rw [hsign]; nlinarith [Real.neg_one_le_cos (x + c a)]
    · have hc := hcos_neg1 x hx
      have hsin : Real.sin (x + c a) = 0 := by
        have := Real.sin_sq_add_cos_sq (x + c a)
        rw [hc] at this
        have hsq : Real.sin (x + c a) ^ 2 = 0 := by linarith
        exact sq_eq_zero_iff.mp hsq
      have hd1 : deriv (r3Comp α₁ β c a) x = -2 * β * Real.sin (x + c a) :=
        (hasDerivAt_r3Comp α₁ β c a x).deriv
      have hd_fun : deriv (r3Comp α₁ β c a) = fun t : ℝ => -2 * β * Real.sin (t + c a) := by
        funext t; exact (hasDerivAt_r3Comp α₁ β c a t).deriv
      have hd2 : deriv (deriv (r3Comp α₁ β c a)) x = -2 * β * Real.cos (x + c a) := by
        rw [hd_fun]; exact (hasDerivAt_r3Comp_deriv α₁ β c a x).deriv
      constructor
      · rw [hd1, hsin]; ring
      · rw [hd2, hc]; ring
    · have hc1 := hcos_neg1 x hx
      have hc2 := hcos_neg1 (x + (h : ℝ) * θ) hx'
      have hs1 : Real.sin (x + c a) = 0 := by
        have := Real.sin_sq_add_cos_sq (x + c a); rw [hc1] at this
        exact sq_eq_zero_iff.mp (by linarith)
      have hs2 : Real.sin (x + (h : ℝ) * θ + c a) = 0 := by
        have := Real.sin_sq_add_cos_sq (x + (h : ℝ) * θ + c a); rw [hc2] at this
        exact sq_eq_zero_iff.mp (by linarith)
      have hcos_diff : Real.cos ((h : ℝ) * θ) = 1 := by
        have hsub : (h : ℝ) * θ = (x + (h : ℝ) * θ + c a) - (x + c a) := by ring
        rw [hsub, Real.cos_sub, hc2, hc1, hs2, hs1]; ring
      have hsin_diff : Real.sin ((h : ℝ) * θ) = 0 := by
        have := Real.sin_sq_add_cos_sq ((h : ℝ) * θ)
        rw [hcos_diff] at this
        exact sq_eq_zero_iff.mp (by linarith)
      have hexp : Complex.exp ((((h : ℝ) * θ : ℝ) : ℂ) * Complex.I) = 1 := by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos_diff, hsin_diff]
        simp
      rcases Complex.exp_eq_one_iff.mp hexp with ⟨k, hk⟩
      have hmulI : (((h : ℝ) * θ : ℝ) : ℂ) * Complex.I = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        push_cast at hk ⊢; rw [hk]; ring
      have hre := mul_right_cancel₀ Complex.I_ne_zero hmulI
      exact hirr h hh k (Complex.ofReal_injective hre)
  rcases eq_or_eq_neg_of_abs_eq heq with hpos | hneg
  · have h0 := hzero_unique 0 (by simp [hpos])
    refine ⟨0, 1, by decide, fun x => ?_, h0.1, h0.2.1, h0.2.2⟩
    unfold r3Comp; simp only [Fin.val_one, pow_one]; nlinarith [Real.cos_le_one (x + c 1)]
  · have h1 := hzero_unique 1 (by simp [hneg])
    refine ⟨1, 0, by decide, fun x => ?_, h1.1, h1.2.1, h1.2.2⟩
    unfold r3Comp; simp only [Fin.val_zero, pow_zero, one_mul]
    nlinarith [Real.cos_le_one (x + c 0)]

end RecurrenceMSO
