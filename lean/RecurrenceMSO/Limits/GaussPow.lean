/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import RecurrenceMSO.Defs.Recurrence
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# Gaussian integer powers, non-degeneracy via `ZMod p`, and circle density

Helper lemmas for Proposition 1.4 (`Order5`, `Order8D2`, `Order8D1`, `MinimalOrder`):
* `gaussPow_complex` and `gaussPow_re`: link `gaussPow a b n` to `(a + b i)^n`.
* `zeta34_not_root_of_unity`, `zeta512_not_root_of_unity`, `zeta34_zeta512_indep`:
  pure modular proofs in `ZMod 5` and `ZMod 13` that `ζ₁ = (3+4i)/5` and `ζ₂ = (5+12i)/13`
  are multiplicatively independent (in particular neither is a root of unity).
* `dense_powers_on_unit_circle`: if `‖ζ‖ = 1` and `∀ m > 0, ζ^m ≠ 1`, then `{ζ^n : n ∈ ℕ}` is
  dense in `{z : ℂ | ‖z‖ = 1}`.
-/

@[expose] public section

namespace RecurrenceMSO

/-- `gaussPow a b n` computes the exact real and imaginary parts of `(a + b i)^n`. -/
theorem gaussPow_complex (a b : ℤ) (n : ℕ) :
    ((gaussPow a b n).1 : ℂ) + ((gaussPow a b n).2 : ℂ) * Complex.I =
      ((a : ℂ) + (b : ℂ) * Complex.I) ^ n := by
  induction n with
  | zero => simp [gaussPow]
  | succ n ih =>
    simp only [gaussPow, Int.cast_sub, Int.cast_add, Int.cast_mul, pow_succ]
    rw [← ih]
    ring_nf
    rw [Complex.I_sq]
    ring

/-- The first coordinate of `gaussPow a b n` equals `Re((a + b i)^n)`. -/
theorem gaussPow_re (a b : ℤ) (n : ℕ) :
    ((gaussPow a b n).1 : ℝ) = (((a : ℂ) + (b : ℂ) * Complex.I) ^ n).re := by
  have h := congrArg Complex.re (gaussPow_complex a b n)
  simpa using h

/-- The second coordinate of `gaussPow a b n` equals `Im((a + b i)^n)`. -/
theorem gaussPow_im (a b : ℤ) (n : ℕ) :
    ((gaussPow a b n).2 : ℝ) = (((a : ℂ) + (b : ℂ) * Complex.I) ^ n).im := by
  have h := congrArg Complex.im (gaussPow_complex a b n)
  simpa using h

/-- Gaussian integer ring homomorphism `ℤ × ℤ → ZMod p` sending `(u, v) ↦ u + s * v` when `s^2 = -1`. -/
private def gaussMod (p : ℕ) (s : ZMod p) (u : ℤ × ℤ) : ZMod p :=
  (u.1 : ZMod p) + s * (u.2 : ZMod p)

private lemma gaussMod_pow {p : ℕ} {s : ZMod p} (hs : s ^ 2 = -1) (a b : ℤ) (n : ℕ) :
    gaussMod p s (gaussPow a b n) = (gaussMod p s (a, b)) ^ n := by
  induction n with
  | zero => simp [gaussMod, gaussPow]
  | succ n ih =>
    rw [pow_succ, ← ih]
    simp only [gaussMod, gaussPow, Int.cast_sub, Int.cast_add, Int.cast_mul]
    have hsq : s * s = -1 := by rw [← sq, hs]
    linear_combination -(b : ZMod p) * (gaussPow a b n).2 * hsq

/-- The unit complex number `ζ₁ = (3 + 4i)/5`. -/
noncomputable def zeta34 : ℂ := ((3 : ℂ) + 4 * Complex.I) / 5

/-- The unit complex number `ζ₂ = (5 + 12i)/13`. -/
noncomputable def zeta512 : ℂ := ((5 : ℂ) + 12 * Complex.I) / 13

theorem norm_zeta34 : ‖zeta34‖ = 1 := by
  rw [zeta34, norm_div]
  have h1 : ‖(3 : ℂ) + 4 * Complex.I‖ = 5 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have : (3 : ℝ) * 3 + 4 * 4 = 5 ^ 2 := by norm_num
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
      mul_zero, sub_zero, add_zero, mul_one, zero_add]
    rw [this, Real.sqrt_sq (by norm_num)]
  have h2 : ‖(5 : ℂ)‖ = 5 := by norm_num
  rw [h1, h2, div_self (by norm_num)]

theorem norm_zeta512 : ‖zeta512‖ = 1 := by
  rw [zeta512, norm_div]
  have h1 : ‖(5 : ℂ) + 12 * Complex.I‖ = 13 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have : (5 : ℝ) * 5 + 12 * 12 = 13 ^ 2 := by norm_num
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
      mul_zero, sub_zero, add_zero, mul_one, zero_add]
    rw [this, Real.sqrt_sq (by norm_num)]
  have h2 : ‖(13 : ℂ)‖ = 13 := by norm_num
  rw [h1, h2, div_self (by norm_num)]

/-- If `((a + b i)/r)^m = 1`, then `(a + s b)^m = r^m` in `ZMod p` whenever `s^2 = -1`. -/
private lemma gauss_pow_eq_one_mod {p : ℕ} {s : ZMod p} (hs : s ^ 2 = -1)
    {a b r : ℤ} (hr : (r : ℂ) ≠ 0) {m : ℕ}
    (h : (((a : ℂ) + (b : ℂ) * Complex.I) / (r : ℂ)) ^ m = 1) :
    ((a : ZMod p) + s * (b : ZMod p)) ^ m = (r : ZMod p) ^ m := by
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero m hr)] at h
  have hrm : ((r : ℂ) ^ m) = ((r ^ m : ℤ) : ℂ) := by push_cast; rfl
  have hre : ((gaussPow a b m).1 : ℝ) = ((r ^ m : ℤ) : ℝ) := by
    rw [gaussPow_re, h, hrm, Complex.intCast_re]
  have him : ((gaussPow a b m).2 : ℝ) = ((0 : ℤ) : ℝ) := by
    rw [gaussPow_im, h, hrm, Complex.intCast_im, Int.cast_zero]
  have hreZ : (gaussPow a b m).1 = r ^ m := Int.cast_injective hre
  have himZ : (gaussPow a b m).2 = 0 := Int.cast_injective him
  have hmod := gaussMod_pow hs a b m
  simp only [gaussMod, hreZ, himZ, Int.cast_pow, Int.cast_zero, mul_zero, add_zero] at hmod
  exact hmod.symm

/-- `ζ₁ = (3 + 4i)/5` is not a root of unity. -/
theorem zeta34_not_root_of_unity {m : ℕ} (hm : 0 < m) : zeta34 ^ m ≠ 1 := by
  intro h
  have hmod := gauss_pow_eq_one_mod (p := 5) (s := (2 : ZMod 5)) (by decide)
    (a := 3) (b := 4) (r := 5) (by norm_num) (by simpa [zeta34] using h)
  have h1 : (((3 : ℤ) : ZMod 5) + (2 : ZMod 5) * ((4 : ℤ) : ZMod 5)) = 1 := by decide
  have h0 : ((5 : ℤ) : ZMod 5) = 0 := by decide
  rw [h1, h0, one_pow, zero_pow hm.ne'] at hmod
  exact (by decide : (1 : ZMod 5) ≠ 0) hmod

/-- `ζ₂ = (5 + 12i)/13` is not a root of unity. -/
theorem zeta512_not_root_of_unity {m : ℕ} (hm : 0 < m) : zeta512 ^ m ≠ 1 := by
  intro h
  have hmod := gauss_pow_eq_one_mod (p := 13) (s := (-5 : ZMod 13)) (by decide)
    (a := 5) (b := 12) (r := 13) (by norm_num) (by simpa [zeta512] using h)
  have h1 : (((5 : ℤ) : ZMod 13) + (-5 : ZMod 13) * ((12 : ℤ) : ZMod 13)) = 10 := by decide
  have h0 : ((13 : ℤ) : ZMod 13) = 0 := by decide
  rw [h1, h0, zero_pow hm.ne'] at hmod
  have h10 : ((10 : ZMod 13) ^ m) * ((4 : ZMod 13) ^ m) = 1 := by
    rw [← mul_pow]; exact one_pow m
  rw [hmod, zero_mul] at h10
  exact (by decide : (0 : ZMod 13) ≠ 1) h10

/-- Multiplicative independence of `ζ₁ = (3+4i)/5` and `ζ₂ = (5+12i)/13`:
`ζ₁ ^ a * ζ₂ ^ b = 1` (`a, b : ℤ`) implies `a = 0 ∧ b = 0`. -/
theorem zeta34_zeta512_indep (a b : ℤ) (h : zeta34 ^ a * zeta512 ^ b = 1) : a = 0 ∧ b = 0 := by
  have ha0 : a = 0 := by
    by_contra ha
    have hpos : ∃ (m : ℕ) (b' : ℤ), 0 < m ∧ zeta34 ^ (m : ℤ) * zeta512 ^ b' = 1 := by
      rcases lt_or_gt_of_ne ha with hlt | hgt
      · refine ⟨(-a).toNat, -b, by omega, ?_⟩
        have h1 : ((-a).toNat : ℤ) = -a := Int.toNat_of_nonneg (by omega)
        rw [h1, zpow_neg, zpow_neg, ← mul_inv, h, inv_one]
      · refine ⟨a.toNat, b, by omega, ?_⟩
        have h1 : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by omega)
        rw [h1]; exact h
    rcases hpos with ⟨m, b', hm, heq⟩
    have hgauss : ∃ (n : ℕ) (sgn : ℤ), (sgn = 1 ∨ sgn = -1) ∧
        (((3 : ℤ) : ℂ) + ((4 : ℤ) : ℂ) * Complex.I) ^ m *
          (((5 : ℤ) : ℂ) + ((12 * sgn : ℤ) : ℂ) * Complex.I) ^ n =
          ((5 : ℂ) ^ m * (13 : ℂ) ^ n) := by
      by_cases hb : 0 ≤ b'
      · refine ⟨b'.toNat, 1, Or.inl rfl, ?_⟩
        have hb' : (b'.toNat : ℤ) = b' := Int.toNat_of_nonneg hb
        rw [← hb', zpow_natCast, zpow_natCast, zeta34, zeta512, div_pow, div_pow,
            div_mul_div_comm] at heq
        have hden : (5 : ℂ) ^ m * (13 : ℂ) ^ b'.toNat ≠ 0 :=
          mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
        have h1 := (div_eq_one_iff_eq hden).mp heq
        simpa using h1
      · refine ⟨(-b').toNat, -1, Or.inr rfl, ?_⟩
        have hb' : ((-b').toNat : ℤ) = -b' := Int.toNat_of_nonneg (by omega)
        have hinv : zeta512⁻¹ = ((5 : ℂ) + ((-12 : ℤ) : ℂ) * Complex.I) / 13 := by
          rw [zeta512, inv_div]
          have hne : (5 : ℂ) + 12 * Complex.I ≠ 0 := by
            intro hc; have := congrArg Complex.re hc; norm_num at this
          rw [div_eq_div_iff hne (by norm_num : (13 : ℂ) ≠ 0)]
          push_cast; ring_nf; rw [Complex.I_sq]; ring
        have hzb : zeta512 ^ b' = (zeta512⁻¹) ^ (-b').toNat := by
          rw [← zpow_natCast, hb', inv_zpow, zpow_neg, inv_inv]
        rw [zpow_natCast, hzb, hinv, zeta34, div_pow, div_pow, div_mul_div_comm] at heq
        have hden : (5 : ℂ) ^ m * (13 : ℂ) ^ (-b').toNat ≠ 0 :=
          mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
        have h1 := (div_eq_one_iff_eq hden).mp heq
        simpa using h1
    rcases hgauss with ⟨n, sgn, hsgn, hprod⟩
    rw [← gaussPow_complex 3 4 m, ← gaussPow_complex 5 (12 * sgn) n] at hprod
    set p1 := gaussPow 3 4 m
    set p2 := gaussPow 5 (12 * sgn) n
    have hrhs : (5 : ℂ) ^ m * (13 : ℂ) ^ n = ((5 ^ m * 13 ^ n : ℤ) : ℂ) := by push_cast; rfl
    rw [hrhs] at hprod
    have hre : ((p1.1 * p2.1 - p1.2 * p2.2 : ℤ) : ℝ) = ((5 ^ m * 13 ^ n : ℤ) : ℝ) := by
      have h1 := congrArg Complex.re hprod
      simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
        Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
        mul_zero, add_zero, zero_add, mul_one, sub_zero] at h1
      push_cast at h1 ⊢; linarith
    have him : ((p1.1 * p2.2 + p1.2 * p2.1 : ℤ) : ℝ) = ((0 : ℤ) : ℝ) := by
      have h1 := congrArg Complex.im hprod
      simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
        mul_zero, add_zero, zero_add, mul_one, sub_zero] at h1
      push_cast at h1 ⊢; linarith
    have hreZ : p1.1 * p2.1 - p1.2 * p2.2 = 5 ^ m * 13 ^ n := Int.cast_injective hre
    have himZ : p1.1 * p2.2 + p1.2 * p2.1 = 0 := Int.cast_injective him
    have hmodmul : gaussMod 5 2 p1 * gaussMod 5 2 p2 =
        ((p1.1 * p2.1 - p1.2 * p2.2 : ℤ) : ZMod 5) +
          (2 : ZMod 5) * ((p1.1 * p2.2 + p1.2 * p2.1 : ℤ) : ZMod 5) := by
      simp only [gaussMod, Int.cast_sub, Int.cast_add, Int.cast_mul]
      have hsq : (2 : ZMod 5) * 2 = -1 := by decide
      linear_combination (p1.2 : ZMod 5) * (p2.2 : ZMod 5) * hsq
    rw [hreZ, himZ, Int.cast_zero, mul_zero, add_zero, Int.cast_mul, Int.cast_pow, Int.cast_pow] at hmodmul
    have h50 : ((5 : ℤ) : ZMod 5) = 0 := by decide
    rw [h50, zero_pow hm.ne', zero_mul] at hmodmul
    rw [gaussMod_pow (p := 5) (s := 2) (by decide) 3 4 m,
        gaussMod_pow (p := 5) (s := 2) (by decide) 5 (12 * sgn) n] at hmodmul
    have h1 : gaussMod 5 2 (3, 4) = 1 := by decide
    rw [h1, one_pow, one_mul] at hmodmul
    rcases hsgn with rfl | rfl
    · have hv : gaussMod 5 2 (5, 12 * 1) = 4 := by decide
      rw [hv] at hmodmul
      have hinv4 : ((4 : ZMod 5) ^ n) * ((4 : ZMod 5) ^ n) = 1 := by
        rw [← mul_pow]; exact one_pow n
      rw [hmodmul, zero_mul] at hinv4
      exact (by decide : (0 : ZMod 5) ≠ 1) hinv4
    · have hv : gaussMod 5 2 (5, 12 * (-1)) = 1 := by decide
      rw [hv, one_pow] at hmodmul
      exact (by decide : (1 : ZMod 5) ≠ 0) hmodmul
  refine ⟨ha0, ?_⟩
  rw [ha0, zpow_zero, one_mul] at h
  by_contra hb
  rcases lt_or_gt_of_ne hb with hlt | hgt
  · have h1 : zeta512 ^ (-b).toNat = 1 := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, h, inv_one]
    exact zeta512_not_root_of_unity (by omega) h1
  · have h1 : zeta512 ^ b.toNat = 1 := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]; exact h
    exact zeta512_not_root_of_unity (by omega) h1

/-- Chord length on the unit circle: `‖exp(α I) - 1‖ = 2 |sin(α / 2)|`. -/
private lemma norm_exp_mul_I_sub_one (α : ℝ) :
    ‖Complex.exp ((α : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (α / 2)| := by
  have hsub : Complex.exp ((α : ℂ) * Complex.I) - 1 =
      Complex.exp (((α / 2 : ℝ) : ℂ) * Complex.I) *
        (((2 * Real.sin (α / 2) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
        mul_zero, sub_zero, mul_one, zero_sub, add_zero, zero_add]
      have hc : Real.cos α = Real.cos (2 * (α / 2)) := by ring_nf
      rw [hc, Real.cos_two_mul']
      have hsc := Real.sin_sq_add_cos_sq (α / 2)
      nlinarith
    · simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im,
        mul_zero, sub_zero, mul_one, add_zero, zero_add]
      have hs : Real.sin α = Real.sin (2 * (α / 2)) := by ring_nf
      rw [hs, Real.sin_two_mul]; ring
  rw [hsub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- If `‖ζ‖ = 1` and `ζ` is not a root of unity, then `{ζ ^ n : n ∈ ℕ}` is dense in `{z : ℂ | ‖z‖ = 1}`. -/
theorem dense_powers_on_unit_circle {ζ : ℂ} (hnorm : ‖ζ‖ = 1)
    (hroot : ∀ m : ℕ, 0 < m → ζ ^ m ≠ 1) :
    ∀ z : ℂ, ‖z‖ = 1 → ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ‖ζ ^ n - z‖ < ε := by
  intro z hz ε hε
  have hstep : ∀ δ : ℝ, 0 < δ → ∃ d : ℕ, 0 < d ∧ ‖ζ ^ d - 1‖ < δ := by
    intro δ hδ
    have hcomp : IsCompact (Metric.sphere (0 : ℂ) 1) := isCompact_sphere 0 1
    have hseq : ∀ n : ℕ, ζ ^ n ∈ Metric.sphere (0 : ℂ) 1 := by
      intro n; simp [norm_pow, hnorm]
    obtain ⟨w, -, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq hseq
    rw [Metric.tendsto_atTop] at hφ_lim
    obtain ⟨N, hN⟩ := hφ_lim (δ / 2) (half_pos hδ)
    have hlt : φ N < φ (N + 1) := hφ_mono (Nat.lt_succ_self N)
    refine ⟨φ (N + 1) - φ N, Nat.sub_pos_of_lt hlt, ?_⟩
    have hdist : ‖ζ ^ (φ (N + 1)) - ζ ^ (φ N)‖ < δ := by
      have h1 := hN (N + 1) (Nat.le_succ N)
      have h2 := hN N le_rfl
      rw [dist_eq_norm] at h1 h2
      calc ‖ζ ^ (φ (N + 1)) - ζ ^ (φ N)‖
          = ‖(ζ ^ (φ (N + 1)) - w) - (ζ ^ (φ N) - w)‖ := by ring_nf
        _ ≤ ‖ζ ^ (φ (N + 1)) - w‖ + ‖ζ ^ (φ N) - w‖ := norm_sub_le _ _
        _ < δ / 2 + δ / 2 := add_lt_add h1 h2
        _ = δ := add_halves δ
    have hpow : ζ ^ (φ (N + 1)) - ζ ^ (φ N) = ζ ^ (φ N) * (ζ ^ (φ (N + 1) - φ N) - 1) := by
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hlt.le]
    rw [hpow, norm_mul, norm_pow, hnorm, one_pow, one_mul] at hdist
    exact hdist
  obtain ⟨d', hd', hδ'⟩ := hstep (2 * ε / Real.pi) (div_pos (by linarith) Real.pi_pos)
  set w' := ζ ^ d'
  have hw'_norm : ‖w'‖ = 1 := by simp [w', norm_pow, hnorm]
  have hw'_ne : w' ≠ 1 := hroot d' hd'
  set α' : ℝ := Complex.arg w'
  have hw'_exp : Complex.exp ((α' : ℂ) * Complex.I) = w' := by
    have := Complex.norm_mul_exp_arg_mul_I w'
    rwa [hw'_norm, Complex.ofReal_one, one_mul] at this
  have hα'_ne : α' ≠ 0 := by
    intro h0; apply hw'_ne; rw [← hw'_exp, h0, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  have hα'_le : |α'| ≤ Real.pi := Complex.abs_arg_le_pi w'
  have hα'_lt : |α'| < ε := by
    have hab : |α' / 2| ≤ Real.pi / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have h1 := Real.mul_le_sin (abs_nonneg (α' / 2)) hab
    have h2 : |Real.sin (α' / 2)| = Real.sin |α' / 2| := by
      rcases le_or_gt 0 (α' / 2) with hnn | hneg
      · have hle : α' / 2 ≤ Real.pi := by
          have := (abs_le.mp hab).2; linarith [Real.pi_pos]
        rw [abs_of_nonneg hnn, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hnn hle)]
      · have hle : -(α' / 2) ≤ Real.pi := by
          have := (abs_le.mp hab).1; linarith [Real.pi_pos]
        have hsn : 0 ≤ Real.sin (-(α' / 2)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hle
        rw [abs_of_neg hneg]
        have hneg' : Real.sin (α' / 2) ≤ 0 := by rw [← neg_neg (α' / 2), Real.sin_neg]; linarith
        rw [abs_of_nonpos hneg', ← Real.sin_neg]
    rw [← hw'_exp, norm_exp_mul_I_sub_one] at hδ'
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1 h2
    have h3 : 2 / Real.pi * |α'| ≤ 2 * |Real.sin (α' / 2)| := by linarith
    have h4 : 2 / Real.pi * |α'| < 2 * ε / Real.pi := lt_of_le_of_lt h3 hδ'
    have h5 : (2 / Real.pi) * |α'| < (2 / Real.pi) * ε := by
      have h6 : (2 / Real.pi) * ε = 2 * ε / Real.pi := by ring
      linarith
    exact lt_of_mul_lt_mul_left h5 (div_nonneg (by norm_num) Real.pi_pos.le)
  set β : ℝ := Complex.arg z
  have hz_exp : Complex.exp ((β : ℂ) * Complex.I) = z := by
    have := Complex.norm_mul_exp_arg_mul_I z
    rwa [hz, Complex.ofReal_one, one_mul] at this
  have hk_ex : ∃ k : ℕ, ∃ m : ℤ, |(k : ℝ) * α' - (β + m * (2 * Real.pi))| < ε := by
    rcases lt_or_gt_of_ne hα'_ne with hneg | hpos
    · have hβ_le : β ≤ Real.pi := Complex.arg_le_pi z
      have hq : 0 < (β - 2 * Real.pi) / α' :=
        div_pos_of_neg_of_neg (by linarith [Real.pi_pos]) hneg
      set k : ℕ := ⌊(β - 2 * Real.pi) / α'⌋.toNat
      refine ⟨k, -1, ?_⟩
      have hk_cast : (k : ℝ) = (⌊(β - 2 * Real.pi) / α'⌋ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hq.le)
      have hfl1 : (k : ℝ) ≤ (β - 2 * Real.pi) / α' := by rw [hk_cast]; exact Int.floor_le _
      have hfl2 : (β - 2 * Real.pi) / α' < (k : ℝ) + 1 := by
        rw [hk_cast]; exact Int.lt_floor_add_one _
      have hmul1 : β - 2 * Real.pi ≤ (k : ℝ) * α' := by
        have := mul_le_mul_of_nonpos_right hfl1 hneg.le
        rwa [div_mul_cancel₀ _ hneg.ne] at this
      have hmul2 : ((k : ℝ) + 1) * α' < β - 2 * Real.pi := by
        have := mul_lt_mul_of_neg_right hfl2 hneg
        rwa [div_mul_cancel₀ _ hneg.ne] at this
      rw [abs_lt] at hα'_lt ⊢
      push_cast; constructor <;> linarith
    · have hβ_ge : -Real.pi < β := Complex.neg_pi_lt_arg z
      have hq : 0 < (β + 2 * Real.pi) / α' := div_pos (by linarith [Real.pi_pos]) hpos
      set k : ℕ := ⌊(β + 2 * Real.pi) / α'⌋.toNat
      refine ⟨k, 1, ?_⟩
      have hk_cast : (k : ℝ) = (⌊(β + 2 * Real.pi) / α'⌋ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hq.le)
      have hfl1 : (k : ℝ) ≤ (β + 2 * Real.pi) / α' := by rw [hk_cast]; exact Int.floor_le _
      have hfl2 : (β + 2 * Real.pi) / α' < (k : ℝ) + 1 := by
        rw [hk_cast]; exact Int.lt_floor_add_one _
      have hmul1 : (k : ℝ) * α' ≤ β + 2 * Real.pi := by
        have := mul_le_mul_of_nonneg_right hfl1 hpos.le
        rwa [div_mul_cancel₀ _ hpos.ne'] at this
      have hmul2 : β + 2 * Real.pi < ((k : ℝ) + 1) * α' := by
        have := mul_lt_mul_of_pos_right hfl2 hpos
        rwa [div_mul_cancel₀ _ hpos.ne'] at this
      rw [abs_lt] at hα'_lt ⊢
      push_cast; constructor <;> linarith
  rcases hk_ex with ⟨k, m, hkm⟩
  refine ⟨d' * k, ?_⟩
  rw [pow_mul]
  change ‖w' ^ k - z‖ < ε
  rw [← hw'_exp, ← Complex.exp_nat_mul, ← hz_exp]
  have hper : Complex.exp (((β + m * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((β : ℂ) * Complex.I) := by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    have hm1 : Complex.exp (((m * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = 1 := by
      have : ((m * (2 * Real.pi) : ℝ) : ℂ) * Complex.I = (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    rw [hm1, mul_one]
  rw [← hper]
  have hlip : ∀ x y : ℝ,
      ‖Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)‖ ≤ |x - y| := by
    intro x y
    have hfac : Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I) =
        Complex.exp ((y : ℂ) * Complex.I) *
          (Complex.exp (((x - y : ℝ) : ℂ) * Complex.I) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 1; rw [Complex.ofReal_sub, sub_mul, add_sub_cancel]
    rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_exp_mul_I_sub_one]
    have hsin : |Real.sin ((x - y) / 2)| ≤ |(x - y) / 2| := Real.abs_sin_le_abs
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin
    linarith
  have h1 : (k : ℂ) * ((α' : ℂ) * Complex.I) = (((k : ℝ) * α' : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1]
  exact lt_of_le_of_lt (hlip _ _) hkm

end RecurrenceMSO
