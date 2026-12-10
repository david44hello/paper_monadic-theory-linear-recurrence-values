/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import RecurrenceMSO.Defs.Recurrence
public import RecurrenceMSO.Limits.GaussPow
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Example 8.4 (Proposition 1.4(2), `D = 1`): Failure of prodisjunctivity

Proves that for the order-8 simple integer recurrence
`uOrder8D1 n = 203 * 5000^n + 100 * (Re((3000+4000i)^n) + Re((-1400+4800i)^n) + Re((4680-1760i)^n)) + (-1)^n`:
* `valueSetNat uOrder8D1` is infinite;
* its strictly increasing enumeration `Nat.nth (· ∈ valueSetNat uOrder8D1)` takes both `1` and `3`
  modulo `4` infinitely often;
* the consecutive block `(1, 1, 1)` modulo `4` never occurs (`¬ HasBlock111Mod4 uOrder8D1`).
-/

@[expose] public section

namespace RecurrenceMSO

private lemma uOrder8D1_zero : uOrder8D1 0 = 504 := by
  simp [uOrder8D1, gaussPow]

private lemma uOrder8D1_mod4_even {k : ℕ} (hk : 1 ≤ k) : uOrder8D1 (2 * k) % 4 = 1 := by
  have h5000 : (4 : ℤ) ∣ 5000 ^ (2 * k) := by
    have : 2 * k = (2 * k - 1) + 1 := by omega
    rw [this, pow_succ]
    exact dvd_mul_of_dvd_right (by norm_num) _
  have hm1 : (-1 : ℤ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
  rcases h5000 with ⟨q, hq⟩
  simp only [uOrder8D1, hq, hm1]
  omega

private lemma uOrder8D1_mod4_odd (k : ℕ) : uOrder8D1 (2 * k + 1) % 4 = 3 := by
  have h5000 : (4 : ℤ) ∣ 5000 ^ (2 * k + 1) := by
    rw [pow_succ]; exact dvd_mul_of_dvd_right (by norm_num) _
  have hm1 : (-1 : ℤ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rcases h5000 with ⟨q, hq⟩
  simp only [uOrder8D1, hq, hm1]
  omega

private lemma root1_D1 :
    ((3000 : ℤ) : ℂ) + ((4000 : ℤ) : ℂ) * Complex.I = (5000 : ℂ) * zeta34 := by
  rw [zeta34]; push_cast; ring

private lemma root2_D1 :
    ((-1400 : ℤ) : ℂ) + ((4800 : ℤ) : ℂ) * Complex.I = (5000 : ℂ) * zeta34 ^ 2 := by
  rw [zeta34]; push_cast; ring_nf; rw [Complex.I_sq]; ring

private lemma root3_D1 :
    ((4680 : ℤ) : ℂ) + ((-1760 : ℤ) : ℂ) * Complex.I = (5000 : ℂ) * (-zeta34 ^ 3) := by
  rw [zeta34]; push_cast; ring_nf
  rw [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring, Complex.I_sq]
  ring

/-- Chebyshev identities for unit complex `w`: `(w^2).re = 2 t^2 - 1` and `(w^3).re = 4 t^3 - 3 t`. -/
private lemma unit_pow2_pow3_re {w : ℂ} (hw : ‖w‖ = 1) :
    (w ^ 2).re = 2 * w.re ^ 2 - 1 ∧ (w ^ 3).re = 4 * w.re ^ 3 - 3 * w.re := by
  have hsq : w.re ^ 2 + w.im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq w
    rw [hw, one_pow, Complex.normSq_apply] at this
    nlinarith
  have h2 : (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := by
    rw [sq, Complex.mul_re]; ring
  have h2im : (w ^ 2).im = 2 * w.re * w.im := by
    rw [sq, Complex.mul_im]; ring
  have h3 : (w ^ 3).re = (w ^ 2).re * w.re - (w ^ 2).im * w.im := by
    rw [pow_succ, Complex.mul_re]
  constructor
  · nlinarith
  · rw [h3, h2, h2im]
    have him : w.im ^ 2 = 1 - w.re ^ 2 := by linarith
    have halg : (w.re ^ 2 - w.im ^ 2) * w.re - 2 * w.re * w.im * w.im =
        w.re ^ 3 - 3 * w.re * w.im ^ 2 := by ring
    rw [halg, him]; ring

private lemma uOrder8D1_real_even (k : ℕ) :
    (uOrder8D1 (2 * k) : ℝ) =
      (5000 : ℝ) ^ (2 * k) *
        (203 + 100 * (4 * (zeta34 ^ (2 * k)).re ^ 3 + 2 * (zeta34 ^ (2 * k)).re ^ 2 -
          2 * (zeta34 ^ (2 * k)).re - 1)) + 1 := by
  have hR : ∀ (w : ℂ) (n : ℕ), (((5000 : ℂ) * w) ^ n).re = (5000 : ℝ) ^ n * (w ^ n).re := by
    intro w n; rw [mul_pow]
    have : (5000 : ℂ) ^ n = (((5000 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.re_ofReal_mul]
  set w := zeta34 ^ (2 * k)
  have hw : ‖w‖ = 1 := by simp [w, norm_pow, norm_zeta34]
  have ⟨h2, h3⟩ := unit_pow2_pow3_re hw
  have hre1 : ((gaussPow 3000 4000 (2 * k)).1 : ℝ) = (5000 : ℝ) ^ (2 * k) * w.re := by
    rw [gaussPow_re, root1_D1, hR]
  have hre2 : ((gaussPow (-1400) 4800 (2 * k)).1 : ℝ) = (5000 : ℝ) ^ (2 * k) * (w ^ 2).re := by
    rw [gaussPow_re, root2_D1, hR]
    congr 1; congr 1
    simp only [w, ← pow_mul, mul_comm 2 (2 * k)]
  have hre3 : ((gaussPow 4680 (-1760) (2 * k)).1 : ℝ) = (5000 : ℝ) ^ (2 * k) * (w ^ 3).re := by
    rw [gaussPow_re, root3_D1, hR]
    have hpow : (-zeta34 ^ 3) ^ (2 * k) = w ^ 3 := by
      rw [neg_pow, pow_mul (-1 : ℂ), neg_one_sq, one_pow, one_mul, ← pow_mul, mul_comm 3 (2 * k),
        pow_mul]
    rw [hpow]
  simp only [uOrder8D1, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_neg,
    Int.cast_one, hre1, hre2, hre3, h2, h3]
  have hm1 : ((-1 : ℝ) ^ (2 * k)) = 1 := by rw [pow_mul]; norm_num
  rw [hm1]; ring

private lemma uOrder8D1_real_odd (k : ℕ) :
    (uOrder8D1 (2 * k + 1) : ℝ) =
      (5000 : ℝ) ^ (2 * k + 1) *
        (203 + 100 * (-4 * (zeta34 ^ (2 * k + 1)).re ^ 3 + 2 * (zeta34 ^ (2 * k + 1)).re ^ 2 +
          4 * (zeta34 ^ (2 * k + 1)).re - 1)) - 1 := by
  have hR : ∀ (w : ℂ) (n : ℕ), (((5000 : ℂ) * w) ^ n).re = (5000 : ℝ) ^ n * (w ^ n).re := by
    intro w n; rw [mul_pow]
    have : (5000 : ℂ) ^ n = (((5000 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.re_ofReal_mul]
  set w := zeta34 ^ (2 * k + 1)
  have hw : ‖w‖ = 1 := by simp [w, norm_pow, norm_zeta34]
  have ⟨h2, h3⟩ := unit_pow2_pow3_re hw
  have hre1 : ((gaussPow 3000 4000 (2 * k + 1)).1 : ℝ) = (5000 : ℝ) ^ (2 * k + 1) * w.re := by
    rw [gaussPow_re, root1_D1, hR]
  have hre2 : ((gaussPow (-1400) 4800 (2 * k + 1)).1 : ℝ) =
      (5000 : ℝ) ^ (2 * k + 1) * (w ^ 2).re := by
    rw [gaussPow_re, root2_D1, hR]
    congr 1; congr 1
    simp only [w, ← pow_mul, mul_comm 2 (2 * k + 1)]
  have hre3 : ((gaussPow 4680 (-1760) (2 * k + 1)).1 : ℝ) =
      -(5000 : ℝ) ^ (2 * k + 1) * (w ^ 3).re := by
    rw [gaussPow_re, root3_D1, hR]
    have hpow : (-zeta34 ^ 3) ^ (2 * k + 1) = -(w ^ 3) := by
      rw [neg_pow, pow_succ (-1 : ℂ), pow_mul (-1 : ℂ), neg_one_sq, one_pow, one_mul, neg_one_mul,
        ← pow_mul, mul_comm 3 (2 * k + 1), pow_mul]
    rw [hpow, Complex.neg_re]; ring
  simp only [uOrder8D1, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_neg,
    Int.cast_one, hre1, hre2, hre3, h2, h3]
  have hm1 : ((-1 : ℝ) ^ (2 * k + 1)) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [hm1]; ring

private lemma uOrder8D1_even_bounds (k : ℕ) :
    53 * (5000 : ℝ) ^ (2 * k) + 1 ≤ (uOrder8D1 (2 * k) : ℝ) ∧
    (uOrder8D1 (2 * k) : ℝ) ≤ 503 * (5000 : ℝ) ^ (2 * k) + 1 := by
  rw [uOrder8D1_real_even]
  set w := zeta34 ^ (2 * k)
  set t := w.re
  have hw : ‖w‖ = 1 := by simp [w, norm_pow, norm_zeta34]
  have ht_abs : |t| ≤ 1 := by simpa [t, hw] using Complex.abs_re_le_norm w
  have ht_lo : -(1 : ℝ) ≤ t := (abs_le.mp ht_abs).1
  have ht_hi : t ≤ 1 := (abs_le.mp ht_abs).2
  -- Exact sum-of-squares identity on `[-1, 1]`:
  -- `4 t^3 + 2 t^2 - 2 t - 1 + 3/2 = 4 (t - 1/4)^2 (t + 1) + (1/4) (1 - t) ≥ 0`.
  have hlb : -(3 : ℝ) / 2 ≤ 4 * t ^ 3 + 2 * t ^ 2 - 2 * t - 1 := by
    have h1 : 0 ≤ 4 * (t - 1 / 4) ^ 2 * (t + 1) := mul_nonneg (by positivity) (by linarith)
    have h2 : 0 ≤ (1 / 4 : ℝ) * (1 - t) := by linarith
    nlinarith
  have hub : 4 * t ^ 3 + 2 * t ^ 2 - 2 * t - 1 ≤ 3 := by
    have h1 : 0 ≤ (1 - t) * (4 * t ^ 2 + 6 * t + 4) := by
      have hq : 0 ≤ 4 * (t + 3 / 4) ^ 2 + 7 / 4 := by positivity
      have hq' : 4 * t ^ 2 + 6 * t + 4 = 4 * (t + 3 / 4) ^ 2 + 7 / 4 := by ring
      rw [hq']; exact mul_nonneg (by linarith) hq
    nlinarith
  have hpow : (0 : ℝ) < (5000 : ℝ) ^ (2 * k) := by positivity
  constructor <;> nlinarith

private lemma uOrder8D1_even_pos (k : ℕ) : (0 : ℤ) < uOrder8D1 (2 * k) := by
  have h : (0 : ℝ) < (uOrder8D1 (2 * k) : ℝ) := by
    have h1 := (uOrder8D1_even_bounds k).1
    have hpow : (0 : ℝ) < (5000 : ℝ) ^ (2 * k) := by positivity
    linarith
  exact_mod_cast h

private lemma uOrder8D1_even_lt_succ (k : ℕ) : uOrder8D1 (2 * k) < uOrder8D1 (2 * (k + 1)) := by
  have h : (uOrder8D1 (2 * k) : ℝ) < (uOrder8D1 (2 * (k + 1)) : ℝ) := by
    have h1 := (uOrder8D1_even_bounds k).2
    have h2 := (uOrder8D1_even_bounds (k + 1)).1
    have hpow : (5000 : ℝ) ^ (2 * (k + 1)) = 5000 ^ 2 * (5000 : ℝ) ^ (2 * k) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
    have hpos : (0 : ℝ) < (5000 : ℝ) ^ (2 * k) := by positivity
    rw [hpow] at h2
    nlinarith
  exact_mod_cast h

private lemma uOrder8D1_even_strictMono : StrictMono (fun k : ℕ => uOrder8D1 (2 * k)) :=
  strictMono_nat_of_lt_succ uOrder8D1_even_lt_succ

private lemma uOrder8D1_odd_lt_next_even (k : ℕ) :
    uOrder8D1 (2 * k + 1) < uOrder8D1 (2 * (k + 1)) := by
  have h : (uOrder8D1 (2 * k + 1) : ℝ) < (uOrder8D1 (2 * (k + 1)) : ℝ) := by
    rw [uOrder8D1_real_odd]
    set w := zeta34 ^ (2 * k + 1)
    set t := w.re
    have hw : ‖w‖ = 1 := by simp [w, norm_pow, norm_zeta34]
    have ht_abs : |t| ≤ 1 := by simpa [t, hw] using Complex.abs_re_le_norm w
    have ht_lo : -(1 : ℝ) ≤ t := (abs_le.mp ht_abs).1
    have ht_hi : t ≤ 1 := (abs_le.mp ht_abs).2
    have hub : -4 * t ^ 3 + 2 * t ^ 2 + 4 * t - 1 ≤ 7 := by
      have ht3 : -1 ≤ t ^ 3 := by nlinarith [sq_nonneg t]
      have ht2 : t ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have h2 := (uOrder8D1_even_bounds (k + 1)).1
    have hpow : (5000 : ℝ) ^ (2 * (k + 1)) = 5000 * (5000 : ℝ) ^ (2 * k + 1) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]; ring
    have hpos : (0 : ℝ) < (5000 : ℝ) ^ (2 * k + 1) := by positivity
    rw [hpow] at h2
    nlinarith
  exact_mod_cast h

/-- Exact algebraic sign lemma for the odd cubic `g(t) = -4 t^3 + 2 t^2 + 4 t - 1`:
`g(t) + 2 = -(2 t + 1) (2 t^2 - 2 t - 1)`, which is `≥ 0` on `[-1, -1/2] ∪ [-1/3, 1]`. -/
private lemma odd_cubic_ge_neg2 {t : ℝ} (ht_hi : t ≤ 1) (hcase : t ≤ -1 / 2 ∨ -1 / 3 ≤ t) :
    -(2 : ℝ) ≤ -4 * t ^ 3 + 2 * t ^ 2 + 4 * t - 1 := by
  have hfac : -4 * t ^ 3 + 2 * t ^ 2 + 4 * t + 1 = -(2 * t + 1) * (2 * t ^ 2 - 2 * t - 1) := by
    ring
  rcases hcase with hle | hge
  · have h1 : 0 ≤ -(2 * t + 1) := by linarith
    have h2 : 0 ≤ 2 * t ^ 2 - 2 * t - 1 := by nlinarith
    have h3 : 0 ≤ -(2 * t + 1) * (2 * t ^ 2 - 2 * t - 1) := mul_nonneg h1 h2
    linarith
  · have h1 : 0 ≤ 2 * t + 1 := by linarith
    have h2 : 0 ≤ -(2 * t ^ 2 - 2 * t - 1) := by
      have : -(2 * t ^ 2 - 2 * t - 1) = 3 / 2 - 2 * (t - 1 / 2) ^ 2 := by ring
      nlinarith
    have h3 : 0 ≤ (2 * t + 1) * -(2 * t ^ 2 - 2 * t - 1) := mul_nonneg h1 h2
    linarith

/-- Core step-by-2 obstruction of Example 8.4: for every `k ≥ 1`, `u_{2k+1} ≤ u_{2k}` forces
`u_{2k+3} > u_{2k+2}`. -/
private lemma uOrder8D1_step2_gt {k : ℕ} (hk : 1 ≤ k)
    (hle : uOrder8D1 (2 * k + 1) ≤ uOrder8D1 (2 * k)) :
    uOrder8D1 (2 * (k + 1)) < uOrder8D1 (2 * (k + 1) + 1) := by
  have hleR : (uOrder8D1 (2 * k + 1) : ℝ) ≤ (uOrder8D1 (2 * k) : ℝ) := by exact_mod_cast hle
  rw [uOrder8D1_real_odd] at hleR
  have hev := (uOrder8D1_even_bounds k).2
  set w := zeta34 ^ (2 * k + 1)
  set t := w.re
  set s := w.im
  have hw : ‖w‖ = 1 := by simp [w, norm_pow, norm_zeta34]
  have ht_abs : |t| ≤ 1 := by simpa [t, hw] using Complex.abs_re_le_norm w
  have ht_hi : t ≤ 1 := (abs_le.mp ht_abs).2
  have hpow_ge : (2 : ℝ) ≤ (5000 : ℝ) ^ (2 * k) := by
    have : 1 ≤ 2 * k := by omega
    calc (2 : ℝ) ≤ 5000 ^ 1 := by norm_num
      _ ≤ (5000 : ℝ) ^ (2 * k) := pow_le_pow_right₀ (by norm_num) this
  have hpow_pos : (0 : ℝ) < (5000 : ℝ) ^ (2 * k) := by positivity
  -- Deduce `F_1(t) < 3`, i.e., `g(t) < -2`
  have hg_lt : -4 * t ^ 3 + 2 * t ^ 2 + 4 * t - 1 < -2 := by
    have h1 : (5000 : ℝ) ^ (2 * k + 1) *
        (203 + 100 * (-4 * t ^ 3 + 2 * t ^ 2 + 4 * t - 1)) ≤
        504 * (5000 : ℝ) ^ (2 * k) := by linarith
    rw [pow_succ] at h1
    nlinarith
  -- By `odd_cubic_ge_neg2`, this forces `-1/2 < t < -1/3`
  have ht_gt : -(1 : ℝ) / 2 < t := by
    by_contra h; push Not at h
    linarith [odd_cubic_ge_neg2 ht_hi (Or.inl h)]
  have ht_lt : t < -(1 : ℝ) / 3 := by
    by_contra h; push Not at h
    linarith [odd_cubic_ge_neg2 ht_hi (Or.inr h)]
  have hsq : t ^ 2 + s ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq w
    rw [hw, one_pow, Complex.normSq_apply] at this
    nlinarith
  have hs_sq : ((86 : ℝ) / 100) ^ 2 < s ^ 2 := by nlinarith
  -- Step forward by 2: `w' = w * zeta34 ^ 2 = w * ((-7 + 24i) / 25)`
  set w' := zeta34 ^ (2 * (k + 1) + 1)
  have hw'_eq : w' = w * (((-7 : ℂ) + 24 * Complex.I) / 25) := by
    have hz2 : zeta34 ^ 2 = ((-7 : ℂ) + 24 * Complex.I) / 25 := by
      rw [zeta34]; ring_nf; rw [Complex.I_sq]; ring
    have hexp : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [show w' = zeta34 ^ (2 * (k + 1) + 1) from rfl, hexp, pow_add, hz2]
  have ht'_eq : w'.re = -(7 : ℝ) / 25 * t - (24 : ℝ) / 25 * s := by
    rw [hw'_eq, mul_div_assoc', Complex.div_ofNat_re, Complex.mul_re]
    simp only [Complex.add_re, Complex.neg_re, Complex.re_ofNat, Complex.mul_re, Complex.I_re,
      Complex.im_ofNat, Complex.I_im, Complex.add_im, Complex.neg_im, Complex.mul_im,
      mul_zero, sub_zero, add_zero, mul_one]
    ring
  have hw' : ‖w'‖ = 1 := by simp [w', norm_pow, norm_zeta34]
  have ht'_hi : w'.re ≤ 1 := by linarith [Complex.re_le_norm w']
  have ht'_case : w'.re ≤ -1 / 2 ∨ -1 / 3 ≤ w'.re := by
    by_cases hs : 0 ≤ s
    · left
      have hs_ge : (86 : ℝ) / 100 < s := by nlinarith
      linarith
    · right
      have hs_le : s < -(86 : ℝ) / 100 := by nlinarith
      linarith
  have hg'_ge : -(2 : ℝ) ≤ -4 * w'.re ^ 3 + 2 * w'.re ^ 2 + 4 * w'.re - 1 :=
    odd_cubic_ge_neg2 ht'_hi ht'_case
  have hgtR : (uOrder8D1 (2 * (k + 1)) : ℝ) < (uOrder8D1 (2 * (k + 1) + 1) : ℝ) := by
    rw [uOrder8D1_real_odd]
    have hev2 := (uOrder8D1_even_bounds (k + 1)).2
    have hpow2 : (5000 : ℝ) ^ (2 * (k + 1) + 1) = 5000 * (5000 : ℝ) ^ (2 * (k + 1)) := by
      rw [pow_succ]; ring
    have hpos2 : (1 : ℝ) ≤ (5000 : ℝ) ^ (2 * (k + 1)) := one_le_pow₀ (by norm_num)
    rw [hpow2]
    nlinarith
  exact_mod_cast hgtR

private lemma infinite_valueSetNat_uOrder8D1 : Set.Infinite (valueSetNat uOrder8D1) := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (uOrder8D1 (2 * k)).toNat) ?_ ?_
  · intro a b hab
    dsimp only at hab
    have ha : (0 : ℤ) ≤ uOrder8D1 (2 * a) := (uOrder8D1_even_pos a).le
    have hb : (0 : ℤ) ≤ uOrder8D1 (2 * b) := (uOrder8D1_even_pos b).le
    have heq : uOrder8D1 (2 * a) = uOrder8D1 (2 * b) := by
      rw [← Int.toNat_of_nonneg ha, ← Int.toNat_of_nonneg hb, hab]
    exact uOrder8D1_even_strictMono.injective heq
  · intro k
    refine ⟨2 * k, (Int.toNat_of_nonneg (uOrder8D1_even_pos k).le).symm⟩

private lemma infinite_nth_mod4_D1 {S : Set ℕ} {r : ℕ}
    (hT : (S ∩ {x : ℕ | x % 4 = r}).Infinite) :
    Set.Infinite {m : ℕ | Nat.nth (· ∈ S) m % 4 = r} := by
  classical
  have hsub : S ∩ {x : ℕ | x % 4 = r} ⊆ Nat.nth (· ∈ S) '' {m : ℕ | Nat.nth (· ∈ S) m % 4 = r} := by
    intro x ⟨hxS, hxr⟩
    refine ⟨Nat.count (· ∈ S) x, ?_, Nat.nth_count hxS⟩
    simp only [Set.mem_ofPred_eq, Nat.nth_count hxS]
    exact hxr
  exact (hT.mono hsub).of_image

/-- Normalized dominant roots of `uOrder8D1`: `1, ζ₁, conj ζ₁, ζ₁², conj(ζ₁²), -ζ₁³, -conj(ζ₁³)`. -/
noncomputable def gammaOrder8D1 : Fin 7 → ℂ :=
  ![1, zeta34, starRingEnd ℂ zeta34, zeta34 ^ 2, starRingEnd ℂ (zeta34 ^ 2),
    -(zeta34 ^ 3), -(starRingEnd ℂ (zeta34 ^ 3))]

/-- Dominant coefficients of `uOrder8D1`: `203, 50, 50, 50, 50, 50, 50`. -/
def alphaOrder8D1 : Fin 7 → ℂ :=
  ![203, 50, 50, 50, 50, 50, 50]

private lemma conj_zeta34_eq_inv_D1 : starRingEnd ℂ zeta34 = zeta34⁻¹ := by
  have hnorm : ‖zeta34‖ = 1 := norm_zeta34
  have hmul : zeta34 * starRingEnd ℂ zeta34 = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
  have hne : zeta34 ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
  exact mul_left_cancel₀ hne (by rw [hmul, mul_inv_cancel₀ hne])

private lemma zeta34_zpow_not_pm_one_D1 {k : ℤ} (hk : k ≠ 0) {m : ℕ} (hm : 0 < m) :
    (zeta34 ^ k) ^ m ≠ 1 ∧ (-(zeta34 ^ k)) ^ m ≠ 1 := by
  have hsq : ∀ z : ℂ, (z ^ m = 1 ∨ (-z) ^ m = 1) → z ^ (2 * m) = 1 := by
    intro z hz
    rw [mul_comm, pow_mul]
    rcases hz with h | h
    · rw [h, one_pow]
    · have : (z ^ m) ^ 2 = ((-z) ^ m) ^ 2 := by
        rw [neg_pow, mul_pow, ← pow_mul (-1 : ℂ), mul_comm m 2, pow_mul, neg_one_sq, one_pow, one_mul]
      rw [this, h, one_pow]
  have hcore : (zeta34 ^ k) ^ (2 * m) ≠ 1 := by
    intro h
    rw [← zpow_natCast, ← zpow_mul] at h
    set e : ℤ := k * ((2 * m : ℕ) : ℤ)
    have he_ne : e ≠ 0 := mul_ne_zero hk (Int.natCast_ne_zero.mpr (by omega))
    rcases lt_or_gt_of_ne he_ne with hlt | hgt
    · have h1 : zeta34 ^ (-e).toNat = 1 := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, h, inv_one]
      exact zeta34_not_root_of_unity (by omega) h1
    · have h1 : zeta34 ^ e.toNat = 1 := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]; exact h
      exact zeta34_not_root_of_unity (by omega) h1
  exact ⟨fun h => hcore (hsq _ (Or.inl h)), fun h => hcore (hsq _ (Or.inr h))⟩

private lemma gammaOrder8D1_nondeg : NonDegenerateDom gammaOrder8D1 := by
  have hne : zeta34 ≠ 0 := by intro h0; have := norm_zeta34; rw [h0, norm_zero] at this; norm_num at this
  have hinv := conj_zeta34_eq_inv_D1
  let expD1 : Fin 7 → ℤ := ![0, 1, -1, 2, -2, 3, -3]
  have hexp_inj : ∀ i j : Fin 7, i ≠ j → expD1 i ≠ expD1 j := by decide
  have hform : ∀ j : Fin 7, ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ gammaOrder8D1 j = s * zeta34 ^ (expD1 j) := by
    intro j; fin_cases j
    · exact ⟨1, Or.inl rfl, by simp [gammaOrder8D1, expD1]⟩
    · exact ⟨1, Or.inl rfl, by simp [gammaOrder8D1, expD1]⟩
    · exact ⟨1, Or.inl rfl, by simp [gammaOrder8D1, expD1, hinv]⟩
    · exact ⟨1, Or.inl rfl, by simp [gammaOrder8D1, expD1]⟩
    · exact ⟨1, Or.inl rfl, by simp [gammaOrder8D1, expD1, map_pow, hinv, inv_pow, zpow_neg]⟩
    · exact ⟨-1, Or.inr rfl, by simp [gammaOrder8D1, expD1]⟩
    · exact ⟨-1, Or.inr rfl, by simp [gammaOrder8D1, expD1, map_pow, hinv, inv_pow, zpow_neg]⟩
  constructor
  · intro j
    rcases hform j with ⟨s, hs, hj⟩
    rw [hj, norm_mul, norm_zpow, norm_zeta34, one_zpow, mul_one]
    rcases hs with rfl | rfl <;> simp
  · intro i j hij m hm
    rcases hform i with ⟨si, hsi, hi⟩
    rcases hform j with ⟨sj, hsj, hj⟩
    have hei_ne : expD1 i ≠ expD1 j := hexp_inj i j hij
    rw [hi, hj, mul_div_mul_comm, ← zpow_sub₀ hne]
    rcases hsi with rfl | rfl <;> rcases hsj with rfl | rfl
    · simpa using (zeta34_zpow_not_pm_one_D1 (sub_ne_zero.mpr hei_ne) hm).1
    · simpa using (zeta34_zpow_not_pm_one_D1 (sub_ne_zero.mpr hei_ne) hm).2
    · simpa using (zeta34_zpow_not_pm_one_D1 (sub_ne_zero.mpr hei_ne) hm).2
    · simpa using (zeta34_zpow_not_pm_one_D1 (sub_ne_zero.mpr hei_ne) hm).1

private lemma gammaOrder8D1_conj : ConjClosedDom gammaOrder8D1 alphaOrder8D1 := by
  constructor
  · intro j; fin_cases j <;> simp [alphaOrder8D1]
  · intro j; fin_cases j
    · exact ⟨0, by simp [gammaOrder8D1], by simp [alphaOrder8D1, map_ofNat]⟩
    · exact ⟨2, by simp [gammaOrder8D1], by simp [alphaOrder8D1, map_ofNat]⟩
    · exact ⟨1, by simp [gammaOrder8D1], by simp [alphaOrder8D1, map_ofNat]⟩
    · exact ⟨4, by simp [gammaOrder8D1], by simp [alphaOrder8D1, map_ofNat]⟩
    · exact ⟨3, by simp [gammaOrder8D1], by simp [alphaOrder8D1, map_ofNat]⟩
    · exact ⟨6, by simp [gammaOrder8D1], by simp [alphaOrder8D1, map_ofNat]⟩
    · exact ⟨5, by simp [gammaOrder8D1], by simp [alphaOrder8D1, map_ofNat]⟩

private lemma domEval_alphaOrder8D1 (z : Fin 7 → ℂ) :
    domEval alphaOrder8D1 z =
      203 * (z 0).re +
        50 * ((z 1).re + (z 2).re + (z 3).re + (z 4).re + (z 5).re + (z 6).re) := by
  unfold domEval
  rw [Fin.sum_univ_seven]
  simp only [alphaOrder8D1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  ring

private lemma uOrder8D1_eq_domEval (n : ℕ) :
    (uOrder8D1 n : ℝ) =
      (5000 : ℝ) ^ n * domEval alphaOrder8D1 (fun j => (gammaOrder8D1 j) ^ n) + (-1 : ℝ) ^ n := by
  have hR : ∀ (w : ℂ), (((5000 : ℂ) * w) ^ n).re = (5000 : ℝ) ^ n * (w ^ n).re := by
    intro w; rw [mul_pow]
    have : (5000 : ℂ) ^ n = (((5000 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.re_ofReal_mul]
  have hre1 : ((gaussPow 3000 4000 n).1 : ℝ) = (5000 : ℝ) ^ n * (zeta34 ^ n).re := by
    rw [gaussPow_re, root1_D1, hR]
  have hre2 : ((gaussPow (-1400) 4800 n).1 : ℝ) = (5000 : ℝ) ^ n * ((zeta34 ^ 2) ^ n).re := by
    rw [gaussPow_re, root2_D1, hR]
  have hre3 : ((gaussPow 4680 (-1760) n).1 : ℝ) = (5000 : ℝ) ^ n * ((-zeta34 ^ 3) ^ n).re := by
    rw [gaussPow_re, root3_D1, hR]
  rw [domEval_alphaOrder8D1]
  simp only [uOrder8D1, gammaOrder8D1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    one_pow, Complex.one_re, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_neg,
    Int.cast_one, hre1, hre2, hre3]
  have hc1 : ((starRingEnd ℂ zeta34) ^ n).re = (zeta34 ^ n).re := by rw [← map_pow, Complex.conj_re]
  have hc2 : ((starRingEnd ℂ (zeta34 ^ 2)) ^ n).re = ((zeta34 ^ 2) ^ n).re := by rw [← map_pow, Complex.conj_re]
  have hc3 : ((-(starRingEnd ℂ (zeta34 ^ 3))) ^ n).re = ((-zeta34 ^ 3) ^ n).re := by
    have : -(starRingEnd ℂ (zeta34 ^ 3)) = starRingEnd ℂ (-zeta34 ^ 3) := by simp
    rw [this, ← map_pow, Complex.conj_re]
  rw [hc1, hc2, hc3]; ring

private lemma order8D1_coset_props :
    IsConnected (domOrbitCoset gammaOrder8D1 2 0) ∧
    IsPosComponent alphaOrder8D1 (domOrbitCoset gammaOrder8D1 2 0) ∧
    IsZeroReachingComponent alphaOrder8D1 (domOrbitCoset gammaOrder8D1 2 1) := by
  let φ0 : Circle → (Fin 7 → ℂ) := fun w =>
    ![1, (w : ℂ), starRingEnd ℂ (w : ℂ), (w : ℂ) ^ 2, starRingEnd ℂ ((w : ℂ) ^ 2),
      (w : ℂ) ^ 3, starRingEnd ℂ ((w : ℂ) ^ 3)]
  have hφ0_cont : Continuous φ0 := by
    refine continuous_pi fun j => ?_
    fin_cases j
    · exact continuous_const
    · exact continuous_subtype_val
    · exact Complex.continuous_conj.comp continuous_subtype_val
    · exact continuous_subtype_val.pow 2
    · exact Complex.continuous_conj.comp (continuous_subtype_val.pow 2)
    · exact continuous_subtype_val.pow 3
    · exact Complex.continuous_conj.comp (continuous_subtype_val.pow 3)
  have hsq_norm : ‖zeta34 ^ 2‖ = 1 := by simp [norm_zeta34]
  have hsq_root : ∀ m : ℕ, 0 < m → (zeta34 ^ 2) ^ m ≠ 1 := by
    intro m hm; rw [← pow_mul]; exact zeta34_not_root_of_unity (by omega)
  have hpts0 : ∀ m : ℕ,
      φ0 ⟨zeta34 ^ (2 * m), mem_sphere_zero_iff_norm.mpr (by simp [norm_pow, norm_zeta34])⟩ =
        fun j : Fin 7 => (gammaOrder8D1 j) ^ (2 * m + 0) := by
    intro m; funext j; fin_cases j
    · simp [φ0, gammaOrder8D1]
    · simp [φ0, gammaOrder8D1]
    · simp [φ0, gammaOrder8D1, map_pow]
    · simp [φ0, gammaOrder8D1, ← pow_mul, mul_comm 2 (2 * m)]
    · simp [φ0, gammaOrder8D1, map_pow, ← pow_mul, mul_comm 2 (2 * m)]
    · change (zeta34 ^ (2 * m)) ^ 3 = (-(zeta34 ^ 3)) ^ (2 * m + 0)
      rw [add_zero, neg_pow, pow_mul (-1 : ℂ), neg_one_sq, one_pow, one_mul, ← pow_mul, ← pow_mul,
        mul_comm 3 (2 * m)]
    · change starRingEnd ℂ ((zeta34 ^ (2 * m)) ^ 3) = (-(starRingEnd ℂ (zeta34 ^ 3))) ^ (2 * m + 0)
      rw [add_zero, neg_pow, pow_mul (-1 : ℂ), neg_one_sq, one_pow, one_mul, ← map_pow,
        ← pow_mul, ← pow_mul, mul_comm 3 (2 * m)]
  have hrange0 : domOrbitCoset gammaOrder8D1 2 0 = Set.range φ0 := by
    apply Set.Subset.antisymm
    · have hclosed : IsClosed (Set.range φ0) := (isCompact_range hφ0_cont).isClosed
      have hsub : Set.range (fun m : ℕ => fun j : Fin 7 => (gammaOrder8D1 j) ^ (2 * m + 0)) ⊆ Set.range φ0 := by
        rintro _ ⟨m, rfl⟩
        exact ⟨⟨zeta34 ^ (2 * m), mem_sphere_zero_iff_norm.mpr (by simp [norm_pow, norm_zeta34])⟩, hpts0 m⟩
      exact closure_minimal hsub hclosed
    · rintro _ ⟨w, rfl⟩
      rw [domOrbitCoset, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hφ0_cont.continuousAt ε hε
      obtain ⟨m, hm⟩ := dense_powers_on_unit_circle hsq_norm hsq_root (w : ℂ) (Circle.norm_coe w) δ hδ_pos
      have hwm_norm : ‖zeta34 ^ (2 * m)‖ = 1 := by simp [norm_pow, norm_zeta34]
      let wm : Circle := ⟨zeta34 ^ (2 * m), mem_sphere_zero_iff_norm.mpr hwm_norm⟩
      have hdist_w : dist wm w < δ := by
        have h : dist wm w = ‖(wm : ℂ) - (w : ℂ)‖ := Complex.dist_eq (wm : ℂ) (w : ℂ)
        rw [h]
        simpa [wm, pow_mul] using hm
      have hdist_φ : dist (φ0 wm) (φ0 w) < ε := hδ hdist_w
      rw [hpts0 m, dist_comm] at hdist_φ
      exact ⟨fun j => (gammaOrder8D1 j) ^ (2 * m + 0), ⟨m, rfl⟩, hdist_φ⟩
  refine ⟨?_, ?_, ?_⟩
  · -- `IsConnected`
    rw [hrange0]
    have hreal_eq : Set.range φ0 = Set.range (fun t : ℝ => φ0 (Circle.exp t)) := by
      apply Set.Subset.antisymm
      · rintro _ ⟨w, rfl⟩
        refine ⟨Complex.arg (w : ℂ), ?_⟩
        dsimp only; congr 1; apply Subtype.ext; rw [Circle.coe_exp]
        simpa [Circle.norm_coe] using Complex.norm_mul_exp_arg_mul_I (w : ℂ)
      · rintro _ ⟨t, rfl⟩; exact ⟨Circle.exp t, rfl⟩
    rw [hreal_eq]
    exact isConnected_range (hφ0_cont.comp Circle.exp.continuous)
  · -- `IsPosComponent`
    intro z hz
    rw [hrange0] at hz
    rcases hz with ⟨w, rfl⟩
    have hw : ‖(w : ℂ)‖ = 1 := Circle.norm_coe w
    have ⟨h2, h3⟩ := unit_pow2_pow3_re hw
    have ht_abs : |(w : ℂ).re| ≤ 1 := by simpa [hw] using Complex.abs_re_le_norm (w : ℂ)
    have ht_lo : -(1 : ℝ) ≤ (w : ℂ).re := (abs_le.mp ht_abs).1
    have ht_hi : (w : ℂ).re ≤ 1 := (abs_le.mp ht_abs).2
    have heval : domEval alphaOrder8D1 (φ0 w) =
        203 + 100 * (4 * (w : ℂ).re ^ 3 + 2 * (w : ℂ).re ^ 2 - 2 * (w : ℂ).re - 1) := by
      rw [domEval_alphaOrder8D1]
      simp only [φ0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Complex.one_re, Complex.conj_re, h2, h3]
      ring
    rw [heval]
    have h1 : 0 ≤ 4 * ((w : ℂ).re - 1 / 4) ^ 2 * ((w : ℂ).re + 1) := mul_nonneg (by positivity) (by linarith)
    have h2' : 0 ≤ (1 / 4 : ℝ) * (1 - (w : ℂ).re) := by linarith
    nlinarith
  · -- `IsZeroReachingComponent` on coset `1`
    let φ1 : Circle → (Fin 7 → ℂ) := fun w =>
      ![1, (w : ℂ), starRingEnd ℂ (w : ℂ), (w : ℂ) ^ 2, starRingEnd ℂ ((w : ℂ) ^ 2),
        -((w : ℂ) ^ 3), -(starRingEnd ℂ ((w : ℂ) ^ 3))]
    have hφ1_cont : Continuous φ1 := by
      refine continuous_pi fun j => ?_
      fin_cases j
      · exact continuous_const
      · exact continuous_subtype_val
      · exact Complex.continuous_conj.comp continuous_subtype_val
      · exact continuous_subtype_val.pow 2
      · exact Complex.continuous_conj.comp (continuous_subtype_val.pow 2)
      · exact (continuous_subtype_val.pow 3).neg
      · exact (Complex.continuous_conj.comp (continuous_subtype_val.pow 3)).neg
    have hmem1 : ∀ w : Circle, φ1 w ∈ domOrbitCoset gammaOrder8D1 2 1 := by
      intro w
      rw [domOrbitCoset, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hφ1_cont.continuousAt ε hε
      have hne : zeta34 ≠ 0 := by intro h0; have := norm_zeta34; rw [h0, norm_zero] at this; norm_num at this
      have htgt_norm : ‖(w : ℂ) * zeta34⁻¹‖ = 1 := by
        rw [norm_mul, Circle.norm_coe, norm_inv, norm_zeta34]; norm_num
      obtain ⟨m, hm⟩ := dense_powers_on_unit_circle hsq_norm hsq_root ((w : ℂ) * zeta34⁻¹) htgt_norm δ hδ_pos
      have hwm_norm : ‖zeta34 ^ (2 * m + 1)‖ = 1 := by simp [norm_pow, norm_zeta34]
      let wm : Circle := ⟨zeta34 ^ (2 * m + 1), mem_sphere_zero_iff_norm.mpr hwm_norm⟩
      have hdist_w : dist wm w < δ := by
        have h : dist wm w = ‖(wm : ℂ) - (w : ℂ)‖ := Complex.dist_eq (wm : ℂ) (w : ℂ)
        rw [h]
        have hfac : zeta34 ^ (2 * m + 1) - (w : ℂ) = zeta34 * ((zeta34 ^ 2) ^ m - (w : ℂ) * zeta34⁻¹) := by
          rw [mul_sub, ← pow_mul, ← pow_succ', mul_left_comm, mul_inv_cancel₀ hne, mul_one]
        change ‖zeta34 ^ (2 * m + 1) - (w : ℂ)‖ < δ
        rw [hfac, norm_mul, norm_zeta34, one_mul]
        exact hm
      have hdist_φ : dist (φ1 wm) (φ1 w) < ε := hδ hdist_w
      have hφ_eq : φ1 wm = fun j : Fin 7 => (gammaOrder8D1 j) ^ (2 * m + 1) := by
        funext j; fin_cases j
        · simp [φ1, wm, gammaOrder8D1]
        · simp [φ1, wm, gammaOrder8D1]
        · simp [φ1, wm, gammaOrder8D1, map_pow]
        · simp [φ1, wm, gammaOrder8D1, ← pow_mul, mul_comm 2 (2 * m + 1)]
        · simp [φ1, wm, gammaOrder8D1, map_pow, ← pow_mul, mul_comm 2 (2 * m + 1)]
        · change -((zeta34 ^ (2 * m + 1)) ^ 3) = (-(zeta34 ^ 3)) ^ (2 * m + 1)
          rw [neg_pow, pow_succ (-1 : ℂ), pow_mul (-1 : ℂ), neg_one_sq, one_pow, one_mul,
            neg_one_mul, ← pow_mul, ← pow_mul, mul_comm 3 (2 * m + 1)]
        · change -(starRingEnd ℂ ((zeta34 ^ (2 * m + 1)) ^ 3)) = (-(starRingEnd ℂ (zeta34 ^ 3))) ^ (2 * m + 1)
          rw [neg_pow, pow_succ (-1 : ℂ), pow_mul (-1 : ℂ), neg_one_sq, one_pow, one_mul,
            neg_one_mul, ← map_pow, ← pow_mul, ← pow_mul, mul_comm 3 (2 * m + 1)]
      rw [hφ_eq, dist_comm] at hdist_φ
      exact ⟨fun j => (gammaOrder8D1 j) ^ (2 * m + 1), ⟨m, rfl⟩, hdist_φ⟩
    constructor
    · -- Witness `≤ 0` at `w = -3/7 + (√40 / 7) i` where `domEval = -71/343 ≤ 0`
      let wnegC : ℂ := ((-3 : ℝ) / 7 : ℝ) + ((Real.sqrt 40 / 7 : ℝ) : ℂ) * Complex.I
      have hwneg_norm : ‖wnegC‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_apply]
        have hre : wnegC.re = -3 / 7 := by simp [wnegC]
        have him : wnegC.im = Real.sqrt 40 / 7 := by simp [wnegC]
        rw [hre, him]
        have hsq : (-3 / 7 : ℝ) * (-3 / 7) + Real.sqrt 40 / 7 * (Real.sqrt 40 / 7) = 1 := by
          have h40 : Real.sqrt 40 * Real.sqrt 40 = 40 := Real.mul_self_sqrt (by norm_num)
          nlinarith
        rw [hsq, Real.sqrt_one]
      let wneg : Circle := ⟨wnegC, mem_sphere_zero_iff_norm.mpr hwneg_norm⟩
      refine ⟨φ1 wneg, hmem1 wneg, ?_⟩
      have ⟨h2, h3⟩ := unit_pow2_pow3_re hwneg_norm
      have hre : wnegC.re = -3 / 7 := by simp [wnegC]
      rw [domEval_alphaOrder8D1]
      simp only [φ1, wneg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Complex.one_re, Complex.conj_re, Complex.neg_re, h2, h3, hre]
      norm_num
    · -- Witness `> 0` at `w = 1` where `domEval = 303 > 0`
      refine ⟨φ1 1, hmem1 1, ?_⟩
      rw [domEval_alphaOrder8D1]
      simp only [φ1, Circle.coe_one, one_pow, map_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Complex.one_re, Complex.neg_re]
      norm_num

/-- **Example 8.4 (Proposition 1.4(2), `D = 1`).** -/
theorem example_8_4_order8_D1 :
    (∃ (γ α : Fin 7 → ℂ),
      NonDegenerateDom γ ∧ ConjClosedDom γ α ∧
      (∀ n : ℕ, (uOrder8D1 n : ℝ) =
        (5000 : ℝ) ^ n * domEval α (fun j => (γ j) ^ n) + (-1 : ℝ) ^ n) ∧
      IsConnected (domOrbitCoset γ 2 0) ∧
      IsPosComponent α (domOrbitCoset γ 2 0) ∧
      IsZeroReachingComponent α (domOrbitCoset γ 2 1)) ∧
    Set.Infinite (valueSetNat uOrder8D1) ∧
    Set.Infinite {m : ℕ | Nat.nth (· ∈ valueSetNat uOrder8D1) m % 4 = 1} ∧
    Set.Infinite {m : ℕ | Nat.nth (· ∈ valueSetNat uOrder8D1) m % 4 = 3} ∧
    ¬ HasBlock111Mod4 uOrder8D1 := by
  have hdom : ∃ (γ α : Fin 7 → ℂ),
      NonDegenerateDom γ ∧ ConjClosedDom γ α ∧
      (∀ n : ℕ, (uOrder8D1 n : ℝ) =
        (5000 : ℝ) ^ n * domEval α (fun j => (γ j) ^ n) + (-1 : ℝ) ^ n) ∧
      IsConnected (domOrbitCoset γ 2 0) ∧
      IsPosComponent α (domOrbitCoset γ 2 0) ∧
      IsZeroReachingComponent α (domOrbitCoset γ 2 1) :=
    ⟨gammaOrder8D1, alphaOrder8D1, gammaOrder8D1_nondeg, gammaOrder8D1_conj,
      uOrder8D1_eq_domEval, order8D1_coset_props.1, order8D1_coset_props.2.1, order8D1_coset_props.2.2⟩
  have hInf := infinite_valueSetNat_uOrder8D1
  refine ⟨hdom, hInf, ?_, ?_, ?_⟩
  · apply infinite_nth_mod4_D1
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (uOrder8D1 (2 * (k + 1))).toNat) ?_ ?_
    · intro a b hab
      dsimp only at hab
      have ha := (uOrder8D1_even_pos (a + 1)).le
      have hb := (uOrder8D1_even_pos (b + 1)).le
      have heq : uOrder8D1 (2 * (a + 1)) = uOrder8D1 (2 * (b + 1)) := by
        rw [← Int.toNat_of_nonneg ha, ← Int.toNat_of_nonneg hb, hab]
      have := uOrder8D1_even_strictMono.injective heq; omega
    · intro k
      have hpos := uOrder8D1_even_pos (k + 1)
      have hmod := uOrder8D1_mod4_even (k := k + 1) (by omega)
      refine ⟨⟨2 * (k + 1), (Int.toNat_of_nonneg hpos.le).symm⟩, ?_⟩
      change (uOrder8D1 (2 * (k + 1))).toNat % 4 = 1
      omega
  · apply infinite_nth_mod4_D1
    rw [Set.infinite_iff_exists_gt]
    intro B
    have hbig : ∀ t : ℕ, 1 ≤ t → (B : ℤ) < uOrder8D1 (2 * t) →
        ∃ x ∈ valueSetNat uOrder8D1 ∩ {x : ℕ | x % 4 = 3}, B < x := by
      intro t ht hBt
      by_cases hle : uOrder8D1 (2 * t + 1) ≤ uOrder8D1 (2 * t)
      · have hgt := uOrder8D1_step2_gt ht hle
        have hlt := uOrder8D1_even_lt_succ t
        have hpos : (0 : ℤ) < uOrder8D1 (2 * (t + 1) + 1) := by linarith [uOrder8D1_even_pos (t + 1)]
        have hmod := uOrder8D1_mod4_odd (t + 1)
        refine ⟨(uOrder8D1 (2 * (t + 1) + 1)).toNat,
          ⟨⟨2 * (t + 1) + 1, (Int.toNat_of_nonneg hpos.le).symm⟩, ?_⟩, ?_⟩
        · change (uOrder8D1 (2 * (t + 1) + 1)).toNat % 4 = 3; omega
        · omega
      · push Not at hle
        have hpos : (0 : ℤ) < uOrder8D1 (2 * t + 1) := by linarith [uOrder8D1_even_pos t]
        have hmod := uOrder8D1_mod4_odd t
        refine ⟨(uOrder8D1 (2 * t + 1)).toNat,
          ⟨⟨2 * t + 1, (Int.toNat_of_nonneg hpos.le).symm⟩, ?_⟩, ?_⟩
        · change (uOrder8D1 (2 * t + 1)).toNat % 4 = 3; omega
        · omega
    have hgtB : (B : ℤ) < uOrder8D1 (2 * (B + 1)) := by
      have h1 := (uOrder8D1_even_bounds (B + 1)).1
      have h2 : (B + 1 : ℝ) ≤ (5000 : ℝ) ^ (2 * (B + 1)) := by
        have hpow : (B + 1 : ℝ) ≤ (2 : ℝ) ^ (B + 1) := by
          exact_mod_cast (Nat.lt_two_pow_self (n := B + 1)).le
        have hpow2 : (2 : ℝ) ^ (B + 1) ≤ (5000 : ℝ) ^ (2 * (B + 1)) := by
          calc (2 : ℝ) ^ (B + 1) ≤ (5000 : ℝ) ^ (B + 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
            _ ≤ (5000 : ℝ) ^ (2 * (B + 1)) := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      have hR : (B : ℝ) < (uOrder8D1 (2 * (B + 1)) : ℝ) := by linarith
      exact_mod_cast hR
    exact hbig (B + 1) (by omega) hgtB
  · rintro ⟨m, hm0, hm1, hm2⟩
    set p := Nat.nth (· ∈ valueSetNat uOrder8D1)
    have hp_mem : ∀ i : ℕ, p i ∈ valueSetNat uOrder8D1 := fun i => Nat.nth_mem_of_infinite hInf i
    have hp_strict : StrictMono p := Nat.nth_strictMono hInf
    have heven_of_mod1 : ∀ x ∈ valueSetNat uOrder8D1, x % 4 = 1 →
        ∃ k : ℕ, 1 ≤ k ∧ uOrder8D1 (2 * k) = (x : ℤ) := by
      rintro x ⟨n, hn⟩ hx1
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have h2k : k + k = 2 * k := by omega
        rw [h2k] at hn
        by_cases hk : k = 0
        · rw [hk, mul_zero, uOrder8D1_zero] at hn; omega
        · exact ⟨k, by omega, hn⟩
      · have hodd := uOrder8D1_mod4_odd k; omega
    obtain ⟨k0, hk0, hpm0⟩ := heven_of_mod1 (p m) (hp_mem m) hm0
    obtain ⟨k1, hk1, hpm1⟩ := heven_of_mod1 (p (m + 1)) (hp_mem (m + 1)) hm1
    obtain ⟨k2, hk2, hpm2⟩ := heven_of_mod1 (p (m + 2)) (hp_mem (m + 2)) hm2
    have hconsec : ∀ (i : ℕ) (x : ℕ), x ∈ valueSetNat uOrder8D1 → p i < x → p (i + 1) ≤ x := by
      classical
      intro i x hx hlt
      have hidx : x = p (Nat.count (· ∈ valueSetNat uOrder8D1) x) := (Nat.nth_count hx).symm
      rw [hidx] at hlt ⊢
      have hlt_idx : i < Nat.count (· ∈ valueSetNat uOrder8D1) x := hp_strict.lt_iff_lt.mp hlt
      exact hp_strict.monotone hlt_idx
    have hk01 : k0 < k1 := by
      have : uOrder8D1 (2 * k0) < uOrder8D1 (2 * k1) := by
        rw [hpm0, hpm1]; exact_mod_cast hp_strict (Nat.lt_succ_self m)
      exact uOrder8D1_even_strictMono.lt_iff_lt.mp this
    have hk12 : k1 < k2 := by
      have : uOrder8D1 (2 * k1) < uOrder8D1 (2 * k2) := by
        rw [hpm1, hpm2]; exact_mod_cast hp_strict (Nat.lt_succ_self (m + 1))
      exact uOrder8D1_even_strictMono.lt_iff_lt.mp this
    have hk1_eq : k1 = k0 + 1 := by
      have hmem_next : (uOrder8D1 (2 * (k0 + 1))).toNat ∈ valueSetNat uOrder8D1 :=
        ⟨2 * (k0 + 1), (Int.toNat_of_nonneg (uOrder8D1_even_pos (k0 + 1)).le).symm⟩
      have hlt_next : p m < (uOrder8D1 (2 * (k0 + 1))).toNat := by
        have := uOrder8D1_even_lt_succ k0; omega
      have hle_next := hconsec m _ hmem_next hlt_next
      have hleZ : uOrder8D1 (2 * k1) ≤ uOrder8D1 (2 * (k0 + 1)) := by
        have := uOrder8D1_even_pos (k0 + 1); omega
      have : k1 ≤ k0 + 1 := uOrder8D1_even_strictMono.le_iff_le.mp hleZ
      omega
    have hk2_eq : k2 = k0 + 2 := by
      have hmem_next : (uOrder8D1 (2 * (k1 + 1))).toNat ∈ valueSetNat uOrder8D1 :=
        ⟨2 * (k1 + 1), (Int.toNat_of_nonneg (uOrder8D1_even_pos (k1 + 1)).le).symm⟩
      have hlt_next : p (m + 1) < (uOrder8D1 (2 * (k1 + 1))).toNat := by
        have := uOrder8D1_even_lt_succ k1; omega
      have hle_next := hconsec (m + 1) _ hmem_next hlt_next
      have hm2' : p (m + 1 + 1) = p (m + 2) := rfl
      have hleZ : uOrder8D1 (2 * k2) ≤ uOrder8D1 (2 * (k1 + 1)) := by
        have := uOrder8D1_even_pos (k1 + 1); omega
      have : k2 ≤ k1 + 1 := uOrder8D1_even_strictMono.le_iff_le.mp hleZ
      omega
    have hle1 : uOrder8D1 (2 * k0 + 1) ≤ uOrder8D1 (2 * k0) := by
      by_contra hgt; push Not at hgt
      have hpos : (0 : ℤ) < uOrder8D1 (2 * k0 + 1) := by linarith [uOrder8D1_even_pos k0]
      have hmem : (uOrder8D1 (2 * k0 + 1)).toNat ∈ valueSetNat uOrder8D1 :=
        ⟨2 * k0 + 1, (Int.toNat_of_nonneg hpos.le).symm⟩
      have hlt : p m < (uOrder8D1 (2 * k0 + 1)).toNat := by omega
      have hge := hconsec m _ hmem hlt
      have hlt_ev := uOrder8D1_odd_lt_next_even k0
      rw [hk1_eq] at hpm1
      omega
    have hgt2 := uOrder8D1_step2_gt hk0 hle1
    have hpos2 : (0 : ℤ) < uOrder8D1 (2 * (k0 + 1) + 1) := by
      linarith [uOrder8D1_even_pos (k0 + 1)]
    have hmem2 : (uOrder8D1 (2 * (k0 + 1) + 1)).toNat ∈ valueSetNat uOrder8D1 :=
      ⟨2 * (k0 + 1) + 1, (Int.toNat_of_nonneg hpos2.le).symm⟩
    have hlt2 : p (m + 1) < (uOrder8D1 (2 * (k0 + 1) + 1)).toNat := by
      rw [hk1_eq] at hpm1; omega
    have hge2 := hconsec (m + 1) _ hmem2 hlt2
    have hm2' : p (m + 1 + 1) = p (m + 2) := rfl
    have hlt_ev2 := uOrder8D1_odd_lt_next_even (k0 + 1)
    rw [hk2_eq] at hpm2
    have h2eq : 2 * (k0 + 1 + 1) = 2 * (k0 + 2) := by omega
    rw [h2eq] at hlt_ev2
    omega

end RecurrenceMSO
