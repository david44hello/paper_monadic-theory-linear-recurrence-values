/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import RecurrenceMSO.Defs.Recurrence
public import RecurrenceMSO.Limits.GaussPow
public import RecurrenceMSO.Torus.Stabilizer
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Example 8.3 (Proposition 1.4(2), `D = 2`): Failure of prodisjunctivity

Proves that for the order-8 simple integer recurrence
`uOrder8D2 n = 599 * 6500^n + 200 * (Re((3900+5200i)^n) + Re((2500+6000i)^n) + Re((3300+5600i)^n)) + (-1)^n`:
* `valueSetNat uOrder8D2` is infinite;
* its strictly increasing enumeration `Nat.nth (· ∈ valueSetNat uOrder8D2)` takes both `1` and `3`
  modulo `4` infinitely often;
* the consecutive block `(1, 1, 1)` modulo `4` never occurs (`¬ HasBlock111Mod4 uOrder8D2`).
-/

@[expose] public section

namespace RecurrenceMSO

private lemma uOrder8D2_zero : uOrder8D2 0 = 1200 := by
  simp [uOrder8D2, gaussPow]

private lemma uOrder8D2_mod4_even {k : ℕ} (hk : 1 ≤ k) : uOrder8D2 (2 * k) % 4 = 1 := by
  have h6500 : (4 : ℤ) ∣ 6500 ^ (2 * k) := by
    have : 2 * k = (2 * k - 1) + 1 := by omega
    rw [this, pow_succ]
    exact dvd_mul_of_dvd_right (by norm_num) _
  have hm1 : (-1 : ℤ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
  rcases h6500 with ⟨q, hq⟩
  simp only [uOrder8D2, hq, hm1]
  omega

private lemma uOrder8D2_mod4_odd (k : ℕ) : uOrder8D2 (2 * k + 1) % 4 = 3 := by
  have h6500 : (4 : ℤ) ∣ 6500 ^ (2 * k + 1) := by
    rw [pow_succ]; exact dvd_mul_of_dvd_right (by norm_num) _
  have hm1 : (-1 : ℤ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rcases h6500 with ⟨q, hq⟩
  simp only [uOrder8D2, hq, hm1]
  omega

/-- Key unit-circle identity: `(33 + 56i)/65 = -(zeta34 * zeta512)⁻¹ = -(conj (zeta34 * zeta512))`. -/
private lemma zeta3_eq_neg_conj :
    ((3300 : ℤ) : ℂ) + ((5600 : ℤ) : ℂ) * Complex.I =
      (6500 : ℂ) * (-starRingEnd ℂ (zeta34 * zeta512)) := by
  rw [zeta34, zeta512]
  have hmul : (((3 : ℂ) + 4 * Complex.I) / 5) * (((5 : ℂ) + 12 * Complex.I) / 13) =
      ((-33 : ℂ) + 56 * Complex.I) / 65 := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [hmul, map_div₀, map_add, map_mul, Complex.conj_I]
  push_cast
  simp only [map_ofNat, map_neg]
  ring

private lemma uOrder8D2_real_even (k : ℕ) :
    (uOrder8D2 (2 * k) : ℝ) =
      (6500 : ℝ) ^ (2 * k) *
        (599 + 200 * ((zeta34 ^ (2 * k)).re + (zeta512 ^ (2 * k)).re +
          (zeta34 ^ (2 * k) * zeta512 ^ (2 * k)).re)) + 1 := by
  have h1 : ((3900 : ℤ) : ℂ) + ((5200 : ℤ) : ℂ) * Complex.I = (6500 : ℂ) * zeta34 := by
    rw [zeta34]; push_cast; ring
  have h2 : ((2500 : ℤ) : ℂ) + ((6000 : ℤ) : ℂ) * Complex.I = (6500 : ℂ) * zeta512 := by
    rw [zeta512]; push_cast; ring
  have hR : ∀ (w : ℂ) (n : ℕ), (((6500 : ℂ) * w) ^ n).re = (6500 : ℝ) ^ n * (w ^ n).re := by
    intro w n; rw [mul_pow]
    have : (6500 : ℂ) ^ n = (((6500 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.re_ofReal_mul]
  have hre1 : ((gaussPow 3900 5200 (2 * k)).1 : ℝ) = (6500 : ℝ) ^ (2 * k) * (zeta34 ^ (2 * k)).re := by
    rw [gaussPow_re, h1, hR]
  have hre2 : ((gaussPow 2500 6000 (2 * k)).1 : ℝ) = (6500 : ℝ) ^ (2 * k) * (zeta512 ^ (2 * k)).re := by
    rw [gaussPow_re, h2, hR]
  have hre3 : ((gaussPow 3300 5600 (2 * k)).1 : ℝ) =
      (6500 : ℝ) ^ (2 * k) * (zeta34 ^ (2 * k) * zeta512 ^ (2 * k)).re := by
    rw [gaussPow_re, zeta3_eq_neg_conj, hR]
    have hpow : (-starRingEnd ℂ (zeta34 * zeta512)) ^ (2 * k) =
        starRingEnd ℂ (zeta34 ^ (2 * k) * zeta512 ^ (2 * k)) := by
      rw [neg_pow, pow_mul (-1 : ℂ), neg_one_sq, one_pow, one_mul, ← map_pow, mul_pow]
    rw [hpow, Complex.conj_re]
  have hm1 : ((-1 : ℤ) ^ (2 * k) : ℝ) = 1 := by
    rw [pow_mul]; norm_num
  simp only [uOrder8D2, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_neg,
    Int.cast_one, hre1, hre2, hre3]
  have hm1' : ((-1 : ℝ) ^ (2 * k)) = 1 := by rw [pow_mul]; norm_num
  rw [hm1']; ring

private lemma uOrder8D2_real_odd (k : ℕ) :
    (uOrder8D2 (2 * k + 1) : ℝ) =
      (6500 : ℝ) ^ (2 * k + 1) *
        (599 + 200 * ((zeta34 ^ (2 * k + 1)).re + (zeta512 ^ (2 * k + 1)).re -
          (zeta34 ^ (2 * k + 1) * zeta512 ^ (2 * k + 1)).re)) - 1 := by
  have h1 : ((3900 : ℤ) : ℂ) + ((5200 : ℤ) : ℂ) * Complex.I = (6500 : ℂ) * zeta34 := by
    rw [zeta34]; push_cast; ring
  have h2 : ((2500 : ℤ) : ℂ) + ((6000 : ℤ) : ℂ) * Complex.I = (6500 : ℂ) * zeta512 := by
    rw [zeta512]; push_cast; ring
  have hR : ∀ (w : ℂ) (n : ℕ), (((6500 : ℂ) * w) ^ n).re = (6500 : ℝ) ^ n * (w ^ n).re := by
    intro w n; rw [mul_pow]
    have : (6500 : ℂ) ^ n = (((6500 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.re_ofReal_mul]
  have hre1 : ((gaussPow 3900 5200 (2 * k + 1)).1 : ℝ) =
      (6500 : ℝ) ^ (2 * k + 1) * (zeta34 ^ (2 * k + 1)).re := by
    rw [gaussPow_re, h1, hR]
  have hre2 : ((gaussPow 2500 6000 (2 * k + 1)).1 : ℝ) =
      (6500 : ℝ) ^ (2 * k + 1) * (zeta512 ^ (2 * k + 1)).re := by
    rw [gaussPow_re, h2, hR]
  have hre3 : ((gaussPow 3300 5600 (2 * k + 1)).1 : ℝ) =
      -(6500 : ℝ) ^ (2 * k + 1) * (zeta34 ^ (2 * k + 1) * zeta512 ^ (2 * k + 1)).re := by
    rw [gaussPow_re, zeta3_eq_neg_conj, hR]
    have hpow : (-starRingEnd ℂ (zeta34 * zeta512)) ^ (2 * k + 1) =
        -starRingEnd ℂ (zeta34 ^ (2 * k + 1) * zeta512 ^ (2 * k + 1)) := by
      rw [neg_pow, pow_succ (-1 : ℂ), pow_mul (-1 : ℂ), neg_one_sq, one_pow, one_mul, neg_one_mul,
        ← map_pow, mul_pow]
    rw [hpow, Complex.neg_re, Complex.conj_re]; ring
  simp only [uOrder8D2, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_neg,
    Int.cast_one, hre1, hre2, hre3]
  have hm1' : ((-1 : ℝ) ^ (2 * k + 1)) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [hm1']; ring

/-- Elementary unit-circle lower bound: for `‖w1‖ = ‖w2‖ = 1`, `w1.re + w2.re + (w1*w2).re ≥ -3/2`. -/
private lemma unit_sum_ge {w1 w2 : ℂ} (h1 : ‖w1‖ = 1) (h2 : ‖w2‖ = 1) :
    -(3 : ℝ) / 2 ≤ w1.re + w2.re + (w1 * w2).re := by
  have hsq1 : w1.re ^ 2 + w1.im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq w1; rw [h1, one_pow, Complex.normSq_apply] at this; nlinarith
  have hsq2 : w2.re ^ 2 + w2.im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq w2; rw [h2, one_pow, Complex.normSq_apply] at this; nlinarith
  -- `|w1 + star w2 + 1|² = (w1.re + w2.re + 1)² + (w1.im - w2.im)² ≥ 0`
  have hnn : 0 ≤ (w1.re + w2.re + 1) ^ 2 + (w1.im - w2.im) ^ 2 := by positivity
  rw [Complex.mul_re]
  nlinarith

private lemma uOrder8D2_even_bounds (k : ℕ) :
    299 * (6500 : ℝ) ^ (2 * k) + 1 ≤ (uOrder8D2 (2 * k) : ℝ) ∧
    (uOrder8D2 (2 * k) : ℝ) ≤ 1199 * (6500 : ℝ) ^ (2 * k) + 1 := by
  rw [uOrder8D2_real_even]
  set w1 := zeta34 ^ (2 * k)
  set w2 := zeta512 ^ (2 * k)
  have hw1 : ‖w1‖ = 1 := by simp [w1, norm_pow, norm_zeta34]
  have hw2 : ‖w2‖ = 1 := by simp [w2, norm_pow, norm_zeta512]
  have hlb := unit_sum_ge hw1 hw2
  have hub1 : w1.re ≤ 1 := by linarith [Complex.re_le_norm w1]
  have hub2 : w2.re ≤ 1 := by linarith [Complex.re_le_norm w2]
  have hub3 : (w1 * w2).re ≤ 1 := by
    have h := Complex.re_le_norm (w1 * w2); rw [norm_mul, hw1, hw2, mul_one] at h; exact h
  have hpow : (0 : ℝ) < (6500 : ℝ) ^ (2 * k) := by positivity
  constructor <;> nlinarith

private lemma uOrder8D2_even_pos (k : ℕ) : (0 : ℤ) < uOrder8D2 (2 * k) := by
  have h : (0 : ℝ) < (uOrder8D2 (2 * k) : ℝ) := by
    have h1 := (uOrder8D2_even_bounds k).1
    have hpow : (0 : ℝ) < (6500 : ℝ) ^ (2 * k) := by positivity
    linarith
  exact_mod_cast h

private lemma uOrder8D2_even_lt_succ (k : ℕ) : uOrder8D2 (2 * k) < uOrder8D2 (2 * (k + 1)) := by
  have h : (uOrder8D2 (2 * k) : ℝ) < (uOrder8D2 (2 * (k + 1)) : ℝ) := by
    have h1 := (uOrder8D2_even_bounds k).2
    have h2 := (uOrder8D2_even_bounds (k + 1)).1
    have hpow : (6500 : ℝ) ^ (2 * (k + 1)) = 6500 ^ 2 * (6500 : ℝ) ^ (2 * k) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
    have hpos : (0 : ℝ) < (6500 : ℝ) ^ (2 * k) := by positivity
    rw [hpow] at h2
    nlinarith
  exact_mod_cast h

private lemma uOrder8D2_even_strictMono : StrictMono (fun k : ℕ => uOrder8D2 (2 * k)) :=
  strictMono_nat_of_lt_succ uOrder8D2_even_lt_succ

private lemma uOrder8D2_odd_lt_next_even (k : ℕ) :
    uOrder8D2 (2 * k + 1) < uOrder8D2 (2 * (k + 1)) := by
  have h : (uOrder8D2 (2 * k + 1) : ℝ) < (uOrder8D2 (2 * (k + 1)) : ℝ) := by
    rw [uOrder8D2_real_odd]
    set w1 := zeta34 ^ (2 * k + 1)
    set w2 := zeta512 ^ (2 * k + 1)
    have hw1 : ‖w1‖ = 1 := by simp [w1, norm_pow, norm_zeta34]
    have hw2 : ‖w2‖ = 1 := by simp [w2, norm_pow, norm_zeta512]
    have hub1 : w1.re ≤ 1 := by linarith [Complex.re_le_norm w1]
    have hub2 : w2.re ≤ 1 := by linarith [Complex.re_le_norm w2]
    have hlb3 : -(1 : ℝ) ≤ (w1 * w2).re := by
      have h := Complex.abs_re_le_norm (w1 * w2)
      rw [norm_mul, hw1, hw2, mul_one] at h
      linarith [(abs_le.mp h).1]
    have h2 := (uOrder8D2_even_bounds (k + 1)).1
    have hpow : (6500 : ℝ) ^ (2 * (k + 1)) = 6500 * (6500 : ℝ) ^ (2 * k + 1) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]; ring
    have hpos : (0 : ℝ) < (6500 : ℝ) ^ (2 * k + 1) := by positivity
    rw [hpow] at h2
    nlinarith
  exact_mod_cast h

/-- Core step-by-2 obstruction of Example 8.3: for every `k ≥ 1`, `u_{2k+1} ≤ u_{2k}` forces
`u_{2k+3} > u_{2k+2}`. -/
private lemma uOrder8D2_step2_gt {k : ℕ} (hk : 1 ≤ k)
    (hle : uOrder8D2 (2 * k + 1) ≤ uOrder8D2 (2 * k)) :
    uOrder8D2 (2 * (k + 1)) < uOrder8D2 (2 * (k + 1) + 1) := by
  have hleR : (uOrder8D2 (2 * k + 1) : ℝ) ≤ (uOrder8D2 (2 * k) : ℝ) := by exact_mod_cast hle
  rw [uOrder8D2_real_odd] at hleR
  have hev := (uOrder8D2_even_bounds k).2
  set w1 := zeta34 ^ (2 * k + 1)
  set w2 := zeta512 ^ (2 * k + 1)
  have hw1 : ‖w1‖ = 1 := by simp [w1, norm_pow, norm_zeta34]
  have hw2 : ‖w2‖ = 1 := by simp [w2, norm_pow, norm_zeta512]
  have hpow_ge : (2 : ℝ) ≤ (6500 : ℝ) ^ (2 * k) := by
    have : 1 ≤ 2 * k := by omega
    calc (2 : ℝ) ≤ 6500 ^ 1 := by norm_num
      _ ≤ (6500 : ℝ) ^ (2 * k) := pow_le_pow_right₀ (by norm_num) this
  have hpow_pos : (0 : ℝ) < (6500 : ℝ) ^ (2 * k) := by positivity
  -- Deduce `F1(w1, w2) < 1 / 5`
  have hF1 : 599 + 200 * (w1.re + w2.re - (w1 * w2).re) < 1 / 5 := by
    have h1 : (6500 : ℝ) ^ (2 * k + 1) * (599 + 200 * (w1.re + w2.re - (w1 * w2).re)) ≤
        1200 * (6500 : ℝ) ^ (2 * k) := by linarith
    rw [pow_succ] at h1
    nlinarith
  -- Since `w2.re ≤ 1` and `-(w1 * w2).re ≤ 1`, this forces `w1.re < -0.994` and `|w1.im| < 0.11`.
  have hw2_le : w2.re ≤ 1 := by linarith [Complex.re_le_norm w2]
  have hw12_ge : -(1 : ℝ) ≤ (w1 * w2).re := by
    have h := Complex.abs_re_le_norm (w1 * w2)
    rw [norm_mul, hw1, hw2, mul_one] at h; linarith [(abs_le.mp h).1]
  have hw1_re : w1.re < -(994 : ℝ) / 1000 := by
    -- Wait: `w2.re ≥ -1` and `-(w1*w2).re ≥ -1` gives `w1.re - 2 ≤ w1.re + w2.re - (w1*w2).re`!
    have hw2_ge : -(1 : ℝ) ≤ w2.re := by
      have h := Complex.abs_re_le_norm w2; rw [hw2] at h; linarith [(abs_le.mp h).1]
    have hw12_le : (w1 * w2).re ≤ 1 := by
      have h := Complex.re_le_norm (w1 * w2); rw [norm_mul, hw1, hw2, mul_one] at h; exact h
    linarith
  have hw1_sq : w1.re ^ 2 + w1.im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq w1; rw [hw1, one_pow, Complex.normSq_apply] at this; nlinarith
  have hw1_im : |w1.im| < (11 : ℝ) / 100 := by
    have hsq : w1.im ^ 2 < ((11 : ℝ) / 100) ^ 2 := by nlinarith
    exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  -- Step forward by 2: `w1' = w1 * zeta34 ^ 2 = w1 * ((-7 + 24i) / 25)`
  set w1' := zeta34 ^ (2 * (k + 1) + 1)
  set w2' := zeta512 ^ (2 * (k + 1) + 1)
  have hw1'_eq : w1' = w1 * (((-7 : ℂ) + 24 * Complex.I) / 25) := by
    have hz2 : zeta34 ^ 2 = ((-7 : ℂ) + 24 * Complex.I) / 25 := by
      rw [zeta34]; ring_nf; rw [Complex.I_sq]; ring
    have hexp : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [show w1' = zeta34 ^ (2 * (k + 1) + 1) from rfl, hexp, pow_add, hz2]
  have hw1'_re : (17 : ℝ) / 100 < w1'.re := by
    have hre : w1'.re = -(7 : ℝ) / 25 * w1.re - (24 : ℝ) / 25 * w1.im := by
      rw [hw1'_eq, mul_div_assoc', Complex.div_ofNat_re, Complex.mul_re]
      simp only [Complex.add_re, Complex.neg_re, Complex.re_ofNat, Complex.mul_re, Complex.I_re,
        Complex.im_ofNat, Complex.I_im, Complex.add_im, Complex.neg_im, Complex.mul_im,
        mul_zero, sub_zero, add_zero, mul_one]
      ring
    have hab := abs_lt.mp hw1_im
    linarith
  have hw1' : ‖w1'‖ = 1 := by simp [w1', norm_pow, norm_zeta34]
  have hw2' : ‖w2'‖ = 1 := by simp [w2', norm_pow, norm_zeta512]
  have hw2'_ge : -(1 : ℝ) ≤ w2'.re := by
    have h := Complex.abs_re_le_norm w2'; rw [hw2'] at h; linarith [(abs_le.mp h).1]
  have hw12'_le : (w1' * w2').re ≤ 1 := by
    have h := Complex.re_le_norm (w1' * w2'); rw [norm_mul, hw1', hw2', mul_one] at h; exact h
  have hgtR : (uOrder8D2 (2 * (k + 1)) : ℝ) < (uOrder8D2 (2 * (k + 1) + 1) : ℝ) := by
    rw [uOrder8D2_real_odd]
    have hev2 := (uOrder8D2_even_bounds (k + 1)).2
    have hpow2 : (6500 : ℝ) ^ (2 * (k + 1) + 1) = 6500 * (6500 : ℝ) ^ (2 * (k + 1)) := by
      rw [pow_succ]; ring
    have hpos2 : (1 : ℝ) ≤ (6500 : ℝ) ^ (2 * (k + 1)) := one_le_pow₀ (by norm_num)
    rw [hpow2]
    nlinarith
  exact_mod_cast hgtR

private lemma infinite_valueSetNat_uOrder8D2 : Set.Infinite (valueSetNat uOrder8D2) := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (uOrder8D2 (2 * k)).toNat) ?_ ?_
  · intro a b hab
    dsimp only at hab
    have ha : (0 : ℤ) ≤ uOrder8D2 (2 * a) := (uOrder8D2_even_pos a).le
    have hb : (0 : ℤ) ≤ uOrder8D2 (2 * b) := (uOrder8D2_even_pos b).le
    have heq : uOrder8D2 (2 * a) = uOrder8D2 (2 * b) := by
      rw [← Int.toNat_of_nonneg ha, ← Int.toNat_of_nonneg hb, hab]
    exact uOrder8D2_even_strictMono.injective heq
  · intro k
    refine ⟨2 * k, (Int.toNat_of_nonneg (uOrder8D2_even_pos k).le).symm⟩

/-- Helper: if a set `S ⊆ ℕ` is infinite and has an infinite subset `T ⊆ S` with `∀ x ∈ T, x % 4 = r`,
then `{m : ℕ | Nat.nth (· ∈ S) m % 4 = r}` is infinite. -/
private lemma infinite_nth_mod4 {S : Set ℕ} (_hS : S.Infinite) {r : ℕ}
    (hT : (S ∩ {x : ℕ | x % 4 = r}).Infinite) :
    Set.Infinite {m : ℕ | Nat.nth (· ∈ S) m % 4 = r} := by
  classical
  have hsub : S ∩ {x : ℕ | x % 4 = r} ⊆ Nat.nth (· ∈ S) '' {m : ℕ | Nat.nth (· ∈ S) m % 4 = r} := by
    intro x ⟨hxS, hxr⟩
    refine ⟨Nat.count (· ∈ S) x, ?_, Nat.nth_count hxS⟩
    simp only [Set.mem_ofPred_eq, Nat.nth_count hxS]
    exact hxr
  exact (hT.mono hsub).of_image

/-- Normalized dominant roots of `uOrder8D2`:
`1, ζ₁, conj ζ₁, ζ₂, conj ζ₂, -conj(ζ₁ ζ₂), -(ζ₁ ζ₂)`. -/
noncomputable def gammaOrder8D2 : Fin 7 → ℂ :=
  ![1, zeta34, starRingEnd ℂ zeta34, zeta512, starRingEnd ℂ zeta512,
    -(starRingEnd ℂ (zeta34 * zeta512)), -(zeta34 * zeta512)]

/-- Dominant coefficients of `uOrder8D2`: `599, 100, 100, 100, 100, 100, 100`. -/
def alphaOrder8D2 : Fin 7 → ℂ :=
  ![599, 100, 100, 100, 100, 100, 100]

private lemma conj_eq_inv_of_norm_one {w : ℂ} (hw : ‖w‖ = 1) : starRingEnd ℂ w = w⁻¹ := by
  have hmul : w * starRingEnd ℂ w = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; norm_num
  have hne : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hw; norm_num at hw
  exact mul_left_cancel₀ hne (by rw [hmul, mul_inv_cancel₀ hne])

private lemma zeta_pair_not_pm_one {a b : ℤ} (hab : a ≠ 0 ∨ b ≠ 0) {m : ℕ} (hm : 0 < m) :
    (zeta34 ^ a * zeta512 ^ b) ^ m ≠ 1 ∧ (-(zeta34 ^ a * zeta512 ^ b)) ^ m ≠ 1 := by
  have hsq : ∀ z : ℂ, (z ^ m = 1 ∨ (-z) ^ m = 1) → z ^ (2 * m) = 1 := by
    intro z hz
    rw [mul_comm, pow_mul]
    rcases hz with h | h
    · rw [h, one_pow]
    · have : (z ^ m) ^ 2 = ((-z) ^ m) ^ 2 := by
        rw [neg_pow, mul_pow, ← pow_mul (-1 : ℂ), mul_comm m 2, pow_mul, neg_one_sq, one_pow, one_mul]
      rw [this, h, one_pow]
  have hcore : (zeta34 ^ a * zeta512 ^ b) ^ (2 * m) ≠ 1 := by
    intro h
    rw [mul_pow, ← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul] at h
    have ⟨ha0, hb0⟩ := zeta34_zeta512_indep (a * ((2 * m : ℕ) : ℤ)) (b * ((2 * m : ℕ) : ℤ)) h
    have h2m : ((2 * m : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
    rcases hab with ha | hb
    · exact ha (mul_right_cancel₀ h2m (by simpa using ha0))
    · exact hb (mul_right_cancel₀ h2m (by simpa using hb0))
  exact ⟨fun h => hcore (hsq _ (Or.inl h)), fun h => hcore (hsq _ (Or.inr h))⟩

private lemma gammaOrder8D2_nondeg : NonDegenerateDom gammaOrder8D2 := by
  have hne1 : zeta34 ≠ 0 := by intro h0; have := norm_zeta34; rw [h0, norm_zero] at this; norm_num at this
  have hne2 : zeta512 ≠ 0 := by intro h0; have := norm_zeta512; rw [h0, norm_zero] at this; norm_num at this
  have hinv1 := conj_eq_inv_of_norm_one norm_zeta34
  have hinv2 := conj_eq_inv_of_norm_one norm_zeta512
  let expD2 : Fin 7 → ℤ × ℤ := ![(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (-1, -1), (1, 1)]
  have hexp_inj : ∀ i j : Fin 7, i ≠ j → expD2 i ≠ expD2 j := by decide
  have hform : ∀ j : Fin 7, ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      gammaOrder8D2 j = s * (zeta34 ^ (expD2 j).1 * zeta512 ^ (expD2 j).2) := by
    intro j; fin_cases j
    · exact ⟨1, Or.inl rfl, by simp [gammaOrder8D2, expD2]⟩
    · exact ⟨1, Or.inl rfl, by simp [gammaOrder8D2, expD2]⟩
    · exact ⟨1, Or.inl rfl, by simp [gammaOrder8D2, expD2, hinv1]⟩
    · exact ⟨1, Or.inl rfl, by simp [gammaOrder8D2, expD2]⟩
    · exact ⟨1, Or.inl rfl, by simp [gammaOrder8D2, expD2, hinv2]⟩
    · exact ⟨-1, Or.inr rfl, by simp [gammaOrder8D2, expD2, hinv1, hinv2]⟩
    · exact ⟨-1, Or.inr rfl, by simp [gammaOrder8D2, expD2]⟩
  constructor
  · intro j
    rcases hform j with ⟨s, hs, hj⟩
    rw [hj, norm_mul, norm_mul, norm_zpow, norm_zpow, norm_zeta34, norm_zeta512,
      one_zpow, one_zpow, mul_one, mul_one]
    rcases hs with rfl | rfl <;> simp
  · intro i j hij m hm
    rcases hform i with ⟨si, hsi, hi⟩
    rcases hform j with ⟨sj, hsj, hj⟩
    have hne_pair : expD2 i ≠ expD2 j := hexp_inj i j hij
    have hab : (expD2 i).1 - (expD2 j).1 ≠ 0 ∨ (expD2 i).2 - (expD2 j).2 ≠ 0 := by
      by_contra h; push Not at h
      exact hne_pair (Prod.ext (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2))
    have hdiv : gammaOrder8D2 i / gammaOrder8D2 j =
        (si / sj) * (zeta34 ^ ((expD2 i).1 - (expD2 j).1) * zeta512 ^ ((expD2 i).2 - (expD2 j).2)) := by
      rw [hi, hj, mul_div_mul_comm, mul_div_mul_comm, ← zpow_sub₀ hne1, ← zpow_sub₀ hne2]
    rw [hdiv]
    rcases hsi with rfl | rfl <;> rcases hsj with rfl | rfl
    · simpa using (zeta_pair_not_pm_one hab hm).1
    · simpa using (zeta_pair_not_pm_one hab hm).2
    · simpa using (zeta_pair_not_pm_one hab hm).2
    · simpa using (zeta_pair_not_pm_one hab hm).1

private lemma gammaOrder8D2_conj : ConjClosedDom gammaOrder8D2 alphaOrder8D2 := by
  constructor
  · intro j; fin_cases j <;> simp [alphaOrder8D2]
  · intro j; fin_cases j
    · exact ⟨0, by simp [gammaOrder8D2], by simp [alphaOrder8D2, map_ofNat]⟩
    · exact ⟨2, by simp [gammaOrder8D2], by simp [alphaOrder8D2, map_ofNat]⟩
    · exact ⟨1, by simp [gammaOrder8D2], by simp [alphaOrder8D2, map_ofNat]⟩
    · exact ⟨4, by simp [gammaOrder8D2], by simp [alphaOrder8D2, map_ofNat]⟩
    · exact ⟨3, by simp [gammaOrder8D2], by simp [alphaOrder8D2, map_ofNat]⟩
    · exact ⟨6, by simp [gammaOrder8D2], by simp [alphaOrder8D2, map_ofNat]⟩
    · exact ⟨5, by simp [gammaOrder8D2], by simp [alphaOrder8D2, map_ofNat]⟩

private lemma domEval_alphaOrder8D2 (z : Fin 7 → ℂ) :
    domEval alphaOrder8D2 z =
      599 * (z 0).re +
        100 * ((z 1).re + (z 2).re + (z 3).re + (z 4).re + (z 5).re + (z 6).re) := by
  unfold domEval
  rw [Fin.sum_univ_seven]
  simp only [alphaOrder8D2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  ring

private lemma uOrder8D2_eq_domEval (n : ℕ) :
    (uOrder8D2 n : ℝ) =
      (6500 : ℝ) ^ n * domEval alphaOrder8D2 (fun j => (gammaOrder8D2 j) ^ n) + (-1 : ℝ) ^ n := by
  have h1 : ((3900 : ℤ) : ℂ) + ((5200 : ℤ) : ℂ) * Complex.I = (6500 : ℂ) * zeta34 := by
    rw [zeta34]; push_cast; ring
  have h2 : ((2500 : ℤ) : ℂ) + ((6000 : ℤ) : ℂ) * Complex.I = (6500 : ℂ) * zeta512 := by
    rw [zeta512]; push_cast; ring
  have hR : ∀ (w : ℂ), (((6500 : ℂ) * w) ^ n).re = (6500 : ℝ) ^ n * (w ^ n).re := by
    intro w; rw [mul_pow]
    have : (6500 : ℂ) ^ n = (((6500 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.re_ofReal_mul]
  have hre1 : ((gaussPow 3900 5200 n).1 : ℝ) = (6500 : ℝ) ^ n * (zeta34 ^ n).re := by
    rw [gaussPow_re, h1, hR]
  have hre2 : ((gaussPow 2500 6000 n).1 : ℝ) = (6500 : ℝ) ^ n * (zeta512 ^ n).re := by
    rw [gaussPow_re, h2, hR]
  have hre3 : ((gaussPow 3300 5600 n).1 : ℝ) =
      (6500 : ℝ) ^ n * ((-starRingEnd ℂ (zeta34 * zeta512)) ^ n).re := by
    rw [gaussPow_re, zeta3_eq_neg_conj, hR]
  rw [domEval_alphaOrder8D2]
  simp only [uOrder8D2, gammaOrder8D2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    one_pow, Complex.one_re, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_neg,
    Int.cast_one, hre1, hre2, hre3]
  have hc1 : ((starRingEnd ℂ zeta34) ^ n).re = (zeta34 ^ n).re := by rw [← map_pow, Complex.conj_re]
  have hc2 : ((starRingEnd ℂ zeta512) ^ n).re = (zeta512 ^ n).re := by rw [← map_pow, Complex.conj_re]
  have hc3 : ((-(zeta34 * zeta512)) ^ n).re = ((-starRingEnd ℂ (zeta34 * zeta512)) ^ n).re := by
    have : -(starRingEnd ℂ (zeta34 * zeta512)) = starRingEnd ℂ (-(zeta34 * zeta512)) := by simp
    rw [this, ← map_pow, Complex.conj_re]
  rw [hc1, hc2, hc3]; ring

/-- 2D Kronecker density of `{(zeta34 ^ (2m), zeta512 ^ (2m)) : m ∈ ℕ}` in `Circle × Circle`
via `dense_nat_orbit_of_irrational` and `zeta34_zeta512_indep`. -/
private lemma dense_pairs_zeta34_zeta512 :
    Dense (Set.range fun m : ℕ =>
      ((⟨zeta34 ^ (2 * m), mem_sphere_zero_iff_norm.mpr (by simp [norm_pow, norm_zeta34])⟩ : Circle),
       (⟨zeta512 ^ (2 * m), mem_sphere_zero_iff_norm.mpr (by simp [norm_pow, norm_zeta512])⟩ : Circle))) := by
  let θ : Torus 2 :=
    ![((Complex.arg (zeta34 ^ 2) / (2 * Real.pi) : ℝ) : UnitAddCircle),
      ((Complex.arg (zeta512 ^ 2) / (2 * Real.pi) : ℝ) : UnitAddCircle)]
  have htoC : ∀ (w : ℂ), ‖w‖ = 1 →
      (AddCircle.toCircle (((Complex.arg w / (2 * Real.pi) : ℝ) : UnitAddCircle)) : ℂ) = w := by
    intro w hw
    rw [AddCircle.toCircle, Function.Periodic.lift_coe, Circle.coe_exp]
    have hmul : 2 * Real.pi / 1 * (Complex.arg w / (2 * Real.pi)) = Complex.arg w := by
      field_simp [Real.pi_ne_zero]
    rw [hmul]
    simpa [hw] using Complex.norm_mul_exp_arg_mul_I w
  have hθ0 : (AddCircle.toCircle (θ 0) : ℂ) = zeta34 ^ 2 :=
    htoC (zeta34 ^ 2) (by simp [norm_zeta34])
  have hθ1 : (AddCircle.toCircle (θ 1) : ℂ) = zeta512 ^ 2 :=
    htoC (zeta512 ^ 2) (by simp [norm_zeta512])
  have htoC_zsmul : ∀ (n : ℤ) (u : UnitAddCircle),
      (AddCircle.toCircle (n • u) : ℂ) = (AddCircle.toCircle u : ℂ) ^ n := by
    intro n u
    have h1 := AddCircle.toCircle_zsmul (T := (1 : ℝ)) u n
    simpa using congrArg Subtype.val h1
  have htoC_nsmul : ∀ (m : ℕ) (u : UnitAddCircle),
      (AddCircle.toCircle (m • u) : ℂ) = (AddCircle.toCircle u : ℂ) ^ m := by
    intro m u
    simpa [natCast_zsmul, zpow_natCast] using htoC_zsmul (m : ℤ) u
  have hirr : IsIrrationalRotation θ := by
    intro k hk hsum0
    have h1 : (AddCircle.toCircle (∑ i : Fin 2, k i • θ i) : ℂ) = 1 := by
      rw [hsum0, AddCircle.toCircle_zero]; rfl
    rw [Fin.sum_univ_two, AddCircle.toCircle_add] at h1
    change (AddCircle.toCircle (k 0 • θ 0) : ℂ) * (AddCircle.toCircle (k 1 • θ 1) : ℂ) = 1 at h1
    rw [htoC_zsmul, htoC_zsmul, hθ0, hθ1, ← zpow_natCast zeta34 2, ← zpow_mul,
      ← zpow_natCast zeta512 2, ← zpow_mul] at h1
    have ⟨h0, h1'⟩ := zeta34_zeta512_indep (2 * k 0) (2 * k 1) h1
    apply hk; funext i; fin_cases i
    · change k 0 = 0; omega
    · change k 1 = 0; omega
  have hdense_torus : Dense (Set.range fun m : ℕ => m • θ) :=
    dense_nat_orbit_of_irrational hirr
  let ψ : Torus 2 → Circle × Circle :=
    fun x => (AddCircle.toCircle (x 0), AddCircle.toCircle (x 1))
  have hψ_cont : Continuous ψ := by
    change Continuous (fun x : Torus 2 => (AddCircle.toCircle (x 0), AddCircle.toCircle (x 1)))
    exact ((AddCircle.continuous_toCircle (T := (1 : ℝ))).comp (continuous_apply 0)).prodMk
      ((AddCircle.continuous_toCircle (T := (1 : ℝ))).comp (continuous_apply 1))
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨w1, w2⟩
    refine ⟨![((Complex.arg (w1 : ℂ) / (2 * Real.pi) : ℝ) : UnitAddCircle),
              ((Complex.arg (w2 : ℂ) / (2 * Real.pi) : ℝ) : UnitAddCircle)], ?_⟩
    ext
    · exact htoC w1 (Circle.norm_coe w1)
    · exact htoC w2 (Circle.norm_coe w2)
  have hdense_im : Dense (ψ '' Set.range (fun m : ℕ => m • θ)) :=
    hψ_surj.denseRange.dense_image hψ_cont hdense_torus
  have him_eq : ψ '' Set.range (fun m : ℕ => m • θ) =
      Set.range fun m : ℕ =>
        ((⟨zeta34 ^ (2 * m), mem_sphere_zero_iff_norm.mpr (by simp [norm_pow, norm_zeta34])⟩ : Circle),
         (⟨zeta512 ^ (2 * m), mem_sphere_zero_iff_norm.mpr (by simp [norm_pow, norm_zeta512])⟩ : Circle)) := by
    ext p
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    refine exists_congr fun m => ?_
    have heq_m : ψ (m • θ) =
        ((⟨zeta34 ^ (2 * m), mem_sphere_zero_iff_norm.mpr (by simp [norm_pow, norm_zeta34])⟩ : Circle),
         (⟨zeta512 ^ (2 * m), mem_sphere_zero_iff_norm.mpr (by simp [norm_pow, norm_zeta512])⟩ : Circle)) := by
      ext
      · change (AddCircle.toCircle (m • θ 0) : ℂ) = zeta34 ^ (2 * m)
        rw [htoC_nsmul, hθ0, ← pow_mul]
      · change (AddCircle.toCircle (m • θ 1) : ℂ) = zeta512 ^ (2 * m)
        rw [htoC_nsmul, hθ1, ← pow_mul]
    rw [heq_m]; rfl
  rwa [← him_eq]

private lemma order8D2_coset_props :
    IsConnected (domOrbitCoset gammaOrder8D2 2 0) ∧
    (∀ w1 w2 : ℂ, ‖w1‖ = 1 → ‖w2‖ = 1 →
      ∃ z ∈ domOrbitCoset gammaOrder8D2 2 0, z 1 = w1 ∧ z 3 = w2) ∧
    IsPosComponent alphaOrder8D2 (domOrbitCoset gammaOrder8D2 2 0) ∧
    IsZeroReachingComponent alphaOrder8D2 (domOrbitCoset gammaOrder8D2 2 1) := by
  let φ0 : Circle × Circle → (Fin 7 → ℂ) := fun p =>
    ![1, (p.1 : ℂ), starRingEnd ℂ (p.1 : ℂ), (p.2 : ℂ), starRingEnd ℂ (p.2 : ℂ),
      starRingEnd ℂ ((p.1 : ℂ) * (p.2 : ℂ)), (p.1 : ℂ) * (p.2 : ℂ)]
  have hφ0_cont : Continuous φ0 := by
    refine continuous_pi fun j => ?_
    fin_cases j
    · exact continuous_const
    · exact continuous_subtype_val.comp continuous_fst
    · exact Complex.continuous_conj.comp (continuous_subtype_val.comp continuous_fst)
    · exact continuous_subtype_val.comp continuous_snd
    · exact Complex.continuous_conj.comp (continuous_subtype_val.comp continuous_snd)
    · exact Complex.continuous_conj.comp ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd))
    · exact (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  have hrange0 : domOrbitCoset gammaOrder8D2 2 0 = Set.range φ0 := by
    have hpts : ∀ m : ℕ, (fun j : Fin 7 => (gammaOrder8D2 j) ^ (2 * m + 0)) =
        φ0 (⟨zeta34 ^ (2 * m), mem_sphere_zero_iff_norm.mpr (by simp [norm_pow, norm_zeta34])⟩,
            ⟨zeta512 ^ (2 * m), mem_sphere_zero_iff_norm.mpr (by simp [norm_pow, norm_zeta512])⟩) := by
      intro m; funext j; fin_cases j
      · simp [φ0, gammaOrder8D2]
      · simp [φ0, gammaOrder8D2]
      · simp [φ0, gammaOrder8D2, map_pow]
      · simp [φ0, gammaOrder8D2]
      · simp [φ0, gammaOrder8D2, map_pow]
      · change (-(starRingEnd ℂ (zeta34 * zeta512))) ^ (2 * m + 0) =
          starRingEnd ℂ (zeta34 ^ (2 * m) * zeta512 ^ (2 * m))
        rw [add_zero, neg_pow, pow_mul (-1 : ℂ), neg_one_sq, one_pow, one_mul, ← map_pow, mul_pow]
      · change (-(zeta34 * zeta512)) ^ (2 * m + 0) = zeta34 ^ (2 * m) * zeta512 ^ (2 * m)
        rw [add_zero, neg_pow, pow_mul (-1 : ℂ), neg_one_sq, one_pow, one_mul, mul_pow]
    apply Set.Subset.antisymm
    · have hclosed : IsClosed (Set.range φ0) := (isCompact_range hφ0_cont).isClosed
      refine closure_minimal ?_ hclosed
      rintro _ ⟨m, rfl⟩
      exact ⟨_, (hpts m).symm⟩
    · rintro _ ⟨p, rfl⟩
      rw [domOrbitCoset, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hφ0_cont.continuousAt ε hε
      obtain ⟨q, hq_ball, ⟨m, rfl⟩⟩ := Metric.dense_iff.mp dense_pairs_zeta34_zeta512 p δ hδ_pos
      have hdist_φ : dist (φ0 _) (φ0 p) < ε := hδ (Metric.mem_ball.mp hq_ball)
      rw [← hpts m, dist_comm] at hdist_φ
      exact ⟨fun j => (gammaOrder8D2 j) ^ (2 * m + 0), ⟨m, rfl⟩, hdist_φ⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `IsConnected`
    rw [hrange0]
    have hreal_eq : Set.range φ0 = Set.range (fun t : ℝ × ℝ => φ0 (Circle.exp t.1, Circle.exp t.2)) := by
      apply Set.Subset.antisymm
      · rintro _ ⟨⟨w1, w2⟩, rfl⟩
        refine ⟨(Complex.arg (w1 : ℂ), Complex.arg (w2 : ℂ)), ?_⟩
        dsimp only; congr 1
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · rw [Circle.coe_exp]; simpa [Circle.norm_coe] using Complex.norm_mul_exp_arg_mul_I (w1 : ℂ)
        · rw [Circle.coe_exp]; simpa [Circle.norm_coe] using Complex.norm_mul_exp_arg_mul_I (w2 : ℂ)
      · rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩
    rw [hreal_eq]
    exact isConnected_range (hφ0_cont.comp ((Circle.exp.continuous.comp continuous_fst).prodMk (Circle.exp.continuous.comp continuous_snd)))
  · -- Explicit `D = 2` surjectivity onto `(z 1, z 3)`
    intro w1 w2 hw1 hw2
    refine ⟨φ0 (⟨w1, mem_sphere_zero_iff_norm.mpr hw1⟩, ⟨w2, mem_sphere_zero_iff_norm.mpr hw2⟩),
      by rw [hrange0]; exact ⟨_, rfl⟩, rfl, rfl⟩
  · -- `IsPosComponent`
    intro z hz
    rw [hrange0] at hz
    rcases hz with ⟨⟨w1, w2⟩, rfl⟩
    have hlb := unit_sum_ge (Circle.norm_coe w1) (Circle.norm_coe w2)
    rw [domEval_alphaOrder8D2]
    simp only [φ0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Complex.one_re, Complex.conj_re]
    linarith
  · -- `IsZeroReachingComponent` on coset `1`
    let φ1 : Circle × Circle → (Fin 7 → ℂ) := fun p =>
      ![1, (p.1 : ℂ) * zeta34, starRingEnd ℂ ((p.1 : ℂ) * zeta34),
        (p.2 : ℂ) * zeta512, starRingEnd ℂ ((p.2 : ℂ) * zeta512),
        -(starRingEnd ℂ (((p.1 : ℂ) * zeta34) * ((p.2 : ℂ) * zeta512))),
        -(((p.1 : ℂ) * zeta34) * ((p.2 : ℂ) * zeta512))]
    have hφ1_cont : Continuous φ1 := by
      refine continuous_pi fun j => ?_
      fin_cases j
      · exact continuous_const
      · exact (continuous_subtype_val.comp continuous_fst).mul continuous_const
      · exact Complex.continuous_conj.comp ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
      · exact (continuous_subtype_val.comp continuous_snd).mul continuous_const
      · exact Complex.continuous_conj.comp ((continuous_subtype_val.comp continuous_snd).mul continuous_const)
      · exact (Complex.continuous_conj.comp (((continuous_subtype_val.comp continuous_fst).mul continuous_const).mul ((continuous_subtype_val.comp continuous_snd).mul continuous_const))).neg
      · exact (((continuous_subtype_val.comp continuous_fst).mul continuous_const).mul ((continuous_subtype_val.comp continuous_snd).mul continuous_const)).neg
    have hmem1 : ∀ p : Circle × Circle, φ1 p ∈ domOrbitCoset gammaOrder8D2 2 1 := by
      intro p
      have hpts1 : ∀ m : ℕ, (fun j : Fin 7 => (gammaOrder8D2 j) ^ (2 * m + 1)) =
          φ1 (⟨zeta34 ^ (2 * m), mem_sphere_zero_iff_norm.mpr (by simp [norm_pow, norm_zeta34])⟩,
              ⟨zeta512 ^ (2 * m), mem_sphere_zero_iff_norm.mpr (by simp [norm_pow, norm_zeta512])⟩) := by
        intro m; funext j; fin_cases j
        · simp [φ1, gammaOrder8D2]
        · simp [φ1, gammaOrder8D2, pow_succ]
        · simp [φ1, gammaOrder8D2, map_pow, pow_succ, map_mul]
        · simp [φ1, gammaOrder8D2, pow_succ]
        · simp [φ1, gammaOrder8D2, map_pow, pow_succ, map_mul]
        · change (-(starRingEnd ℂ (zeta34 * zeta512))) ^ (2 * m + 1) =
            -(starRingEnd ℂ ((zeta34 ^ (2 * m) * zeta34) * (zeta512 ^ (2 * m) * zeta512)))
          rw [neg_pow, pow_succ (-1 : ℂ), pow_mul (-1 : ℂ), neg_one_sq, one_pow, one_mul,
            neg_one_mul, ← map_pow, mul_pow, pow_succ, pow_succ]
        · change (-(zeta34 * zeta512)) ^ (2 * m + 1) =
            -((zeta34 ^ (2 * m) * zeta34) * (zeta512 ^ (2 * m) * zeta512))
          rw [neg_pow, pow_succ (-1 : ℂ), pow_mul (-1 : ℂ), neg_one_sq, one_pow, one_mul,
            neg_one_mul, mul_pow, pow_succ, pow_succ]
      rw [domOrbitCoset, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hφ1_cont.continuousAt ε hε
      obtain ⟨q, hq_ball, ⟨m, rfl⟩⟩ := Metric.dense_iff.mp dense_pairs_zeta34_zeta512 p δ hδ_pos
      have hdist_φ : dist (φ1 _) (φ1 p) < ε := hδ (Metric.mem_ball.mp hq_ball)
      rw [← hpts1 m, dist_comm] at hdist_φ
      exact ⟨fun j => (gammaOrder8D2 j) ^ (2 * m + 1), ⟨m, rfl⟩, hdist_φ⟩
    have hne1 : zeta34 ≠ 0 := by intro h0; have := norm_zeta34; rw [h0, norm_zero] at this; norm_num at this
    have hne2 : zeta512 ≠ 0 := by intro h0; have := norm_zeta512; rw [h0, norm_zero] at this; norm_num at this
    constructor
    · -- Witness `≤ 0` at `p = (-zeta34⁻¹, -zeta512⁻¹)` -> `(w1, w2) = (-1, -1)` -> `domEval = -1 ≤ 0`
      let pneg : Circle × Circle :=
        (⟨-zeta34⁻¹, mem_sphere_zero_iff_norm.mpr (by simp [norm_zeta34])⟩,
         ⟨-zeta512⁻¹, mem_sphere_zero_iff_norm.mpr (by simp [norm_zeta512])⟩)
      refine ⟨φ1 pneg, hmem1 pneg, ?_⟩
      have h1 : (-zeta34⁻¹ : ℂ) * zeta34 = -1 := by rw [neg_mul, inv_mul_cancel₀ hne1]
      have h2 : (-zeta512⁻¹ : ℂ) * zeta512 = -1 := by rw [neg_mul, inv_mul_cancel₀ hne2]
      rw [domEval_alphaOrder8D2]
      simp only [φ1, pneg, h1, h2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Complex.one_re, Complex.neg_re, Complex.conj_re]
      norm_num
    · -- Witness `> 0` at `p = (zeta34⁻¹, zeta512⁻¹)` -> `(w1, w2) = (1, 1)` -> `domEval = 799 > 0`
      let ppos : Circle × Circle :=
        (⟨zeta34⁻¹, mem_sphere_zero_iff_norm.mpr (by simp [norm_zeta34])⟩,
         ⟨zeta512⁻¹, mem_sphere_zero_iff_norm.mpr (by simp [norm_zeta512])⟩)
      refine ⟨φ1 ppos, hmem1 ppos, ?_⟩
      have h1 : (zeta34⁻¹ : ℂ) * zeta34 = 1 := inv_mul_cancel₀ hne1
      have h2 : (zeta512⁻¹ : ℂ) * zeta512 = 1 := inv_mul_cancel₀ hne2
      rw [domEval_alphaOrder8D2]
      simp only [φ1, ppos, h1, h2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Complex.one_re, Complex.neg_re, Complex.conj_re]
      norm_num

/-- **Example 8.3 (Proposition 1.4(2), `D = 2`).** -/
theorem example_8_3_order8_D2 :
    (∃ (γ α : Fin 7 → ℂ),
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
    ¬ HasBlock111Mod4 uOrder8D2 := by
  have hdom : ∃ (γ α : Fin 7 → ℂ),
      NonDegenerateDom γ ∧ ConjClosedDom γ α ∧
      (∀ n : ℕ, (uOrder8D2 n : ℝ) =
        (6500 : ℝ) ^ n * domEval α (fun j => (γ j) ^ n) + (-1 : ℝ) ^ n) ∧
      IsConnected (domOrbitCoset γ 2 0) ∧
      (∀ w1 w2 : ℂ, ‖w1‖ = 1 → ‖w2‖ = 1 →
        ∃ z ∈ domOrbitCoset γ 2 0, z 1 = w1 ∧ z 3 = w2) ∧
      IsPosComponent α (domOrbitCoset γ 2 0) ∧
      IsZeroReachingComponent α (domOrbitCoset γ 2 1) :=
    ⟨gammaOrder8D2, alphaOrder8D2, gammaOrder8D2_nondeg, gammaOrder8D2_conj,
      uOrder8D2_eq_domEval, order8D2_coset_props.1, order8D2_coset_props.2.1,
      order8D2_coset_props.2.2.1, order8D2_coset_props.2.2.2⟩
  have hInf := infinite_valueSetNat_uOrder8D2
  refine ⟨hdom, hInf, ?_, ?_, ?_⟩
  · -- Infinitely many `1 mod 4`
    apply infinite_nth_mod4 hInf
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (uOrder8D2 (2 * (k + 1))).toNat) ?_ ?_
    · intro a b hab
      dsimp only at hab
      have ha := (uOrder8D2_even_pos (a + 1)).le
      have hb := (uOrder8D2_even_pos (b + 1)).le
      have heq : uOrder8D2 (2 * (a + 1)) = uOrder8D2 (2 * (b + 1)) := by
        rw [← Int.toNat_of_nonneg ha, ← Int.toNat_of_nonneg hb, hab]
      have := uOrder8D2_even_strictMono.injective heq; omega
    · intro k
      have hpos := uOrder8D2_even_pos (k + 1)
      have hmod := uOrder8D2_mod4_even (k := k + 1) (by omega)
      refine ⟨⟨2 * (k + 1), (Int.toNat_of_nonneg hpos.le).symm⟩, ?_⟩
      change (uOrder8D2 (2 * (k + 1))).toNat % 4 = 1
      omega
  · -- Infinitely many `3 mod 4` (for every `B`, pick `k ≥ 1` with `u_{2k} > B`; by `step2_gt`,
    -- either `u_{2k+1} > u_{2k} > B` or `u_{2k+3} > u_{2k+2} > B`!)
    apply infinite_nth_mod4 hInf
    rw [Set.infinite_iff_exists_gt]
    intro B
    -- Pick `k = B + 1 ≥ 1`; since `u_{2k} ≥ 299 * 6500^(2k) > k > B`
    have hbig : ∀ t : ℕ, 1 ≤ t → (B : ℤ) < uOrder8D2 (2 * t) →
        ∃ x ∈ valueSetNat uOrder8D2 ∩ {x : ℕ | x % 4 = 3}, B < x := by
      intro t ht hBt
      by_cases hle : uOrder8D2 (2 * t + 1) ≤ uOrder8D2 (2 * t)
      · have hgt := uOrder8D2_step2_gt ht hle
        have hlt := uOrder8D2_even_lt_succ t
        have hpos : (0 : ℤ) < uOrder8D2 (2 * (t + 1) + 1) := by linarith [uOrder8D2_even_pos (t + 1)]
        have hmod := uOrder8D2_mod4_odd (t + 1)
        refine ⟨(uOrder8D2 (2 * (t + 1) + 1)).toNat,
          ⟨⟨2 * (t + 1) + 1, (Int.toNat_of_nonneg hpos.le).symm⟩, ?_⟩, ?_⟩
        · change (uOrder8D2 (2 * (t + 1) + 1)).toNat % 4 = 3; omega
        · omega
      · push Not at hle
        have hpos : (0 : ℤ) < uOrder8D2 (2 * t + 1) := by linarith [uOrder8D2_even_pos t]
        have hmod := uOrder8D2_mod4_odd t
        refine ⟨(uOrder8D2 (2 * t + 1)).toNat,
          ⟨⟨2 * t + 1, (Int.toNat_of_nonneg hpos.le).symm⟩, ?_⟩, ?_⟩
        · change (uOrder8D2 (2 * t + 1)).toNat % 4 = 3; omega
        · omega
    have hgtB : (B : ℤ) < uOrder8D2 (2 * (B + 1)) := by
      have h1 := (uOrder8D2_even_bounds (B + 1)).1
      have h2 : (B + 1 : ℝ) ≤ (6500 : ℝ) ^ (2 * (B + 1)) := by
        have hpow : (B + 1 : ℝ) ≤ (2 : ℝ) ^ (B + 1) := by
          exact_mod_cast (Nat.lt_two_pow_self (n := B + 1)).le
        have hpow2 : (2 : ℝ) ^ (B + 1) ≤ (6500 : ℝ) ^ (2 * (B + 1)) := by
          calc (2 : ℝ) ^ (B + 1) ≤ (6500 : ℝ) ^ (B + 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
            _ ≤ (6500 : ℝ) ^ (2 * (B + 1)) := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      have hR : (B : ℝ) < (uOrder8D2 (2 * (B + 1)) : ℝ) := by linarith
      exact_mod_cast hR
    exact hbig (B + 1) (by omega) hgtB
  · -- `¬ HasBlock111Mod4 uOrder8D2`
    rintro ⟨m, hm0, hm1, hm2⟩
    set p := Nat.nth (· ∈ valueSetNat uOrder8D2)
    have hp_mem : ∀ i : ℕ, p i ∈ valueSetNat uOrder8D2 := fun i => Nat.nth_mem_of_infinite hInf i
    have hp_strict : StrictMono p := Nat.nth_strictMono hInf
    -- Helper: any element `x ∈ valueSetNat uOrder8D2` with `x % 4 = 1` equals `uOrder8D2 (2 * k)` for some `k ≥ 1`
    have heven_of_mod1 : ∀ x ∈ valueSetNat uOrder8D2, x % 4 = 1 →
        ∃ k : ℕ, 1 ≤ k ∧ uOrder8D2 (2 * k) = (x : ℤ) := by
      rintro x ⟨n, hn⟩ hx1
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have h2k : k + k = 2 * k := by omega
        rw [h2k] at hn
        by_cases hk : k = 0
        · rw [hk, mul_zero, uOrder8D2_zero] at hn; omega
        · exact ⟨k, by omega, hn⟩
      · have hodd := uOrder8D2_mod4_odd k; omega
    obtain ⟨k0, hk0, hpm0⟩ := heven_of_mod1 (p m) (hp_mem m) hm0
    obtain ⟨k1, hk1, hpm1⟩ := heven_of_mod1 (p (m + 1)) (hp_mem (m + 1)) hm1
    obtain ⟨k2, hk2, hpm2⟩ := heven_of_mod1 (p (m + 2)) (hp_mem (m + 2)) hm2
    -- Since `p m < p (m+1) < p (m+2)` are consecutive in `valueSetNat uOrder8D2`, we get `k1 = k0 + 1` and `k2 = k0 + 2`!
    have hconsec : ∀ (i : ℕ) (x : ℕ), x ∈ valueSetNat uOrder8D2 → p i < x → p (i + 1) ≤ x := by
      classical
      intro i x hx hlt
      have hidx : x = p (Nat.count (· ∈ valueSetNat uOrder8D2) x) := (Nat.nth_count hx).symm
      rw [hidx] at hlt ⊢
      have hlt_idx : i < Nat.count (· ∈ valueSetNat uOrder8D2) x := hp_strict.lt_iff_lt.mp hlt
      exact hp_strict.monotone hlt_idx
    have hk01 : k0 < k1 := by
      have : uOrder8D2 (2 * k0) < uOrder8D2 (2 * k1) := by
        rw [hpm0, hpm1]; exact_mod_cast hp_strict (Nat.lt_succ_self m)
      exact uOrder8D2_even_strictMono.lt_iff_lt.mp this
    have hk12 : k1 < k2 := by
      have : uOrder8D2 (2 * k1) < uOrder8D2 (2 * k2) := by
        rw [hpm1, hpm2]; exact_mod_cast hp_strict (Nat.lt_succ_self (m + 1))
      exact uOrder8D2_even_strictMono.lt_iff_lt.mp this
    have hk1_eq : k1 = k0 + 1 := by
      have hmem_next : (uOrder8D2 (2 * (k0 + 1))).toNat ∈ valueSetNat uOrder8D2 :=
        ⟨2 * (k0 + 1), (Int.toNat_of_nonneg (uOrder8D2_even_pos (k0 + 1)).le).symm⟩
      have hlt_next : p m < (uOrder8D2 (2 * (k0 + 1))).toNat := by
        have := uOrder8D2_even_lt_succ k0; omega
      have hle_next := hconsec m _ hmem_next hlt_next
      have hleZ : uOrder8D2 (2 * k1) ≤ uOrder8D2 (2 * (k0 + 1)) := by
        have := uOrder8D2_even_pos (k0 + 1); omega
      have : k1 ≤ k0 + 1 := uOrder8D2_even_strictMono.le_iff_le.mp hleZ
      omega
    have hk2_eq : k2 = k0 + 2 := by
      have hmem_next : (uOrder8D2 (2 * (k1 + 1))).toNat ∈ valueSetNat uOrder8D2 :=
        ⟨2 * (k1 + 1), (Int.toNat_of_nonneg (uOrder8D2_even_pos (k1 + 1)).le).symm⟩
      have hlt_next : p (m + 1) < (uOrder8D2 (2 * (k1 + 1))).toNat := by
        have := uOrder8D2_even_lt_succ k1; omega
      have hle_next := hconsec (m + 1) _ hmem_next hlt_next
      have hm2' : p (m + 1 + 1) = p (m + 2) := rfl
      have hleZ : uOrder8D2 (2 * k2) ≤ uOrder8D2 (2 * (k1 + 1)) := by
        have := uOrder8D2_even_pos (k1 + 1); omega
      have : k2 ≤ k1 + 1 := uOrder8D2_even_strictMono.le_iff_le.mp hleZ
      omega
    -- Therefore `uOrder8D2 (2 * k0 + 1) ≤ uOrder8D2 (2 * k0)` (cannot lie in `(p m, p (m+1))`),
    -- and `uOrder8D2 (2 * (k0 + 1) + 1) ≤ uOrder8D2 (2 * (k0 + 1))`, contradicting `uOrder8D2_step2_gt`!
    have hle1 : uOrder8D2 (2 * k0 + 1) ≤ uOrder8D2 (2 * k0) := by
      by_contra hgt; push Not at hgt
      have hpos : (0 : ℤ) < uOrder8D2 (2 * k0 + 1) := by linarith [uOrder8D2_even_pos k0]
      have hmem : (uOrder8D2 (2 * k0 + 1)).toNat ∈ valueSetNat uOrder8D2 :=
        ⟨2 * k0 + 1, (Int.toNat_of_nonneg hpos.le).symm⟩
      have hlt : p m < (uOrder8D2 (2 * k0 + 1)).toNat := by omega
      have hge := hconsec m _ hmem hlt
      have hlt_ev := uOrder8D2_odd_lt_next_even k0
      rw [hk1_eq] at hpm1
      omega
    have hgt2 := uOrder8D2_step2_gt hk0 hle1
    have hpos2 : (0 : ℤ) < uOrder8D2 (2 * (k0 + 1) + 1) := by
      linarith [uOrder8D2_even_pos (k0 + 1)]
    have hmem2 : (uOrder8D2 (2 * (k0 + 1) + 1)).toNat ∈ valueSetNat uOrder8D2 :=
      ⟨2 * (k0 + 1) + 1, (Int.toNat_of_nonneg hpos2.le).symm⟩
    have hlt2 : p (m + 1) < (uOrder8D2 (2 * (k0 + 1) + 1)).toNat := by
      rw [hk1_eq] at hpm1; omega
    have hge2 := hconsec (m + 1) _ hmem2 hlt2
    have hm2' : p (m + 1 + 1) = p (m + 2) := rfl
    have hlt_ev2 := uOrder8D2_odd_lt_next_even (k0 + 1)
    rw [hk2_eq] at hpm2
    have h2eq : 2 * (k0 + 1 + 1) = 2 * (k0 + 2) := by omega
    rw [h2eq] at hlt_ev2
    omega

end RecurrenceMSO
