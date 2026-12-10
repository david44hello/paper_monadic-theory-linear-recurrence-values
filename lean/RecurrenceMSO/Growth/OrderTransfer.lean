/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Corollary 3.4, Lemma 3.5, and Section 4 Step 1: Sign Agreement, Order Transfer & Sorting Window

Formalizes the unconditional transfer arguments from Section 3 (`cor:sign`, `lem:order` non-computable
existence parts) and Section 4 Step 1 (bounded sorting window `W` when no component reaches zero):
given dominant/remainder decomposition `u n = v n + r n` with `|r n| ≤ C_r R_1^n` (`1 ≤ R_1 < R`)
and growth/separation bounds `|v n| ≥ R^{(1-ε₀) n}` and `|v n₁ - v n₂| ≥ R^{(1-ε₀) max n₁ n₂}`:

1. **Corollary 3.4 (`cor_3_4_sign_agreement`):** `0 < u n * v n` and
   `0 < (u n₁ - u n₂) * (v n₁ - v n₂)` for all sufficiently large `n, n₁ ≠ n₂`.
2. **Lemma 3.5(1)–(2) (`lem_3_5_order_transfer`, `lem_3_5_sparsity`):** strict order agreement
   `u n₁ < u n₂ ↔ v n₁ < v n₂`, injectivity on `[N_ord, ∞)`, and arbitrary-gap sparsity
   `|u n₁ - u n₂| > G` for distinct `n₁, n₂ ≥ N'(G)`.
3. **Section 4 Step 1 (`sec_4_sorting_window`):** whenever `0 < m_+ ≤ F_a ≤ M_+` on positive
   components, there is an explicit window `W` such that `n₂ ≥ n₁ + W` forces `u n₁ < u n₂`.
-/

@[expose] public section

namespace RecurrenceMSO

/-- Helper: if `1 ≤ R₁ < R` and `R₁ < R ^ (1 - ε₀)` and `C > 0`, then `C * R₁ ^ n < R ^ ((1 - ε₀) * n)`
for all sufficiently large `n`. -/
lemma eventually_mul_pow_lt_rpow {R R₁ ε₀ C : ℝ}
    (hR : 1 < R) (hR₁ : 1 ≤ R₁) (_hC : 0 ≤ C) (hlt : R₁ < R ^ (1 - ε₀)) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C * R₁ ^ n < R ^ ((1 - ε₀) * (n : ℝ)) := by
  have hq_pos : 0 < R ^ (1 - ε₀) := Real.rpow_pos_of_pos (by linarith) _
  have hratio_lt : R₁ / R ^ (1 - ε₀) < 1 := (div_lt_one hq_pos).mpr hlt
  have hratio_nn : 0 ≤ R₁ / R ^ (1 - ε₀) := div_nonneg (by linarith) hq_pos.le
  have htend : Filter.Tendsto (fun n : ℕ => (R₁ / R ^ (1 - ε₀)) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt
  have htendC : Filter.Tendsto (fun n : ℕ => C * (R₁ / R ^ (1 - ε₀)) ^ n) Filter.atTop (nhds 0) := by
    simpa [mul_zero] using htend.const_mul C
  have hN := htendC.eventually (gt_mem_nhds (one_pos : (0 : ℝ) < 1))
  rw [Filter.eventually_atTop] at hN
  rcases hN with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have h1 : C * (R₁ / R ^ (1 - ε₀)) ^ n < 1 := hN n hn
  have hpow : (R ^ (1 - ε₀)) ^ n = R ^ ((1 - ε₀) * (n : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  have hposn : 0 < (R ^ (1 - ε₀)) ^ n := pow_pos hq_pos n
  rw [div_pow] at h1
  have h2 : C * R₁ ^ n / (R ^ (1 - ε₀)) ^ n < 1 := by
    rwa [← mul_div_assoc] at h1
  rw [div_lt_one hposn] at h2
  rwa [← hpow]

/-- **Corollary 3.4 (Sign agreement, `cor:sign`, `body_B.tex:266–276`).** -/
theorem cor_3_4_sign_agreement {u v : ℕ → ℝ} {R R₁ C_r ε₀ : ℝ} {N_gr N_sep : ℕ}
    (hR : 1 < R) (hR₁ : 1 ≤ R₁) (hC : 0 ≤ C_r) (hlt : R₁ < R ^ (1 - ε₀))
    (hrem : ∀ n : ℕ, |u n - v n| ≤ C_r * R₁ ^ n)
    (hgr : ∀ n : ℕ, N_gr ≤ n → R ^ ((1 - ε₀) * (n : ℝ)) ≤ |v n|)
    (hsep : ∀ n₁ n₂ : ℕ, N_sep ≤ n₁ → n₂ < n₁ → R ^ ((1 - ε₀) * (n₁ : ℝ)) ≤ |v n₁ - v n₂|) :
    ∃ N₁ : ℕ,
      (∀ n : ℕ, N₁ ≤ n → 0 < u n * v n) ∧
      (∀ n₁ n₂ : ℕ, N₁ ≤ n₂ → n₂ < n₁ → 0 < (u n₁ - u n₂) * (v n₁ - v n₂)) := by
  obtain ⟨N_dom, hN_dom⟩ := eventually_mul_pow_lt_rpow hR hR₁ (show 0 ≤ 2 * C_r by linarith) hlt
  refine ⟨max (max N_gr N_sep) N_dom, fun n hn => ?_, fun n₁ n₂ hn₂ hlt12 => ?_⟩
  · have hn_gr : N_gr ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn_dom : N_dom ≤ n := le_trans (le_max_right _ _) hn
    have hr1 : |u n - v n| < |v n| := by
      have h1 := hrem n
      have h2 := hN_dom n hn_dom
      have h3 := hgr n hn_gr
      have hpow_nn : 0 ≤ R₁ ^ n := pow_nonneg (by linarith) n
      nlinarith
    have hsq : (u n - v n) ^ 2 < v n ^ 2 := by
      have h := sq_lt_sq.mpr hr1; exact h
    -- `u * v = v^2 + (u - v) * v > v^2 - |u - v| * |v| > 0`
    have hmul : |u n - v n| * |v n| < |v n| * |v n| := by
      have hv_pos : 0 < |v n| := lt_of_le_of_lt (abs_nonneg _) hr1
      exact mul_lt_mul_of_pos_right hr1 hv_pos
    have hab : |(u n - v n) * v n| ≤ |u n - v n| * |v n| := by rw [abs_mul]
    have hlo := (abs_le.mp hab).1
    have hvsq : |v n| * |v n| = v n * v n := by rw [← sq, sq_abs, sq]
    nlinarith
  · have hn₁_sep : N_sep ≤ n₁ := by omega
    have hn₁_dom : N_dom ≤ n₁ := by omega
    have hpow_mono : R₁ ^ n₂ ≤ R₁ ^ n₁ := pow_le_pow_right₀ hR₁ hlt12.le
    have hdiff_rem : |(u n₁ - u n₂) - (v n₁ - v n₂)| < |v n₁ - v n₂| := by
      have htri : |(u n₁ - u n₂) - (v n₁ - v n₂)| ≤ |u n₁ - v n₁| + |u n₂ - v n₂| := by
        have : (u n₁ - u n₂) - (v n₁ - v n₂) = (u n₁ - v n₁) - (u n₂ - v n₂) := by ring
        rw [this]; exact abs_sub _ _
      have h1 := hrem n₁
      have h2 := hrem n₂
      have h3 := hN_dom n₁ hn₁_dom
      have h4 := hsep n₁ n₂ hn₁_sep hlt12
      nlinarith
    set A := u n₁ - u n₂
    set B := v n₁ - v n₂
    have hB_pos : 0 < |B| := lt_of_le_of_lt (abs_nonneg _) hdiff_rem
    have hmul : |A - B| * |B| < |B| * |B| := mul_lt_mul_of_pos_right hdiff_rem hB_pos
    have hlo := (abs_le.mp (show |(A - B) * B| ≤ |A - B| * |B| by rw [abs_mul])).1
    have hBsq : |B| * |B| = B * B := by rw [← sq, sq_abs, sq]
    nlinarith

/-- **Lemma 3.5(1) (Order transfer & injectivity, `lem:order`, `body_B.tex:278–289`).** -/
theorem lem_3_5_order_transfer {u v : ℕ → ℝ} {N₁ : ℕ}
    (hsign : ∀ n₁ n₂ : ℕ, N₁ ≤ n₂ → n₂ < n₁ → 0 < (u n₁ - u n₂) * (v n₁ - v n₂)) :
    (∀ n₁ n₂ : ℕ, N₁ ≤ n₁ → N₁ ≤ n₂ → (u n₁ < u n₂ ↔ v n₁ < v n₂)) ∧
    (∀ n₁ n₂ : ℕ, N₁ ≤ n₁ → N₁ ≤ n₂ → n₁ ≠ n₂ → u n₁ ≠ u n₂ ∧ v n₁ ≠ v n₂) := by
  have hne : ∀ n₁ n₂ : ℕ, N₁ ≤ n₁ → N₁ ≤ n₂ → n₁ ≠ n₂ →
      0 < (u n₁ - u n₂) * (v n₁ - v n₂) := by
    intro n₁ n₂ h1 h2 hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := hsign n₂ n₁ h1 hlt
      have : (u n₁ - u n₂) * (v n₁ - v n₂) = (u n₂ - u n₁) * (v n₂ - v n₁) := by ring
      linarith
    · exact hsign n₁ n₂ h2 hgt
  constructor
  · intro n₁ n₂ h1 h2
    by_cases heq : n₁ = n₂
    · subst heq; simp
    · have hp := hne n₁ n₂ h1 h2 heq
      constructor <;> intro h <;> nlinarith
  · intro n₁ n₂ h1 h2 hne12
    have hp := hne n₁ n₂ h1 h2 hne12
    constructor <;> intro h <;> simp [h] at hp

/-- **Lemma 3.5(2) (Sparsity gap bound, `lem:order`, `body_B.tex:282, 294`).** -/
theorem lem_3_5_sparsity {u : ℕ → ℝ} {R : ℝ} {N_sep : ℕ} (hR : 1 < R)
    (hsep : ∀ n₁ n₂ : ℕ, N_sep ≤ max n₁ n₂ → n₁ ≠ n₂ →
      R ^ ((2 : ℝ) / 3 * (max n₁ n₂ : ℝ)) ≤ |u n₁ - u n₂|) :
    ∀ G : ℝ, ∃ N' : ℕ, ∀ n₁ n₂ : ℕ, N' ≤ max n₁ n₂ → n₁ ≠ n₂ → G < |u n₁ - u n₂| := by
  intro G
  have hbase : 1 < R ^ ((2 : ℝ) / 3) := Real.one_lt_rpow hR (by norm_num)
  have htend : Filter.Tendsto (fun n : ℕ => (R ^ ((2 : ℝ) / 3)) ^ n) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hbase
  rw [Filter.tendsto_atTop_atTop] at htend
  obtain ⟨N0, hN0⟩ := htend (G + 1)
  refine ⟨max N_sep N0, fun n₁ n₂ hmax hne => ?_⟩
  have h1 := hsep n₁ n₂ (le_trans (le_max_left _ _) hmax) hne
  have h2 := hN0 (max n₁ n₂) (le_trans (le_max_right _ _) hmax)
  have hpow : (R ^ ((2 : ℝ) / 3)) ^ (max n₁ n₂) = R ^ ((2 : ℝ) / 3 * (max n₁ n₂ : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), Nat.cast_max]
  rw [hpow] at h2
  linarith

/-- **Section 4 Step 1 (Bounded sorting window `W`, `body_B.tex:378–381`).**
When positive-component values satisfy `m_+ R^n / 2 < u n < 2 M_+ R^n` for `n ≥ N₂`, any two
positive-component indices separated by at least `W` are strictly ordered (`u n₁ < u n₂`). -/
theorem sec_4_sorting_window {u : ℕ → ℝ} {R m_pos M_pos : ℝ} {N₂ : ℕ}
    (hR : 1 < R) (hm : 0 < m_pos) (_hM : m_pos ≤ M_pos)
    (P : ℕ → Prop)
    (hbounds : ∀ n : ℕ, N₂ ≤ n → P n →
      (m_pos / 2) * R ^ n < u n ∧ u n < (2 * M_pos) * R ^ n) :
    ∃ W : ℕ, 1 ≤ W ∧ ∀ n₁ n₂ : ℕ, N₂ ≤ n₁ → P n₁ → P n₂ → n₁ + W ≤ n₂ → u n₁ < u n₂ := by
  have htend : Filter.Tendsto (fun w : ℕ => R ^ w) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hR
  rw [Filter.tendsto_atTop_atTop] at htend
  obtain ⟨W0, hW0⟩ := htend (4 * M_pos / m_pos + 1)
  refine ⟨max W0 1, le_max_right _ _, fun n₁ n₂ hn₁ hP1 hP2 hgap => ?_⟩
  have hn₂ : N₂ ≤ n₂ := by omega
  have h1 := (hbounds n₁ hn₁ hP1).2
  have h2 := (hbounds n₂ hn₂ hP2).1
  have hW : 4 * M_pos / m_pos < R ^ (n₂ - n₁) := by
    have : W0 ≤ n₂ - n₁ := by omega
    linarith [hW0 (n₂ - n₁) this]
  have hpow : R ^ n₂ = R ^ n₁ * R ^ (n₂ - n₁) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hR1 : 0 < R ^ n₁ := pow_pos (by linarith) n₁
  have hmul : 2 * M_pos < (m_pos / 2) * R ^ (n₂ - n₁) := by
    have h4 := (div_lt_iff₀ hm).mp hW
    linarith
  rw [hpow] at h2
  nlinarith

end RecurrenceMSO
