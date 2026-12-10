/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import RecurrenceMSO.Defs.Matveev
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lemma 3.6 (`lem:oneangle`) and Proposition 3.7 (`prop:classical`): Classical `r ≤ 3` Growth & Separation

Formalizes the classical `r ≤ 3` growth and separation route (`body_B.tex:315–359`):
1. **Unconditional unit-circle identity (`unit_re_sub_eq_half_mul`):** for `z, w ∈ S¹`,
   `|z.re - w.re| = (1 / 2) * ‖z * conj w - 1‖ * ‖z * w - 1‖`.
2. **Lemma 3.6 (`lem_3_6_one_angle`, conditional on refereed `MatveevUnitBound` + Liouville):**
   derives `OneAngleLowerBound` (`|Re(η ζ^n) - t| ≥ exp(-C_A H log n)`).
3. **Proposition 3.7 (`prop_3_7_classical_r3_growth_sep`, conditional on `OneAngleLowerBound`):**
   for the `r ∈ {2, 3}` normal form `v_n = R^n (A σ^n + 2 Re(B ζ^n))` (`σ ∈ {1, -1}`, `B ≠ 0`,
   `R > 1`) with remainder `|u_n - v_n| ≤ C_r R_1^n` (`1 ≤ R_1 < R`), proves BOTH exponential
   growth (`|v_n|, |u_n| ≥ R^{(1 - ε) n}`) and exponential separation
   (`|v_{n₁} - v_{n₂}|, |u_{n₁} - u_{n₂}| ≥ R^{(1 - ε) n₁}`) for every `ε ∈ (0, 1)`.

This is a **companion** module (never imported by `RegistryChallenge.lean` or `RegistrySolution.lean`).
-/

@[expose] public section

namespace RecurrenceMSO

open Filter

/-- **Unconditional unit-circle identity (`body_B.tex:325`):**
for `z, w ∈ ℂ` with `‖z‖ = ‖w‖ = 1`, `|z.re - w.re| = (1 / 2) * ‖z * conj w - 1‖ * ‖z * w - 1‖`. -/
theorem unit_re_sub_eq_half_mul {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    |z.re - w.re| = (1 / 2 : ℝ) * ‖z * starRingEnd ℂ w - 1‖ * ‖z * w - 1‖ := by
  have hzsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq z; rw [hz, one_pow, Complex.normSq_apply] at this; nlinarith
  have hwsq : w.re ^ 2 + w.im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq w; rw [hw, one_pow, Complex.normSq_apply] at this; nlinarith
  have h1 : ‖z * starRingEnd ℂ w - 1‖ ^ 2 = 2 - 2 * (z.re * w.re + z.im * w.im) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re,
      Complex.sub_im, Complex.mul_im, Complex.one_im, sub_zero]
    nlinarith
  have h2 : ‖z * w - 1‖ ^ 2 = 2 - 2 * (z.re * w.re - z.im * w.im) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.sub_im, Complex.mul_im,
      Complex.one_im, sub_zero]
    nlinarith
  have hsq : |z.re - w.re| ^ 2 = ((1 / 2 : ℝ) * ‖z * starRingEnd ℂ w - 1‖ * ‖z * w - 1‖) ^ 2 := by
    rw [sq_abs]
    have hmul : ((1 / 2 : ℝ) * ‖z * starRingEnd ℂ w - 1‖ * ‖z * w - 1‖) ^ 2 =
        (1 / 4 : ℝ) * ‖z * starRingEnd ℂ w - 1‖ ^ 2 * ‖z * w - 1‖ ^ 2 := by ring
    rw [hmul, h1, h2]
    nlinarith [hzsq, hwsq]
  have hnn1 : 0 ≤ |z.re - w.re| := abs_nonneg _
  have hnn2 : 0 ≤ (1 / 2 : ℝ) * ‖z * starRingEnd ℂ w - 1‖ * ‖z * w - 1‖ := by positivity
  nlinarith [sq_nonneg (|z.re - w.re| - (1 / 2 : ℝ) * ‖z * starRingEnd ℂ w - 1‖ * ‖z * w - 1‖)]

/-- **Lemma 3.6 (`lem:oneangle`, `body_B.tex:315–328`, conditional on refereed `MatveevUnitBound`):**
deduces the one-angle lower bound `|Re(η ζ^n) - t| ≥ exp(-C_A H log n)` from `MatveevUnitBound`
for the two factors `η conj(ω) ζ^n - 1`, `η ω ζ^n - 1` (when `|t| ≤ 1`) and the Liouville lower
bound for `|t| > 1`. -/
theorem lem_3_6_one_angle {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (heightOf : ℂ → ℝ) (heightPair : ℂ → ℝ → ℝ)
    (hMat : MatveevUnitBound ζ heightOf)
    (hHeight_mul : ∀ (η : ℂ) (t : ℝ), ‖η‖ = 1 → |t| ≤ 1 →
      let ω : ℂ := (t : ℂ) + ((Real.sqrt (1 - t ^ 2) : ℝ) : ℂ) * Complex.I
      heightOf (η * starRingEnd ℂ ω) ≤ 2 * heightPair η t ∧
      heightOf (η * ω) ≤ 2 * heightPair η t)
    (hLiouville : ∃ CL : ℝ, 0 < CL ∧ ∀ (η : ℂ) (t : ℝ), ‖η‖ = 1 → 1 < |t| →
      Real.exp (-CL * heightPair η t) ≤ min |t - 1| |t + 1|) :
    OneAngleLowerBound ζ heightPair := by
  rcases hMat with ⟨cM, CM, hcM, hCM, hMat_bound⟩
  rcases hLiouville with ⟨CL, hCL, hLio_bound⟩
  refine ⟨2 * cM, 4 * CM + 2 * CL + 2, by positivity, by positivity, ?_⟩
  intro η t H hη hH1 hH_le n hn2 hn_ge
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num)
      rw [Real.log_inv] at h1; linarith
    exact hlog2.trans (Real.log_le_log (by norm_num) h2)
  by_cases ht : |t| ≤ 1
  · let ω : ℂ := (t : ℂ) + ((Real.sqrt (1 - t ^ 2) : ℝ) : ℂ) * Complex.I
    have hω_norm : ‖ω‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      have hre : ω.re = t := by simp [ω]
      have him : ω.im = Real.sqrt (1 - t ^ 2) := by simp [ω]
      have h1mt : 0 ≤ 1 - t ^ 2 := by
        have ht2 : t ^ 2 ≤ 1 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
        linarith
      rw [hre, him, Real.mul_self_sqrt h1mt]
      have : t * t + (1 - t ^ 2) = 1 := by ring
      rw [this, Real.sqrt_one]
    have hω_re : ω.re = t := by simp [ω]
    have h1 := (hHeight_mul η t hη ht).1
    have h2 := (hHeight_mul η t hη ht).2
    have hb1 := hMat_bound (η * starRingEnd ℂ ω) (by rw [norm_mul, hη, Complex.norm_conj, hω_norm, mul_one])
      (2 * H) (by linarith) (by linarith) n hn2 (by linarith)
    have hb2 := hMat_bound (η * ω) (by rw [norm_mul, hη, hω_norm, mul_one])
      (2 * H) (by linarith) (by linarith) n hn2 (by linarith)
    have hre_id := unit_re_sub_eq_half_mul (z := η * ζ ^ n) (w := ω)
      (by rw [norm_mul, hη, norm_pow, hζ, one_pow, mul_one]) hω_norm
    rw [hω_re] at hre_id
    have hassoc1 : (η * ζ ^ n) * starRingEnd ℂ ω = (η * starRingEnd ℂ ω) * ζ ^ n := by ring
    have hassoc2 : (η * ζ ^ n) * ω = (η * ω) * ζ ^ n := by ring
    rw [hassoc1, hassoc2] at hre_id
    have hhalf_ge : Real.exp (-2 * H * Real.log (n : ℝ)) ≤ (1 / 2 : ℝ) := by
      have hlog2 : Real.log 2 ≤ 2 * H * Real.log (n : ℝ) := by
        have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        have hln := Real.log_le_log (by norm_num) h2
        nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      have hexp := Real.exp_le_exp.mpr (show -2 * H * Real.log (n : ℝ) ≤ -Real.log 2 by linarith)
      rwa [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), ← one_div] at hexp
    have hprod : Real.exp (-(4 * CM + 2 * CL + 2) * H * Real.log (n : ℝ)) ≤
        (1 / 2 : ℝ) * ‖(η * starRingEnd ℂ ω) * ζ ^ n - 1‖ * ‖(η * ω) * ζ ^ n - 1‖ := by
      have hexp_le : Real.exp (-(4 * CM + 2 * CL + 2) * H * Real.log (n : ℝ)) ≤
          Real.exp (-2 * H * Real.log (n : ℝ)) *
          Real.exp (-CM * (2 * H) * Real.log (n : ℝ)) *
          Real.exp (-CM * (2 * H) * Real.log (n : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have : 0 ≤ 2 * CL * H * Real.log (n : ℝ) := by positivity
        linarith
      calc Real.exp (-(4 * CM + 2 * CL + 2) * H * Real.log (n : ℝ))
          ≤ Real.exp (-2 * H * Real.log (n : ℝ)) *
              Real.exp (-CM * (2 * H) * Real.log (n : ℝ)) *
              Real.exp (-CM * (2 * H) * Real.log (n : ℝ)) := hexp_le
        _ ≤ (1 / 2 : ℝ) * ‖(η * starRingEnd ℂ ω) * ζ ^ n - 1‖ * ‖(η * ω) * ζ ^ n - 1‖ := by
            refine mul_le_mul (mul_le_mul hhalf_ge hb1 (Real.exp_nonneg _) (by norm_num))
              hb2 (Real.exp_nonneg _) (by positivity)
    linarith
  · push Not at ht
    have hlio := hLio_bound η t hη ht
    have hre_le1 : |(η * ζ ^ n).re| ≤ 1 := by
      have h := Complex.abs_re_le_norm (η * ζ ^ n)
      rwa [norm_mul, hη, norm_pow, hζ, one_pow, mul_one] at h
    have hgap : min |t - 1| |t + 1| ≤ |(η * ζ ^ n).re - t| := by
      have hab := abs_le.mp hre_le1
      rcases lt_or_gt_of_ne (show t ≠ 0 by intro h0; rw [h0, abs_zero] at ht; linarith) with hneg | hpos
      · have ht1 : t < -1 := by rw [abs_of_neg hneg] at ht; linarith
        have h1 : |t + 1| = -(t + 1) := abs_of_neg (by linarith)
        have h2 : |(η * ζ ^ n).re - t| = (η * ζ ^ n).re - t := abs_of_pos (by linarith)
        exact (min_le_right _ _).trans (by linarith)
      · have ht1 : 1 < t := by rw [abs_of_pos hpos] at ht; linarith
        have h1 : |t - 1| = t - 1 := abs_of_pos (by linarith)
        have h2 : |(η * ζ ^ n).re - t| = t - (η * ζ ^ n).re := by
          rw [abs_sub_comm]; exact abs_of_pos (by linarith)
        exact (min_le_left _ _).trans (by linarith)
    have hexp_le : Real.exp (-(4 * CM + 2 * CL + 2) * H * Real.log (n : ℝ)) ≤
        Real.exp (-CL * heightPair η t) := by
      apply Real.exp_le_exp.mpr
      have h1 : CL * heightPair η t ≤ CL * H := mul_le_mul_of_nonneg_left hH_le hCL.le
      have h2 : CL * H ≤ 2 * CL * H * Real.log (n : ℝ) := by
        have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 * Real.log (n : ℝ) by linarith) (by positivity : 0 ≤ CL * H)
        linarith
      have hpos : 0 ≤ (4 * CM + 2) * H * Real.log (n : ℝ) := by positivity
      linarith
    exact hexp_le.trans (hlio.trans hgap)

/-- Helper: `log n ^ 2 / n → 0` as `n → ∞`, so `exp(-C * (log n)^2) ≥ R ^ (-ε * n)` eventually. -/
private lemma eventually_exp_neg_log_sq_ge_rpow {R C ε : ℝ} (hR : 1 < R) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → R ^ (-ε * (n : ℝ)) ≤ Real.exp (-C * (Real.log (n : ℝ)) ^ 2) := by
  have hlogR : 0 < Real.log R := Real.log_pos hR
  have htend : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x) atTop (nhds 0) := by
    have h1 := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)
    have h2 : Tendsto (fun x : ℝ => Real.log x / x ^ ((1 : ℝ) / 2)) atTop (nhds 0) := h1.tendsto_div_nhds_zero
    have hsq := h2.mul h2
    simp only [mul_zero] at hsq
    refine hsq.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [div_mul_div_comm, ← sq, ← Real.rpow_add hx]
    norm_num
  have hcomp : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ 2 / (n : ℝ)) atTop (nhds 0) :=
    htend.comp tendsto_natCast_atTop_atTop
  have hev := (hcomp.eventually (gt_mem_nhds (show (0 : ℝ) < ε * Real.log R / (C + 1) by positivity))).and
    (eventually_ge_atTop 2)
  rw [eventually_atTop] at hev
  rcases hev with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rcases hN n hn with ⟨hlt, hn2⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1 : (Real.log (n : ℝ)) ^ 2 < (ε * Real.log R / (C + 1)) * (n : ℝ) :=
    (div_lt_iff₀ hn_pos).mp hlt
  have h2 : C * (Real.log (n : ℝ)) ^ 2 ≤ ε * (n : ℝ) * Real.log R := by
    have ha : C * ((Real.log (n : ℝ)) ^ 2) ≤ (C + 1) * ((Real.log (n : ℝ)) ^ 2) := by
      nlinarith [sq_nonneg (Real.log (n : ℝ))]
    have hb : (C + 1) * ((Real.log (n : ℝ)) ^ 2) < (C + 1) * ((ε * Real.log R / (C + 1)) * (n : ℝ)) :=
      mul_lt_mul_of_pos_left h1 (by linarith)
    have hc : (C + 1) * ((ε * Real.log R / (C + 1)) * (n : ℝ)) = ε * (n : ℝ) * Real.log R := by
      field_simp [show C + 1 ≠ 0 by linarith]
    linarith
  rw [Real.rpow_def_of_pos (by linarith : 0 < R)]
  apply Real.exp_le_exp.mpr
  linarith

/-- **Proposition 3.7 (`prop:classical`, `body_B.tex:330–359`, conditional on `OneAngleLowerBound`):**
for `v_n = R^n (A σ^n + 2 Re(B ζ^n))` (`σ ∈ {1, -1}`, `B ≠ 0`, `‖ζ‖ = 1`, `R > 1`), given
`OneAngleLowerBound ζ heightPair` and linear height growth `heightPair η_d t_{d,±} ≤ C_h (1 + d)`,
proves BOTH exponential growth (`|v_n| ≥ R^{(1 - ε) n}`) AND exponential separation
(`|v_{n₁} - v_{n₂}| ≥ R^{(1 - ε) n₁}` for `n₁ > n₂`) for every `ε ∈ (0, 1)`. -/
theorem prop_3_7_classical_r3_growth_sep {R A σ : ℝ} {B ζ : ℂ}
    (hR : 1 < R) (hσ : σ = 1 ∨ σ = -1) (hB : B ≠ 0) (hζ : ‖ζ‖ = 1)
    (heightPair : ℂ → ℝ → ℝ) (hOne : OneAngleLowerBound ζ heightPair)
    (Ch : ℝ) (hCh : 1 ≤ Ch)
    (hH_base : heightPair (((‖B‖ : ℝ) : ℂ)⁻¹ * B) (-A / (2 * ‖B‖)) ≤ Ch ∧
      heightPair (((‖B‖ : ℝ) : ℂ)⁻¹ * B) (A / (2 * ‖B‖)) ≤ Ch)
    (hH_diff : ∀ d : ℕ, 1 ≤ d →
      let Bd : ℂ := B * (((R : ℂ) * ζ) ^ d - 1)
      let Ad : ℝ := A * ((σ * R) ^ d - 1)
      heightPair (((‖Bd‖ : ℝ) : ℂ)⁻¹ * Bd) (-Ad / (2 * ‖Bd‖)) ≤ Ch * (1 + (d : ℝ)) ∧
      heightPair (((‖Bd‖ : ℝ) : ℂ)⁻¹ * Bd) (Ad / (2 * ‖Bd‖)) ≤ Ch * (1 + (d : ℝ))) :
    let v : ℕ → ℝ := fun n => R ^ n * (A * σ ^ n + 2 * (B * ζ ^ n).re)
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      (∃ N_gr : ℕ, ∀ n : ℕ, N_gr ≤ n → R ^ ((1 - ε) * (n : ℝ)) ≤ |v n|) ∧
      (∃ N_sep : ℕ, ∀ n₁ n₂ : ℕ, N_sep ≤ n₁ → n₂ < n₁ →
        R ^ ((1 - ε) * (n₁ : ℝ)) ≤ |v n₁ - v n₂|) := by
  intro v ε hε hε1
  rcases hOne with ⟨cA, CA, hcA, hCA, hOA⟩
  have hBpos : 0 < ‖B‖ := norm_pos_iff.mpr hB
  have hRpos : 0 < R := by linarith
  have hlogR : 0 < Real.log R := Real.log_pos hR
  have hσ_abs : ∀ n : ℕ, σ ^ n = 1 ∨ σ ^ n = -1 := fun n => by
    rcases hσ with rfl | rfl
    · left; simp
    · rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · left; rw [show k + k = 2 * k by omega, pow_mul]; norm_num
      · right; rw [pow_succ, pow_mul]; norm_num
  -- Growth bound: `|v n| ≥ 2 * ‖B‖ * R^n * exp(-CA * Ch * log n)` for all `n ≥ max 2 (⌈cA * Ch⌉)`
  have hG_poly : ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n →
      2 * ‖B‖ * R ^ n * Real.exp (-CA * Ch * Real.log (n : ℝ)) ≤ |v n| := by
    obtain ⟨N0, hN0⟩ := exists_nat_ge (max 2 (cA * Ch))
    refine ⟨N0, fun n hn => ?_⟩
    have hnR : max 2 (cA * Ch) ≤ (n : ℝ) := hN0.trans (Nat.cast_le.mpr hn)
    have hn2 : 2 ≤ n := by exact_mod_cast (le_max_left _ _).trans hnR
    have hn_cA : cA * Ch ≤ (n : ℝ) := (le_max_right _ _).trans hnR
    let η : ℂ := ((‖B‖ : ℝ) : ℂ)⁻¹ * B
    have hη_norm : ‖η‖ = 1 := by
      simp [η, Complex.norm_real, inv_mul_cancel₀ hBpos.ne']
    have hfac : A * σ ^ n + 2 * (B * ζ ^ n).re =
        2 * ‖B‖ * ((η * ζ ^ n).re - (-A * σ ^ n / (2 * ‖B‖))) := by
      have hre : (B * ζ ^ n).re = ‖B‖ * (η * ζ ^ n).re := by
        have hBeq : B * ζ ^ n = ((‖B‖ : ℝ) : ℂ) * (η * ζ ^ n) := by
          simp only [η]; rw [← mul_assoc, ← mul_assoc]
          have : ((‖B‖ : ℝ) : ℂ) * ((‖B‖ : ℝ) : ℂ)⁻¹ = 1 :=
            mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hBpos.ne')
          rw [this, one_mul]
        rw [hBeq, Complex.re_ofReal_mul]
      rw [hre]; field_simp [hBpos.ne']; ring
    have hOA_n : Real.exp (-CA * Ch * Real.log (n : ℝ)) ≤
        |(η * ζ ^ n).re - (-A * σ ^ n / (2 * ‖B‖))| := by
      rcases hσ_abs n with hs | hs
      · rw [hs, mul_one]; exact hOA η (-A / (2 * ‖B‖)) Ch hη_norm hCh hH_base.1 n hn2 hn_cA
      · rw [hs, show -A * -1 / (2 * ‖B‖) = A / (2 * ‖B‖) by ring]
        exact hOA η (A / (2 * ‖B‖)) Ch hη_norm hCh hH_base.2 n hn2 hn_cA
    have hv_abs : |v n| = R ^ n * (2 * ‖B‖ * |(η * ζ ^ n).re - (-A * σ ^ n / (2 * ‖B‖))|) := by
      simp only [v, hfac, abs_mul, abs_of_pos (pow_pos hRpos n), abs_of_pos (by linarith : 0 < 2 * ‖B‖)]
    rw [hv_abs]
    have h1 := mul_le_mul_of_nonneg_left hOA_n (show 0 ≤ 2 * ‖B‖ * R ^ n by positivity)
    linarith
  rcases hG_poly with ⟨N0, hN0⟩
  -- Deduce Part 1 (Growth) from `hN0` + `eventually_exp_neg_log_sq_ge_rpow`
  have hPart1 : ∃ N_gr : ℕ, ∀ n : ℕ, N_gr ≤ n → R ^ ((1 - ε) * (n : ℝ)) ≤ |v n| := by
    let C1 : ℝ := CA * Ch + |Real.log (2 * ‖B‖)| + 1
    obtain ⟨N1, hN1⟩ := eventually_exp_neg_log_sq_ge_rpow hR (show 0 ≤ C1 by positivity) hε
    refine ⟨max (max N0 N1) 3, fun n hn => ?_⟩
    have hn0 : N0 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn1 : N1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
    have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
      have hn3R : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      have h3 : Real.exp 1 ≤ (n : ℝ) := Real.exp_one_lt_d9.le.trans (by linarith)
      have := Real.log_le_log (Real.exp_pos 1) h3
      rwa [Real.log_exp] at this
    have hpoly := hN0 n hn0
    have hexp_n := hN1 n hn1
    have hB_exp : Real.exp (-C1 * (Real.log (n : ℝ)) ^ 2) ≤
        2 * ‖B‖ * Real.exp (-CA * Ch * Real.log (n : ℝ)) := by
      have h2B : Real.exp (Real.log (2 * ‖B‖)) = 2 * ‖B‖ := Real.exp_log (by positivity)
      rw [← h2B, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hab : -|Real.log (2 * ‖B‖)| ≤ Real.log (2 * ‖B‖) := neg_abs_le _
      have hsq : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
      have hsq1 : 1 ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
      have h1 : CA * Ch * Real.log (n : ℝ) ≤ CA * Ch * (Real.log (n : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      have h2 : |Real.log (2 * ‖B‖)| ≤ |Real.log (2 * ‖B‖)| * (Real.log (n : ℝ)) ^ 2 := by
        simpa using mul_le_mul_of_nonneg_left hsq1 (abs_nonneg (Real.log (2 * ‖B‖)))
      have h3 : 0 ≤ (Real.log (n : ℝ)) ^ 2 := sq_nonneg _
      simp only [C1]; linarith
    have hsplit : R ^ ((1 - ε) * (n : ℝ)) = R ^ n * R ^ (-ε * (n : ℝ)) := by
      rw [← Real.rpow_natCast R n, ← Real.rpow_add hRpos]; congr 1; ring
    rw [hsplit]
    have hmul := mul_le_mul_of_nonneg_left (hexp_n.trans hB_exp) (pow_nonneg hRpos.le n)
    linarith
  refine ⟨hPart1, ?_⟩
  -- Part 2 (Separation): split gap `d = n₁ - n₂` at `C2 * log n₁`
  let MG : ℝ := |A| + 2 * ‖B‖
  have hMG_pos : 0 < MG := by positivity
  have hv_ub : ∀ m : ℕ, |v m| ≤ MG * R ^ m := by
    intro m
    simp only [v, abs_mul, abs_of_pos (pow_pos hRpos m)]
    have h1 : |A * σ ^ m + 2 * (B * ζ ^ m).re| ≤ MG := by
      have htri := abs_add_le (A * σ ^ m) (2 * (B * ζ ^ m).re)
      have hσ1 : |σ ^ m| = 1 := by rcases hσ_abs m with h | h <;> simp [h]
      have hre : |(B * ζ ^ m).re| ≤ ‖B‖ := by
        have := Complex.abs_re_le_norm (B * ζ ^ m)
        rwa [norm_mul, norm_pow, hζ, one_pow, mul_one] at this
      rw [abs_mul, hσ1, mul_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
      linarith
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hRpos.le m)
  let C2 : ℝ := (CA * Ch + 1) / Real.log R
  have hC2_pos : 0 < C2 := by positivity
  -- Pick thresholds so Case (a) and Case (b) both hold for all `n₁ ≥ N_sep`
  let C3 : ℝ := C2 * Real.log R + CA * Ch * (2 + C2) + |Real.log (2 * ‖B‖ * (R - 1))| + |Real.log ‖B‖| + 2
  obtain ⟨N_exp, hN_exp⟩ := eventually_exp_neg_log_sq_ge_rpow hR (show 0 ≤ C3 by positivity) hε
  -- Ensure `(C2 + 2 * cA * Ch * (1 + C2) + 4) * log n₁ < n₁ / 2` for `n₁ ≥ N_lin`
  have hlin_tend : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop |>.congr
      (fun n => by simp)
  let Klin : ℝ := C2 + 2 * cA * Ch * (1 + C2) + 4
  have hKlin_pos : 0 < Klin := by positivity
  obtain ⟨N_lin, hN_lin⟩ := eventually_atTop.mp (hlin_tend.eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * Klin) by positivity)))
  obtain ⟨N_MG, hN_MG⟩ := exists_nat_ge (max (MG / ‖B‖ + 1) 4)
  refine ⟨max (max (max N0 N_exp) N_lin) N_MG, fun n₁ n₂ hn₁ hlt => ?_⟩
  have hn1_0 : N0 ≤ n₁ := by omega
  have hn1_exp : N_exp ≤ n₁ := by omega
  have hn1_lin : N_lin ≤ n₁ := by omega
  have hn1_MG : N_MG ≤ n₁ := by omega
  have hn1_ge4 : 4 ≤ n₁ := by
    have : (4 : ℝ) ≤ (n₁ : ℝ) := (le_max_right _ _).trans (hN_MG.trans (Nat.cast_le.mpr hn1_MG))
    exact_mod_cast this
  have hn1_pos : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast (by omega : 0 < n₁)
  have hlog1_ge1 : 1 ≤ Real.log (n₁ : ℝ) := by
    have hn4R : (4 : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hn1_ge4
    have h4 : Real.exp 1 ≤ (n₁ : ℝ) := Real.exp_one_lt_d9.le.trans (by linarith)
    have := Real.log_le_log (Real.exp_pos 1) h4
    rwa [Real.log_exp] at this
  have hKlin_lt : Klin * Real.log (n₁ : ℝ) < (n₁ : ℝ) / 2 := by
    have h1 : Real.log (n₁ : ℝ) / (n₁ : ℝ) < 1 / (2 * Klin) := hN_lin n₁ hn1_lin
    have h2 : Real.log (n₁ : ℝ) < (n₁ : ℝ) / (2 * Klin) := by
      have hmul := (div_lt_iff₀ hn1_pos).mp h1
      have heq : 1 / (2 * Klin) * (n₁ : ℝ) = (n₁ : ℝ) / (2 * Klin) := by ring
      linarith
    have h3 := mul_lt_mul_of_pos_left h2 hKlin_pos
    have hcancel : Klin * ((n₁ : ℝ) / (2 * Klin)) = (n₁ : ℝ) / 2 := by field_simp [hKlin_pos.ne']
    linarith
  set d : ℕ := n₁ - n₂
  have hd1 : 1 ≤ d := by omega
  have hsplit_R : R ^ ((1 - ε) * (n₁ : ℝ)) = R ^ n₁ * R ^ (-ε * (n₁ : ℝ)) := by
    rw [← Real.rpow_natCast R n₁, ← Real.rpow_add hRpos]; congr 1; ring
  rw [hsplit_R]
  have hexp_n1 := hN_exp n₁ hn1_exp
  by_cases hd_big : C2 * Real.log (n₁ : ℝ) ≤ (d : ℝ)
  · -- Case (a): large gap `d ≥ C2 * log n₁` => `|v n₂| ≤ |v n₁| / 2`
    have hv1_lo := hN0 n₁ hn1_0
    have hv2_hi := hv_ub n₂
    have hRd : R ^ (-(d : ℝ)) ≤ (n₁ : ℝ) ^ (-(CA * Ch + 1)) := by
      rw [Real.rpow_def_of_pos hRpos, Real.rpow_def_of_pos hn1_pos]
      apply Real.exp_le_exp.mpr
      have hmul : C2 * Real.log R = CA * Ch + 1 := div_mul_cancel₀ _ hlogR.ne'
      have h1 := mul_le_mul_of_nonneg_right hd_big hlogR.le
      have h2 : (CA * Ch + 1) * Real.log (n₁ : ℝ) ≤ (d : ℝ) * Real.log R := by
        rw [← hmul]; linarith
      linarith
    have hRn2 : R ^ n₂ = R ^ n₁ * R ^ (-(d : ℝ)) := by
      rw [← Real.rpow_natCast R n₂, ← Real.rpow_natCast R n₁, ← Real.rpow_add hRpos]
      congr 1; have : n₂ + d = n₁ := by omega
      have hR' : (n₂ : ℝ) + (d : ℝ) = (n₁ : ℝ) := by exact_mod_cast this
      linarith
    have hv2_half : |v n₂| ≤ (1 / 2 : ℝ) * |v n₁| := by
      have hMG_le : MG ≤ ‖B‖ * (n₁ : ℝ) := by
        have h1 : MG / ‖B‖ ≤ (n₁ : ℝ) := by
          have := (le_max_left (MG / ‖B‖ + 1) 4).trans (hN_MG.trans (Nat.cast_le.mpr hn1_MG))
          linarith
        have h2 := (div_le_iff₀ hBpos).mp h1
        linarith
      have hpow_eq : (n₁ : ℝ) ^ (-(CA * Ch + 1)) = (n₁ : ℝ)⁻¹ * Real.exp (-CA * Ch * Real.log (n₁ : ℝ)) := by
        rw [Real.rpow_def_of_pos hn1_pos, show Real.log (n₁ : ℝ) * -(CA * Ch + 1) =
            -Real.log (n₁ : ℝ) + -CA * Ch * Real.log (n₁ : ℝ) by ring, Real.exp_add,
          Real.exp_neg, Real.exp_log hn1_pos]
      have h1 : MG * R ^ n₂ ≤ ‖B‖ * R ^ n₁ * Real.exp (-CA * Ch * Real.log (n₁ : ℝ)) := by
        rw [hRn2]
        calc MG * (R ^ n₁ * R ^ (-(d : ℝ)))
            ≤ MG * (R ^ n₁ * (n₁ : ℝ) ^ (-(CA * Ch + 1))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRd (pow_nonneg hRpos.le _)) hMG_pos.le
          _ = (MG * (n₁ : ℝ)⁻¹) * R ^ n₁ * Real.exp (-CA * Ch * Real.log (n₁ : ℝ)) := by
              rw [hpow_eq]; ring
          _ ≤ ‖B‖ * R ^ n₁ * Real.exp (-CA * Ch * Real.log (n₁ : ℝ)) := by
              have hdiv : MG * (n₁ : ℝ)⁻¹ ≤ ‖B‖ := by
                rw [← div_eq_mul_inv]; exact (div_le_iff₀ hn1_pos).mpr hMG_le
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hdiv (pow_nonneg hRpos.le _)) (Real.exp_nonneg _)
      linarith
    have hdiff_ge : ‖B‖ * R ^ n₁ * Real.exp (-CA * Ch * Real.log (n₁ : ℝ)) ≤ |v n₁ - v n₂| := by
      have htri : |v n₁| - |v n₂| ≤ |v n₁ - v n₂| := abs_sub_abs_le_abs_sub (v n₁) (v n₂)
      linarith
    have hcomp : Real.exp (-C3 * (Real.log (n₁ : ℝ)) ^ 2) ≤
        ‖B‖ * Real.exp (-CA * Ch * Real.log (n₁ : ℝ)) := by
      rw [← Real.exp_log hBpos, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hab : -|Real.log ‖B‖| ≤ Real.log ‖B‖ := neg_abs_le _
      have hsq : Real.log (n₁ : ℝ) ≤ (Real.log (n₁ : ℝ)) ^ 2 := by
        simpa [sq] using mul_le_mul_of_nonneg_left hlog1_ge1 (by linarith : 0 ≤ Real.log (n₁ : ℝ))
      have hsq1 : 1 ≤ (Real.log (n₁ : ℝ)) ^ 2 := hlog1_ge1.trans hsq
      have h1 : CA * Ch * Real.log (n₁ : ℝ) ≤ CA * Ch * (2 + C2) * (Real.log (n₁ : ℝ)) ^ 2 := by
        have ha : CA * Ch * Real.log (n₁ : ℝ) ≤ CA * Ch * (Real.log (n₁ : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        have hb : CA * Ch ≤ CA * Ch * (2 + C2) := by
          have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 + C2 by linarith) (by positivity : 0 ≤ CA * Ch)
          linarith
        exact ha.trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
      have h2 : |Real.log ‖B‖| ≤ |Real.log ‖B‖| * (Real.log (n₁ : ℝ)) ^ 2 := by
        simpa using mul_le_mul_of_nonneg_left hsq1 (abs_nonneg (Real.log ‖B‖))
      have hnn : 0 ≤ (C2 * Real.log R + |Real.log (2 * ‖B‖ * (R - 1))| + 2) *
          (Real.log (n₁ : ℝ)) ^ 2 := by positivity
      simp only [C3]; linarith
    have hmul := mul_le_mul_of_nonneg_left (hexp_n1.trans hcomp) (pow_nonneg hRpos.le n₁)
    linarith
  · -- Case (b): small gap `d < C2 * log n₁` => apply `OneAngleLowerBound` to `v n₁ - v n₂ = R^n₂ G_d(n₂)`
    push Not at hd_big
    let Bd : ℂ := B * (((R : ℂ) * ζ) ^ d - 1)
    let Ad : ℝ := A * ((σ * R) ^ d - 1)
    have hBd_norm : ‖B‖ * (R - 1) ≤ ‖Bd‖ := by
      have h1 : R ^ d - 1 ≤ ‖((R : ℂ) * ζ) ^ d - 1‖ := by
        have htri := norm_sub_norm_le (((R : ℂ) * ζ) ^ d) 1
        have hpow : ‖((R : ℂ) * ζ) ^ d‖ = R ^ d := by
          rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRpos, hζ, mul_one]
        rwa [hpow, norm_one] at htri
      have h2 : R - 1 ≤ R ^ d - 1 := by
        have : R ^ 1 ≤ R ^ d := pow_le_pow_right₀ hR.le hd1
        simpa using sub_le_sub_right this 1
      calc ‖B‖ * (R - 1) ≤ ‖B‖ * ‖((R : ℂ) * ζ) ^ d - 1‖ :=
            mul_le_mul_of_nonneg_left (h2.trans h1) hBpos.le
        _ = ‖Bd‖ := (norm_mul B _).symm
    have hBd_pos : 0 < ‖Bd‖ := lt_of_lt_of_le (mul_pos hBpos (by linarith)) hBd_norm
    let ηd : ℂ := ((‖Bd‖ : ℝ) : ℂ)⁻¹ * Bd
    have hηd_norm : ‖ηd‖ = 1 := by
      simp [ηd, Complex.norm_real, inv_mul_cancel₀ hBd_pos.ne']
    have hn1_eq : n₁ = n₂ + d := by omega
    have hv_diff : v n₁ - v n₂ = R ^ n₂ * (Ad * σ ^ n₂ + 2 * (Bd * ζ ^ n₂).re) := by
      simp only [v, hn1_eq, pow_add, Ad, Bd]
      have hre : (B * (((R : ℂ) * ζ) ^ d - 1) * ζ ^ n₂).re =
          R ^ d * (B * (ζ ^ n₂ * ζ ^ d)).re - (B * ζ ^ n₂).re := by
        have halg : B * (((R : ℂ) * ζ) ^ d - 1) * ζ ^ n₂ =
            (((R ^ d : ℝ) : ℂ)) * (B * (ζ ^ n₂ * ζ ^ d)) - B * ζ ^ n₂ := by
          rw [mul_pow]; push_cast; ring
        rw [halg, Complex.sub_re, Complex.re_ofReal_mul]
      rw [hre, mul_pow]; ring
    have hfac : Ad * σ ^ n₂ + 2 * (Bd * ζ ^ n₂).re =
        2 * ‖Bd‖ * ((ηd * ζ ^ n₂).re - (-Ad * σ ^ n₂ / (2 * ‖Bd‖))) := by
      have hre : (Bd * ζ ^ n₂).re = ‖Bd‖ * (ηd * ζ ^ n₂).re := by
        have hBeq : Bd * ζ ^ n₂ = ((‖Bd‖ : ℝ) : ℂ) * (ηd * ζ ^ n₂) := by
          simp only [ηd]; rw [← mul_assoc, ← mul_assoc]
          have : ((‖Bd‖ : ℝ) : ℂ) * ((‖Bd‖ : ℝ) : ℂ)⁻¹ = 1 :=
            mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hBd_pos.ne')
          rw [this, one_mul]
        rw [hBeq, Complex.re_ofReal_mul]
      rw [hre]; field_simp [hBd_pos.ne']; ring
    set Hd : ℝ := Ch * (1 + (d : ℝ))
    have hHd1 : 1 ≤ Hd := by
      have h1 : (1 : ℝ) ≤ 1 + (d : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) d]
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ Ch)
      linarith
    have hn2_ge_half : (n₁ : ℝ) / 2 < (n₂ : ℝ) := by
      have h1 : (d : ℝ) < (n₁ : ℝ) / 2 := by
        have : C2 * Real.log (n₁ : ℝ) ≤ Klin * Real.log (n₁ : ℝ) := by
          have : C2 ≤ Klin := by simp only [Klin]; linarith [show 0 ≤ 2 * cA * Ch * (1 + C2) + 4 by positivity]
          exact mul_le_mul_of_nonneg_right this (by linarith)
        linarith
      have h2 : (n₂ : ℝ) + (d : ℝ) = (n₁ : ℝ) := by exact_mod_cast hn1_eq.symm
      linarith
    have hn2_ge2 : 2 ≤ n₂ := by
      have hn4R : (4 : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hn1_ge4
      have : (2 : ℝ) ≤ (n₁ : ℝ) / 2 := by linarith
      have : (2 : ℝ) < (n₂ : ℝ) := by linarith
      exact_mod_cast this.le
    have hn2_cA : cA * Hd ≤ (n₂ : ℝ) := by
      have h1 : cA * Hd ≤ cA * Ch * (1 + C2) * Real.log (n₁ : ℝ) := by
        have ha : 1 + (d : ℝ) ≤ (1 + C2) * Real.log (n₁ : ℝ) := by linarith
        have hb := mul_le_mul_of_nonneg_left ha (show 0 ≤ cA * Ch by positivity)
        simpa [Hd, mul_assoc] using hb
      have h2 : cA * Ch * (1 + C2) * Real.log (n₁ : ℝ) ≤ Klin * Real.log (n₁ : ℝ) := by
        have : cA * Ch * (1 + C2) ≤ Klin := by
          simp only [Klin]; linarith [show 0 ≤ C2 + cA * Ch * (1 + C2) + 4 by positivity]
        exact mul_le_mul_of_nonneg_right this (by linarith)
      linarith
    have hOA_d : Real.exp (-CA * Hd * Real.log (n₂ : ℝ)) ≤
        |(ηd * ζ ^ n₂).re - (-Ad * σ ^ n₂ / (2 * ‖Bd‖))| := by
      rcases hσ_abs n₂ with hs | hs
      · rw [hs, mul_one]; exact hOA ηd (-Ad / (2 * ‖Bd‖)) Hd hηd_norm hHd1 (hH_diff d hd1).1 n₂ hn2_ge2 hn2_cA
      · rw [hs, show -Ad * -1 / (2 * ‖Bd‖) = Ad / (2 * ‖Bd‖) by ring]
        exact hOA ηd (Ad / (2 * ‖Bd‖)) Hd hηd_norm hHd1 (hH_diff d hd1).2 n₂ hn2_ge2 hn2_cA
    have hlog2_le : Real.log (n₂ : ℝ) ≤ Real.log (n₁ : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < n₂)) (Nat.cast_le.mpr hlt.le)
    have hOA_n1 : Real.exp (-CA * Hd * Real.log (n₁ : ℝ)) ≤
        |(ηd * ζ ^ n₂).re - (-Ad * σ ^ n₂ / (2 * ‖Bd‖))| := by
      refine le_trans (Real.exp_le_exp.mpr ?_) hOA_d
      have hmul := mul_le_mul_of_nonneg_left hlog2_le (show 0 ≤ CA * Hd by positivity)
      linarith
    have hRn2 : R ^ n₂ = R ^ n₁ * R ^ (-(d : ℝ)) := by
      rw [← Real.rpow_natCast R n₂, ← Real.rpow_natCast R n₁, ← Real.rpow_add hRpos]
      congr 1; have hR' : (n₂ : ℝ) + (d : ℝ) = (n₁ : ℝ) := by exact_mod_cast hn1_eq.symm
      linarith
    have hRd_ge : Real.exp (-C2 * Real.log R * Real.log (n₁ : ℝ)) ≤ R ^ (-(d : ℝ)) := by
      rw [Real.rpow_def_of_pos hRpos]
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right hd_big.le hlogR.le
      linarith
    have hdiff_lo : R ^ n₁ * (2 * ‖B‖ * (R - 1) *
        Real.exp (-C2 * Real.log R * Real.log (n₁ : ℝ)) *
        Real.exp (-CA * Hd * Real.log (n₁ : ℝ))) ≤ |v n₁ - v n₂| := by
      rw [hv_diff, hfac, abs_mul, abs_mul, abs_of_pos (pow_pos hRpos n₂),
        abs_of_pos (by linarith : 0 < 2 * ‖Bd‖), hRn2]
      have h2B : 2 * ‖B‖ * (R - 1) ≤ 2 * ‖Bd‖ := by linarith
      have h1 := mul_le_mul h2B hOA_n1 (Real.exp_nonneg _) (by positivity)
      have h2 := mul_le_mul hRd_ge h1 (by positivity) (Real.rpow_nonneg hRpos.le _)
      have h3 := mul_le_mul_of_nonneg_left h2 (pow_nonneg hRpos.le n₁)
      linarith
    have hcomp : Real.exp (-C3 * (Real.log (n₁ : ℝ)) ^ 2) ≤
        2 * ‖B‖ * (R - 1) * Real.exp (-C2 * Real.log R * Real.log (n₁ : ℝ)) *
        Real.exp (-CA * Hd * Real.log (n₁ : ℝ)) := by
      have hpos_coef : 0 < 2 * ‖B‖ * (R - 1) := mul_pos (by linarith) (by linarith)
      rw [← Real.exp_log hpos_coef, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hab : -|Real.log (2 * ‖B‖ * (R - 1))| ≤ Real.log (2 * ‖B‖ * (R - 1)) := neg_abs_le _
      have hHd_le : Hd ≤ Ch * (2 + C2) * Real.log (n₁ : ℝ) := by
        have ha : 1 + (d : ℝ) ≤ (2 + C2) * Real.log (n₁ : ℝ) := by linarith
        have hb := mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ Ch)
        simpa [Hd, mul_assoc] using hb
      have hCA_Hd : CA * Hd * Real.log (n₁ : ℝ) ≤ CA * Ch * (2 + C2) * (Real.log (n₁ : ℝ)) ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left hHd_le hCA.le
        have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ Real.log (n₁ : ℝ))
        linarith
      have hsq : Real.log (n₁ : ℝ) ≤ (Real.log (n₁ : ℝ)) ^ 2 := by
        simpa [sq] using mul_le_mul_of_nonneg_left hlog1_ge1 (by linarith : 0 ≤ Real.log (n₁ : ℝ))
      have hsq1 : 1 ≤ (Real.log (n₁ : ℝ)) ^ 2 := hlog1_ge1.trans hsq
      have h1 : C2 * Real.log R * Real.log (n₁ : ℝ) ≤ C2 * Real.log R * (Real.log (n₁ : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      have h2 : |Real.log (2 * ‖B‖ * (R - 1))| ≤ |Real.log (2 * ‖B‖ * (R - 1))| * (Real.log (n₁ : ℝ)) ^ 2 := by
        simpa using mul_le_mul_of_nonneg_left hsq1 (abs_nonneg _)
      have hnn : 0 ≤ (|Real.log ‖B‖| + 2) * (Real.log (n₁ : ℝ)) ^ 2 := by positivity
      simp only [C3]; linarith
    have hmul := mul_le_mul_of_nonneg_left (hexp_n1.trans hcomp) (pow_nonneg hRpos.le n₁)
    linarith

end RecurrenceMSO
