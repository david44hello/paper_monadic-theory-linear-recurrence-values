/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import RecurrenceMSO.Defs.Recurrence
public import RecurrenceMSO.Limits.GaussPow
public import Mathlib.Data.Fin.VecNotation

/-!
# Example 8.1 (Proposition 1.4(1)): Order-5 mixed witness

Proves that `uOrder5 n = 5(-25)^n + 4 Re((15 + 20i)^n) + 2 Re((-7 + 24i)^n)` has a non-degenerate,
conjugate-closed 5-root dominant system `γ, α : Fin 5 → ℂ` of modulus `25` with `q0 = 2`, one
positive component (`a = 0`, where `F_0(x) = (2 cos x + 1)^2 + 2 ≥ 2 > 0`) and one zero-reaching
component (`a = 1`, where `F_1` takes `-79/25 ≤ 0` and `+1 > 0`).
-/

@[expose] public section

namespace RecurrenceMSO

/-- Normalized dominant roots of `uOrder5`: `-1, ζ₁, conj ζ₁, ζ₁², conj(ζ₁²)` with `ζ₁ = (3+4i)/5`. -/
noncomputable def gammaOrder5 : Fin 5 → ℂ :=
  ![-1, zeta34, starRingEnd ℂ zeta34, zeta34 ^ 2, starRingEnd ℂ (zeta34 ^ 2)]

/-- Dominant coefficients of `uOrder5`: `5, 2, 2, 1, 1`. -/
def alphaOrder5 : Fin 5 → ℂ :=
  ![5, 2, 2, 1, 1]

private lemma conj_zeta34_eq_inv : starRingEnd ℂ zeta34 = zeta34⁻¹ := by
  have hnorm : ‖zeta34‖ = 1 := norm_zeta34
  have hmul : zeta34 * starRingEnd ℂ zeta34 = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
  have hne : zeta34 ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
  exact mul_left_cancel₀ hne (by rw [hmul, mul_inv_cancel₀ hne])

private lemma zeta34_zpow_not_pm_one {k : ℤ} (hk : k ≠ 0) {m : ℕ} (hm : 0 < m) :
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

private lemma gammaOrder5_nondeg : NonDegenerateDom gammaOrder5 := by
  have hinv := conj_zeta34_eq_inv
  have hinv2 : starRingEnd ℂ (zeta34 ^ 2) = zeta34 ^ (-2 : ℤ) := by
    rw [map_pow, hinv, zpow_neg, zpow_ofNat, inv_pow]
  refine ⟨?_, ?_⟩
  · intro j; fin_cases j <;> simp [gammaOrder5, norm_zeta34]
  · intro i j hij m hm
    have hform : ∀ t : Fin 5,
        (t = 0 ∧ gammaOrder5 t = -1) ∨
        ∃ k : ℤ, (t = 1 ∧ k = 1 ∨ t = 2 ∧ k = -1 ∨ t = 3 ∧ k = 2 ∨ t = 4 ∧ k = -2) ∧
          gammaOrder5 t = zeta34 ^ k := by
      intro t; fin_cases t
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨1, Or.inl ⟨rfl, rfl⟩, by simp [gammaOrder5]⟩
      · exact Or.inr ⟨-1, Or.inr (Or.inl ⟨rfl, rfl⟩), by simp [gammaOrder5, hinv]⟩
      · exact Or.inr ⟨2, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), by simp [gammaOrder5]⟩
      · exact Or.inr ⟨-2, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), by simp [gammaOrder5, hinv2]⟩
    rcases hform i with ⟨rfl, hi⟩ | ⟨ki, hki, hi⟩ <;> rcases hform j with ⟨rfl, hj⟩ | ⟨kj, hkj, hj⟩
    · exact absurd rfl hij
    · have hkj_ne : kj ≠ 0 := by rcases hkj with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
      rw [hi, hj, neg_div, one_div, ← zpow_neg]
      exact (zeta34_zpow_not_pm_one (neg_ne_zero.mpr hkj_ne) hm).2
    · have hki_ne : ki ≠ 0 := by rcases hki with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
      rw [hi, hj, div_neg, div_one]
      exact (zeta34_zpow_not_pm_one hki_ne hm).2
    · have hne : ki - kj ≠ 0 := by
        rcases hki with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hkj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | exact absurd rfl hij | decide
      rw [hi, hj, ← zpow_sub₀ (by intro h0; have := norm_zeta34; rw [h0, norm_zero] at this; norm_num at this)]
      exact (zeta34_zpow_not_pm_one hne hm).1

private lemma gammaOrder5_conj : ConjClosedDom gammaOrder5 alphaOrder5 := by
  refine ⟨?_, ?_⟩
  · intro j; fin_cases j <;> simp [alphaOrder5]
  · intro j; fin_cases j
    · exact ⟨0, by simp [gammaOrder5], by simp [alphaOrder5, map_ofNat]⟩
    · exact ⟨2, by simp [gammaOrder5], by simp [alphaOrder5, map_ofNat]⟩
    · exact ⟨1, by simp [gammaOrder5], by simp [alphaOrder5, map_ofNat]⟩
    · exact ⟨4, by simp [gammaOrder5], by simp [alphaOrder5]⟩
    · exact ⟨3, by simp [gammaOrder5], by simp [alphaOrder5]⟩

private lemma uOrder5_eq_domEval (n : ℕ) :
    (uOrder5 n : ℝ) = (25 : ℝ) ^ n * domEval alphaOrder5 (fun j => (gammaOrder5 j) ^ n) := by
  have h1 : ((15 : ℤ) : ℂ) + ((20 : ℤ) : ℂ) * Complex.I = (25 : ℂ) * zeta34 := by
    rw [zeta34]; push_cast; ring
  have h2 : ((-7 : ℤ) : ℂ) + ((24 : ℤ) : ℂ) * Complex.I = (25 : ℂ) * (zeta34 ^ 2) := by
    rw [zeta34]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have h25 : ∀ w : ℂ, (((25 : ℂ) * w) ^ n).re = (25 : ℝ) ^ n * (w ^ n).re := by
    intro w
    rw [mul_pow]
    have : (25 : ℂ) ^ n = (((25 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.re_ofReal_mul]
  have hre1 : ((gaussPow 15 20 n).1 : ℝ) = (25 : ℝ) ^ n * (zeta34 ^ n).re := by
    rw [gaussPow_re, h1, h25]
  have hre2 : ((gaussPow (-7) 24 n).1 : ℝ) = (25 : ℝ) ^ n * ((zeta34 ^ 2) ^ n).re := by
    rw [gaussPow_re, h2, h25]
  have hm1 : ((-1 : ℂ) ^ n).re = (-1 : ℝ) ^ n := by
    have : (-1 : ℂ) ^ n = (((-1 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]
  simp only [uOrder5, domEval, Fin.sum_univ_five, alphaOrder5, gammaOrder5,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_neg,
    hre1, hre2, Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero, one_mul, ← map_pow, Complex.conj_re, hm1]
  rw [show (-25 : ℝ) ^ n = (-1 : ℝ) ^ n * (25 : ℝ) ^ n by rw [← mul_pow]; norm_num]
  ring

private lemma domEval_alphaOrder5_eval (z : Fin 5 → ℂ) :
    domEval alphaOrder5 z =
      5 * (z 0).re + 2 * (z 1).re + 2 * (z 2).re + (z 3).re + (z 4).re := by
  simp only [domEval, Fin.sum_univ_five, alphaOrder5, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Complex.add_re, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, zero_mul, sub_zero, one_mul]

private lemma order5_pos_component : IsPosComponent alphaOrder5 (domOrbitCoset gammaOrder5 2 0) := by
  have hcont : Continuous (domEval alphaOrder5) := by
    unfold domEval
    exact Complex.continuous_re.comp
      (continuous_finsetSum Finset.univ fun j _ => continuous_const.mul (continuous_apply j))
  have hclosed : IsClosed {z : Fin 5 → ℂ | (2 : ℝ) ≤ domEval alphaOrder5 z} :=
    isClosed_le continuous_const hcont
  have hsub : Set.range (fun m : ℕ => fun j : Fin 5 => (gammaOrder5 j) ^ (2 * m + 0)) ⊆
      {z : Fin 5 → ℂ | (2 : ℝ) ≤ domEval alphaOrder5 z} := by
    rintro _ ⟨m, rfl⟩
    simp only [Set.mem_ofPred_eq, add_zero, domEval_alphaOrder5_eval]
    have h0 : ((gammaOrder5 0) ^ (2 * m)).re = 1 := by
      simp [gammaOrder5, pow_mul]
    set w := zeta34 ^ (2 * m)
    have hw_norm : ‖w‖ = 1 := by simp [w, norm_pow, norm_zeta34]
    have h1 : ((gammaOrder5 1) ^ (2 * m)).re = w.re := rfl
    have h2 : ((gammaOrder5 2) ^ (2 * m)).re = w.re := by
      simp [gammaOrder5, ← map_pow, w]
    have h3 : ((gammaOrder5 3) ^ (2 * m)).re = (w ^ 2).re := by
      simp only [gammaOrder5, Matrix.cons_val, ← pow_mul, mul_comm 2 (2 * m), w]
    have h4 : ((gammaOrder5 4) ^ (2 * m)).re = (w ^ 2).re := by
      simp only [gammaOrder5, Matrix.cons_val, ← map_pow, Complex.conj_re,
        ← pow_mul, mul_comm 2 (2 * m), w]
    have hsq : (w ^ 2).re = 2 * w.re ^ 2 - 1 := by
      have hn : w.re ^ 2 + w.im ^ 2 = 1 := by
        have := Complex.normSq_eq_norm_sq w
        rw [hw_norm, one_pow, Complex.normSq_apply] at this
        nlinarith
      rw [sq, Complex.mul_re]
      nlinarith
    rw [h0, h1, h2, h3, h4, hsq]
    nlinarith [sq_nonneg (2 * w.re + 1)]
  intro z hz
  have hle : (2 : ℝ) ≤ domEval alphaOrder5 z := closure_minimal hsub hclosed hz
  linarith

private lemma order5_zero_reaching :
    IsZeroReachingComponent alphaOrder5 (domOrbitCoset gammaOrder5 2 1) := by
  constructor
  · -- `m = 0` gives `γ5 ^ 1`, where `domEval = -79/25 ≤ 0`
    refine ⟨fun j => (gammaOrder5 j) ^ (2 * 0 + 1), subset_closure ⟨0, rfl⟩, ?_⟩
    simp only [mul_zero, zero_add, pow_one, domEval_alphaOrder5_eval, gammaOrder5,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Complex.conj_re, Complex.neg_re, Complex.one_re]
    have hz1 : zeta34.re = 3 / 5 := by
      rw [zeta34]; norm_num [Complex.div_re, Complex.normSq_apply]
    have hz2 : (zeta34 ^ 2).re = -7 / 25 := by
      have : zeta34 ^ 2 = ((-7 : ℂ) + 24 * Complex.I) / 25 := by
        rw [zeta34]; ring_nf; rw [Complex.I_sq]; ring
      rw [this]; norm_num [Complex.div_re, Complex.normSq_apply]
    rw [hz1, hz2]; norm_num
  · -- `z_pos = ![-1, 1, 1, 1, 1]` lies in `domOrbitCoset gammaOrder5 2 1` and has `domEval = 1 > 0`
    let zpos : Fin 5 → ℂ := ![-1, 1, 1, 1, 1]
    refine ⟨zpos, ?_, ?_⟩
    · rw [domOrbitCoset, Metric.mem_closure_iff]
      intro ε hε
      have hsq_norm : ‖zeta34 ^ 2‖ = 1 := by simp [norm_zeta34]
      have hsq_root : ∀ m : ℕ, 0 < m → (zeta34 ^ 2) ^ m ≠ 1 := by
        intro m hm; rw [← pow_mul]; exact zeta34_not_root_of_unity (by omega)
      have htarget_norm : ‖zeta34⁻¹‖ = 1 := by simp [norm_zeta34]
      obtain ⟨m, hm⟩ := dense_powers_on_unit_circle hsq_norm hsq_root zeta34⁻¹ htarget_norm
        (min (ε / 4) 1) (lt_min (by linarith) one_pos)
      refine ⟨fun j => (gammaOrder5 j) ^ (2 * m + 1), ⟨m, rfl⟩, ?_⟩
      -- Bound `‖zeta34 ^ (2*m + 1) - 1‖ < ε / 4`
      have hw1 : ‖zeta34 ^ (2 * m + 1) - 1‖ < ε / 4 := by
        have hfac : zeta34 ^ (2 * m + 1) - 1 = zeta34 * ((zeta34 ^ 2) ^ m - zeta34⁻¹) := by
          have hne : zeta34 ≠ 0 := by intro h0; have := norm_zeta34; rw [h0, norm_zero] at this; norm_num at this
          rw [mul_sub, mul_inv_cancel₀ hne, ← pow_mul, ← pow_succ']
        rw [hfac, norm_mul, norm_zeta34, one_mul]
        exact lt_of_lt_of_le hm (min_le_left _ _)
      have hw1_le1 : ‖zeta34 ^ (2 * m + 1) - 1‖ < 1 := by
        have hfac : zeta34 ^ (2 * m + 1) - 1 = zeta34 * ((zeta34 ^ 2) ^ m - zeta34⁻¹) := by
          have hne : zeta34 ≠ 0 := by intro h0; have := norm_zeta34; rw [h0, norm_zero] at this; norm_num at this
          rw [mul_sub, mul_inv_cancel₀ hne, ← pow_mul, ← pow_succ']
        rw [hfac, norm_mul, norm_zeta34, one_mul]
        exact lt_of_lt_of_le hm (min_le_right _ _)
      have hw2 : ‖(zeta34 ^ 2) ^ (2 * m + 1) - 1‖ < ε := by
        set u := zeta34 ^ (2 * m + 1)
        have hpow : (zeta34 ^ 2) ^ (2 * m + 1) = u ^ 2 := by
          simp only [u, ← pow_mul, mul_comm 2 (2 * m + 1)]
        have hu_norm : ‖u‖ = 1 := by simp [u, norm_pow, norm_zeta34]
        rw [hpow, show u ^ 2 - 1 = (u + 1) * (u - 1) by ring, norm_mul]
        have hle : ‖u + 1‖ ≤ 2 := by
          calc ‖u + 1‖ ≤ ‖u‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
            _ = 2 := by rw [hu_norm, norm_one]; norm_num
        have hnn : 0 ≤ ‖u - 1‖ := norm_nonneg _
        nlinarith
      rw [dist_pi_lt_iff hε]
      intro j
      fin_cases j
      · have h0 : (-1 : ℂ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
        simp [zpos, gammaOrder5, h0, hε]
      · rw [dist_eq_norm]; change ‖(1 : ℂ) - zeta34 ^ (2 * m + 1)‖ < ε
        rw [norm_sub_rev]; linarith
      · rw [dist_eq_norm]; change ‖(1 : ℂ) - (starRingEnd ℂ zeta34) ^ (2 * m + 1)‖ < ε
        rw [← map_pow, show (1 : ℂ) - (starRingEnd ℂ) (zeta34 ^ (2 * m + 1)) =
            starRingEnd ℂ (1 - zeta34 ^ (2 * m + 1)) by simp,
          Complex.norm_conj, norm_sub_rev]
        linarith
      · rw [dist_eq_norm]; change ‖(1 : ℂ) - (zeta34 ^ 2) ^ (2 * m + 1)‖ < ε
        rw [norm_sub_rev]; exact hw2
      · rw [dist_eq_norm]; change ‖(1 : ℂ) - (starRingEnd ℂ (zeta34 ^ 2)) ^ (2 * m + 1)‖ < ε
        rw [← map_pow, show (1 : ℂ) - (starRingEnd ℂ) ((zeta34 ^ 2) ^ (2 * m + 1)) =
            starRingEnd ℂ (1 - (zeta34 ^ 2) ^ (2 * m + 1)) by simp,
          Complex.norm_conj, norm_sub_rev]
        exact hw2
    · simp only [zpos, domEval_alphaOrder5_eval, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Complex.neg_re, Complex.one_re]
      norm_num

private lemma order5_connected :
    IsConnected (domOrbitCoset gammaOrder5 2 0) := by
  let φ : Circle → (Fin 5 → ℂ) := fun w =>
    ![1, (w : ℂ), starRingEnd ℂ (w : ℂ), (w : ℂ) ^ 2, starRingEnd ℂ ((w : ℂ) ^ 2)]
  have hφ_cont : Continuous φ := by
    refine continuous_pi fun j => ?_
    fin_cases j
    · exact continuous_const
    · exact continuous_subtype_val
    · exact Complex.continuous_conj.comp continuous_subtype_val
    · exact continuous_subtype_val.pow 2
    · exact Complex.continuous_conj.comp (continuous_subtype_val.pow 2)
  have hrange_eq : domOrbitCoset gammaOrder5 2 0 = Set.range φ := by
    apply Set.Subset.antisymm
    · have hclosed : IsClosed (Set.range φ) := (isCompact_range hφ_cont).isClosed
      have hsub : Set.range (fun m : ℕ => fun j : Fin 5 => (gammaOrder5 j) ^ (2 * m + 0)) ⊆ Set.range φ := by
        rintro _ ⟨m, rfl⟩
        have hw : ‖zeta34 ^ (2 * m)‖ = 1 := by simp [norm_pow, norm_zeta34]
        refine ⟨⟨zeta34 ^ (2 * m), mem_sphere_zero_iff_norm.mpr hw⟩, ?_⟩
        funext j; fin_cases j
        · simp [φ, gammaOrder5, pow_mul]
        · simp [φ, gammaOrder5]
        · simp [φ, gammaOrder5, map_pow]
        · simp [φ, gammaOrder5, ← pow_mul, mul_comm 2 (2 * m)]
        · simp [φ, gammaOrder5, map_pow, ← pow_mul, mul_comm 2 (2 * m)]
      exact closure_minimal hsub hclosed
    · rintro _ ⟨w, rfl⟩
      have hsq_norm : ‖zeta34 ^ 2‖ = 1 := by simp [norm_zeta34]
      have hsq_root : ∀ m : ℕ, 0 < m → (zeta34 ^ 2) ^ m ≠ 1 := by
        intro m hm; rw [← pow_mul]; exact zeta34_not_root_of_unity (by omega)
      rw [domOrbitCoset, Metric.mem_closure_iff]
      intro ε hε
      have hcont_at : ContinuousAt φ w := hφ_cont.continuousAt
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_at ε hε
      obtain ⟨m, hm⟩ := dense_powers_on_unit_circle hsq_norm hsq_root (w : ℂ) (Circle.norm_coe w) δ hδ_pos
      have hwm_norm : ‖zeta34 ^ (2 * m)‖ = 1 := by simp [norm_pow, norm_zeta34]
      let wm : Circle := ⟨zeta34 ^ (2 * m), mem_sphere_zero_iff_norm.mpr hwm_norm⟩
      have hdist_w : dist wm w < δ := by
        have h : dist wm w = ‖(wm : ℂ) - (w : ℂ)‖ := Complex.dist_eq (wm : ℂ) (w : ℂ)
        rw [h]
        simpa [wm, pow_mul] using hm
      have hdist_φ : dist (φ wm) (φ w) < ε := hδ hdist_w
      have hφ_eq : φ wm = fun j : Fin 5 => (gammaOrder5 j) ^ (2 * m + 0) := by
        funext j; fin_cases j
        · simp [φ, wm, gammaOrder5, pow_mul]
        · simp [φ, wm, gammaOrder5]
        · simp [φ, wm, gammaOrder5, map_pow]
        · simp [φ, wm, gammaOrder5, ← pow_mul, mul_comm 2 (2 * m)]
        · simp [φ, wm, gammaOrder5, map_pow, ← pow_mul, mul_comm 2 (2 * m)]
      rw [hφ_eq, dist_comm] at hdist_φ
      exact ⟨fun j => (gammaOrder5 j) ^ (2 * m + 0), ⟨m, rfl⟩, hdist_φ⟩
  rw [hrange_eq]
  have hreal_eq : Set.range φ = Set.range (fun t : ℝ => φ (Circle.exp t)) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨w, rfl⟩
      refine ⟨Complex.arg (w : ℂ), ?_⟩
      dsimp only
      congr 1
      apply Subtype.ext
      rw [Circle.coe_exp]
      have h := Complex.norm_mul_exp_arg_mul_I (w : ℂ)
      simpa [Circle.norm_coe] using h
    · rintro _ ⟨t, rfl⟩; exact ⟨Circle.exp t, rfl⟩
  rw [hreal_eq]
  exact isConnected_range (hφ_cont.comp Circle.exp.continuous)

/-- **Example 8.1 (Proposition 1.4(1) witness).** -/
theorem example_8_1_order5 :
    ∃ (γ α : Fin 5 → ℂ),
      NonDegenerateDom γ ∧ ConjClosedDom γ α ∧
      (∀ n : ℕ, (uOrder5 n : ℝ) = (25 : ℝ) ^ n * domEval α (fun j => (γ j) ^ n)) ∧
      IsConnected (domOrbitCoset γ 2 0) ∧
      IsPosComponent α (domOrbitCoset γ 2 0) ∧
      IsZeroReachingComponent α (domOrbitCoset γ 2 1) :=
  ⟨gammaOrder5, alphaOrder5, gammaOrder5_nondeg, gammaOrder5_conj,
   uOrder5_eq_domEval, order5_connected, order5_pos_component, order5_zero_reaching⟩

end RecurrenceMSO
