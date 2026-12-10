/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import RecurrenceMSO.Defs.Recurrence
public import RecurrenceMSO.Limits.GaussPow

/-!
# Remark 7.1 & Lemma 8.2 (Proposition 1.4(1) minimality)

Proves that no non-degenerate, conjugate-closed dominant system with `r ≤ 4` roots (in particular,
no non-degenerate simple integer LRS of order `k ≤ 4`) has both a positive component and a
zero-reaching component (for any period `q0 ≥ 1`).
-/

@[expose] public section

namespace RecurrenceMSO

/-- Every orbit coset lies inside the compact product of unit spheres, hence is compact. -/
private lemma isCompact_domOrbitCoset {r : ℕ} {γ : Fin r → ℂ} (hnorm : ∀ j, ‖γ j‖ = 1)
    (q0 a : ℕ) : IsCompact (domOrbitCoset γ q0 a) := by
  have hcomp : IsCompact (Set.pi Set.univ fun _ : Fin r => Metric.sphere (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_sphere 0 1
  have hsub : domOrbitCoset γ q0 a ⊆ Set.pi Set.univ fun _ : Fin r => Metric.sphere (0 : ℂ) 1 := by
    refine closure_minimal ?_ hcomp.isClosed
    rintro _ ⟨m, rfl⟩ j _
    simp [norm_pow, hnorm j]
  exact hcomp.of_isClosed_subset isClosed_closure hsub

private lemma continuous_domEval {r : ℕ} (α : Fin r → ℂ) : Continuous (domEval α) := by
  unfold domEval
  exact Complex.continuous_re.comp
    (continuous_finsetSum Finset.univ fun j _ => continuous_const.mul (continuous_apply j))

private lemma geom_sum_eq_div {z : ℂ} (hz : z ≠ 1) (N : ℕ) :
    ∑ m ∈ Finset.range N, z ^ m = (z ^ N - 1) / (z - 1) := by
  have hmul : (∑ m ∈ Finset.range N, z ^ m) * (z - 1) = z ^ N - 1 := by
    induction N with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring
  exact eq_div_of_mul_eq (sub_ne_zero.mpr hz) hmul

/-- If no `γ j` is a root of unity, then Cesàro averaging along `q0 * m + a` tends to `0`, so
`domOrbitCoset γ q0 a` cannot be a positive component. -/
theorem not_isPosComponent_of_no_root_of_unity {r : ℕ} {γ α : Fin r → ℂ}
    (hnorm : ∀ j, ‖γ j‖ = 1) (hno : ∀ j : Fin r, ∀ m : ℕ, 0 < m → (γ j) ^ m ≠ 1)
    {q0 : ℕ} (hq0 : 0 < q0) (a : ℕ) :
    ¬ IsPosComponent α (domOrbitCoset γ q0 a) := by
  intro hpos
  have hcomp := isCompact_domOrbitCoset hnorm q0 a
  have hne : (domOrbitCoset γ q0 a).Nonempty := ⟨fun j => (γ j) ^ (q0 * 0 + a), subset_closure ⟨0, rfl⟩⟩
  obtain ⟨zmin, hzmin, hmin⟩ := hcomp.exists_isMinOn hne (continuous_domEval α).continuousOn
  set c : ℝ := domEval α zmin
  have hc : 0 < c := hpos zmin hzmin
  -- Every orbit point has `domEval ≥ c`, so the `N`-term average is `≥ c` for all `N ≥ 1`.
  have havg_ge : ∀ N : ℕ, 0 < N →
      c * (N : ℝ) ≤ ∑ m ∈ Finset.range N, domEval α (fun j => (γ j) ^ (q0 * m + a)) := by
    intro N _
    have h1 : ∀ m ∈ Finset.range N, c ≤ domEval α (fun j => (γ j) ^ (q0 * m + a)) :=
      fun m _ => hmin (subset_closure ⟨m, rfl⟩)
    calc c * (N : ℝ) = ∑ _m ∈ Finset.range N, c := by simp [mul_comm]
      _ ≤ ∑ m ∈ Finset.range N, domEval α (fun j => (γ j) ^ (q0 * m + a)) := Finset.sum_le_sum h1
  -- On the other hand, each term's geometric sum is bounded independently of `N`:
  -- `‖∑_{m < N} α_j γ_j^{q0 m + a}‖ ≤ 2 ‖α_j‖ / ‖γ_j^{q0} - 1‖`.
  set B : ℝ := ∑ j : Fin r, 2 * ‖α j‖ / ‖(γ j) ^ q0 - 1‖
  have havg_le : ∀ N : ℕ,
      ∑ m ∈ Finset.range N, domEval α (fun j => (γ j) ^ (q0 * m + a)) ≤ B := by
    intro N
    have hswap : ∑ m ∈ Finset.range N, domEval α (fun j => (γ j) ^ (q0 * m + a)) =
        ∑ j : Fin r, (α j * (γ j) ^ a * ∑ m ∈ Finset.range N, ((γ j) ^ q0) ^ m).re := by
      unfold domEval
      rw [← Complex.re_sum, Finset.sum_comm, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp only
      rw [mul_assoc, add_comm (q0 * m) a, pow_add, pow_mul]
    rw [hswap]
    refine Finset.sum_le_sum fun j _ => ?_
    have hne1 : (γ j) ^ q0 ≠ 1 := hno j q0 hq0
    have hgeom : ∑ m ∈ Finset.range N, ((γ j) ^ q0) ^ m = (((γ j) ^ q0) ^ N - 1) / ((γ j) ^ q0 - 1) :=
      geom_sum_eq_div hne1 N
    calc (α j * (γ j) ^ a * ∑ m ∈ Finset.range N, ((γ j) ^ q0) ^ m).re
        ≤ ‖α j * (γ j) ^ a * ∑ m ∈ Finset.range N, ((γ j) ^ q0) ^ m‖ := Complex.re_le_norm _
      _ = ‖α j‖ * ‖(γ j) ^ a‖ * (‖((γ j) ^ q0) ^ N - 1‖ / ‖(γ j) ^ q0 - 1‖) := by
          rw [hgeom, norm_mul, norm_mul, norm_div]
      _ ≤ ‖α j‖ * 1 * (2 / ‖(γ j) ^ q0 - 1‖) := by
          have ha1 : ‖(γ j) ^ a‖ = 1 := by simp [norm_pow, hnorm j]
          have hnum : ‖((γ j) ^ q0) ^ N - 1‖ ≤ 2 := by
            calc ‖((γ j) ^ q0) ^ N - 1‖
                ≤ ‖((γ j) ^ q0) ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
              _ = 2 := by simp [norm_pow, hnorm j]; norm_num
          rw [ha1]
          have hdiv : ‖((γ j) ^ q0) ^ N - 1‖ / ‖(γ j) ^ q0 - 1‖ ≤ 2 / ‖(γ j) ^ q0 - 1‖ :=
            div_le_div_of_nonneg_right hnum (norm_nonneg _)
          have hnn : 0 ≤ ‖α j‖ * 1 := by positivity
          exact mul_le_mul_of_nonneg_left hdiv hnn
      _ = 2 * ‖α j‖ / ‖(γ j) ^ q0 - 1‖ := by ring
  -- Pick `N > max(0, B / c)` to obtain a contradiction.
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 (B / c))
  have hNpos : 0 < N := by
    by_contra h0; push Not at h0
    have hN0 : N = 0 := Nat.eq_zero_of_le_zero h0
    rw [hN0, Nat.cast_zero] at hN
    linarith [le_max_left (0 : ℝ) (B / c)]
  have h1 := havg_ge N hNpos
  have h2 := havg_le N
  have h3 : B / c < (N : ℝ) := lt_of_le_of_lt (le_max_right 0 (B / c)) hN
  have h4 : B < (N : ℝ) * c := (div_lt_iff₀ hc).mp h3
  linarith

/-- Any root `γ j` that is a root of unity must be fixed by conjugation (hence `±1`). -/
private lemma conj_eq_of_root_of_unity {r : ℕ} {γ α : Fin r → ℂ}
    (hnd : NonDegenerateDom γ) (hcc : ConjClosedDom γ α) {j : Fin r}
    {m : ℕ} (hm : 0 < m) (hroot : (γ j) ^ m = 1) :
    starRingEnd ℂ (γ j) = γ j := by
  obtain ⟨j', hj', -⟩ := hcc.2 j
  have hmul : γ j * starRingEnd ℂ (γ j) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnd.1 j]; norm_num
  have hne0 : γ j ≠ 0 := by intro h0; have := hnd.1 j; rw [h0, norm_zero] at this; norm_num at this
  have hinv : starRingEnd ℂ (γ j) = (γ j)⁻¹ :=
    mul_left_cancel₀ hne0 (by rw [hmul, mul_inv_cancel₀ hne0])
  by_cases hjj : j = j'
  · rw [← hj', hjj]
  · exfalso
    have hdiv : (γ j / γ j') ^ m = 1 := by
      rw [hj', hinv, div_inv_eq_mul, ← sq, ← pow_mul, mul_comm 2 m, pow_mul, hroot, one_pow]
    exact hnd.2 j j' hjj m hm hdiv

/-- A real unit complex number (`star z = z`, `‖z‖ = 1`) equals `1` or `-1`. -/
private lemma eq_one_or_neg_one_of_conj_eq {z : ℂ} (hnorm : ‖z‖ = 1) (hconj : starRingEnd ℂ z = z) :
    z = 1 ∨ z = -1 := by
  have him : z.im = 0 := by
    have := congrArg Complex.im hconj
    simp only [Complex.conj_im] at this
    linarith
  have hsq : z.re ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq z
    rw [hnorm, one_pow, Complex.normSq_apply, him] at this
    nlinarith
  have hre : z.re = 1 ∨ z.re = -1 := sq_eq_one_iff.mp hsq
  rcases hre with h | h
  · left; exact Complex.ext (by simp [h]) (by simp [him])
  · right; exact Complex.ext (by simp [h]) (by simp [him])

/-- Under `NonDegenerateDom γ`, at most one index `j : Fin r` is fixed by conjugation. -/
private lemma fixed_unique {r : ℕ} {γ : Fin r → ℂ} (hnd : NonDegenerateDom γ)
    {i j : Fin r} (hi : starRingEnd ℂ (γ i) = γ i) (hj : starRingEnd ℂ (γ j) = γ j) : i = j := by
  by_contra hij
  rcases eq_one_or_neg_one_of_conj_eq (hnd.1 i) hi with h1 | h1 <;>
  rcases eq_one_or_neg_one_of_conj_eq (hnd.1 j) hj with h2 | h2
  · exact hnd.2 i j hij 1 one_pos (by rw [h1, h2]; norm_num)
  · exact hnd.2 i j hij 2 two_pos (by rw [h1, h2]; norm_num)
  · exact hnd.2 i j hij 2 two_pos (by rw [h1, h2]; norm_num)
  · exact hnd.2 i j hij 1 one_pos (by rw [h1, h2]; norm_num)

/-- Conjugation defines a unique partner `σ(j)` for each `j` (`γ` is injective by `NonDegenerateDom`). -/
private lemma gamma_injective {r : ℕ} {γ : Fin r → ℂ} (hnd : NonDegenerateDom γ) :
    Function.Injective γ := by
  intro i j hij
  by_contra hne
  have hj0 : γ j ≠ 0 := by intro h0; have := hnd.1 j; rw [h0, norm_zero] at this; norm_num at this
  exact hnd.2 i j hne 1 one_pos (by rw [pow_one, hij, div_self hj0])

/-- If `r` is even, no root of a non-degenerate conjugate-closed dominant system is a root of unity,
so NO component can be positive (Remark 7.1(4)). -/
theorem even_not_isPosComponent {r : ℕ} (heven : Even r) {γ α : Fin r → ℂ}
    (hnd : NonDegenerateDom γ) (hcc : ConjClosedDom γ α) {q0 : ℕ} (hq0 : 0 < q0) (a : ℕ) :
    ¬ IsPosComponent α (domOrbitCoset γ q0 a) := by
  apply not_isPosComponent_of_no_root_of_unity hnd.1 _ hq0 a
  intro j m hm hroot
  have hfix : starRingEnd ℂ (γ j) = γ j := conj_eq_of_root_of_unity hnd hcc hm hroot
  -- Show the non-fixed indices pair up via conjugation, forcing `r - 1` even, contradiction!
  choose σ hσγ _ using hcc.2
  have hσ_invol : ∀ i : Fin r, σ (σ i) = i := fun i =>
    gamma_injective hnd (by rw [hσγ (σ i), hσγ i, starRingEnd_self_apply])
  have hσ_fix : ∀ i : Fin r, σ i = i ↔ i = j := by
    intro i
    constructor
    · intro h; exact fixed_unique hnd (by rw [← hσγ i, h]) hfix
    · rintro rfl; exact gamma_injective hnd (by rw [hσγ i, hfix])
  set S := Finset.univ.erase j
  set Slt := S.filter (fun i => i < σ i)
  set Sgt := S.filter (fun i => σ i < i)
  have hdisj : Disjoint Slt Sgt := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2; exact absurd (lt_trans h1 h2) (lt_irrefl i)
  have hunion : Slt ∪ Sgt = S := by
    ext i
    simp only [Finset.mem_union, Slt, Sgt, Finset.mem_filter, S, Finset.mem_erase,
      Finset.mem_univ, and_true]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hij
      have hne : σ i ≠ i := fun h => hij ((hσ_fix i).mp h)
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inr ⟨hij, h⟩
      · exact Or.inl ⟨hij, h⟩
  have hcard_eq : Slt.card = Sgt.card := by
    refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
    · intro i hi
      simp only [Slt, Sgt, Finset.mem_filter, S, Finset.mem_erase, Finset.mem_univ, and_true] at hi ⊢
      refine ⟨fun h => hi.1 ?_, by rw [hσ_invol]; exact hi.2⟩
      have := congrArg σ h; rw [hσ_invol, (hσ_fix j).mpr rfl] at this; exact this
    · intro i₁ _ i₂ _ h
      have := congrArg σ h; rwa [hσ_invol, hσ_invol] at this
    · intro i hi
      simp only [Slt, Sgt, Finset.mem_filter, S, Finset.mem_erase, Finset.mem_univ, and_true] at hi ⊢
      refine ⟨σ i, ⟨fun h => hi.1 ?_, by rw [hσ_invol]; exact hi.2⟩, hσ_invol i⟩
      have := congrArg σ h; rw [hσ_invol, (hσ_fix j).mpr rfl] at this; exact this
  have hS_card : S.card = r - 1 := by simp [S]
  have hsum : S.card = 2 * Slt.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj, ← hcard_eq]; omega
  rcases heven with ⟨t, rfl⟩
  have hrpos : 1 ≤ t + t := by have := j.2; omega
  omega

/-- Case `r = 1` (Remark 7.1(1)): cannot have both a positive and a zero-reaching component. -/
private lemma r1_not_mixed {γ α : Fin 1 → ℂ} (hnd : NonDegenerateDom γ) (hcc : ConjClosedDom γ α)
    {q0 : ℕ} (hq0 : 0 < q0) (a b : ℕ) :
    ¬ (IsPosComponent α (domOrbitCoset γ q0 a) ∧ IsZeroReachingComponent α (domOrbitCoset γ q0 b)) := by
  rintro ⟨hpos, hzero⟩
  obtain ⟨j', hj', hα'⟩ := hcc.2 0
  have hj0 : j' = 0 := Subsingleton.elim j' 0
  rw [hj0] at hj' hα'
  rcases eq_one_or_neg_one_of_conj_eq (hnd.1 0) hj'.symm with h1 | hm1
  · -- `γ 0 = 1`: `domOrbitCoset γ q0 b = {fun _ => 1}` is a singleton
    have hconst : ∀ z ∈ domOrbitCoset γ q0 b, z = fun _ => 1 := by
      have hsub : Set.range (fun m : ℕ => fun j : Fin 1 => (γ j) ^ (q0 * m + b)) ⊆ {fun _ => 1} := by
        rintro _ ⟨m, rfl⟩; funext j; dsimp only; rw [Subsingleton.elim j 0, h1, one_pow]
      exact fun z hz => closure_minimal hsub isClosed_singleton hz
    rcases hzero with ⟨⟨z1, hz1, hle⟩, ⟨z2, hz2, hgt⟩⟩
    rw [hconst z1 hz1] at hle; rw [hconst z2 hz2] at hgt; linarith
  · -- `γ 0 = -1`: either `Even q0` (coset `b` is a singleton) or `Odd q0` (coset `a` hits both `±1`)
    rcases Nat.even_or_odd q0 with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have hconst : ∀ z ∈ domOrbitCoset γ (t + t) b, z = fun _ => (-1 : ℂ) ^ b := by
        have hsub : Set.range (fun m : ℕ => fun j : Fin 1 => (γ j) ^ ((t + t) * m + b)) ⊆
            {fun _ => (-1 : ℂ) ^ b} := by
          rintro _ ⟨m, rfl⟩; funext j; dsimp only
          rw [Subsingleton.elim j 0, hm1, pow_add, show (t + t) * m = 2 * (t * m) by ring,
            pow_mul, neg_one_sq, one_pow, one_mul]
        exact fun z hz => closure_minimal hsub isClosed_singleton hz
      rcases hzero with ⟨⟨z1, hz1, hle⟩, ⟨z2, hz2, hgt⟩⟩
      rw [hconst z1 hz1] at hle; rw [hconst z2 hz2] at hgt; linarith
    · have hp0 : 0 < domEval α (fun j => (γ j) ^ ((2 * t + 1) * 0 + a)) :=
        hpos _ (subset_closure ⟨0, rfl⟩)
      have hp1 : 0 < domEval α (fun j => (γ j) ^ ((2 * t + 1) * 1 + a)) :=
        hpos _ (subset_closure ⟨1, rfl⟩)
      have hneg : domEval α (fun j => (γ j) ^ ((2 * t + 1) * 1 + a)) =
          -domEval α (fun j => (γ j) ^ ((2 * t + 1) * 0 + a)) := by
        have hpow : (-1 : ℂ) ^ (2 * t + 1 + a) = -((-1 : ℂ) ^ a) := by
          rw [pow_add, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul]
        simp only [domEval, Fin.sum_univ_one, hm1, mul_zero, zero_add, mul_one, hpow,
          mul_neg, Complex.neg_re]
      linarith

/-- Case `r = 3` (Remark 7.1(3)): cannot have both a positive and a zero-reaching component. -/
private lemma r3_not_mixed {γ α : Fin 3 → ℂ} (hnd : NonDegenerateDom γ) (hcc : ConjClosedDom γ α)
    {q0 : ℕ} (hq0 : 0 < q0) (a b : ℕ) :
    ¬ (IsPosComponent α (domOrbitCoset γ q0 a) ∧ IsZeroReachingComponent α (domOrbitCoset γ q0 b)) := by
  rintro ⟨hpos, hzero⟩
  choose σ hσγ hσα using hcc.2
  have hσ_invol : ∀ i : Fin 3, σ (σ i) = i := fun i =>
    gamma_injective hnd (by rw [hσγ (σ i), hσγ i, starRingEnd_self_apply])
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x => by fin_cases x <;> simp
  have hex_fix : ∃ j0 : Fin 3, σ j0 = j0 := by
    by_contra hno; push Not at hno
    have h0 := hno 0; have h1 := hno 1; have h2 := hno 2
    rcases hfin3 (σ 0) with h00 | h01 | h02
    · exact h0 h00
    · have h10 : σ 1 = 0 := by rw [← h01, hσ_invol]
      rcases hfin3 (σ 2) with h20 | h21 | h22
      · have := congrArg σ h20; rw [hσ_invol, h01] at this; exact (by decide : (2 : Fin 3) ≠ 1) this
      · have := congrArg σ h21; rw [hσ_invol, h10] at this; exact (by decide : (2 : Fin 3) ≠ 0) this
      · exact h2 h22
    · have h20 : σ 2 = 0 := by rw [← h02, hσ_invol]
      rcases hfin3 (σ 1) with h10 | h11 | h12
      · have := congrArg σ h10; rw [hσ_invol, h02] at this; exact (by decide : (1 : Fin 3) ≠ 2) this
      · exact h1 h11
      · have := congrArg σ h12; rw [hσ_invol, h20] at this; exact (by decide : (1 : Fin 3) ≠ 0) this
  rcases hex_fix with ⟨j0, hj0_fix⟩
  have hex_pair : ∃ j1 j2 : Fin 3, j1 ≠ j0 ∧ j2 ≠ j0 ∧ j1 ≠ j2 ∧ σ j1 = j2 ∧
      ∀ k : Fin 3, k = j0 ∨ k = j1 ∨ k = j2 := by
    have hex1 : ∃ j1 : Fin 3, j1 ≠ j0 := by
      by_cases h : (0 : Fin 3) = j0
      · exact ⟨1, by rw [← h]; decide⟩
      · exact ⟨0, h⟩
    rcases hex1 with ⟨j1, hj1⟩
    have hj20 : σ j1 ≠ j0 := fun h => hj1 (by have := congrArg σ h; rwa [hσ_invol, hj0_fix] at this)
    have hj12 : j1 ≠ σ j1 := fun h =>
      hj1 (fixed_unique hnd (by rw [← hσγ j1, ← h]) (by rw [← hσγ j0, hj0_fix]))
    refine ⟨j1, σ j1, hj1, hj20, hj12, rfl, fun k => ?_⟩
    set j2 := σ j1
    rcases hfin3 j0 with hj0' | hj0' | hj0' <;> rcases hfin3 j1 with hj1' | hj1' | hj1' <;>
      rcases hfin3 j2 with hj2' | hj2' | hj2' <;> rcases hfin3 k with hk' | hk' | hk' <;>
      simp_all
  rcases hex_pair with ⟨j1, j2, hj10, hj20, hj12, hσ12, hall⟩
  have hfix0 : starRingEnd ℂ (γ j0) = γ j0 := by rw [← hσγ j0, hj0_fix]
  have hα0_real : starRingEnd ℂ (α j0) = α j0 := by rw [← hσα j0, hj0_fix]
  have hα0_im : (α j0).im = 0 := by
    have := congrArg Complex.im hα0_real; simp at this; linarith
  have hγ2 : γ j2 = starRingEnd ℂ (γ j1) := by rw [← hσ12, hσγ j1]
  have hα2 : α j2 = starRingEnd ℂ (α j1) := by rw [← hσ12, hσα j1]
  -- `γ j1` is not a root of unity (else fixed by conjugation, contradicting `j1 ≠ j0`)
  have hζ_not_root : ∀ m : ℕ, 0 < m → (γ j1) ^ m ≠ 1 := fun m hm hr =>
    hj10 (fixed_unique hnd (conj_eq_of_root_of_unity hnd hcc hm hr) hfix0)
  -- Express `domEval α z` on `Fin 3` as `(α j0 * z j0).re + (α j1 * z j1 + α j2 * z j2).re`
  have hsum3 : ∀ z : Fin 3 → ℂ, domEval α z =
      (α j0 * z j0).re + (α j1 * z j1).re + (α j2 * z j2).re := by
    intro z
    have hperm : (Finset.univ : Finset (Fin 3)) = {j0, j1, j2} := by
      ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact hall k
    unfold domEval
    rw [hperm, Finset.sum_insert (by simp [hj10.symm, hj20.symm]),
      Finset.sum_insert (by simp [hj12]), Finset.sum_singleton]
    simp [Complex.add_re, add_assoc]
  -- Helper: for any `c_sign ∈ {1, -1}` and `w` on `S¹`, if `γ j0 ^ (s * m + k) = c_sign` for all `m`
  -- with `s > 0`, then `z_target` (with `z j0 = c_sign`, `z j1 = w`, `z j2 = conj w`) lies in
  -- `domOrbitCoset γ s k`.
  have hreach : ∀ (s k : ℕ) (hs : 0 < s) (cs : ℂ)
      (hcs : ∀ m : ℕ, (γ j0) ^ (s * m + k) = cs) (w : ℂ) (hw : ‖w‖ = 1),
      ∃ z ∈ domOrbitCoset γ s k, z j0 = cs ∧ z j1 = w ∧ z j2 = starRingEnd ℂ w := by
    intro s k hs cs hcs w hw
    let zt : Fin 3 → ℂ := fun i =>
      if i = j0 then cs else if i = j1 then w else starRingEnd ℂ w
    refine ⟨zt, ?_, by simp [zt], by simp [zt, hj10], by simp [zt, hj20, hj12.symm]⟩
    rw [domOrbitCoset, Metric.mem_closure_iff]
    intro ε hε
    have hnorm_s : ‖(γ j1) ^ s‖ = 1 := by simp [norm_pow, hnd.1 j1]
    have hroot_s : ∀ m : ℕ, 0 < m → ((γ j1) ^ s) ^ m ≠ 1 := by
      intro m hm; rw [← pow_mul]; exact hζ_not_root (s * m) (Nat.mul_pos hs hm)
    have hnorm_tgt : ‖w * ((γ j1) ^ k)⁻¹‖ = 1 := by
      rw [norm_mul, hw, one_mul, norm_inv, norm_pow, hnd.1 j1, one_pow, inv_one]
    obtain ⟨m, hm⟩ := dense_powers_on_unit_circle hnorm_s hroot_s (w * ((γ j1) ^ k)⁻¹) hnorm_tgt ε hε
    refine ⟨fun i => (γ i) ^ (s * m + k), ⟨m, rfl⟩, ?_⟩
    have hne1 : (γ j1) ^ k ≠ 0 := by
      intro h0; have : ‖(γ j1) ^ k‖ = 1 := by simp [norm_pow, hnd.1 j1]
      rw [h0, norm_zero] at this; norm_num at this
    have hdist1 : ‖w - (γ j1) ^ (s * m + k)‖ < ε := by
      have hfac : (γ j1) ^ (s * m + k) - w = (γ j1) ^ k * (((γ j1) ^ s) ^ m - w * ((γ j1) ^ k)⁻¹) := by
        rw [mul_sub, ← pow_mul, ← pow_add, add_comm k, mul_comm ((γ j1) ^ k), mul_assoc,
          inv_mul_cancel₀ hne1, mul_one]
      rw [norm_sub_rev, hfac, norm_mul, norm_pow, hnd.1 j1, one_pow, one_mul]
      exact hm
    rw [dist_pi_lt_iff hε]
    intro i
    rcases hall i with rfl | rfl | rfl
    · simp [zt, hcs m, hε]
    · simp only [zt, hj10, ↓reduceIte, dist_eq_norm]; exact hdist1
    · simp only [zt, hj20, hj12.symm, ↓reduceIte, dist_eq_norm, hγ2, ← map_pow]
      rw [show starRingEnd ℂ w - starRingEnd ℂ ((γ j1) ^ (s * m + k)) =
          starRingEnd ℂ (w - (γ j1) ^ (s * m + k)) by simp, Complex.norm_conj]
      exact hdist1
  -- Pick `wmin := -(star (α j1)) / ‖α j1‖` (unit circle, makes `Re(α j1 * wmin) = -‖α j1‖`)
  have hα1_ne : α j1 ≠ 0 := hcc.1 j1
  have hα1_pos : 0 < ‖α j1‖ := norm_pos_iff.mpr hα1_ne
  set wmin : ℂ := -(starRingEnd ℂ (α j1)) / (‖α j1‖ : ℂ)
  have hwmin_norm : ‖wmin‖ = 1 := by
    simp only [wmin, norm_div, norm_neg, Complex.norm_conj, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hα1_pos, div_self hα1_pos.ne']
  have hα1_wmin : (α j1 * wmin).re = -‖α j1‖ := by
    have hmul : α j1 * wmin = -((‖α j1‖ : ℂ)) := by
      simp only [wmin, mul_div_assoc', mul_neg, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hne : (‖α j1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα1_pos.ne'
      rw [neg_div, Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ hne]
    rw [hmul, Complex.neg_re, Complex.ofReal_re]
  -- Now split on `γ j0 = 1` vs `γ j0 = -1` and parity of `q0`:
  have heval_pair : ∀ w : ℂ,
      (α j1 * w).re + (α j2 * starRingEnd ℂ w).re = 2 * (α j1 * w).re := by
    intro w; rw [hα2, ← map_mul, Complex.conj_re]; ring
  rcases eq_one_or_neg_one_of_conj_eq (hnd.1 j0) hfix0 with hγ0_1 | hγ0_m1
  · -- `γ j0 = 1`: every orbit coset has `z j0 = 1`
    obtain ⟨z, hz, hz0, hz1, hz2⟩ := hreach q0 a hq0 1 (fun m => by rw [hγ0_1, one_pow]) wmin hwmin_norm
    have hgt : 0 < domEval α z := hpos z hz
    rw [hsum3, add_assoc, hz1, hz2, heval_pair wmin, hz0, mul_one, hα1_wmin] at hgt
    have hclosed : IsClosed {z' : Fin 3 → ℂ | (α j0).re - 2 * ‖α j1‖ ≤ domEval α z'} :=
      isClosed_le continuous_const (continuous_domEval α)
    have hsub : Set.range (fun m : ℕ => fun i : Fin 3 => (γ i) ^ (q0 * m + b)) ⊆
        {z' : Fin 3 → ℂ | (α j0).re - 2 * ‖α j1‖ ≤ domEval α z'} := by
      rintro _ ⟨m, rfl⟩
      simp only [Set.mem_ofPred_eq, hsum3, add_assoc]
      have hz2' : (γ j2) ^ (q0 * m + b) = starRingEnd ℂ ((γ j1) ^ (q0 * m + b)) := by
        rw [hγ2, map_pow]
      rw [hz2', heval_pair _, hγ0_1, one_pow, mul_one]
      have hre : -‖α j1‖ ≤ (α j1 * (γ j1) ^ (q0 * m + b)).re := by
        have h1 := Complex.abs_re_le_norm (α j1 * (γ j1) ^ (q0 * m + b))
        rw [norm_mul, norm_pow, hnd.1 j1, one_pow, mul_one] at h1
        linarith [(abs_le.mp h1).1]
      linarith
    rcases hzero with ⟨⟨z1, hz1, hle⟩, -⟩
    have hlb : (α j0).re - 2 * ‖α j1‖ ≤ domEval α z1 := closure_minimal hsub hclosed hz1
    linarith
  · -- `γ j0 = -1`: split on parity of `q0`
    rcases Nat.even_or_odd q0 with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · -- `q0 = t + t` even: `(-1)^((t+t)*m + k) = (-1)^k`
      have hpow_even : ∀ k m : ℕ, (γ j0) ^ ((t + t) * m + k) = (-1 : ℂ) ^ k := fun k m => by
        rw [hγ0_m1, pow_add, show (t + t) * m = 2 * (t * m) by ring, pow_mul, neg_one_sq, one_pow, one_mul]
      obtain ⟨z, hz, hz0, hz1, hz2⟩ := hreach (t + t) a hq0 ((-1 : ℂ) ^ a) (hpow_even a) wmin hwmin_norm
      have hgt : 0 < domEval α z := hpos z hz
      rw [hsum3, add_assoc, hz1, hz2, heval_pair wmin, hz0, hα1_wmin] at hgt
      have hpm1 : ∀ n : ℕ, (-1 : ℂ) ^ n = 1 ∨ (-1 : ℂ) ^ n = -1 := fun n => by
        rcases Nat.even_or_odd n with ⟨u, rfl⟩ | ⟨u, rfl⟩
        · left; rw [show u + u = 2 * u by omega, pow_mul, neg_one_sq, one_pow]
        · right; rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
      have hpm : ((-1 : ℂ) ^ a = 1 ∨ (-1 : ℂ) ^ a = -1) ∧ ((-1 : ℂ) ^ b = 1 ∨ (-1 : ℂ) ^ b = -1) :=
        ⟨hpm1 a, hpm1 b⟩
      by_cases hab : (-1 : ℂ) ^ b = (-1 : ℂ) ^ a
      · have hclosed : IsClosed {z' : Fin 3 → ℂ | (α j0 * (-1 : ℂ) ^ a).re - 2 * ‖α j1‖ ≤ domEval α z'} :=
          isClosed_le continuous_const (continuous_domEval α)
        have hsub : Set.range (fun m : ℕ => fun i : Fin 3 => (γ i) ^ ((t + t) * m + b)) ⊆
            {z' : Fin 3 → ℂ | (α j0 * (-1 : ℂ) ^ a).re - 2 * ‖α j1‖ ≤ domEval α z'} := by
          rintro _ ⟨m, rfl⟩
          simp only [Set.mem_ofPred_eq, hsum3, add_assoc]
          have hz2' : (γ j2) ^ ((t + t) * m + b) = starRingEnd ℂ ((γ j1) ^ ((t + t) * m + b)) := by
            rw [hγ2, map_pow]
          rw [hz2', heval_pair _, hpow_even b m, hab]
          have hre : -‖α j1‖ ≤ (α j1 * (γ j1) ^ ((t + t) * m + b)).re := by
            have h1 := Complex.abs_re_le_norm (α j1 * (γ j1) ^ ((t + t) * m + b))
            rw [norm_mul, norm_pow, hnd.1 j1, one_pow, mul_one] at h1
            linarith [(abs_le.mp h1).1]
          linarith
        rcases hzero with ⟨⟨z1, hz1, hle⟩, -⟩
        have hlb : (α j0 * (-1 : ℂ) ^ a).re - 2 * ‖α j1‖ ≤ domEval α z1 :=
          closure_minimal hsub hclosed hz1
        linarith
      · have hneg : (-1 : ℂ) ^ b = -((-1 : ℂ) ^ a) := by
          rcases hpm.1 with ha1 | ha2 <;> rcases hpm.2 with hb1 | hb2 <;> simp_all
        have hclosed : IsClosed {z' : Fin 3 → ℂ | domEval α z' ≤ -(α j0 * (-1 : ℂ) ^ a).re + 2 * ‖α j1‖} :=
          isClosed_le (continuous_domEval α) continuous_const
        have hsub : Set.range (fun m : ℕ => fun i : Fin 3 => (γ i) ^ ((t + t) * m + b)) ⊆
            {z' : Fin 3 → ℂ | domEval α z' ≤ -(α j0 * (-1 : ℂ) ^ a).re + 2 * ‖α j1‖} := by
          rintro _ ⟨m, rfl⟩
          simp only [Set.mem_ofPred_eq, hsum3, add_assoc]
          have hz2' : (γ j2) ^ ((t + t) * m + b) = starRingEnd ℂ ((γ j1) ^ ((t + t) * m + b)) := by
            rw [hγ2, map_pow]
          rw [hz2', heval_pair _, hpow_even b m, hneg, mul_neg, Complex.neg_re]
          have hre : (α j1 * (γ j1) ^ ((t + t) * m + b)).re ≤ ‖α j1‖ := by
            have h1 := Complex.re_le_norm (α j1 * (γ j1) ^ ((t + t) * m + b))
            rwa [norm_mul, norm_pow, hnd.1 j1, one_pow, mul_one] at h1
          linarith
        rcases hzero with ⟨-, ⟨z2, hz2, hgt2⟩⟩
        have hub : domEval α z2 ≤ -(α j0 * (-1 : ℂ) ^ a).re + 2 * ‖α j1‖ :=
          closure_minimal hsub hclosed hz2
        linarith
    · -- `q0 = 2 * t + 1` odd: even `m = 2u` gives `(-1)^a`, odd `m = 2u + 1` gives `-(-1)^a`!
      have hsub_even : domOrbitCoset γ (2 * (2 * t + 1)) a ⊆ domOrbitCoset γ (2 * t + 1) a := by
        refine closure_mono ?_
        rintro _ ⟨u, rfl⟩
        exact ⟨2 * u, by funext i; dsimp only; rw [show (2 * t + 1) * (2 * u) + a = 2 * (2 * t + 1) * u + a by ring]⟩
      have hsub_odd : domOrbitCoset γ (2 * (2 * t + 1)) (a + (2 * t + 1)) ⊆ domOrbitCoset γ (2 * t + 1) a := by
        refine closure_mono ?_
        rintro _ ⟨u, rfl⟩
        exact ⟨2 * u + 1, by funext i; dsimp only; rw [show (2 * t + 1) * (2 * u + 1) + a = 2 * (2 * t + 1) * u + (a + (2 * t + 1)) by ring]⟩
      obtain ⟨ze, hze, hze0, hze1, hze2⟩ := hreach (2 * (2 * t + 1)) a (by omega) ((-1 : ℂ) ^ a)
        (fun u => by rw [hγ0_m1, pow_add, show 2 * (2 * t + 1) * u = 2 * ((2 * t + 1) * u) by ring,
          pow_mul, neg_one_sq, one_pow, one_mul]) wmin hwmin_norm
      obtain ⟨zo, hzo, hzo0, hzo1, hzo2⟩ := hreach (2 * (2 * t + 1)) (a + (2 * t + 1)) (by omega)
        (-((-1 : ℂ) ^ a))
        (fun u => by
          rw [hγ0_m1, pow_add, show 2 * (2 * t + 1) * u = 2 * ((2 * t + 1) * u) by ring,
            pow_mul, neg_one_sq, one_pow, one_mul, pow_add, pow_succ, pow_mul, neg_one_sq,
            one_pow, one_mul, mul_neg, mul_one]) wmin hwmin_norm
      have hge := hpos ze (hsub_even hze)
      have hgo := hpos zo (hsub_odd hzo)
      rw [hsum3, add_assoc, hze1, hze2, heval_pair wmin, hze0, hα1_wmin] at hge
      rw [hsum3, add_assoc, hzo1, hzo2, heval_pair wmin, hzo0, hα1_wmin, mul_neg, Complex.neg_re] at hgo
      linarith

/-- **Lemma 8.2 (Proposition 1.4(1) minimality).** No non-degenerate, conjugate-closed dominant
system with `r ≤ 4` roots has both a positive and a zero-reaching component. -/
theorem lemma_8_2_minimal_order (r : ℕ) (hr : r ≤ 4) (γ α : Fin r → ℂ)
    (hnd : NonDegenerateDom γ) (hcc : ConjClosedDom γ α) (q0 : ℕ) (hq0 : 0 < q0) (a b : ℕ) :
    ¬ (IsPosComponent α (domOrbitCoset γ q0 a) ∧ IsZeroReachingComponent α (domOrbitCoset γ q0 b)) := by
  match r with
  | 0 => exact fun ⟨hp, _⟩ => even_not_isPosComponent ⟨0, rfl⟩ hnd hcc hq0 a hp
  | 1 => exact r1_not_mixed hnd hcc hq0 a b
  | 2 => exact fun ⟨hp, _⟩ => even_not_isPosComponent ⟨1, rfl⟩ hnd hcc hq0 a hp
  | 3 => exact r3_not_mixed hnd hcc hq0 a b
  | 4 => exact fun ⟨hp, _⟩ => even_not_isPosComponent ⟨2, rfl⟩ hnd hcc hq0 a hp
  | n + 5 => omega

end RecurrenceMSO
