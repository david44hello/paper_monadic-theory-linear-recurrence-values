/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import RecurrenceMSO.Defs.Torus
public import RecurrenceMSO.Torus.Weyl

/-!
# Lemma 5.8(2): Finiteness and Cardinality Bound on Resonant Shifts `H_bad(V₀)`

Formalizes Lemma 5.8(2) (`lem:stabilizer`, `body_B.tex:575`, `appendix_B_lemmas.tex:77`)
unconditionally in arbitrary torus dimension `D`:
if `q0 • θ₀` is a totally irrational rotation on `Torus D`, `H₀` is a proper closed subgroup of
`Torus D`, and `t₁, …, t_s ∈ Torus D` are coset representatives, then the set of resonant integer
shifts
`H_bad = {h : ℤ | ∃ j : Fin s, h • θ₀ - t j ∈ H₀}`
is finite of cardinality at most `s * q0`.
-/

@[expose] public section

namespace RecurrenceMSO

open MeasureTheory Filter Topology

/-- Helper: positive integer multiples of a totally irrational rotation remain totally irrational. -/
lemma irrational_pos_zsmul {D : ℕ} {θ : Torus D} (hθ : IsIrrationalRotation θ)
    {k : ℕ} (hk : 0 < k) : IsIrrationalRotation ((k : ℤ) • θ) := by
  intro m hm
  have hkm : (fun i => (k : ℤ) * m i) ≠ 0 := by
    intro h0
    apply hm; funext i
    have hi := congr_fun h0 i
    dsimp only [Pi.zero_apply] at hi
    rcases mul_eq_zero.mp hi with hk0 | hmi
    · exact absurd hk0 (Int.natCast_ne_zero.mpr hk.ne')
    · exact hmi
  have hsum : (∑ i : Fin D, m i • ((k : ℤ) • θ) i) =
      ∑ i : Fin D, ((k : ℤ) * m i) • θ i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, mul_comm (k : ℤ) (m i), mul_zsmul]
  rw [hsum]
  exact hθ _ hkm

/-- Helper: under a totally irrational rotation `θ` on `Torus D`, the forward orbit `{k • θ : k ∈ ℕ}`
is dense in `Torus D`. -/
lemma dense_nat_orbit_of_irrational {D : ℕ} {θ : Torus D} (hθ : IsIrrationalRotation θ) :
    Dense (Set.range fun k : ℕ => k • θ) := by
  rw [Metric.dense_iff]
  intro x r hr
  let g : C(Torus D, ℝ) :=
    ⟨fun y => max 0 (r - dist y x),
      continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))⟩
  have hg_nonneg : ∀ y, 0 ≤ g y := fun y => le_max_left _ _
  have hint_pos : 0 < ∫ y : Torus D, g y ∂volume := by
    have hball_pos : 0 < volume (Metric.ball x (r / 2)) :=
      Metric.measure_ball_pos volume x (by linarith)
    have hball_fin : volume (Metric.ball x (r / 2)) ≠ ⊤ := measure_ne_top volume _
    have hball_real : 0 < (volume (Metric.ball x (r / 2))).toReal :=
      ENNReal.toReal_pos hball_pos.ne' hball_fin
    let h_ind : Torus D → ℝ := (Metric.ball x (r / 2)).indicator (fun _ => r / 2)
    have hle : ∀ y, h_ind y ≤ g y := by
      intro y
      by_cases hy : y ∈ Metric.ball x (r / 2)
      · simp only [h_ind, Set.indicator_of_mem hy]
        have hd : dist y x < r / 2 := Metric.mem_ball.mp hy
        exact le_trans (by linarith) (le_max_right 0 (r - dist y x))
      · simp only [h_ind, Set.indicator_of_notMem hy]
        exact hg_nonneg y
    have hind_int : Integrable h_ind volume :=
      (integrable_const (r / 2)).indicator Metric.isOpen_ball.measurableSet
    have hg_int : Integrable (fun y => g y) volume :=
      g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_le := integral_mono hind_int hg_int hle
    have hind_val : ∫ y : Torus D, h_ind y ∂volume = (r / 2) * (volume (Metric.ball x (r / 2))).toReal := by
      rw [integral_indicator Metric.isOpen_ball.measurableSet]
      simp [Measure.real, mul_comm]
    rw [hind_val] at hint_le
    nlinarith
  have hweyl := weyl_continuous_real (0 : Torus D) θ hθ g
  have hev := (hweyl.eventually (lt_mem_nhds hint_pos)).and (eventually_ge_atTop 1)
  obtain ⟨N, hN_pos, _hN1⟩ := hev.exists
  have hsum_pos : 0 < ∑ k ∈ Finset.range N, g (k • θ) := by
    have h1 : 0 < ((N : ℝ)⁻¹) * ∑ k ∈ Finset.range N, g (0 + k • θ) := hN_pos
    have h2 := pos_of_mul_pos_right h1 (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹)
    simpa [zero_add] using h2
  have hex : ∃ k ∈ Finset.range N, 0 < g (k • θ) := by
    by_contra hno; push Not at hno
    have hle0 : ∑ k ∈ Finset.range N, g (k • θ) ≤ 0 :=
      Finset.sum_nonpos fun k hk => hno k hk
    linarith
  rcases hex with ⟨k, _, hk⟩
  refine ⟨k • θ, ?_, ⟨k, rfl⟩⟩
  rw [Metric.mem_ball]
  by_contra hge; push Not at hge
  have h0 : g (k • θ) = 0 := max_eq_left (by linarith)
  linarith

/-- **Lemma 5.8(2) (`lem:stabilizer`, `body_B.tex:575`, `appendix_B_lemmas.tex:77`).**
For any proper closed subgroup `H₀ ⊊ Torus D` and `s` coset representatives `ts : Fin s → Torus D`,
the set `H_bad = {h : ℤ | ∃ j : Fin s, h • θ₀ - ts j ∈ H₀}` is finite with `|H_bad| ≤ s * q0`. -/
theorem lem_5_8_stabilizer_card {D q0 s : ℕ} (hq0 : 0 < q0)
    {θ₀ : Torus D} (hθ : IsIrrationalRotation ((q0 : ℤ) • θ₀))
    (H₀ : AddSubgroup (Torus D)) (hH₀_closed : IsClosed (H₀ : Set (Torus D)))
    (hH₀_proper : (H₀ : Set (Torus D)) ≠ Set.univ)
    (ts : Fin s → Torus D) :
    let Hbad : Set ℤ := {h : ℤ | ∃ j : Fin s, h • θ₀ - ts j ∈ H₀}
    Hbad.Finite ∧ Hbad.ncard ≤ s * q0 := by
  classical
  intro Hbad
  have hnot_mem : ∀ m : ℤ, m ≠ 0 → m • ((q0 : ℤ) • θ₀) ∉ H₀ := by
    intro m hm hmem
    have habs_pos : 0 < m.natAbs := Int.natAbs_pos.mpr hm
    have hmem_abs : ((m.natAbs : ℕ) : ℤ) • ((q0 : ℤ) • θ₀) ∈ H₀ := by
      rcases Int.natAbs_eq m with hpos | hneg
      · rwa [← hpos]
      · have hneg' : ((m.natAbs : ℕ) : ℤ) = -m := by linarith
        rw [hneg', neg_zsmul]
        exact H₀.neg_mem hmem
    have hirr_m : IsIrrationalRotation (((m.natAbs : ℕ) : ℤ) • ((q0 : ℤ) • θ₀)) :=
      irrational_pos_zsmul hθ habs_pos
    have hdense := dense_nat_orbit_of_irrational hirr_m
    have hsub : Set.range (fun k : ℕ => k • (((m.natAbs : ℕ) : ℤ) • ((q0 : ℤ) • θ₀))) ⊆
        (H₀ : Set (Torus D)) := by
      rintro _ ⟨k, rfl⟩
      exact H₀.nsmul_mem hmem_abs k
    have huniv : (Set.univ : Set (Torus D)) ⊆ (H₀ : Set (Torus D)) := by
      rw [← hdense.closure_eq]
      exact closure_minimal hsub hH₀_closed
    exact hH₀_proper (Set.eq_univ_of_univ_subset huniv)
  have hq0Z : (0 : ℤ) < (q0 : ℤ) := Int.natCast_pos.mpr hq0
  let φ : Hbad → Fin s × Fin q0 := fun h =>
    (h.2.choose,
      ⟨(h.1 % (q0 : ℤ)).toNat,
        (Int.toNat_lt (Int.emod_nonneg _ hq0Z.ne')).mpr (Int.emod_lt_of_pos _ hq0Z)⟩)
  have hφ_inj : Function.Injective φ := by
    intro h1 h2 heq
    have hj : h1.2.choose = h2.2.choose := congrArg Prod.fst heq
    have hmod_nat : (h1.1 % (q0 : ℤ)).toNat = (h2.1 % (q0 : ℤ)).toNat :=
      congrArg (fun p => p.2.1) heq
    have hmod : h1.1 % (q0 : ℤ) = h2.1 % (q0 : ℤ) := by
      have h1nn := Int.emod_nonneg h1.1 hq0Z.ne'
      have h2nn := Int.emod_nonneg h2.1 hq0Z.ne'
      omega
    have hdvd : (q0 : ℤ) ∣ (h1.1 - h2.1) := Int.ModEq.dvd hmod.symm
    rcases hdvd with ⟨m, hm⟩
    have hm1 : h1.1 • θ₀ - ts h1.2.choose ∈ H₀ := h1.2.choose_spec
    have hm2 : h2.1 • θ₀ - ts h1.2.choose ∈ H₀ := by rw [hj]; exact h2.2.choose_spec
    have hdiff : (h1.1 - h2.1) • θ₀ ∈ H₀ := by
      have hsub := H₀.sub_mem hm1 hm2
      have halg : (h1.1 • θ₀ - ts h1.2.choose) - (h2.1 • θ₀ - ts h1.2.choose) =
          (h1.1 - h2.1) • θ₀ := by
        rw [sub_zsmul]; abel
      rwa [halg] at hsub
    have hmul : m • ((q0 : ℤ) • θ₀) ∈ H₀ := by
      rwa [hm, mul_comm (q0 : ℤ) m, mul_zsmul] at hdiff
    have hm0 : m = 0 := by
      by_contra hne
      exact hnot_mem m hne hmul
    apply Subtype.ext
    rw [hm0, mul_zero] at hm
    exact sub_eq_zero.mp hm
  have hfin : Finite Hbad := Finite.of_injective φ hφ_inj
  have hHbad_fin : Hbad.Finite := Set.finite_coe_iff.mp hfin
  refine ⟨hHbad_fin, ?_⟩
  have hcard : Nat.card Hbad ≤ Nat.card (Fin s × Fin q0) :=
    Nat.card_le_card_of_injective φ hφ_inj
  rw [Nat.card_coe_set_eq, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fin, Fintype.card_fin] at hcard
  exact hcard

end RecurrenceMSO
