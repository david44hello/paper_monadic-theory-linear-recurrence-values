/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import RecurrenceMSO.Defs.Torus
public import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Group.Integral

/-! # Equidistribution of translations of a torus -/

@[expose] public section

noncomputable section

namespace RecurrenceMSO

open Filter MeasureTheory UnitAddTorus
open scoped Topology BigOperators

variable {D : ℕ}

private local instance unitCircleProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) := by
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  simpa using (inferInstance : IsProbabilityMeasure (@AddCircle.haarAddCircle 1 _))

/-- A nonzero integral multiple of a totally irrational rotation is totally irrational. -/
theorem IsIrrationalRotation.zsmul {θ : Torus D} (hθ : IsIrrationalRotation θ)
    {q : ℤ} (hq : q ≠ 0) : IsIrrationalRotation (q • θ) := by
  intro m hm
  have hmq : (fun i => m i * q) ≠ 0 := by
    intro h
    apply hm
    funext i
    exact (mul_eq_zero.mp (congrFun h i)).resolve_right hq
  simpa only [Pi.smul_apply, mul_zsmul] using hθ _ hmq

/-- A progression with positive step divisible by the component period is still irrational. -/
theorem IsIrrationalRotation.of_dvd {θ : Torus D} {q T : ℕ}
    (hθ : IsIrrationalRotation ((q : ℤ) • θ)) (hT : 0 < T) (hqT : q ∣ T) :
    IsIrrationalRotation ((T : ℤ) • θ) := by
  obtain ⟨k, rfl⟩ := hqT
  have hk : (k : ℤ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_left hT).ne'
  simpa only [← mul_zsmul, Nat.cast_mul, mul_comm (k : ℤ)] using hθ.zsmul hk

private lemma toCircle_sum {ι : Type*} (s : Finset ι) (u : ι → UnitAddCircle) :
    AddCircle.toCircle (∑ i ∈ s, u i) = ∏ i ∈ s, AddCircle.toCircle (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, AddCircle.toCircle_add, ih]

private lemma monomial_phase (m : Fin D → ℤ) (x : Torus D) :
    mFourier m x = (AddCircle.toCircle (∑ i, m i • x i) : ℂ) := by
  simp only [mFourier, ContinuousMap.coe_mk, fourier_apply, toCircle_sum]
  exact (map_prod Circle.coeHom _ _).symm

private lemma monomial_add (m : Fin D → ℤ) (x y : Torus D) :
    mFourier m (x + y) = mFourier m x * mFourier m y := by
  simp [monomial_phase, Pi.add_apply, Finset.sum_add_distrib, AddCircle.toCircle_add]

private lemma monomial_nsmul (m : Fin D → ℤ) (θ : Torus D) (k : ℕ) :
    mFourier m (k • θ) = mFourier m θ ^ k := by
  induction k with
  | zero => simp [monomial_phase]
  | succ k ih => rw [succ_nsmul, monomial_add, ih, pow_succ]

private lemma monomial_ne_one {m : Fin D → ℤ} {θ : Torus D} (hθ : IsIrrationalRotation θ)
    (hm : m ≠ 0) : mFourier m θ ≠ 1 := by
  rw [monomial_phase]
  intro h
  apply hθ m hm
  apply AddCircle.injective_toCircle one_ne_zero
  apply Subtype.ext
  simpa using h

private lemma geom_mean_zero {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, z ^ k) atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ (tendsto_const_div_atTop_nhds_zero_nat (2 / ‖z - 1‖))
  filter_upwards with N
  rw [norm_mul, norm_inv, Complex.norm_natCast, geom_sum_eq hne, norm_div]
  have h := norm_sub_le (z ^ N) (1 : ℂ)
  rw [norm_pow, hz, one_pow, norm_one] at h
  calc
    (N : ℝ)⁻¹ * (‖z ^ N - 1‖ / ‖z - 1‖) ≤ (N : ℝ)⁻¹ * (2 / ‖z - 1‖) := by
      gcongr
      linarith
    _ = _ := by ring

private lemma monomial_integral_eq_zero {m : Fin D → ℤ} {θ : Torus D}
    (hθ : IsIrrationalRotation θ) (hm : m ≠ 0) :
    (∫ x : Torus D, mFourier m x) = 0 := by
  have h := integral_add_right_eq_self (μ := (volume : Measure (Torus D))) (mFourier m) θ
  simp_rw [monomial_add] at h
  rw [integral_mul_const] at h
  exact (mul_eq_zero.mp (show (∫ x : Torus D, mFourier m x) * (mFourier m θ - 1) = 0 by
    rw [mul_sub, h, mul_one, sub_self])).resolve_right (sub_ne_zero.mpr (monomial_ne_one hθ hm))


private def orbitMean (u : ℕ → Torus D) (N : ℕ) (f : C(Torus D, ℂ)) : ℂ :=
  (N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, f (u k)

private lemma orbitMean_monomial (x θ : Torus D) (hθ : IsIrrationalRotation θ)
    (m : Fin D → ℤ) :
    Tendsto (fun N => orbitMean (fun k => x + k • θ) N (mFourier m)) atTop
      (𝓝 (∫ y : Torus D, mFourier m y)) := by
  by_cases hm : m = 0
  · subst m
    simp only [mFourier_zero, ContinuousMap.one_apply, integral_const, probReal_univ,
      one_smul]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    simp [orbitMean, Nat.ne_of_gt hN]
  · rw [monomial_integral_eq_zero hθ hm]
    have hn : ‖mFourier m θ‖ = 1 := by rw [monomial_phase, Circle.norm_coe]
    have h := (geom_mean_zero hn (monomial_ne_one hθ hm)).const_mul (mFourier m x)
    simpa only [mul_zero] using h.congr fun N => by
      simp only [orbitMean, monomial_add, monomial_nsmul, ← Finset.mul_sum]
      ring

private lemma cmIntegrable (f : C(Torus D, ℂ)) : Integrable f :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma orbitMean_bound (u : ℕ → Torus D) (N : ℕ) (f : C(Torus D, ℂ)) :
    ‖orbitMean u N f‖ ≤ ‖f‖ := by
  by_cases hN : N = 0
  · simp [orbitMean, hN]
  rw [orbitMean, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    (N : ℝ)⁻¹ * ‖∑ k ∈ Finset.range N, f (u k)‖
      ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ‖f‖ := by
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => f.norm_coe_le_norm (u k))
    _ = ‖f‖ := by simp [hN]

private lemma integral_bound (f : C(Torus D, ℂ)) : ‖∫ y, f y‖ ≤ ‖f‖ := by
  simpa using norm_integral_le_of_norm_le_const
    (μ := (volume : Measure (Torus D))) (Filter.Eventually.of_forall f.norm_coe_le_norm)

/-- The orbit of a totally irrational rotation integrates every continuous test function
against normalized Haar measure, from any initial point. -/
theorem weyl_continuous (x θ : Torus D) (hθ : IsIrrationalRotation θ) (f : C(Torus D, ℂ)) :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, f (x + k • θ))
      atTop (𝓝 (∫ y, f y)) := by
  let u := fun k : ℕ => x + k • θ
  let P := fun g : C(Torus D, ℂ) =>
    Tendsto (fun N => orbitMean u N g) atTop (𝓝 (∫ y, g y))
  have hspan : ∀ g ∈ Submodule.span ℂ (Set.range (mFourier (d := Fin D))), P g := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨m, rfl⟩ := hg
      exact orbitMean_monomial x θ hθ m
    | zero => simp [P, orbitMean]
    | add a b _ _ ha hb =>
      simpa [P, orbitMean, Finset.sum_add_distrib, mul_add, integral_add (cmIntegrable a)
        (cmIntegrable b)] using (show P a from ha).add (show P b from hb)
    | smul c a _ ha =>
      simpa [P, orbitMean, ← Finset.mul_sum, integral_const_mul, mul_left_comm, smul_eq_mul]
        using (show P a from ha).const_mul c
  have hd : f ∈ closure (Submodule.span ℂ (Set.range (mFourier (d := Fin D))) : Set _) := by
    change f ∈ (Submodule.span ℂ (Set.range (mFourier (d := Fin D)))).topologicalClosure
    rw [span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  change P f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hd (ε / 3) (by positivity)
  have hgn := Metric.tendsto_nhds.mp (hspan g hg) (ε / 3) (by positivity)
  filter_upwards [hgn] with N hN
  have hA : dist (orbitMean u N f) (orbitMean u N g) ≤ dist f g := by
    simpa [dist_eq_norm, orbitMean, Finset.sum_sub_distrib, mul_sub] using orbitMean_bound u N (f-g)
  have hB : dist (∫ y, g y) (∫ y, f y) ≤ dist f g := by
    rw [dist_comm, dist_eq_norm, dist_eq_norm]
    simpa [integral_sub (cmIntegrable f) (cmIntegrable g)] using integral_bound (f-g)
  have htri := dist_triangle4 (orbitMean u N f) (orbitMean u N g) (∫ y, g y) (∫ y, f y)
  linarith

/-- The real-test-function form of torus equidistribution. -/
theorem weyl_continuous_real (x θ : Torus D) (hθ : IsIrrationalRotation θ)
    (f : C(Torus D, ℝ)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, f (x + k • θ))
      atTop (𝓝 (∫ y, f y)) := by
  let g : C(Torus D, ℂ) := ⟨fun y => (f y : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hc := weyl_continuous x θ hθ g
  change Tendsto _ _ (𝓝 (∫ y, (f y : ℂ))) at hc
  rw [integral_complex_ofReal] at hc
  have h := Complex.continuous_re.continuousAt.tendsto.comp hc
  simpa [g, Function.comp_def, ← Complex.ofReal_sum, ← Complex.ofReal_natCast,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul] using h

end RecurrenceMSO
