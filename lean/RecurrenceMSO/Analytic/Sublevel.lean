/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real
import RecurrenceMSO.Analytic.Directions
import RecurrenceMSO.Analytic.Slicing
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Uniform directional estimates for analytic functions on a closed ball

The range of restriction to the ball carries the supremum norm. Its unit sphere
is compact even if some nonzero members of the original space vanish on the ball.
-/

namespace RecurrenceMSO

open Set Metric MeasureTheory
open scoped Topology

variable {k : ℕ}

private def restrictToBall (B : Set (Fin k → ℝ)) (V : Submodule ℝ ((Fin k → ℝ) → ℝ))
    (ha : ∀ g ∈ V, AnalyticOnNhd ℝ g B) : V →ₗ[ℝ] C(B, ℝ) where
  toFun g := ⟨fun x ↦ g.val x, continuousOn_iff_continuous_domRestrict.mp
    (fun x hx ↦ (ha _ g.property x hx).continuousAt.continuousWithinAt)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def derivativeOnBall (B : Set (Fin k → ℝ)) (V : Submodule ℝ ((Fin k → ℝ) → ℝ))
    (ha : ∀ g ∈ V, AnalyticOnNhd ℝ g B) (v : Fin k → ℝ) (m : ℕ) : V →ₗ[ℝ] C(B, ℝ) where
  toFun g := ⟨fun x ↦ iteratedFDeriv ℝ m g.val x.val (fun _ ↦ v), by
    apply (continuousOn_iff_continuous_domRestrict (f := fun x ↦
      iteratedFDeriv ℝ m g.val x (fun _ ↦ v)) (s := B)).mp
    intro x hx
    have hc := (ha _ g.property x hx).contDiffAt.continuousAt_iteratedFDeriv
      (k := m) le_rfl
    exact ((continuous_eval_const (fun _ : Fin m ↦ v)).continuousAt.comp hc).continuousWithinAt⟩
  map_add' g h := by
    ext x
    change iteratedFDeriv ℝ m (g.val + h.val) x.val _ = _ + _
    rw [iteratedFDeriv_add_apply (ha _ g.property _ x.property).contDiffAt
      (ha _ h.property _ x.property).contDiffAt]
    rfl
  map_smul' a g := by
    ext x
    change iteratedFDeriv ℝ m (a • g.val) x.val _ = a • _
    rw [iteratedFDeriv_const_smul_apply (ha _ g.property _ x.property).contDiffAt]
    rfl

/-- A spatial ball, a direction and order for slicing, and a lower bound in units of the
supremum norm of the function on the original ball. -/
public structure SublevelChart (E : Type*) where
  center : E
  radius : ℝ
  direction : E
  order : ℕ
  lower : ℝ

/-- A single finite collection of balls and directions works for the entire family.
For each function the balls on which its indicated derivative is large cover the original ball. -/
public theorem exists_finite_sublevel_charts (x₀ : Fin k → ℝ) (r : ℝ) (hr : 0 < r)
    (V : Submodule ℝ ((Fin k → ℝ) → ℝ)) [Module.Finite ℝ V]
    (ha : ∀ g ∈ V, ∀ x ∈ closedBall x₀ r, AnalyticAt ℝ g x) :
    ∃ charts : Finset (SublevelChart (Fin k → ℝ)),
      (∀ a ∈ charts, 0 < a.radius ∧ 0 < a.lower) ∧
      ∀ g ∈ V, (∃ y ∈ closedBall x₀ r, g y ≠ 0) →
      ∀ x ∈ closedBall x₀ r, ∃ a ∈ charts, x ∈ closedBall a.center a.radius ∧
        ∀ z ∈ closedBall x₀ r ∩ closedBall a.center a.radius,
          a.lower * (⨆ y : closedBall x₀ r, |g y.val|) ≤
            |iteratedFDeriv ℝ a.order g z (fun _ ↦ a.direction)| := by
  classical
  let E := Fin k → ℝ
  let B := closedBall x₀ r
  let R := restrictToBall B V ha
  let W := R.range
  obtain ⟨L, hL⟩ := R.rangeRestrict.exists_rightInverse_of_surjective R.range_rangeRestrict
  have hright : Function.RightInverse L R.rangeRestrict := LinearMap.ext_iff.mp hL
  let P := (sphere (0 : W) 1) × B
  let D (v : E) (m : ℕ) := (derivativeOnBall B V ha v m).comp L
  have hcont (v : E) (m : ℕ) :
      Continuous (fun p : P ↦ (D v m p.1.val) p.2) :=
    continuous_eval.comp (((D v m).continuous_of_finiteDimensional.comp
      (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
  have hex (p : P) : ∃ (v : E) (m : ℕ), (D v m p.1.val) p.2 ≠ 0 := by
    have hn : p.1.val ≠ 0 := by
      have h := mem_sphere_zero_iff_norm.mp p.1.property
      rintro he
      simp [he] at h
    have hval : ∃ y : B, (L p.1.val).val y.val ≠ 0 := by
      by_contra! h
      apply hn
      rw [← hright p.1.val]
      apply Subtype.ext
      exact ContinuousMap.ext h
    obtain ⟨y, hy⟩ := hval
    obtain ⟨m, hm⟩ := exists_iteratedDeriv_chord_ne_zero (convex_closedBall x₀ r)
      (ha _ (L p.1.val).property) p.2.property y.property hy
    refine ⟨y.val - p.2.val, m, ?_⟩
    rw [iteratedDeriv_line_eq _ _ _ _ (by simpa using ha _ (L p.1.val).property _ p.2.property)] at hm
    change iteratedFDeriv ℝ m (L p.1.val).val p.2.val (fun _ ↦ y.val - p.2.val) ≠ 0
    simpa only [zero_smul, add_zero] using hm
  choose v m hne using hex
  let c (p : P) := |(D (v p) (m p) p.1.val) p.2| / 2
  have hc (p : P) : 0 < c p := half_pos (abs_pos.mpr (hne p))
  have hloc (p : P) : ∃ ε : ℝ, 0 < ε ∧ ∀ q : P, dist q p < ε →
      c p ≤ |(D (v p) (m p) q.1.val) q.2| := by
    have hnh := (isOpen_lt continuous_const (hcont (v p) (m p)).abs).mem_nhds
      (show c p < |(D (v p) (m p) p.1.val) p.2| from half_lt_self (abs_pos.mpr (hne p)))
    obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.mp hnh
    exact ⟨ε, hε, fun q hq ↦ (hs hq).le⟩
  choose ε hε hlocal using hloc
  obtain ⟨T, hT⟩ := CompactSpace.elim_nhds_subcover (fun p : P ↦ ball p (ε p / 2))
    (fun p ↦ ball_mem_nhds p (half_pos (hε p)))
  let chart (p : P) : SublevelChart E := ⟨p.2.val, ε p / 2, v p, m p, c p⟩
  refine ⟨T.image chart, ?_, ?_⟩
  · intro a ha'
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ha'
    exact ⟨half_pos (hε p), hc p⟩
  intro g hg hg' x hx
  let w : W := R.rangeRestrict ⟨g, hg⟩
  have hn : w ≠ 0 := by
    obtain ⟨y, hy, hgy⟩ := hg'
    exact fun h ↦ hgy (congrArg (fun u : W ↦ u.val ⟨y, hy⟩) h)
  have hnorm : ‖w‖ = ⨆ y : closedBall x₀ r, |g y.val| := ContinuousMap.norm_eq_iSup_norm w.val
  let u := ‖w‖⁻¹ • w
  have hu : u ∈ sphere (0 : W) 1 := by
    simp [u, norm_smul]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (show w.val ≠ 0 from fun h ↦ hn (Subtype.ext h)))
  let q : P := (⟨u, hu⟩, ⟨x, hx⟩)
  have hmem : q ∈ ⋃ p ∈ T, ball p (ε p / 2) := by rw [hT]; trivial
  obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.mp hmem
  have hdist := max_lt_iff.mp (show max (dist q.1 p.1) (dist q.2 p.2) < ε p / 2 from hqp)
  refine ⟨chart p, Finset.mem_image_of_mem _ hp, hdist.2.le, ?_⟩
  intro z hz
  let q' : P := (q.1, ⟨z, hz.1⟩)
  have hnear : dist q' p < ε p := max_lt (hdist.1.trans (half_lt_self (hε p)))
    (lt_of_le_of_lt hz.2 (half_lt_self (hε p)))
  have hlow := hlocal p q' hnear
  have heq : EqOn (L w).val g B := fun z hz ↦
    congrArg (fun u : W ↦ u.val ⟨z, hz⟩) (hright w)
  have hud : UniqueDiffOn ℝ B := uniqueDiffOn_convex (convex_closedBall x₀ r)
    ⟨x₀, ball_subset_interior_closedBall (mem_ball_self hr)⟩
  have hjet : iteratedFDeriv ℝ (m p) (L w).val z = iteratedFDeriv ℝ (m p) g z := by
    rw [← iteratedFDerivWithin_eq_iteratedFDeriv hud (ha _ (L w).property _ hz.1).contDiffAt hz.1,
      ← iteratedFDerivWithin_eq_iteratedFDeriv hud (ha _ hg _ hz.1).contDiffAt hz.1]
    exact iteratedFDerivWithin_congr heq hz.1 _
  change c p ≤ |(D (v p) (m p) (‖w‖⁻¹ • w)) ⟨z, hz.1⟩| at hlow
  simp only [map_smul, ContinuousMap.smul_apply, smul_eq_mul, abs_mul, abs_inv,
    abs_of_nonneg (norm_nonneg w)] at hlow
  change c p ≤ ‖w‖⁻¹ * |iteratedFDeriv ℝ (m p) (L w).val z (fun _ ↦ v p)| at hlow
  rw [hjet, ← div_eq_inv_mul] at hlow
  exact hnorm ▸ (le_div_iff₀ (norm_pos_iff.mpr hn)).mp hlow

private theorem sublevel_chart_bound (x₀ : Fin k → ℝ) (r : ℝ) (a : SublevelChart (Fin k → ℝ))
    (hl : 0 < a.lower) {M : ℕ} (hM : 1 ≤ M) (hmM : a.order ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (g : (Fin k → ℝ) → ℝ), AnalyticOnNhd ℝ g (closedBall x₀ r) →
      ∀ s ζ : ℝ, 0 < s → 0 < ζ → ζ / s ≤ 1 →
      (∀ z ∈ closedBall x₀ r ∩ closedBall a.center a.radius, a.lower * s ≤
        |iteratedFDeriv ℝ a.order g z (fun _ ↦ a.direction)|) →
      volume.real {z ∈ closedBall x₀ r ∩ closedBall a.center a.radius | |g z| ≤ ζ} ≤
        K * (ζ / s) ^ (1 / (M : ℝ)) := by
  let B := closedBall x₀ r
  have Bfin : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
  have hMpos : 0 < (M : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hM)
  by_cases hm : a.order = 0
  · refine ⟨volume.real B / a.lower, div_nonneg measureReal_nonneg hl.le, ?_⟩
    intro g hg s ζ hs hζ hq hbound
    have hqpos := div_pos hζ hs
    by_cases hE : ({z ∈ B ∩ closedBall a.center a.radius | |g z| ≤ ζ} : Set _).Nonempty
    · obtain ⟨z, hz, hgz⟩ := hE
      have hle := hbound z hz
      have hzero (n : ℕ) (hn : n = 0) :
          iteratedFDeriv ℝ n g z (fun _ ↦ a.direction) = g z := by subst n; rfl
      rw [hzero a.order hm] at hle
      have hscale : a.lower ≤ ζ / s := (le_div_iff₀ hs).mpr (hle.trans hgz)
      have hpow : ζ / s ≤ (ζ / s) ^ (1 / (M : ℝ)) := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hqpos hq
          (show 1 / (M : ℝ) ≤ 1 from (div_le_one hMpos).mpr (by exact_mod_cast hM))
      calc
        _ ≤ volume.real B := measureReal_mono (fun z hz ↦ hz.1.1) Bfin
        _ = (volume.real B / a.lower) * a.lower := (div_mul_cancel₀ _ hl.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (hscale.trans hpow) (div_nonneg measureReal_nonneg hl.le)
    · rw [Set.not_nonempty_iff_eq_empty.mp hE]
      simp only [measureReal_empty]
      exact mul_nonneg (div_nonneg measureReal_nonneg hl.le) (Real.rpow_nonneg hqpos.le _)
  · obtain ⟨K, hK, hest⟩ := sublevel_compact_convex_measure
      ((isCompact_closedBall x₀ r).inter_right isClosed_closedBall)
      ((convex_closedBall x₀ r).inter (convex_closedBall a.center a.radius))
      a.direction (Nat.pos_of_ne_zero hm)
    let e := 1 / (a.order : ℝ)
    refine ⟨K / a.lower ^ e, div_nonneg hK (Real.rpow_nonneg hl.le _), ?_⟩
    intro g hg s ζ hs hζ hq hbound
    have hpow := Real.rpow_le_rpow_of_exponent_ge (div_pos hζ hs) hq
      (one_div_le_one_div_of_le (by exact_mod_cast Nat.pos_of_ne_zero hm)
        (show (a.order : ℝ) ≤ M by exact_mod_cast hmM))
    calc
      _ ≤ K * (ζ / (a.lower * s)) ^ e := by
        apply ENNReal.toReal_le_of_le_ofReal (mul_nonneg hK (Real.rpow_nonneg (by positivity) _))
        exact hest g (fun z hz ↦ hg z hz.1) _ ζ (mul_pos hl hs) hζ hbound
      _ = (K / a.lower ^ e) * (ζ / s) ^ e := by
        rw [show ζ / (a.lower * s) = (ζ / s) / a.lower by ring,
          Real.div_rpow (div_nonneg hζ.le hs.le) hl.le]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (div_nonneg hK (Real.rpow_nonneg hl.le _))

/-- Uniform power decay of the sublevel volume of a finite-dimensional analytic family.
All suprema and measures are taken on the closed ball from the statement. -/
public theorem lem_5_4_analytic_sublevel {k0 : ℕ} (hk0 : 1 ≤ k0)
    (x0 : Fin k0 → ℝ) (r : ℝ) (hr : 0 < r)
    (V : Submodule ℝ ((Fin k0 → ℝ) → ℝ)) [Module.Finite ℝ V]
    (hAnalytic : ∀ g ∈ V, ∀ x ∈ Metric.closedBall x0 r, AnalyticAt ℝ g x) :
    ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, 1 ≤ M ∧
      ∀ g ∈ V, (∃ x ∈ Metric.closedBall x0 r, g x ≠ 0) →
      ∀ ζ : ℝ, 0 < ζ →
        (volume {x ∈ Metric.closedBall x0 r | |g x| ≤ ζ}).toReal ≤
          C * (ζ / ⨆ x : Metric.closedBall x0 r, |g x.1|) ^ ((1 : ℝ) / (M : ℝ)) := by
  classical
  let B := closedBall x0 r
  obtain ⟨T, hT, hcov⟩ := exists_finite_sublevel_charts x0 r hr V hAnalytic
  let M := max k0 (T.sup SublevelChart.order)
  have hM : 1 ≤ M := hk0.trans (le_max_left ..)
  let domain (a : SublevelChart (Fin k0 → ℝ)) := B ∩ closedBall a.center a.radius
  have Bfin : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
  have localBound (a : T) := sublevel_chart_bound x0 r a.val (hT _ a.property).2 hM
    ((Finset.le_sup a.property).trans (le_max_right ..))
  choose K hK hlocal using localBound
  let total := ∑ a : T, K a
  have ht : 0 ≤ total := Finset.sum_nonneg fun a _ ↦ hK a
  let C := 1 + volume.real B + total
  have hB0 : 0 ≤ volume.real B := measureReal_nonneg
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, M, hM, ?_⟩
  intro g hg hne ζ hζ
  let s := ⨆ y : closedBall x0 r, |g y.val|
  let f := restrictToBall B V hAnalytic ⟨g, hg⟩
  have hs : 0 < s := by
    obtain ⟨y, hy, hgy⟩ := hne
    have h := (abs_pos.mpr hgy).trans_le (f.norm_coe_le_norm ⟨y, hy⟩)
    have hfs : ‖f‖ = s := ContinuousMap.norm_eq_iSup_norm f
    exact h.trans_eq hfs
  change volume.real {x ∈ B | |g x| ≤ ζ} ≤ C * (ζ / s) ^ (1 / (M : ℝ))
  by_cases hq : ζ / s ≤ 1
  · let active (a : T) := ∀ z ∈ domain a, a.val.lower * s ≤
        |iteratedFDeriv ℝ a.val.order g z (fun _ ↦ a.val.direction)|
    let piece (a : T) : Set (Fin k0 → ℝ) := if active a then {z ∈ domain a | |g z| ≤ ζ} else ∅
    have hcover : {x ∈ B | |g x| ≤ ζ} = ⋃ a : T, piece a := by
      ext x
      constructor
      · rintro ⟨hx, hgz⟩
        obtain ⟨a, haT, hxa, hactive⟩ := hcov g hg hne x hx
        exact mem_iUnion.mpr ⟨⟨a, haT⟩, by
          dsimp only [piece]
          rw [ite_eq_left (show active ⟨a, haT⟩ from hactive)]
          exact ⟨⟨hx, hxa⟩, hgz⟩⟩
      · intro hx
        obtain ⟨a, hx⟩ := mem_iUnion.mp hx
        dsimp only [piece] at hx
        split at hx
        · exact ⟨hx.1.1, hx.2⟩
        · contradiction
    have hpiece (a : T) : volume.real (piece a) ≤ K a * (ζ / s) ^ (1 / (M : ℝ)) := by
      dsimp only [piece]
      split
      · exact hlocal a g (hAnalytic g hg) s ζ hs hζ hq ‹active a›
      · simp only [measureReal_empty]
        exact mul_nonneg (hK a) (Real.rpow_nonneg (div_nonneg hζ.le hs.le) _)
    rw [hcover]
    calc
      _ ≤ ∑ a : T, volume.real (piece a) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ a : T, K a * (ζ / s) ^ (1 / (M : ℝ)) := Finset.sum_le_sum fun a _ ↦ hpiece a
      _ = total * (ζ / s) ^ (1 / (M : ℝ)) := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith)
        (Real.rpow_nonneg (div_nonneg hζ.le hs.le) _)
  · have hpow := Real.one_le_rpow (le_of_not_ge hq) (show 0 ≤ 1 / (M : ℝ) by positivity)
    calc
      _ ≤ volume.real B := measureReal_mono (fun x hx ↦ hx.1) Bfin
      _ ≤ C := by dsimp [C]; linarith
      _ ≤ _ := le_mul_of_one_le_right hC.le hpow

end RecurrenceMSO
