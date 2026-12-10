/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import RecurrenceMSO.Defs.Torus
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Sublevel bounds on a fundamental cube and decay of shifted slices -/

@[expose] public section

noncomputable section
namespace RecurrenceMSO

open Set MeasureTheory
variable {D q : ℕ}

/-- Lift a torus set to the closed unit cube. The half-open fundamental domain has full
mass for this computation, and enlarging to the closed cube gives an upper bound. -/
theorem torus_measure_le_cube (s : Set (Torus D)) (hs : MeasurableSet s) :
    volume s ≤ volume {z ∈ Metric.closedBall (fun _ : Fin D => (1/2 : ℝ)) (1/2) |
      (fun i => (z i : UnitAddCircle)) ∈ s} := by
  let box := Set.univ.pi fun _ : Fin D => Ioc (0 : ℝ) (0 + 1)
  let proj := fun (x : Fin D → ℝ) (i : Fin D) => (x i : UnitAddCircle)
  have hp : MeasurePreserving proj (volume.restrict box) volume := by
    change MeasurePreserving _ ((Measure.pi fun _ : Fin D => (volume : Measure ℝ)).restrict _) _
    rw [Measure.restrict_pi_pi]
    exact measurePreserving_pi _ _ fun _ => UnitAddCircle.measurePreserving_mk 0
  rw [← hp.measure_preimage hs.nullMeasurableSet, Measure.restrict_apply (hp.measurable hs)]
  apply measure_mono
  rintro z ⟨hz, hb⟩
  refine ⟨?_, hz⟩
  rw [closedBall_pi _ (by norm_num)]
  intro i _
  have hi := hb i (Set.mem_univ i)
  change 0 < z i ∧ z i ≤ 0 + 1 at hi
  rw [Real.closedBall_eq_Icc]
  constructor <;> linarith [hi.1, hi.2]

/-- Every torus point has a representative in the closed unit cube. -/
theorem exists_cube_lift (x : Torus D) :
    ∃ z ∈ Metric.closedBall (fun _ : Fin D => (1/2 : ℝ)) (1/2),
      (fun i => (z i : UnitAddCircle)) = x := by
  let z (i : Fin D) : ℝ := AddCircle.equivIoc 1 0 (x i)
  refine ⟨z, ?_, ?_⟩
  · rw [closedBall_pi _ (by norm_num)]
    intro i _
    rw [Real.closedBall_eq_Icc]
    have hi := (AddCircle.equivIoc 1 0 (x i)).property
    change 0 < z i ∧ z i ≤ 0 + 1 at hi
    constructor <;> linarith [hi.1, hi.2]
  · funext i
    exact AddCircle.coe_equivIoc

/-- Transfer a common-exponent estimate on the unit cube to a finite family on the
torus, absorbing each function's normalization into a single constant. -/
theorem sublevel_torus_of_bound_on_lifts {ι : Type*} [Fintype ι]
    (F : ι → Torus D → ℝ) (hc : ∀ a, Continuous (F a))
    (B : ι → ℝ) (hB : ∀ a, 0 ≤ B a) (C α : ℝ) (hC : 0 < C)
    (hbound : ∀ a (ζ : ℝ), 0 < ζ →
      (volume {z ∈ Metric.closedBall (fun _ : Fin D => (1/2 : ℝ)) (1/2) |
        |F a (fun i => (z i : UnitAddCircle))| ≤ ζ}).toReal ≤ C * (ζ / B a) ^ α) :
    ∃ L : ℝ, 0 < L ∧ ∀ a (ζ : ℝ), 0 < ζ →
      (volume {y | |F a y| ≤ ζ}).toReal ≤ L * ζ ^ α := by
  let K (a : ι) := C * (B a)⁻¹ ^ α
  have hK (a : ι) : 0 ≤ K a := mul_nonneg hC.le (Real.rpow_nonneg (inv_nonneg.mpr (hB a)) _)
  refine ⟨1 + ∑ a, K a, add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun a _ => hK a), ?_⟩
  intro a ζ hζ
  have hset := torus_measure_le_cube {y | |F a y| ≤ ζ}
    (isClosed_le (hc a).abs continuous_const).measurableSet
  have hfinite := (isCompact_closedBall (fun _ : Fin D => (1/2 : ℝ)) (1/2)).measure_lt_top
    (μ := volume)
  have hfin : volume {z ∈ Metric.closedBall (fun _ : Fin D => (1/2 : ℝ)) (1/2) |
      |F a (fun i => (z i : UnitAddCircle))| ≤ ζ} ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (fun _ hz => hz.1)) hfinite).ne
  refine ((ENNReal.toReal_mono hfin hset).trans (hbound a ζ hζ)).trans ?_
  have hle := Finset.single_le_sum (f := K) (fun i _ => hK i) (Finset.mem_univ a)
  rw [div_eq_mul_inv, Real.mul_rpow hζ.le (inv_nonneg.mpr (hB a))]
  calc
    _ = K a * ζ ^ α := by dsimp [K]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hζ.le _)

/-- A slice embeds by a translation into a sublevel set of the shifted component. -/
theorem slice_measure_le_sublevel (hq : 0 < q) {R β M : ℝ} (hR : 0 < R) (hβ : 0 < β)
    (θ : Torus D) (F : Fin q → Torus D → ℝ) (a : Fin q) (d : ℕ)
    (hM : ∀ x, F a x ≤ M) :
    volume (sliceSet hq R θ F a d 1 β) ≤
      volume {y | |F (shiftModFin hq a d) y| ≤ β * M / R ^ d} := by
  rw [← measure_preimage_add_right (volume : Measure (Torus D)) ((d : ℤ) • θ)
    {y | |F (shiftModFin hq a d) y| ≤ β * M / R ^ d}]
  apply measure_mono
  intro x hx
  obtain ⟨hpos, hlow, hhigh⟩ := hx
  simp only [one_mul, zpow_natCast] at hlow hhigh
  have hp : 0 < R ^ d := pow_pos hR d
  have hv := pos_of_mul_pos_right (hpos.trans hlow) hp.le
  change |F (shiftModFin hq a d) (x + (d : ℤ) • θ)| ≤ _
  rw [abs_of_pos hv, le_div_iff₀ hp, mul_comm]
  exact hhigh.le.trans (mul_le_mul_of_nonneg_left (hM x) hβ.le)

/-- A power law for the shifted component gives exponential decay in the shift. -/
theorem slice_decay_of_sublevel (hq : 0 < q) {R β M C α : ℝ} (hR : 0 < R)
    (hβ : 0 < β) (hMpos : 0 < M) (θ : Torus D) (F : Fin q → Torus D → ℝ)
    (a : Fin q) (d : ℕ) (hM : ∀ x, F a x ≤ M)
    (hsub : ∀ ζ : ℝ, 0 < ζ →
      (volume {y | |F (shiftModFin hq a d) y| ≤ ζ}).toReal ≤ C * ζ ^ α) :
    (volume (sliceSet hq R θ F a d 1 β)).toReal ≤
      C * (β * M) ^ α * R ^ (-(α * d)) := by
  have hm := slice_measure_le_sublevel hq hR hβ θ F a d hM
  refine (ENNReal.toReal_mono (measure_ne_top _ _) hm).trans ?_
  have h := hsub (β * M / R ^ d) (by positivity)
  rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul hR.le,
    mul_comm (d : ℝ) α] at h
  rw [Real.rpow_neg hR.le]
  convert h using 1
  ring

end RecurrenceMSO
