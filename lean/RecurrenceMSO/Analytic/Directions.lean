/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Derivatives along chords of a ball
-/

public section

namespace RecurrenceMSO

open Set Metric
open scoped Topology

/-- If the other endpoint has nonzero value, the Taylor series along the chord
at its initial endpoint has a nonzero coefficient. -/
theorem exists_iteratedDeriv_chord_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} (hs : Convex ℝ s) {g : E → ℝ}
    (hg : AnalyticOnNhd ℝ g s) {x y : E} (hx : x ∈ s) (hy : y ∈ s) (hgy : g y ≠ 0) :
    ∃ m : ℕ, iteratedDeriv m (fun t : ℝ ↦ g (x + t • (y - x))) 0 ≠ 0 := by
  let f := fun t : ℝ ↦ g (x + t • (y - x))
  have ha : AnalyticOnNhd ℝ f (Icc 0 1) := by
    intro t ht
    have hmem : x + t • (y - x) ∈ s := hs.segment_subset hx hy
      (segment_eq_image' ℝ x y ▸ mem_image_of_mem _ ht)
    have hline : AnalyticAt ℝ (fun u : ℝ ↦ x + u • (y - x)) t :=
      analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    exact AnalyticAt.comp (f := fun u : ℝ ↦ x + u • (y - x)) (hg _ hmem) hline
  change ∃ m, iteratedDeriv m f 0 ≠ 0
  by_contra! h
  have h₀ : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hp := (ha 0 h₀).hasFPowerSeriesAt
  have hzero : HasFPowerSeriesAt f (0 : FormalMultilinearSeries ℝ ℝ ℝ) 0 := by
    convert hp using 1
    ext1 n
    simp [FormalMultilinearSeries.ofScalars, h n]
  have he := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Icc h₀
    hzero.eventually_eq_zero
  exact hgy (by simpa [f] using he (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩))

/-- The ordinary derivative on a line is the diagonal evaluation of the ambient
Fréchet derivative, including when only a neighborhood of the evaluation point is smooth. -/
theorem iteratedDeriv_line_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (x v : E) (t : ℝ) (m : ℕ) (hg : AnalyticAt ℝ g (x + t • v)) :
    iteratedDeriv m (fun u : ℝ ↦ g (x + u • v)) t =
      iteratedFDeriv ℝ m g (x + t • v) (fun _ ↦ v) := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ v
  let f := fun z ↦ g (x + z)
  have hf : ContDiffAt ℝ m f (L t) :=
    hg.contDiffAt.comp (L t) (contDiffAt_const.add contDiffAt_id)
  obtain ⟨U, hU, ht, hdiff⟩ := hf.contDiffOn' le_rfl (by simp)
  have hdU : ContDiffOn ℝ m f U := by simpa using hdiff
  have hopen := hU.preimage L.continuous
  have H := L.iteratedFDerivWithin_comp_right hdU hU.uniqueDiffOn hopen.uniqueDiffOn ht
    (i := m) le_rfl
  rw [iteratedFDerivWithin_of_isOpen m hopen ht, iteratedFDerivWithin_of_isOpen m hU ht] at H
  rw [iteratedDeriv_eq_iteratedFDeriv]
  change iteratedFDeriv ℝ m (f ∘ L) t _ = _
  rw [H]
  simp [f, L, iteratedFDeriv_comp_add_left, ContinuousMultilinearMap.compContinuousLinearMap_apply]

end RecurrenceMSO
