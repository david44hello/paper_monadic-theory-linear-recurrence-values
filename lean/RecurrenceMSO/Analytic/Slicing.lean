/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.Analysis.Convex.Basic
public import RecurrenceMSO.Analytic.Sublevel1D
import RecurrenceMSO.Analytic.Directions
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real

/-!
# Directional slicing of a compact convex set

Apply the volume-preserving shear `(x,t) ↦ (x + t • v,t)` with the extra coordinate
in the unit interval. At fixed time the shear acts by translation. At fixed base
point convexity gives an interval on which the one-dimensional sublevel estimate
applies. All contributing base points belong to the compact image of `K × [0,1]`
under `(z,t) ↦ z - t • v`.
-/

public section

namespace RecurrenceMSO

open Set MeasureTheory
open scoped ENNReal

private theorem sublevel_segment_measure {k m : ℕ} {K : Set (Fin k → ℝ)}
    (hK : IsCompact K) (hconv : Convex ℝ K) (x v : Fin k → ℝ) (hm : 0 < m)
    {f : (Fin k → ℝ) → ℝ} (hf : AnalyticOnNhd ℝ f K) {c ζ : ℝ}
    (hc : 0 < c) (hζ : 0 < ζ)
    (hlower : ∀ z ∈ K, c ≤ |iteratedFDeriv ℝ m f z (fun _ => v)|) :
    volume {t ∈ Icc (0 : ℝ) 1 | x + t • v ∈ K ∧ |f (x + t • v)| ≤ ζ} ≤
      ENNReal.ofReal (6 * ((2 : ℝ) ^ m - 1) * (ζ / c) ^ (1 / (m : ℝ))) := by
  let line := fun t : ℝ => x + t • v
  let J := Icc (0 : ℝ) 1 ∩ line ⁻¹' K
  have hjcompact : IsCompact J :=
    isCompact_Icc.inter_right (hK.isClosed.preimage (by dsimp [line]; fun_prop))
  have hjconv : Convex ℝ J := (convex_Icc 0 1).inter
    ((hconv.translate_preimage_right x).linear_preimage (LinearMap.toSpanSingleton ℝ _ v))
  have hsub : {t ∈ Icc (0 : ℝ) 1 | x + t • v ∈ K ∧ |f (x + t • v)| ≤ ζ} =
      {t ∈ J | |f (line t)| ≤ ζ} := by ext t; exact and_assoc.symm
  rw [hsub]
  rcases J.eq_empty_or_nonempty with hJ | hJ
  · simp [hJ]
  have hinterval := eq_Icc_of_connected_compact (hjconv.isConnected hJ) hjcompact
  have hmem {t : ℝ} (ht : t ∈ Icc (sInf J) (sSup J)) : line t ∈ K :=
    (show t ∈ J from hinterval.symm ▸ ht).2
  conv_lhs => rw [hinterval]
  refine sublevel_interval_measure hm (f := fun t => f (line t)) ?_ hc hζ ?_
  · intro t ht
    exact (hf _ (hmem ht)).contDiffAt.comp t (contDiffAt_const.add (contDiffAt_id.smul_const v))
  · intro t ht
    rw [show iteratedDeriv m (fun t => f (line t)) t =
      iteratedFDeriv ℝ m f (line t) (fun _ => v) from
      iteratedDeriv_line_eq x v t m (hf _ (hmem ht))]
    exact hlower _ (hmem ht)

/-- A uniform sublevel estimate on a compact convex set for functions whose
order-`m` derivative in direction `v` is bounded away from zero. The constant
depends only on the set, the direction, and the order. -/
theorem sublevel_compact_convex_measure {k m : ℕ}
    {K : Set (Fin k → ℝ)} (hK : IsCompact K) (hconv : Convex ℝ K)
    (v : Fin k → ℝ) (hm : 0 < m) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (f : (Fin k → ℝ) → ℝ),
      AnalyticOnNhd ℝ f K → ∀ (c ζ : ℝ), 0 < c → 0 < ζ →
      (∀ z ∈ K, c ≤ |iteratedFDeriv ℝ m f z (fun _ => v)|) →
      volume {z ∈ K | |f z| ≤ ζ} ≤ ENNReal.ofReal (A * (ζ / c) ^ (1 / (m : ℝ))) := by
  classical
  let I := Icc (0 : ℝ) 1
  let B := (fun p : (Fin k → ℝ) × ℝ => p.1 - p.2 • v) '' (K ×ˢ I)
  have hB : IsCompact B := (hK.prod isCompact_Icc).image (by fun_prop)
  let C := 6 * ((2 : ℝ) ^ m - 1)
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
  refine ⟨C * volume.real B, mul_nonneg hC measureReal_nonneg, ?_⟩
  intro f hf c ζ hc hζ hlower
  let T := {z ∈ K | |f z| ≤ ζ}
  have hT : IsClosed T := hK.isClosed.isClosed_le hf.continuousOn.abs continuousOn_const
  let S : Set ((Fin k → ℝ) × ℝ) :=
    Prod.snd ⁻¹' I ∩ (fun p => p.1 + p.2 • v) ⁻¹' T
  have hS : MeasurableSet S :=
    ((isClosed_Icc.preimage continuous_snd).inter (hT.preimage (by fun_prop))).measurableSet
  -- At each time in the unit interval the translated section has volume `volume T`.
  have hmass : (volume.prod volume) S = volume T := by
    rw [Measure.prod_apply_symm hS]
    calc
      _ = ∫⁻ t, I.indicator (fun _ => volume T) t := by
        apply lintegral_congr
        intro t
        by_cases ht : t ∈ I
        · rw [indicator_of_mem ht]
          convert measure_preimage_add_right volume (t • v) T using 2
          ext x
          exact and_iff_right ht
        · rw [indicator_of_notMem ht]
          have hempty : (fun x : Fin k → ℝ => (x, t)) ⁻¹' S = ∅ := by
            ext x
            exact iff_false_intro (fun hx => ht hx.1)
          simp [hempty]
      _ = volume T := by simp [I, Real.volume_Icc]
  let q := (ζ / c) ^ (1 / (m : ℝ))
  let d := ENNReal.ofReal (C * q)
  have hsection (x : Fin k → ℝ) : volume (Prod.mk x ⁻¹' S) ≤ B.indicator (fun _ => d) x := by
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      exact sublevel_segment_measure hK hconv x v hm hf hc hζ hlower
    · rw [indicator_of_notMem hx]
      have hempty : Prod.mk x ⁻¹' S = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        exact hx ⟨(x + t • v, t), ⟨ht.2.1, ht.1⟩, add_sub_cancel_right x (t • v)⟩
      simp [hempty]
  calc
    volume T = (volume.prod volume) S := hmass.symm
    _ = ∫⁻ x, volume (Prod.mk x ⁻¹' S) := Measure.prod_apply hS
    _ ≤ ∫⁻ x, B.indicator (fun _ => d) x := lintegral_mono hsection
    _ = d * volume B := lintegral_indicator_const hB.measurableSet _
    _ = ENNReal.ofReal ((C * volume.real B) * q) := by
      rw [mul_right_comm C, ENNReal.ofReal_mul (mul_nonneg hC (Real.rpow_nonneg (div_nonneg hζ.le hc.le) _)),
        ofReal_measureReal hB.measure_ne_top]

end RecurrenceMSO
