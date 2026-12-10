/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import RecurrenceMSO.Torus.Weyl
public import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Weyl counts for sets with null frontier

The continuous test-function hypothesis applies to any sequence in the torus.
All frequencies are real and use the ambient index scale `N`.
-/

@[expose] public section

namespace RecurrenceMSO

open Filter MeasureTheory
open scoped Topology BigOperators ENNReal Classical

variable {D : ℕ}

/-- The equally weighted probability measure on the first `n + 1` terms, with multiplicity. -/
noncomputable def weylEmpirical (u : ℕ → Torus D) (n : ℕ) : ProbabilityMeasure (Torus D) :=
  ⟨((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range (n + 1), Measure.dirac (u k),
    ⟨by simp [Measure.smul_apply, Measure.finsetSum_apply,
      ENNReal.inv_mul_cancel]⟩⟩

/-- Product volume bundled as a probability measure, with the usual unit-circle normalization. -/
noncomputable def weylHaarProbability (D : ℕ) : ProbabilityMeasure (Torus D) :=
  ⟨volume, ⟨by rw [volume_pi, Measure.pi_univ]; simp⟩⟩

section Transfer

variable {u : ℕ → Torus D}
variable (hu : ∀ f : C(Torus D, ℂ), Tendsto
  (fun N : ℕ => (N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, f (u k)) atTop (𝓝 (∫ x, f x)))

include hu

/-- Continuous complex equidistribution gives weak convergence to normalized Haar measure. -/
theorem weylEmpirical_tendsto :
    Tendsto (weylEmpirical u) atTop
      (𝓝 (weylHaarProbability D)) := by
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).2
  intro f
  apply ((tendsto_add_atTop_iff_nat 1).2 (hu f.toContinuousMap)).congr
  intro n
  change _ = ∫ x, f x ∂(_ • ∑ k ∈ Finset.range (n + 1), Measure.dirac (u k))
  rw [integral_smul_measure, integral_finsetSum_measure (μ := fun k => Measure.dirac (u k))
    (f := (f : Torus D → ℂ)) (fun _ _ => integrable_dirac (by simp))]
  simp [Complex.real_smul, ENNReal.toReal_inv, ENNReal.toReal_add]

/-- Prefix frequency for any set whose frontier has Haar measure zero. -/
theorem weyl_count_range {s : Set (Torus D)} (hs : volume (frontier s) = 0) :
    Tendsto (fun N : ℕ => (((Finset.range N).filter fun k => u k ∈ s).card : ℝ) / N)
      atTop (𝓝 (volume.real s)) := by
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (weylEmpirical_tendsto hu) hs
  apply (tendsto_add_atTop_iff_nat 1).1
  apply ((ENNReal.tendsto_toReal (measure_ne_top volume s)).comp h).congr
  intro n
  change (((((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range (n + 1),
    Measure.dirac (u k)) : Measure (Torus D)) s).toReal = _
  simp [Measure.smul_apply, Measure.finsetSum_apply, Measure.dirac_apply, Set.indicator,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_add, div_eq_inv_mul]

end Transfer

/-- Total irrationality of an integer multiple implies total irrationality of the step. -/
theorem IsIrrationalRotation.of_zsmul {q : ℤ} {θ : Torus D} (h : IsIrrationalRotation (q • θ)) :
    IsIrrationalRotation θ := by
  intro m hm hzero
  apply h m hm
  calc
    ∑ i, m i • (q • θ) i = ∑ i, q • (m i • θ i) :=
      Finset.sum_congr rfl fun i _ => smul_comm (m i) q (θ i)
    _ = q • ∑ i, m i • θ i := (Finset.smul_sum ..).symm
    _ = 0 := by rw [hzero, smul_zero]

/-- An affine orbit on a residue class, in the form used by continuous Weyl equidistribution. -/
theorem weyl_orbit_residue (x θ : Torus D) (a q k : ℕ) :
    x + (a + q * k) • θ = (x + a • θ) + k • (q • θ) := by
  rw [add_nsmul, mul_nsmul, add_assoc]

private theorem rescale_count {c K : ℕ → ℕ} {d b : ℝ}
    (hc : Tendsto (fun n : ℕ => (c n : ℝ) / n) atTop (𝓝 d))
    (hK : Tendsto K atTop atTop)
    (hb : Tendsto (fun n : ℕ => (K n : ℝ) / n) atTop (𝓝 b)) :
    Tendsto (fun n : ℕ => (c (K n) : ℝ) / n) atTop (𝓝 (d * b)) := by
  apply ((hc.comp hK).mul hb).congr'
  filter_upwards [hK.eventually (eventually_ne_atTop 0)] with n hn
  exact div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr hn)

private theorem affine_ratio (b t : ℕ) :
    Tendsto (fun n : ℕ => ((b * n + t : ℕ) : ℝ) / n) atTop (𝓝 (b : ℝ)) := by
  simpa [add_comm] using
    (tendsto_add_mul_div_add_mul_atTop_nhds (t : ℝ) 0 b (d := 1) one_ne_zero)

/-- Transfer a prefix density to a closed interval, including its right endpoint. -/
theorem weyl_count_Icc_of_range (p : ℕ → Prop) [DecidablePred p] {d : ℝ} {b : ℕ} (hb : 0 < b)
    (hp : Tendsto (fun N : ℕ => (((Finset.range N).filter p).card : ℝ) / N) atTop (𝓝 d)) :
    Tendsto (fun N : ℕ => (((Finset.Icc N (b * N)).filter p).card : ℝ) / N)
      atTop (𝓝 (((b : ℝ) - 1) * d)) := by
  let c := fun N => ((Finset.range N).filter p).card
  have hle (N : ℕ) : N ≤ b * N := Nat.le_mul_of_pos_left _ hb
  have hK : Tendsto (fun N : ℕ => b * N + 1) atTop atTop :=
    tendsto_atTop_mono (fun N => (hle N).trans (Nat.le_succ _)) tendsto_id
  have hupper := rescale_count (c := c) hp hK (affine_ratio b 1)
  rw [show ((b : ℝ) - 1) * d = d * b - d by ring]
  apply (hupper.sub hp).congr
  intro N
  change (c (b * N + 1) : ℝ) / N - (c N : ℝ) / N = _
  rw [← sub_div]
  have hsub := Finset.filter_subset_filter p
    (Finset.range_subset_range.mpr ((hle N).trans (Nat.le_succ _)))
  have heq : (Finset.Icc N (b * N)).filter p =
      (Finset.range (b * N + 1)).filter p \ (Finset.range N).filter p := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_sdiff, Finset.mem_range]
    by_cases hk : p k <;> simp [hk]
    omega
  rw [heq, Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]

section Intervals

variable {u : ℕ → Torus D} {s : Set (Torus D)}
variable (hu : ∀ f : C(Torus D, ℂ), Tendsto
  (fun N : ℕ => (N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, f (u k)) atTop (𝓝 (∫ x, f x)))
  (hs : volume (frontier s) = 0)
include hu hs

/-- Visits in `[N, 2N]`, divided by `N`. -/
theorem weyl_count_Icc_two :
    Tendsto (fun N : ℕ => (((Finset.Icc N (2 * N)).filter fun k => u k ∈ s).card : ℝ) / N)
      atTop (𝓝 (volume.real s)) := by
  convert weyl_count_Icc_of_range _ (b := 2) (by decide) (weyl_count_range hu hs) using 1
  norm_num

/-- Visits in `[N, 4N]`, divided by `N`. -/
theorem weyl_count_Icc_four :
    Tendsto (fun N : ℕ => (((Finset.Icc N (4 * N)).filter fun k => u k ∈ s).card : ℝ) / N)
      atTop (𝓝 (3 * volume.real s)) := by
  convert weyl_count_Icc_of_range _ (b := 4) (by decide) (weyl_count_range hu hs) using 1
  norm_num

end Intervals

/-- The exact reindexing uses `(N + q - 1 - a) / q` terms of the progression. -/
private theorem card_range_residue (p : ℕ → Prop) {q : ℕ} (a : Fin q) (N : ℕ) :
    ((Finset.range ((N + (q - (a.val + 1))) / q)).filter (fun k => p (a.val + q * k))).card =
      ((Finset.range N).filter (fun n => n % q = a.val ∧ p n)).card := by
  have hq : 0 < q := (Nat.zero_le _).trans_lt a.isLt
  have hcut (k : ℕ) : k < (N + (q - (a.val + 1))) / q ↔ a.val + q * k < N := by
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hq, Nat.add_mul, Nat.one_mul,
      Nat.mul_comm k q]
    have := a.isLt
    omega
  apply Finset.card_bij (fun k _ => a.val + q * k)
  · intro k hk
    obtain ⟨hk, hp⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hcut k |>.mp (Finset.mem_range.mp hk)),
      by simp [Nat.mod_eq_of_lt a.isLt], hp⟩
  · intro k _ l _ h
    exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel h)
  · intro n hn
    obtain ⟨hn, hr, hp⟩ := Finset.mem_filter.mp hn
    have he : a.val + q * (n / q) = n := hr ▸ Nat.mod_add_div n q
    refine ⟨n / q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((hcut _).mpr ?_), ?_⟩, he⟩
    · rwa [he, ← Finset.mem_range]
    · rwa [he]

private theorem residue_cut_ratio {q : ℕ} (t : ℕ) :
    Tendsto (fun n : ℕ => (((n + t) / q : ℕ) : ℝ) / n) atTop (𝓝 (q : ℝ)⁻¹) := by
  have hfloor : Tendsto (fun n : ℕ => ((n / q : ℕ) : ℝ) / n) atTop (𝓝 (q : ℝ)⁻¹) := by
    simpa [Function.comp_def, ← div_eq_inv_mul, Nat.floor_div_eq_div] using
      (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := (q : ℝ)⁻¹) (by positivity)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hshift : Tendsto (fun n : ℕ => ((n + t : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    simpa using affine_ratio 1 t
  simpa using rescale_count (c := (· / q)) hfloor (tendsto_add_atTop_nat t) hshift

section Residues

variable {u : ℕ → Torus D} {s : Set (Torus D)} {q : ℕ} (a : Fin q)
variable (hres : ∀ f : C(Torus D, ℂ), Tendsto
  (fun N : ℕ => (N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, f (u (a.val + q * k)))
    atTop (𝓝 (∫ x, f x))) (hs : volume (frontier s) = 0)
include hres hs

/-- Ambient prefix density in residue `a`, assuming equidistribution along that progression. -/
theorem weyl_count_residue_range :
    Tendsto (fun N : ℕ =>
      (((Finset.range N).filter fun n => n % q = a.val ∧ u n ∈ s).card : ℝ) / N)
      atTop (𝓝 (volume.real s / q)) := by
  let t := q - (a.val + 1)
  have hq : 0 < q := (Nat.zero_le _).trans_lt a.isLt
  have hK := (Nat.tendsto_div_const_atTop hq.ne').comp (tendsto_add_atTop_nat t)
  have h := rescale_count (weyl_count_range (u := fun k => u (a.val + q * k)) hres hs) hK (residue_cut_ratio (q := q) t)
  simpa only [Function.comp_apply, t, card_range_residue (fun n => u n ∈ s) a, div_eq_mul_inv]
    using h

/-- The residue count with any positive integer upper scale. -/
theorem weyl_count_residue_Icc {b : ℕ} (hb : 0 < b) :
    Tendsto (fun N : ℕ =>
      (((Finset.Icc N (b * N)).filter fun n => n % q = a.val ∧ u n ∈ s).card : ℝ) / N)
      atTop (𝓝 (((b : ℝ) - 1) * (volume.real s / q))) :=
  weyl_count_Icc_of_range (fun n => n % q = a.val ∧ u n ∈ s) (d := volume.real s / q) hb
    (weyl_count_residue_range (u := u) (s := s) a hres hs)

/-- Visits in residue `a` in the closed interval `[N, 2N]`, divided by `N`. -/
theorem weyl_count_residue_Icc_two :
    Tendsto (fun N : ℕ =>
      (((Finset.Icc N (2 * N)).filter fun n => n % q = a.val ∧ u n ∈ s).card : ℝ) / N)
      atTop (𝓝 (volume.real s / q)) := by
  simpa only [Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, one_mul] using
    weyl_count_residue_Icc (u := u) a hres hs (b := 2) (by decide)

/-- Visits in residue `a` in the closed interval `[N, 4N]`, divided by `N`. -/
theorem weyl_count_residue_Icc_four :
    Tendsto (fun N : ℕ =>
      (((Finset.Icc N (4 * N)).filter fun n => n % q = a.val ∧ u n ∈ s).card : ℝ) / N)
      atTop (𝓝 (3 * (volume.real s / q))) := by
  simpa only [Nat.cast_ofNat, show (4 : ℝ) - 1 = 3 by norm_num] using
    weyl_count_residue_Icc (u := u) a hres hs (b := 4) (by decide)

end Residues

/-- The closed-window count used by averaging, with an arbitrary residue representative.
Supply the continuous Weyl theorem at the translated starting point and scaled step. -/
theorem weyl_count_orbitWindow (θ : Torus D) (s : Set (Torus D)) (hs : volume (frontier s) = 0)
    (p r b : ℕ) (hp : 0 < p) (hb : 1 ≤ b)
    (hw : ∀ f : C(Torus D, ℂ), Tendsto
      (fun N : ℕ => (N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, f ((r % p) • θ + k • (p • θ)))
      atTop (𝓝 (∫ x, f x))) :
    Tendsto (fun N : ℕ => (((Finset.Icc N (b * N)).filter
      fun n => n % p = r % p ∧ (n : ℤ) • θ ∈ s).card : ℝ) / N)
      atTop (𝓝 (((b : ℝ) - 1) * (volume s).toReal / p)) := by
  let a : Fin p := ⟨r % p, Nat.mod_lt _ hp⟩
  have h := weyl_count_residue_Icc (u := fun n => (n : ℤ) • θ) a
    (by simpa only [a, natCast_zsmul, add_nsmul, mul_nsmul] using hw) hs hb
  simpa only [a, measureReal_def, mul_div_assoc] using h

/-- The prefix frequency from any starting point of a totally irrational rotation. -/
theorem weyl_count_rotation_range (x θ : Torus D) (hθ : IsIrrationalRotation θ)
    (s : Set (Torus D)) (hs : volume (frontier s) = 0) :
    Tendsto (fun N : ℕ =>
      (((Finset.range N).filter fun n => x + n • θ ∈ s).card : ℝ) / N)
      atTop (𝓝 (volume.real s)) :=
  weyl_count_range (u := fun n => x + n • θ) (weyl_continuous x θ hθ) hs

/-- In a closed window, count hits in one residue modulo a positive multiple of the period. -/
theorem weyl_count_rotation_window {q0 : ℕ} (θ : Torus D)
    (hθ : IsIrrationalRotation ((q0 : ℤ) • θ)) (s : Set (Torus D)) (hs : volume (frontier s) = 0)
    (T r b : ℕ) (hT : 0 < T) (hqT : q0 ∣ T) (hb : 1 ≤ b) :
    Tendsto (fun N : ℕ => (((Finset.Icc N (b * N)).filter
      fun n => n % T = r % T ∧ (n : ℤ) • θ ∈ s).card : ℝ) / N)
      atTop (𝓝 (((b : ℝ) - 1) * (volume s).toReal / T)) := by
  have hstep : IsIrrationalRotation (T • θ) := by
    simpa only [natCast_zsmul] using hθ.of_dvd hT hqT
  exact weyl_count_orbitWindow θ s hs T r b hT hb (weyl_continuous ((r % T) • θ) (T • θ) hstep)

end RecurrenceMSO
