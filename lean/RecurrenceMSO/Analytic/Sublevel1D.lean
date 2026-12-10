/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-dimensional sublevel estimate

Disjoint pairs of separated points yield separated mean value points. Iterating this
observation bounds the number of separated points in a sublevel set, and hence the
number of intervals needed to cover it.
-/

public section

namespace RecurrenceMSO

open Set MeasureTheory

private theorem sublevel_pair_mvt {f : ℝ → ℝ} {u v h ζ : ℝ}
    (hh : 0 < h) (hζ : 0 ≤ ζ) (hgap : h ≤ v - u)
    (hcont : ContinuousOn f (Icc u v)) (hdiff : DifferentiableOn ℝ f (Ioo u v))
    (hu : |f u| ≤ ζ) (hv : |f v| ≤ ζ) :
    ∃ y ∈ Ioo u v, |deriv f y| ≤ (2 / h) * ζ := by
  have huv : u < v := by linarith
  obtain ⟨y, hy, he⟩ := exists_deriv_eq_slope f huv hcont hdiff
  refine ⟨y, hy, ?_⟩
  rw [he, abs_div, abs_of_pos (sub_pos.mpr huv)]
  have hsub : |f v - f u| ≤ 2 * ζ := by
    rcases abs_le.mp hu with ⟨_, _⟩
    rcases abs_le.mp hv with ⟨_, _⟩
    apply abs_le.mpr
    constructor <;> linarith
  calc
    _ ≤ (2 * ζ) / (v - u) := div_le_div_of_nonneg_right hsub (sub_nonneg.mpr huv.le)
    _ ≤ (2 * ζ) / h := div_le_div_of_nonneg_left (by positivity) hh hgap
    _ = _ := by ring

/-- Among the iterated mean value points from `2^m` ordered sublevel points there is
one at which the absolute `m`-th derivative is at most `(2 / h)^m * ζ`. -/
theorem sublevel_separated_points (m : ℕ) {f : ℝ → ℝ} {a b h ζ : ℝ}
    (hh : 0 < h) (hζ : 0 ≤ ζ) (hf : ∀ t ∈ Icc a b, ContDiffAt ℝ m f t)
    (x : Fin (2 ^ m) → ℝ) (hx : ∀ i, x i ∈ Icc a b)
    (hgap : ∀ i j, i < j → h ≤ x j - x i) (hsmall : ∀ i, |f (x i)| ≤ ζ) :
    ∃ t ∈ Icc a b, |iteratedDeriv m f t| ≤ (2 / h) ^ m * ζ := by
  induction m generalizing f ζ with
  | zero =>
    let i : Fin (2 ^ 0) := ⟨0, by decide⟩
    exact ⟨x i, hx i, by simpa using hsmall i⟩
  | succ m ih =>
    let left (i : Fin (2 ^ m)) : Fin (2 ^ (m + 1)) :=
      ⟨2 * i.val, by have := i.isLt; rw [pow_succ]; omega⟩
    let right (i : Fin (2 ^ m)) : Fin (2 ^ (m + 1)) :=
      ⟨2 * i.val + 1, by have := i.isLt; rw [pow_succ]; omega⟩
    have pairs (i : Fin (2 ^ m)) :
        ∃ y ∈ Ioo (x (left i)) (x (right i)), |deriv f y| ≤ (2 / h) * ζ := by
      have hsub : Icc (x (left i)) (x (right i)) ⊆ Icc a b :=
        Icc_subset_Icc (hx _).1 (hx _).2
      apply sublevel_pair_mvt hh hζ (hgap _ _ (by change 2 * i.val < 2 * i.val + 1; omega))
      · exact fun t ht => (hf t (hsub ht)).continuousAt.continuousWithinAt
      · intro t ht
        exact ((hf t (hsub (Ioo_subset_Icc_self ht))).differentiableAt (by simp)).differentiableWithinAt
      · exact hsmall _
      · exact hsmall _
    choose y hy hdy using pairs
    have hymem (i) : y i ∈ Icc a b :=
      ⟨(hx (left i)).1.trans (hy i).1.le, (hy i).2.le.trans (hx (right i)).2⟩
    have hygap (i j) (hij : i < j) : h ≤ y j - y i := by
      have hor : right i < left j := by
        change 2 * i.val + 1 < 2 * j.val
        have := Fin.lt_def.mp hij
        omega
      have := hgap _ _ hor
      linarith [(hy i).2, (hy j).1]
    have hf' (t) (ht : t ∈ Icc a b) : ContDiffAt ℝ m (deriv f) t :=
      (hf t ht).derivWithin (by simp)
    obtain ⟨t, ht, htop⟩ := ih (by positivity) hf' y hymem hygap hdy
    refine ⟨t, ht, ?_⟩
    simpa only [iteratedDeriv_succ', pow_succ, mul_assoc] using htop

private theorem exists_cover_of_packing_bound {E : Set ℝ} {h : ℝ} {N : ℕ}
    (hh : 0 ≤ h)
    (hpack : ∀ s : Finset ℝ, ↑s ⊆ E →
      (s : Set ℝ).Pairwise (fun x y => h ≤ dist x y) → s.card < N) :
    ∃ s : Finset ℝ, ↑s ⊆ E ∧ s.card < N ∧ E ⊆ ⋃ y ∈ s, Metric.closedBall y h := by
  classical
  by_contra hnone
  -- In the absence of a cover, each separated family can be extended.
  have grow (n : ℕ) : ∃ s : Finset ℝ, s.card = n ∧ ↑s ⊆ E ∧
      (s : Set ℝ).Pairwise (fun x y => h ≤ dist x y) := by
    induction n with
    | zero => exact ⟨∅, by simp, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨s, hcard, hsub, hsep⟩ := ih
      have hncover : ¬ E ⊆ ⋃ y ∈ s, Metric.closedBall y h :=
        fun hcov => hnone ⟨s, hsub, hpack s hsub hsep, hcov⟩
      obtain ⟨x, hx, hout⟩ := Set.not_subset.mp hncover
      have hfar (y) (hy : y ∈ s) : h < dist x y := by
        apply lt_of_not_ge
        intro hxy
        exact hout (mem_iUnion₂.mpr ⟨y, hy, hxy⟩)
      have hnew : x ∉ s := fun hx' => by simpa using hh.trans_lt (hfar x hx')
      refine ⟨insert x s, by simp [hnew, hcard], ?_, ?_⟩
      · simpa only [Finset.coe_insert] using insert_subset hx hsub
      · rw [Finset.coe_insert]
        apply hsep.insert
        intro y hy _
        exact ⟨(hfar y hy).le, dist_comm x y ▸ (hfar y hy).le⟩
  obtain ⟨s, hcard, hsub, hsep⟩ := grow N
  exact (hpack s hsub hsep).ne hcard

/-- If the separated-points estimate falls below the derivative lower bound, the
sublevel set is covered by fewer than `2^m` closed balls centered in that set. -/
theorem sublevel_interval_cover {m : ℕ} {f : ℝ → ℝ} {a b c h ζ : ℝ}
    (hh : 0 < h) (hζ : 0 ≤ ζ) (hf : ∀ t ∈ Icc a b, ContDiffAt ℝ m f t)
    (hlower : ∀ t ∈ Icc a b, c ≤ |iteratedDeriv m f t|)
    (hbound : (2 / h) ^ m * ζ < c) :
    ∃ s : Finset ℝ, ↑s ⊆ {t ∈ Icc a b | |f t| ≤ ζ} ∧ s.card < 2 ^ m ∧
      {t ∈ Icc a b | |f t| ≤ ζ} ⊆ ⋃ y ∈ s, Metric.closedBall y h := by
  apply exists_cover_of_packing_bound hh.le
  intro s hsub hsep
  by_contra! hcard
  let x := s.orderEmbOfCardLe hcard
  have hx (i) := hsub (s.orderEmbOfCardLe_mem hcard i)
  have hgap (i j : Fin (2 ^ m)) (hij : i < j) : h ≤ x j - x i := by
    have hlt := x.strictMono hij
    have hd := hsep (s.orderEmbOfCardLe_mem hcard j) (s.orderEmbOfCardLe_mem hcard i) hlt.ne'
    change h ≤ dist (x j) (x i) at hd
    simpa only [Real.dist_eq, abs_of_pos (sub_pos.mpr hlt)] using hd
  obtain ⟨t, ht, htop⟩ := sublevel_separated_points m hh hζ hf x
    (fun i => (hx i).1) hgap (fun i => (hx i).2)
  exact (hlower t ht).not_gt (htop.trans_lt hbound)

/-- One-dimensional sublevel measure estimate for a function locally `C^m` at each
point of a closed interval, with its absolute `m`-th derivative bounded below there. -/
theorem sublevel_interval_measure {m : ℕ} (hm : 0 < m)
    {f : ℝ → ℝ} {a b c ζ : ℝ}
    (hf : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ m f x)
    (hc : 0 < c) (hζ : 0 < ζ)
    (hlower : ∀ x ∈ Set.Icc a b, c ≤ |iteratedDeriv m f x|) :
    MeasureTheory.volume {x ∈ Set.Icc a b | |f x| ≤ ζ} ≤
      ENNReal.ofReal (6 * ((2 : ℝ) ^ m - 1) * (ζ / c) ^ (1 / (m : ℝ))) := by
  let r := (ζ / c) ^ (1 / (m : ℝ))
  have hr : 0 < r := Real.rpow_pos_of_pos (div_pos hζ hc) _
  have hrpow : r ^ m = ζ / c := by
    simpa only [r, one_div] using Real.rpow_inv_natCast_pow (div_nonneg hζ.le hc.le) hm.ne'
  let h := 3 * r
  have hh : 0 < h := by dsimp [h]; positivity
  have hbound : (2 / h) ^ m * ζ < c := by
    calc
      _ = ((2 / 3 : ℝ) / r) ^ m * ζ := by dsimp [h]; ring
      _ = (2 / 3 : ℝ) ^ m * c := by
        rw [div_pow, hrpow]
        field_simp
      _ < 1 * c := mul_lt_mul_of_pos_right (pow_lt_one₀ (by norm_num) (by norm_num) hm.ne') hc
      _ = c := one_mul _
  obtain ⟨s, _, hcard, hcov⟩ := sublevel_interval_cover hh hζ.le hf hlower hbound
  have hcount : (s.card : ℝ) + 1 ≤ (2 : ℝ) ^ m := by
    exact_mod_cast (show s.card + 1 ≤ 2 ^ m from hcard)
  calc
    _ ≤ volume (⋃ y ∈ s, Metric.closedBall y h) := measure_mono hcov
    _ ≤ ∑ y ∈ s, volume (Metric.closedBall y h) := measure_biUnion_finset_le s _
    _ = ENNReal.ofReal ((s.card : ℝ) * (2 * h)) := by
      simp [ENNReal.ofReal_mul (Nat.cast_nonneg _), nsmul_eq_mul]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ ((2 : ℝ) ^ m - 1) * (2 * h) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by dsimp [h, r]; ring

end RecurrenceMSO
