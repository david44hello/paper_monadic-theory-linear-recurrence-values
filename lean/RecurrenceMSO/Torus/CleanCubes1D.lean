/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import RecurrenceMSO.Defs.Torus
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Preimage
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith

/-!
# Clean intervals on the one-dimensional torus

We use normalized coordinates on the circle. A degree bound Δ allows every
frequency from -Δ through Δ, with complex coefficients. The root and incidence
bounds count distinct circle points and closed cells, including the period seam.

For Lemma 5.7, take a positive-measure compact set of centers in the part of I
outside all forbidden tail slices. The first N slices have at most 6ΔN frontier
points altogether. Arcs of width w/N around those points have total measure
at most 6Δw. Choosing w small leaves a center whose arc stays in I and crosses
none of these frontiers.
-/

@[expose] public section

namespace RecurrenceMSO

open Set MeasureTheory
open scoped Classical

/-- The Laurent trigonometric polynomial with coefficient `c i` at frequency `i - Δ`. -/
noncomputable def laurentTrig1D (Δ : ℕ) (c : Fin (2 * Δ + 1) → ℂ) (x : UnitAddCircle) : ℂ :=
  ∑ i, c i * (x.toCircle : ℂ) ^ ((i.val : ℤ) - Δ)

private theorem laurentTrig1D_mul_pow (Δ : ℕ) (c : Fin (2 * Δ + 1) → ℂ)
    (x : UnitAddCircle) :
    laurentTrig1D Δ c x * (x.toCircle : ℂ) ^ Δ =
      (Polynomial.ofFn _ c).eval (x.toCircle : ℂ) := by
  rw [laurentTrig1D, Finset.sum_mul, Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.eval_monomial, mul_assoc, ← zpow_natCast (x.toCircle : ℂ) Δ,
    ← zpow_add₀ x.toCircle.coe_ne_zero, sub_add_cancel, zpow_natCast]

/-- A nonzero coefficient vector gives at most `2 * Δ` distinct zeros on the entire circle. -/
theorem laurentTrig1D_roots (Δ : ℕ) (c : Fin (2 * Δ + 1) → ℂ) (hc : c ≠ 0) :
    ∃ Z : Finset UnitAddCircle, Z.card ≤ 2 * Δ ∧
      ∀ x, x ∈ Z ↔ laurentTrig1D Δ c x = 0 := by
  classical
  let p := Polynomial.ofFn _ c
  have hp : p ≠ 0 := fun h => hc <| Polynomial.injective_ofFn _ (h.trans (map_zero _).symm)
  let z (x : UnitAddCircle) : ℂ := x.toCircle
  have hz : Function.Injective z := Subtype.coe_injective.comp (AddCircle.injective_toCircle one_ne_zero)
  let Z := p.roots.toFinset.preimage z hz.injOn
  refine ⟨Z, ?_, ?_⟩
  · have hs : Z.image z ⊆ p.roots.toFinset := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_preimage.mp hx
    calc
      Z.card = (Z.image z).card := (Finset.card_image_of_injective _ hz).symm
      _ ≤ p.roots.toFinset.card := Finset.card_le_card hs
      _ ≤ p.roots.card := Multiset.toFinset_card_le _
      _ ≤ p.natDegree := Polynomial.card_roots' _
      _ ≤ 2 * Δ := Nat.lt_succ_iff.mp (Polynomial.ofFn_natDegree_lt (by omega) c)
  · intro x
    change x ∈ p.roots.toFinset.preimage z _ ↔ _
    rw [Finset.mem_preimage, Multiset.mem_toFinset, Polynomial.mem_roots hp]
    change (Polynomial.ofFn _ c).eval (x.toCircle : ℂ) = 0 ↔ _
    simp [← laurentTrig1D_mul_pow]

/-- Closed partition cells projected to the circle, with arbitrary real breakpoints. -/
def closedGridCell1D (a : ℕ → ℝ) (i : ℕ) : Set UnitAddCircle :=
  ((↑) : ℝ → UnitAddCircle) '' Icc (a i) (a (i + 1))

/-- Any point belongs to at most two closed cells of a partition of at most one period. -/
theorem card_closedGridCells_containing {N : ℕ} {a : ℕ → ℝ}
    (ha : StrictMono a) (hspan : a N ≤ a 0 + 1) (x : UnitAddCircle) :
    (Finset.univ.filter (fun i : Fin N => x ∈ closedGridCell1D a i)).card ≤ 2 := by
  let L := Finset.univ.filter (fun i : Fin N =>
    x ∈ ((↑) : ℝ → UnitAddCircle) '' Ico (a i) (a (i.val + 1)))
  let R := Finset.univ.filter (fun i : Fin N => (a (i.val + 1) : UnitAddCircle) = x)
  have cover : (Finset.univ.filter (fun i : Fin N => x ∈ closedGridCell1D a i)) ⊆ L ∪ R := by
    intro i hi
    obtain ⟨t, ht, htx⟩ := (Finset.mem_filter.mp hi).2
    rcases lt_or_eq_of_le ht.2 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, ⟨ht.1, h⟩, htx⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ htx⟩)
  have hL : L.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨s, hs, hsx⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨t, ht, htx⟩ := (Finset.mem_filter.mp hj).2
    have memFund (k : Fin N) {u : ℝ} (hu : u ∈ Ico (a k) (a (k.val + 1))) :
        u ∈ Ico (a 0) (a 0 + 1) :=
      ⟨(ha.monotone (Nat.zero_le _)).trans hu.1,
       hu.2.trans_le ((ha.monotone k.isLt).trans hspan)⟩
    have eq := (AddCircle.coe_eq_coe_iff_of_mem_Ico (memFund i hs) (memFund j ht)).mp
      (hsx.trans htx.symm)
    subst t
    apply Fin.ext
    apply le_antisymm <;> by_contra! h
    · exact ((ha.monotone h).trans hs.1).not_gt ht.2
    · exact ((ha.monotone h).trans ht.1).not_gt hs.2
  have hR : R.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have memFund (k : Fin N) : a (k.val + 1) ∈ Ioc (a 0) (a 0 + 1) :=
      ⟨ha (Nat.zero_lt_succ _), (ha.monotone k.isLt).trans hspan⟩
    have eq := (AddCircle.coe_eq_coe_iff_of_mem_Ioc (memFund i) (memFund j)).mp
      ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
    exact Fin.ext (Nat.succ.inj (ha.injective eq))
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans (by omega))

/-- A nonzero Laurent trigonometric polynomial touches at most `4 * Δ` closed partition cells. -/
theorem laurentTrig1D_grid_incidence (Δ : ℕ) (c : Fin (2 * Δ + 1) → ℂ) (hc : c ≠ 0)
    {N : ℕ} {a : ℕ → ℝ} (ha : StrictMono a) (hspan : a N ≤ a 0 + 1) :
    (Finset.univ.filter (fun i : Fin N =>
      ∃ x ∈ closedGridCell1D a i, laurentTrig1D Δ c x = 0)).card ≤ 4 * Δ := by
  obtain ⟨Z, hcard, hZ⟩ := laurentTrig1D_roots Δ c hc
  let cells (x : UnitAddCircle) := Finset.univ.filter (fun i : Fin N => x ∈ closedGridCell1D a i)
  apply (Finset.card_le_card (t := Z.biUnion cells) ?_).trans
  · exact (Finset.card_biUnion_le_card_mul _ _ 2 (fun x _ =>
      card_closedGridCells_containing ha hspan x)).trans (by omega)
  · intro i hi
    obtain ⟨x, hx, hzero⟩ := (Finset.mem_filter.mp hi).2
    exact Finset.mem_biUnion.mpr ⟨x, (hZ x).mpr hzero, Finset.mem_filter.mpr ⟨by simp, hx⟩⟩

/-- Equal subdivision of an arc starting at s, of any positive length up to one period. -/
theorem laurentTrig1D_uniform_grid_incidence (Δ : ℕ) (c : Fin (2 * Δ + 1) → ℂ) (hc : c ≠ 0)
    (s L : ℝ) (hL : L ∈ Ioc 0 1) (N : ℕ) (hN : 0 < N) :
    (Finset.univ.filter (fun i : Fin N => ∃ x ∈ closedGridCell1D
      (fun k => s + (k : ℝ) * (L / N)) i, laurentTrig1D Δ c x = 0)).card ≤ 4 * Δ := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  apply laurentTrig1D_grid_incidence Δ c hc
  · intro i j hij
    exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) (div_pos hL.1 hn)) s
  · simpa [mul_div_cancel₀ L hn.ne'] using (add_le_add_right hL.2 s)

/-- A real-valued circle function whose frequencies lie in the integer interval [-Δ, Δ]. -/
def IsLaurentTrig1D (Δ : ℕ) (f : UnitAddCircle → ℝ) : Prop :=
  ∃ c : Fin (2 * Δ + 1) → ℂ, ∀ x, laurentTrig1D Δ c x = (f x : ℂ)

namespace IsLaurentTrig1D

variable {Δ : ℕ} {f g : UnitAddCircle → ℝ}

theorem continuous (hf : IsLaurentTrig1D Δ f) : Continuous f := by
  obtain ⟨c, hc⟩ := hf
  have he : f = fun x => (laurentTrig1D Δ c x).re := by simp [hc]
  rw [he]
  apply Complex.continuous_re.comp
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul ((continuous_subtype_val.comp AddCircle.continuous_toCircle).zpow₀
    _ (fun x => Or.inl x.toCircle.coe_ne_zero))

theorem sub (hf : IsLaurentTrig1D Δ f) (hg : IsLaurentTrig1D Δ g) :
    IsLaurentTrig1D Δ (fun x => f x - g x) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨fun i => c i - b i, fun x => ?_⟩
  simp [laurentTrig1D, sub_mul, Finset.sum_sub_distrib] at hc hb ⊢
  rw [hc, hb]

theorem const_mul (hf : IsLaurentTrig1D Δ f) (r : ℝ) :
    IsLaurentTrig1D Δ (fun x => r * f x) := by
  obtain ⟨c, hc⟩ := hf
  refine ⟨fun i => (r : ℂ) * c i, fun x => ?_⟩
  simp only [laurentTrig1D, mul_assoc, ← Finset.mul_sum, Complex.ofReal_mul]
  rw [← hc]
  rfl

theorem translate (hf : IsLaurentTrig1D Δ f) (t : UnitAddCircle) :
    IsLaurentTrig1D Δ (fun x => f (x + t)) := by
  obtain ⟨c, hc⟩ := hf
  refine ⟨fun i => c i * (t.toCircle : ℂ) ^ ((i.val : ℤ) - Δ), fun x => ?_⟩
  rw [← hc]
  simp only [laurentTrig1D, AddCircle.toCircle_add, Circle.coe_mul, mul_zpow]
  apply Finset.sum_congr rfl
  intro i _
  ac_rfl

/-- The identically zero polynomial has empty positivity set and empty frontier. -/
theorem frontier_pos (hf : IsLaurentTrig1D Δ f) :
    ∃ Z : Finset UnitAddCircle, Z.card ≤ 2 * Δ ∧ frontier {x | 0 < f x} ⊆ Z := by
  obtain ⟨c, hc⟩ := hf
  by_cases h : c = 0
  · have hf0 (x) : f x = 0 := by simpa [h, laurentTrig1D] using (hc x).symm
    exact ⟨∅, by simp, by simp [hf0]⟩
  obtain ⟨Z, hcard, hZ⟩ := laurentTrig1D_roots Δ c h
  refine ⟨Z, hcard, fun x hx => (hZ x).mpr ?_⟩
  have hz : (0 : ℝ) = f x := frontier_lt_subset_eq continuous_const
    (IsLaurentTrig1D.continuous ⟨c, hc⟩) hx
  simp [hc, ← hz]

end IsLaurentTrig1D

/-- Circle coordinates for the one-dimensional product torus. -/
def torusPoint1D (x : UnitAddCircle) : Torus 1 := fun _ => x

private theorem slice_coordinates {q : ℕ} (hq : 0 < q) (R : ℝ) (θ : Torus 1)
    (F : Fin q → Torus 1 → ℝ) (a : Fin q) (d : ℤ) (δ : ℝ) :
    torusPoint1D ⁻¹' sliceSet hq R θ F a d 1 δ =
      let f := fun x => F a (torusPoint1D x)
      let g := fun x => R ^ d * F (shiftModFin hq a d) (torusPoint1D (x + d • θ 0))
      {x | 0 < f x} ∩ ({x | 0 < g x - f x} ∩ {x | 0 < δ * f x - g x}) := by
  ext x
  have e : torusPoint1D x + d • θ = torusPoint1D (x + d • θ 0) := by
    ext i
    rw [Subsingleton.elim i 0]
    rfl
  simp [sliceSet, e, sub_pos]

/-- Each slice is open and has at most six times the frequency bound in frontier points. -/
theorem sliceSet_frontier_1D {q Δ : ℕ} (hq : 0 < q) (R : ℝ) (θ : Torus 1)
    (F : Fin q → Torus 1 → ℝ) (hF : ∀ a, IsLaurentTrig1D Δ (fun x => F a (torusPoint1D x)))
    (a : Fin q) (d : ℤ) (δ : ℝ) :
    IsOpen (torusPoint1D ⁻¹' sliceSet hq R θ F a d 1 δ) ∧
      ∃ Z : Finset UnitAddCircle, Z.card ≤ 6 * Δ ∧
        frontier (torusPoint1D ⁻¹' sliceSet hq R θ F a d 1 δ) ⊆ Z := by
  let f := fun x => F a (torusPoint1D x)
  let g := fun x => R ^ d * F (shiftModFin hq a d) (torusPoint1D (x + d • θ 0))
  have hf : IsLaurentTrig1D Δ f := hF a
  have hg : IsLaurentTrig1D Δ g := ((hF _).translate (d • θ 0)).const_mul _
  have hl := hg.sub hf
  have hu := (hf.const_mul δ).sub hg
  rw [slice_coordinates]
  constructor
  · exact (isOpen_lt continuous_const hf.continuous).inter
      ((isOpen_lt continuous_const hl.continuous).inter (isOpen_lt continuous_const hu.continuous))
  obtain ⟨A, hA, hAf⟩ := hf.frontier_pos
  obtain ⟨B, hB, hBf⟩ := hl.frontier_pos
  obtain ⟨C, hC, hCf⟩ := hu.frontier_pos
  refine ⟨A ∪ (B ∪ C), ?_, ?_⟩
  · have := Finset.card_union_le A (B ∪ C)
    have := Finset.card_union_le B C
    omega
  · intro x hx
    rcases frontier_inter_subset _ _ hx with h | h
    · exact Finset.mem_union_left _ (hAf h.1)
    · apply Finset.mem_union_right
      rcases frontier_inter_subset _ _ h.2 with t | t
      · exact Finset.mem_union_left _ (hBf t.1)
      · exact Finset.mem_union_right _ (hCf t.2)

/-- The open arc of width ε centered at x, in coordinates of period one. -/
def openArc1D (x : UnitAddCircle) (ε : ℝ) : Set UnitAddCircle :=
  (fun t : ℝ => x + (t : UnitAddCircle)) '' Ioo (-(ε / 2)) (ε / 2)

theorem isOpen_openArc1D (x : UnitAddCircle) (ε : ℝ) : IsOpen (openArc1D x ε) :=
  ((isOpenMap_add_left x).comp QuotientAddGroup.isOpenMap_coe) _ isOpen_Ioo

private theorem arc_subset_ball (x : UnitAddCircle) (ε : ℝ) :
    openArc1D x ε ⊆ Metric.ball x (ε / 2) := by
  rintro y ⟨t, ht, rfl⟩
  change dist (x + (t : UnitAddCircle)) x < ε / 2
  rw [dist_eq_norm, add_sub_cancel_left]
  exact (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (1 : ℝ))).trans_lt
    (abs_lt.mpr ht)

private theorem disjoint_arc_of_avoids_frontier {U : Set UnitAddCircle} (hU : IsOpen U)
    {x : UnitAddCircle} {ε : ℝ} (hε : 0 < ε) (hx : x ∉ U)
    (hf : Disjoint (openArc1D x ε) (frontier U)) : Disjoint (openArc1D x ε) U := by
  have hc : IsPreconnected (openArc1D x ε) :=
    isPreconnected_Ioo.image _ ((continuous_const.add (AddCircle.continuous_mk' 1)).continuousOn)
  have hcenter : x ∈ openArc1D x ε :=
    ⟨0, ⟨by linarith, by linarith⟩, by simp⟩
  by_contra h
  apply hx
  apply hc.subset_of_closure_inter_subset hU (not_disjoint_iff_nonempty_inter.mp h) _ hcenter
  intro y hy
  by_contra hyU
  exact Set.disjoint_left.mp hf hy.2 (hU.frontier_eq.symm ▸ ⟨hy.1, hyU⟩)

private theorem real_volume_root_balls_le (Z : Finset UnitAddCircle) {w : ℝ} (hw : 0 ≤ w) :
    volume.real (⋃ z ∈ Z, Metric.closedBall z (w / 2)) ≤ Z.card * w := by
  calc
    _ ≤ ∑ z ∈ Z, volume.real (Metric.closedBall z (w / 2)) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _z ∈ Z, w := by
      apply Finset.sum_le_sum
      intro z _
      rw [Measure.real, AddCircle.volume_closedBall, ENNReal.toReal_ofReal (by positivity)]
      exact (min_le_right _ _).trans (by linarith)
    _ = _ := by simp

/-- A positive-measure set of clean centers survives after excluding short arcs
around the frontiers of the first N forbidden sets. The width is w/N. -/
theorem exists_clean_arcs_of_finite_frontiers (I : Set UnitAddCircle) (hI : IsOpen I)
    (J : ℕ → Set UnitAddCircle) (M : ℕ) (hJ : ∀ d, IsOpen (J d))
    (hfront : ∀ d, ∃ Z : Finset UnitAddCircle, Z.card ≤ M ∧ frontier (J d) ⊆ Z)
    (hbudget : (∑' d, volume (J d)) < volume I) :
    ∃ w ∈ Ioc (0 : ℝ) (1 / 2), ∀ N : ℕ, 0 < N → ∃ x : UnitAddCircle,
      openArc1D x (w / N) ⊆ I ∧ ∀ d < N, Disjoint (openArc1D x (w / N)) (J d) := by
  let E := I \ ⋃ d, J d
  have hE : 0 < volume E := by
    by_contra! hz
    have heq : volume E = 0 := le_antisymm hz bot_le
    have cover : I ⊆ E ∪ ⋃ d, J d := by
      intro x hx
      by_cases h : x ∈ ⋃ d, J d
      · exact Or.inr h
      · exact Or.inl ⟨hx, h⟩
    have hm := (measure_mono (μ := volume) cover).trans (measure_union_le _ _)
    rw [heq, zero_add] at hm
    exact hbudget.not_ge (hm.trans (measure_iUnion_le _))
  obtain ⟨K, hKE, hK, hmass⟩ := (hI.measurableSet.diff
    (MeasurableSet.iUnion (fun d => (hJ d).measurableSet))).exists_lt_isCompact_of_ne_top
      (measure_ne_top volume E) hE
  obtain ⟨ρ, hρ, hthick⟩ := hK.exists_thickening_subset_open hI
    (fun x hx => (hKE hx).1)
  have hmass' : 0 < volume.real K := ENNReal.toReal_pos hmass.ne' (measure_ne_top volume _)
  let w := min (min (1 / 2 : ℝ) ρ) (volume.real K / (2 * ((M : ℝ) + 1)))
  have hw : 0 < w := lt_min (lt_min (by norm_num) hρ) (div_pos hmass' (by positivity))
  have hsmall : w * M < volume.real K := by
    have h1 : w ≤ volume.real K / (2 * ((M : ℝ) + 1)) := min_le_right _ _
    have h2 := (le_div_iff₀ (by positivity : 0 < 2 * ((M : ℝ) + 1))).mp h1
    nlinarith [mul_nonneg hw.le (Nat.cast_nonneg (α := ℝ) M)]
  refine ⟨w, ⟨hw, (min_le_left _ _).trans (min_le_left _ _)⟩, ?_⟩
  intro N hN
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  let ε := w / N
  have hε : 0 < ε := div_pos hw hNR
  have hεw : ε ≤ w := div_le_self hw.le (by exact_mod_cast hN)
  choose Z hZ hcover using hfront
  let roots := (Finset.range N).biUnion Z
  have hroots : roots.card ≤ N * M := by
    simpa [roots] using Finset.card_biUnion_le_card_mul (Finset.range N) Z M (fun d _ => hZ d)
  let tubes := ⋃ z ∈ roots, Metric.closedBall z (ε / 2)
  have htubes : volume.real tubes < volume.real K := calc
    _ ≤ roots.card * ε := real_volume_root_balls_le roots hε.le
    _ ≤ ((N : ℝ) * M) * ε := by
      apply mul_le_mul_of_nonneg_right _ hε.le
      exact_mod_cast hroots
    _ = w * M := by dsimp [ε]; field_simp
    _ < _ := hsmall
  obtain ⟨x, hxK, hx⟩ := Set.not_subset.mp (fun h => htubes.not_ge (measureReal_mono h (measure_ne_top volume tubes)))
  refine ⟨x, ?_, ?_⟩
  · intro y hy
    apply hthick
    apply Metric.mem_thickening_iff.mpr
    exact ⟨x, hxK, (arc_subset_ball x ε hy).trans_le (by
      have : w ≤ ρ := (min_le_left _ _).trans (min_le_right _ _)
      linarith)⟩
  · intro d hd
    apply disjoint_arc_of_avoids_frontier (hJ d) hε
    · exact fun h => (hKE hxK).2 (mem_iUnion.mpr ⟨d, h⟩)
    · apply Set.disjoint_left.mpr
      intro y hy hf
      apply hx
      apply mem_iUnion₂.mpr
      refine ⟨y, Finset.mem_biUnion.mpr ⟨d, Finset.mem_range.mpr hd, hcover d hf⟩, ?_⟩
      change dist x y ≤ ε / 2
      rw [dist_comm x y]
      exact (Metric.mem_ball.mp (arc_subset_ball x ε hy)).le


private theorem volume_preimage_torusPoint1D (S : Set (Torus 1)) :
    volume (torusPoint1D ⁻¹' S) = torusHaar 1 S :=
  ((volume_preserving_funUnique (Fin 1) UnitAddCircle).symm _).measure_preimage_equiv S

/-- Lemma 5.7 in dimension one. For every sufficiently fine scale ε = ε₁/N
there is an open arc of width ε inside I avoiding all non-excepted slices
with integer shift d < c₂/ε. The tail budget is measured in normalized Haar measure. -/
theorem lem_5_7_clean_cubes_1D {q Δ D₀ : ℕ} (hq : 0 < q) (R : ℝ) (θ : Torus 1)
    (F : Fin q → Torus 1 → ℝ) (hF : ∀ a, IsLaurentTrig1D Δ (fun x => F a (torusPoint1D x)))
    (a : Fin q) (δ : ℝ) (I : Set (Torus 1)) (hI : IsOpen I) (B : Finset ℕ)
    (hShort : ∀ d : ℤ, d < D₀ → d ≠ 0 → (∀ b ∈ B, (b : ℤ) ≠ d) →
      Disjoint I (sliceSet hq R θ F a d 1 δ))
    (hTail : (∑' d : {d : ℕ // D₀ ≤ d ∧ d ∉ B},
      torusHaar 1 (sliceSet hq R θ F a d.val 1 δ)) < torusHaar 1 I / 10) :
    ∃ c₂ > (0 : ℝ), ∃ ε₁ ∈ Ioc (0 : ℝ) (1 / 2), ∀ N : ℕ, 1 ≤ N →
      let ε := ε₁ / N
      ∃ x : UnitAddCircle, let Q := torusPoint1D '' openArc1D x ε
        IsOpen Q ∧ Q ⊆ I ∧ ∀ d : ℤ, (d : ℝ) < c₂ / ε → d ≠ 0 →
          (∀ b ∈ B, (b : ℤ) ≠ d) → Disjoint Q (sliceSet hq R θ F a d 1 δ) := by
  let A : Set ℕ := {d | D₀ ≤ d ∧ d ∉ B}
  let S (d : ℕ) := sliceSet hq R θ F a d 1 δ
  let J (d : ℕ) := if d ∈ A then torusPoint1D ⁻¹' S d else ∅
  have hJ (d) : IsOpen (J d) ∧ ∃ Z : Finset UnitAddCircle,
      Z.card ≤ 6 * Δ ∧ frontier (J d) ⊆ Z := by
    by_cases h : d ∈ A
    · simpa only [J, ite_eq_left h, S] using sliceSet_frontier_1D hq R θ F hF a d δ
    · simp only [J, ite_eq_right h, isOpen_empty, frontier_empty, empty_subset, and_true, true_and]
      exact ⟨∅, by simp⟩
  have budget : (∑' d, volume (J d)) < volume (torusPoint1D ⁻¹' I) := by
    rw [volume_preimage_torusPoint1D]
    calc
      _ = ∑' d : A, torusHaar 1 (S d) := by
        rw [tsum_subtype A (fun d => torusHaar 1 (S d))]
        apply tsum_congr
        intro d
        by_cases h : d ∈ A <;> simp [J, h, indicator, volume_preimage_torusPoint1D]
      _ < torusHaar 1 I / 10 := hTail
      _ ≤ torusHaar 1 I := by
        calc
          _ ≤ torusHaar 1 I / 1 := by gcongr; norm_num
          _ = _ := div_one _
  obtain ⟨w, hw, hclean⟩ := exists_clean_arcs_of_finite_frontiers _ (hI.preimage
    (continuous_pi fun _ => continuous_id)) J (6 * Δ) (fun d => (hJ d).1) (fun d => (hJ d).2) budget
  refine ⟨w, hw.1, w, hw, ?_⟩
  intro N hN
  obtain ⟨x, hx, hcuts⟩ := hclean N hN
  refine ⟨x, ?_, image_subset_iff.mpr hx, ?_⟩
  · exact (Homeomorph.funUnique (Fin 1) UnitAddCircle).symm.isOpenMap _ (isOpen_openArc1D _ _)
  intro d hd hd0 hdB
  by_cases hshort : d < D₀
  · exact (hShort d hshort hd0 hdB).mono_left (image_subset_iff.mpr hx)
  have hdn : (d.toNat : ℤ) = d := Int.toNat_of_nonneg (by omega)
  have hgood : d.toNat ∈ A := by
    constructor
    · omega
    · exact fun h => hdB d.toNat h hdn
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hcancel : w / (w / (N : ℝ)) = N := by field_simp [hw.1.ne']
  rw [hcancel] at hd
  have hd' : d < (N : ℤ) := by exact_mod_cast hd
  have cut := hcuts d.toNat (by omega)
  rw [show J d.toNat = torusPoint1D ⁻¹' S d.toNat from ite_eq_left hgood] at cut
  apply Set.disjoint_left.mpr
  rintro _ ⟨y, hy, rfl⟩ hslice
  exact Set.disjoint_left.mp cut hy (show torusPoint1D y ∈ S d.toNat by simpa [S, hdn] using hslice)

end RecurrenceMSO
