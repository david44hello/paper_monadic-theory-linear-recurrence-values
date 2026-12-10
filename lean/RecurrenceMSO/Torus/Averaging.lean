/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import RecurrenceMSO.Torus.AveragingCount
import RecurrenceMSO.Torus.Weyl
import RecurrenceMSO.Torus.WeylSets
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Order.Compact

/-!
# The averaging principle on a torus
-/

@[expose] public section

namespace RecurrenceMSO

open MeasureTheory Filter
open scoped Topology

private theorem frontier_iUnion_null {D : ℕ} {ι : Type*} [Fintype ι]
    (s : ι → Set (Torus D)) (h : ∀ i, volume (frontier (s i)) = 0) :
    volume (frontier (⋃ i, s i)) = 0 := by
  have hs : frontier (⋃ i, s i) ⊆ ⋃ i, frontier (s i) := by
    simpa using Finset.univ.frontier_biUnion_subset s
  exact measure_mono_null hs (measure_iUnion_null h)

/-- The union of all small nonnegative component levels has arbitrarily small measure.
The cutoff is uniform in the starting index. -/
theorem exists_small_level_union {D q : ℕ} (F : Fin q → Torus D → ℝ)
    (hc : ∀ a, Continuous (F a)) (hz : ∀ a, volume {x | F a x = 0} = 0)
    {A R ε : ℝ} (hA : 0 < A) (hR : 1 < R) (hε : 0 < ε) (D0 : ℕ) :
    ∃ k : ℕ, D0 ≤ k ∧
      (volume (⋃ a, {x : Torus D | 0 ≤ F a x ∧ F a x ≤ A / R ^ k})).toReal < ε := by
  let S (a : Fin q) (k : ℕ) := {x : Torus D | 0 ≤ F a x ∧ F a x ≤ A / R ^ k}
  have hRp : 0 < R := zero_lt_one.trans hR
  have hcvg : Tendsto (fun k : ℕ => A / R ^ k) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt hR).const_div_atTop A
  have hone (a : Fin q) : Tendsto (fun k => (volume (S a k)).toReal) atTop (𝓝 0) := by
    have hmeas (k) : MeasurableSet (S a k) :=
      (isClosed_le continuous_const (hc a)).measurableSet.inter
        (isClosed_le (hc a) continuous_const).measurableSet
    have hanti : Antitone (S a) := by
      intro i j hij x hx
      exact ⟨hx.1, hx.2.trans (div_le_div_of_nonneg_left hA.le (pow_pos hRp i)
        (pow_le_pow_right₀ hR.le hij))⟩
    have hinter : volume (⋂ k, S a k) = 0 := by
      apply measure_mono_null _ (hz a)
      intro x hx
      have hall := Set.mem_iInter.mp hx
      exact le_antisymm (ge_of_tendsto hcvg (Eventually.of_forall fun k => (hall k).2)) (hall 0).1
    have ht := tendsto_measure_iInter_atTop (μ := volume)
      (fun k => (hmeas k).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    rw [hinter] at ht
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  have hsum : Tendsto (fun k => ∑ a, (volume (S a k)).toReal) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun a _ => hone a)
  obtain ⟨k, hk, hsmall⟩ := ((eventually_ge_atTop D0).and (hsum.eventually_lt_const hε)).exists
  refine ⟨k, hk, lt_of_le_of_lt ?_ hsmall⟩
  have hle := measure_iUnion_fintype_le volume (fun a => S a k)
  have hfin : ∑ a, volume (S a k) ≠ ⊤ := ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _
  simpa [ENNReal.toReal_sum, measure_ne_top] using ENNReal.toReal_mono hfin hle

/-- A fixed finite union of admissible slices is controlled by the full tail sum. -/
private theorem finite_slice_union {D : ℕ} (J : ℕ → Set (Torus D)) (ok : ℕ → Prop)
    (K : ℕ) (hbd : ∀ d, ok d → volume (frontier (J d)) = 0) :
    ∃ S : Set (Torus D), (∀ d, d < K → ok d → J d ⊆ S) ∧
      volume (frontier S) = 0 ∧ volume S ≤ ∑' d : {d // ok d}, volume (J d) := by
  classical
  let U := ⋃ i : {i : Fin K // ok i.val}, J i.val.val
  refine ⟨U, fun d hd ho => Set.subset_iUnion_of_subset (⟨⟨d, hd⟩, ho⟩ : {i : Fin K // ok i.val})
    (Set.Subset.rfl), frontier_iUnion_null _ (fun i => hbd _ i.property), ?_⟩
  apply le_trans _ (measure_iUnion_le (μ := volume) (fun d : {d // ok d} => J d))
  apply measure_mono
  exact Set.iUnion_subset fun i =>
    Set.subset_iUnion_of_subset (⟨i.val.val, i.property⟩ : {d // ok d}) Set.Subset.rfl

/-- Subtract the two exceptional counts before passing to a strict eventual lower bound. -/
private theorem eventually_card_lower (G B E H : ℕ → Finset ℕ) {u v w : ℝ} (K : ℕ)
    (hg : Tendsto (fun N => ((G N).card : ℝ) / N) atTop (𝓝 u))
    (hb : Tendsto (fun N => ((B N).card : ℝ) / N) atTop (𝓝 v))
    (he : Tendsto (fun N => ((E N).card : ℝ) / N) atTop (𝓝 w))
    (hs : ∀ᶠ N in atTop, (G N).card ≤ (H N).card + (B N).card + (E N).card * K)
    (hgap : (4 : ℝ) / 5 * u < u - v - w * K) :
    ∀ᶠ N in atTop, (4 : ℝ) / 5 * u * N ≤ (H N).card := by
  have ht := ((hg.sub hb).sub (he.mul_const (K : ℝ))).eventually_const_lt hgap
  filter_upwards [ht, hs, eventually_ge_atTop 1] with N h hcard hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hcard' : ((G N).card : ℝ) ≤ (H N).card + (B N).card + (E N).card * K := by
    exact_mod_cast hcard
  change 4 / 5 * u < (G N).card / (N : ℝ) - (B N).card / (N : ℝ) -
    ((E N).card / (N : ℝ)) * K at h
  field_simp [hN'.ne'] at h
  linarith

/-- Long shifts have few starting indices. A witness belongs to the small-level union in
`[N,4N]`, and each witness accounts for at most `K` starts. -/
theorem count_long_slices {D q N N0 T r cut K L : ℕ} (hq : 0 < q) (hqT : q ∣ T)
    {R β c M : ℝ} (hR : 1 < R) (hβ : 0 < β) (hc : 0 < c)
    (θ : Torus D) (F : Fin q → Torus D → ℝ) (I : Set (Torus D))
    (hlow : ∀ x ∈ I, c ≤ F (modFin hq r) x) (hupp : ∀ x, F (modFin hq r) x ≤ M)
    (hK : β * M ≤ R ^ K * c) (hL : β * M ≤ R ^ L)
    (hN : N0 ≤ N) (hNL : 2 * L ≤ N)
    (hgr : ∀ m : ℕ, N0 ≤ m → R ^ ((2 : ℝ) / 3 * m) ≤ |domPart hq R θ F m|)
    (B : Finset ℕ) (hB : ∀ n ∈ B, n ∈ orbitWindow θ I T r N (2 * N) ∧
      ∃ d : ℕ, cut ≤ d ∧ (n : ℤ) • θ ∈ sliceSet hq R θ F (modFin hq r) d 1 β) :
    B.card ≤ (orbitWindow θ (⋃ a, {x | 0 ≤ F a x ∧ F a x ≤ β * M / R ^ cut})
      1 0 N (4 * N)).card * K := by
  let v := domPart hq R θ F
  let Rel (n m : ℕ) := v n < v m ∧ v m < β * v n
  have hRp : 0 < R := zero_lt_one.trans hR
  have hidx {n} (hn : n ∈ B) : modFin hq n = modFin hq r :=
    Fin.ext (Nat.ModEq.of_dvd hqT (mem_orbitWindow.mp (hB n hn).1).2.2.1)
  have hlo {n} (hn : n ∈ B) : R ^ n * c ≤ v n := by
    dsimp [v, domPart]
    rw [hidx hn]
    exact mul_le_mul_of_nonneg_left (hlow _ (mem_orbitWindow.mp (hB n hn).1).2.2.2)
      (pow_nonneg hRp.le _)
  have hup {n} (hn : n ∈ B) : β * v n ≤ R ^ n * (β * M) := by
    dsimp [v, domPart]
    rw [hidx hn, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hRp.le _)
    exact mul_le_mul_of_nonneg_left (hupp _) hβ.le
  apply card_le_witness_mul B _ Rel K
  · intro n hn
    obtain ⟨hw, d, hd, hs⟩ := hB n hn
    obtain ⟨hnN, hn2, _, _⟩ := mem_orbitWindow.mp hw
    have hdiff : (((n + d : ℕ) : ℤ) - n) = d := by push_cast; omega
    rw [← hidx hn, ← hdiff, mem_sliceSet_sub_iff hq hRp] at hs
    obtain ⟨hp, h₁, h₂⟩ := hs
    rw [one_mul] at h₁
    have hpos := hp.trans h₁
    have hupper := h₂.trans_le (hup hn)
    have hm := le_four_mul_of_growth hR hL hNL hn2 (hgr (n + d) (by omega)) hpos.le hupper
    refine ⟨n + d, mem_orbitWindow.mpr ⟨by omega, hm, by omega, ?_⟩, h₁, h₂⟩
    apply Set.mem_iUnion.mpr
    refine ⟨modFin hq (n + d), ?_, ?_⟩
    · exact ((mul_pos_iff_of_pos_left (pow_pos hRp (n + d))).mp hpos).le
    · change R ^ (n + d) * F _ _ < _ at hupper
      rw [pow_add, mul_assoc] at hupper
      have hfd := (mul_lt_mul_iff_right₀ (pow_pos hRp n)).mp hupper
      rw [le_div_iff₀ (pow_pos hRp cut), mul_comm]
      refine le_trans ?_ hfd.le
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR.le hd)
        ((mul_pos_iff_of_pos_left (pow_pos hRp (n + d))).mp hpos).le
  · intro m _ i hi him j hj hjm
    exact lt_add_of_common_witness hR.le hc hK ((hlo hi).trans_lt him.1) (hjm.2.trans_le (hup hj))


/-- Theorem 5.3. A continuous pattern with a sufficiently small slice tail yields the
stated lower bound on discrete pattern realizations, and a realization above every cutoff. -/
theorem thm_5_3_averaging_principle {D q0 ℓ T D0 N0 : ℕ}
    (hq0 : 0 < q0) (hℓ : 2 ≤ ℓ) (hT : 2 ≤ T) (hqT : q0 ∣ T) (_hD0 : 1 ≤ D0)
    (R : ℝ) (hR : 1 < R) (θ₀ : Torus D) (hθ : IsIrrationalRotation ((q0 : ℤ) • θ₀))
    (F : Fin q0 → Torus D → ℝ) (hF_cont : ∀ a, Continuous (F a))
    (hF_zero : ∀ a, volume {x : Torus D | F a x = 0} = 0)
    (hF_bdry : ∀ a (c : ℝ), 0 < c → volume (frontier {x : Torus D | 0 ≤ F a x ∧ F a x ≤ c}) = 0)
    (hGrow : ∀ m : ℕ, N0 ≤ m → R ^ ((2 : ℝ) / 3 * m) ≤ |domPart hq0 R θ₀ F m|)
    (t : Fin ℓ → ℕ) (I : Set (Torus D))
    (_hI_open : IsOpen I) (hI_bdry : volume (frontier I) = 0) (hI_pos : 0 < (volume I).toReal)
    (cmin : ℝ) (hcmin : 0 < cmin)
    (hFcmin : ∀ x ∈ I, cmin ≤ F (modFin hq0 (t ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hℓ⟩)) x)
    (b : Fin ℓ → ℕ) (hb0 : b ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hℓ⟩ = 0)
    (_hb_pos : ∀ j : Fin ℓ, 0 < j.1 → 1 ≤ b j)
    (hb_mod : ∀ j : Fin ℓ,
      ((b j : ℤ) - ((t j : ℤ) - (t ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hℓ⟩ : ℤ))) % (T : ℤ) = 0)
    (δ : Fin ℓ → ℝ) (hδ0 : δ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hℓ⟩ = 1)
    (hδ_mono : StrictMono δ) (_hδ_lt : ∀ j : Fin ℓ, δ j < Real.sqrt R)
    (hWin : ∀ x ∈ I, ∀ (j : Fin ℓ) (hj : 0 < j.1),
      δ ⟨j.1 - 1, Nat.lt_trans (Nat.sub_lt hj Nat.one_pos) j.2⟩ *
        F (modFin hq0 (t ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hℓ⟩)) x <
        R ^ (b j) * F (modFin hq0 (t j)) (x + (b j : ℤ) • θ₀) ∧
      R ^ (b j) * F (modFin hq0 (t j)) (x + (b j : ℤ) • θ₀) <
        δ j * F (modFin hq0 (t ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hℓ⟩)) x)
    (hShort : ∀ d : ℤ, d < (D0 : ℤ) → (∀ j : Fin ℓ, (b j : ℤ) ≠ d) →
      Disjoint I (sliceSet hq0 R θ₀ F
        (modFin hq0 (t ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hℓ⟩)) d 1
        (δ ⟨ℓ - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hℓ) Nat.one_pos⟩)))
    (hSliceBdry : ∀ d : ℕ, D0 ≤ d →
      volume (frontier (sliceSet hq0 R θ₀ F
        (modFin hq0 (t ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hℓ⟩)) d 1
        (δ ⟨ℓ - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hℓ) Nat.one_pos⟩))) = 0)
    (hTail : ∑' d : {d : ℕ // D0 ≤ d ∧ ∀ j : Fin ℓ, b j ≠ d},
      volume (sliceSet hq0 R θ₀ F
        (modFin hq0 (t ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hℓ⟩)) d.1 1
        (δ ⟨ℓ - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hℓ) Nat.one_pos⟩)) <
      volume I / 10) :
    (∃ N1 : ℕ, ∀ N : ℕ, N1 ≤ N →
      ((4 : ℝ) / 5) * ((volume I).toReal / (T : ℝ)) * (N : ℝ) ≤
        (({n : ℕ | N ≤ n ∧ n ≤ 2 * N ∧
          n % T = t ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hℓ⟩ % T ∧
          SatisfiesDPR hq0 R θ₀ F ℓ N T t (fun j => n + b j)}.ncard) : ℝ)) ∧
    (∀ N : ℕ, 1 ≤ N → ∃ ns : Fin ℓ → ℕ, SatisfiesDPR hq0 R θ₀ F ℓ N T t ns) := by
  classical
  -- The explicit null-frontier and slice hypotheses suffice for the counting argument.
  have windows (S : Set (Torus D)) (hs : volume (frontier S) = 0) (p r k : ℕ)
      (hp : 0 < p) (hk : 1 ≤ k) :
      Tendsto (fun N : ℕ => ((orbitWindow θ₀ S p r N (k * N)).card : ℝ) / N) atTop
        (𝓝 (((k : ℝ) - 1) * (volume S).toReal / p)) := by
    have hstep : IsIrrationalRotation (p • θ₀) := by
      simpa only [natCast_zsmul] using
        hθ.of_zsmul.zsmul (q := (p : ℤ)) (by exact_mod_cast hp.ne')
    exact weyl_count_orbitWindow θ₀ S hs p r k hp hk
      (weyl_continuous ((r % p) • θ₀) (p • θ₀) hstep)
  let z : Fin ℓ := ⟨0, by omega⟩
  let last : Fin ℓ := ⟨ℓ - 1, by omega⟩
  let r := t z
  let a := modFin hq0 r
  let β := δ last
  let J (d : ℕ) := sliceSet hq0 R θ₀ F a d 1 β
  let ok (d : ℕ) := D0 ≤ d ∧ ∀ j, b j ≠ d
  let u := (volume I).toReal / T
  have hpT : 0 < T := by omega
  have hpT' : 0 < (T : ℝ) := by exact_mod_cast hpT
  have hu : 0 < u := div_pos hI_pos hpT'
  have hβ : 0 < β := by
    have hz : z ≤ last := Fin.le_def.mpr (Nat.zero_le _)
    have := hδ_mono.monotone hz
    change δ z ≤ β at this
    linarith only [this, hδ0]
  obtain ⟨xmax, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (hF_cont a).continuousOn
  let M := max 1 (F a xmax)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hupp (x) : F a x ≤ M := (hmax (Set.mem_univ x)).trans (le_max_right _ _)
  -- A gap of K between two starts is incompatible with a shared witness.
  obtain ⟨K, hk⟩ := pow_unbounded_of_one_lt (β * M / cmin) hR
  have hK := ((div_lt_iff₀ hcmin).mp hk).le
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (β * M) hR
  -- The window for witnesses has length 3N, so this cutoff gives 3K μ(E) < u/10.
  have hden : 0 < 40 * ((K : ℝ) + 1) := by positivity
  obtain ⟨cut, _, hsmall⟩ := exists_small_level_union F hF_cont hF_zero
    (mul_pos hβ hM) hR (div_pos hu hden) D0
  let E := ⋃ a', {x : Torus D | 0 ≤ F a' x ∧ F a' x ≤ β * M / R ^ cut}
  have heBd : volume (frontier E) = 0 :=
    frontier_iUnion_null _ (fun i => hF_bdry i _ (div_pos (mul_pos hβ hM)
      (pow_pos (zero_lt_one.trans hR) cut)))
  obtain ⟨S, hS, hsBd, hsMeas⟩ := finite_slice_union J ok cut (fun d hd => hSliceBdry d hd.1)
  have hslt : volume S < volume I / 10 := hsMeas.trans_lt hTail
  have hsr : (volume S).toReal < (volume I).toReal / 10 := by
    have hf : volume I / 10 ≠ ⊤ := ENNReal.div_ne_top (measure_ne_top _ _) (by norm_num)
    simpa [ENNReal.toReal_div] using (ENNReal.toReal_lt_toReal (measure_ne_top _ _) hf).mpr hslt
  let G (N : ℕ) := orbitWindow θ₀ I T r N (2 * N)
  -- Visits to the finite union S cover the medium-shift exceptions B₁.
  let B (N : ℕ) := orbitWindow θ₀ S T r N (2 * N)
  let W (N : ℕ) := orbitWindow θ₀ E 1 0 N (4 * N)
  let B₂ (N : ℕ) := (G N).filter fun n : ℕ => ∃ d : ℕ, cut ≤ d ∧ (n : ℤ) • θ₀ ∈ J d
  let H (N : ℕ) := (Finset.Icc N (2 * N)).filter fun n =>
    n % T = r % T ∧ SatisfiesDPR hq0 R θ₀ F ℓ N T t (fun j => n + b j)
  have hfinite (N : ℕ) (hN : N0 ≤ N) (hNL : 2 * L ≤ N) :
      (G N).card ≤ (H N).card + (B N).card + (W N).card * K := by
    have hlong : (B₂ N).card ≤ (W N).card * K := count_long_slices (cut := cut) hq0 hqT hR hβ hcmin
      θ₀ F I hFcmin hupp hK hL.le hN hNL hGrow (B₂ N) (fun _ hn => Finset.mem_filter.mp hn)
    have hcover : G N ⊆ (H N ∪ B N) ∪ B₂ N := by
      intro n hn
      obtain ⟨hnN, hn2, hres, hx⟩ := mem_orbitWindow.mp hn
      have hpat := dpr_or_long_slice hq0 hℓ (zero_lt_one.trans hR) θ₀ F t b δ z last
        rfl rfl hb0 hδ0 hδ_mono.monotone hnN hres hqT hb_mod
        (hcmin.trans_le (hFcmin _ hx)) (hWin _ hx)
        (fun d hd hne => Set.disjoint_left.mp (hShort d hd hne) hx)
      rcases hpat with hdpr | ⟨d, hd, hne, hsl⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hnN, hn2⟩, hres, hdpr⟩))
      · by_cases hcut : d < cut
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (mem_orbitWindow.mpr ⟨hnN, hn2, hres, hS d hcut ⟨hd, hne⟩ hsl⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, d, by omega, hsl⟩)
    have h := Finset.card_le_card hcover
    have h₁ := Finset.card_union_le (H N ∪ B N) (B₂ N)
    have h₂ := Finset.card_union_le (H N) (B N)
    omega
  have hg : Tendsto (fun N => ((G N).card : ℝ) / N) atTop (𝓝 u) := by
    convert windows I hI_bdry T r 2 hpT (by decide) using 2
    norm_num [G, u]
  have hb : Tendsto (fun N => ((B N).card : ℝ) / N) atTop (𝓝 ((volume S).toReal / T)) := by
    convert windows S hsBd T r 2 hpT (by decide) using 2
    norm_num [B]
  have hw : Tendsto (fun N => ((W N).card : ℝ) / N) atTop (𝓝 (3 * (volume E).toReal)) := by
    convert windows E heBd 1 0 4 (by decide) (by decide) using 2
    norm_num [W]
  have hv : (volume S).toReal / T < u / 10 := by
    dsimp [u]
    rw [div_right_comm]
    exact div_lt_div_of_pos_right hsr hpT'
  change (volume E).toReal < u / (40 * ((K : ℝ) + 1)) at hsmall
  have hw' := (lt_div_iff₀ hden).mp hsmall
  have hgap : 4 / 5 * u < u - (volume S).toReal / T - (3 * (volume E).toReal) * K := by
    nlinarith [ENNReal.toReal_nonneg (a := volume E)]
  have hev := eventually_card_lower G B W H K hg hb hw
    ((eventually_ge_atTop N0).and (eventually_ge_atTop (2 * L)) |>.mono
      (fun N hn => hfinite N hn.1 hn.2)) hgap
  obtain ⟨N1, hcount⟩ := eventually_atTop.mp hev
  refine ⟨⟨N1, fun N hN => ?_⟩, ?_⟩
  · have hset : {n : ℕ | N ≤ n ∧ n ≤ 2 * N ∧ n % T = r % T ∧
        SatisfiesDPR hq0 R θ₀ F ℓ N T t (fun j => n + b j)} = (H N : Set ℕ) := by
      ext n
      simp [H, and_assoc]
    rw [hset, Set.ncard_coe_finset]
    exact hcount N hN
  · intro N hN
    let P := max N N1
    have hNP : N ≤ P := le_max_left _ _
    have hP : 0 < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
    have hposcard : 0 < ((H P).card : ℝ) :=
      lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) hu) hP) (hcount P (le_max_right _ _))
    obtain ⟨n, hn⟩ := Finset.card_pos.mp (show 0 < (H P).card by exact_mod_cast hposcard)
    have hdpr := (Finset.mem_filter.mp hn).2.2
    exact ⟨_, fun j => hNP.trans (hdpr.1 j), hdpr.2⟩

end RecurrenceMSO
