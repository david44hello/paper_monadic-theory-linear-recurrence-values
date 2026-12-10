/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import RecurrenceMSO.Analytic.FourierLift
public import RecurrenceMSO.Analytic.SliceDecay
public import RecurrenceMSO.Analytic.Sublevel

/-! # Uniform sublevel and slice decay for trigonometric components -/

@[expose] public section

noncomputable section
namespace RecurrenceMSO

open MeasureTheory Set Metric

/-- Corollary 5.5. A finite family of nonzero real trigonometric components has
a common sublevel exponent, and every shifted slice decays exponentially in its shift. -/
theorem cor_5_5_decay {D q : ℕ} (hD : 1 ≤ D) (hq : 0 < q)
    (F : Fin q → C(Torus D, ℂ)) (hF : ∀ a, IsTrigPolynomial (F a))
    (hn : ∀ a, ∃ x, (F a x).re ≠ 0) :
    ∃ L α : ℝ, 0 < L ∧ 0 < α ∧
      (∀ a (ζ : ℝ), 0 < ζ → (volume {y | |(F a y).re| ≤ ζ}).toReal ≤ L * ζ ^ α) ∧
      (∀ (θ : Torus D) (a : Fin q) (d : ℕ) (R β M : ℝ), 0 < R → 0 < β → 0 < M →
        (∀ x, (F a x).re ≤ M) →
        (volume (sliceSet hq R θ (fun b y => (F b y).re) a d 1 β)).toReal ≤
          L * (β * M) ^ α * R ^ (-(α * d))) := by
  let center : Fin D → ℝ := fun _ => 1 / 2
  let B := closedBall center (1 / 2)
  let g (a : Fin q) (z : Fin D → ℝ) := (F a (toUnitTorus z)).re
  let V := Submodule.span ℝ (Set.range g)
  let _ : Module.Finite ℝ V := Module.Finite.span_of_finite _ (Set.finite_range _)
  have hV : ∀ f ∈ V, ∀ z ∈ B, AnalyticAt ℝ f z := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨a, rfl⟩ := hf
      exact fun z _ => (hF a).analyticAt_re z
    | zero => exact fun _ _ => analyticAt_const
    | add f h _ _ hf hh => exact fun z hz => (hf z hz).add (hh z hz)
    | smul c f _ hf => exact fun z hz => analyticAt_const.mul (hf z hz)
  obtain ⟨C, hC, m, hm, hs⟩ := lem_5_4_analytic_sublevel hD center (1/2) (by norm_num) V hV
  let normB (a : Fin q) := ⨆ z : B, |g a z.1|
  let α : ℝ := 1 / m
  have hα : 0 < α := by
    have : (0 : ℝ) < m := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
    exact div_pos zero_lt_one this
  obtain ⟨L, hL, hsub⟩ := sublevel_torus_of_bound_on_lifts (fun a y => (F a y).re)
    (fun a => Complex.continuous_re.comp (F a).continuous)
    normB (fun a => Real.iSup_nonneg fun _ => abs_nonneg _) C α hC (by
      intro a ζ hζ
      obtain ⟨x, hx⟩ := hn a
      obtain ⟨z, hz, he⟩ := exists_cube_lift x
      have hg : g a z ≠ 0 := by
        change (F a (toUnitTorus z)).re ≠ 0
        have he' : toUnitTorus z = x := he
        rwa [he']
      exact hs (g a) (Submodule.subset_span (Set.mem_range_self a)) ⟨z, hz, hg⟩ ζ hζ)
  refine ⟨L, α, hL, hα, hsub, ?_⟩
  intro θ a d R β M hR hβ hMpos hM
  exact slice_decay_of_sublevel hq hR hβ hMpos θ _ a d hM (hsub _)

end RecurrenceMSO
