/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import RecurrenceMSO.Defs.Torus

/-! # Real analyticity of trigonometric polynomials in torus coordinates -/

@[expose] public section

noncomputable section
namespace RecurrenceMSO

open UnitAddTorus
variable {D : ℕ}

/-- Complex trigonometric polynomials are finite linear combinations of torus characters. -/
def IsTrigPolynomial (f : C(Torus D, ℂ)) : Prop :=
  f ∈ Submodule.span ℂ (Set.range (mFourier (d := Fin D)))

/-- Project standard real coordinates to the torus. -/
def toUnitTorus (z : Fin D → ℝ) : Torus D := fun i => (z i : UnitAddCircle)

/-- A trigonometric polynomial lifts to a real-analytic complex-valued function
on the entire covering space. -/
theorem IsTrigPolynomial.analyticAt {f : C(Torus D, ℂ)} (hf : IsTrigPolynomial f)
    (x : Fin D → ℝ) : AnalyticAt ℝ (fun z => f (toUnitTorus z)) x := by
  change f ∈ Submodule.span ℂ _ at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨m, rfl⟩ := hg
    simp only [mFourier, ContinuousMap.coe_mk, toUnitTorus, fourier_coe_apply,
      Complex.ofReal_one, div_one]
    apply Finset.analyticAt_fun_prod
    intro i _
    apply (analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp
    exact analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp
      ((ContinuousLinearMap.proj i : (Fin D → ℝ) →L[ℝ] ℝ).analyticAt x))
  | zero => exact analyticAt_const
  | add f g _ _ hf hg => exact hf.add hg
  | smul c f _ hf => exact analyticAt_const.mul hf

/-- The real part of a trigonometric polynomial gives a real-analytic component lift. -/
theorem IsTrigPolynomial.analyticAt_re {f : C(Torus D, ℂ)} (hf : IsTrigPolynomial f)
    (x : Fin D → ℝ) : AnalyticAt ℝ (fun z => (f (toUnitTorus z)).re) x :=
  (Complex.reCLM.analyticAt _).comp (hf.analyticAt x)

end RecurrenceMSO
