/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import RecurrenceMSO.Defs.Recurrence
public import RecurrenceMSO.Defs.Torus
public import RecurrenceMSO.Defs.Matveev
public import RecurrenceMSO.Limits.GaussPow
public import RecurrenceMSO.Limits.Order5
public import RecurrenceMSO.Limits.MinimalOrder
public import RecurrenceMSO.Limits.Order8D2
public import RecurrenceMSO.Limits.Order8D1
public import RecurrenceMSO.Limits
public import RecurrenceMSO.R3.NoLowerPartner
public import RecurrenceMSO.Growth.LogR
public import RecurrenceMSO.Growth.OrderTransfer
public import RecurrenceMSO.Growth.ClassicalR3
public import RecurrenceMSO.Torus.Weyl
public import RecurrenceMSO.Torus.WeylSets
public import RecurrenceMSO.Torus.AveragingCount
public import RecurrenceMSO.Torus.Averaging
public import RecurrenceMSO.Torus.Stabilizer
public import RecurrenceMSO.Torus.CleanCubes1D
public import RecurrenceMSO.Analytic.Sublevel1D
public import RecurrenceMSO.Analytic.Directions
public import RecurrenceMSO.Analytic.Slicing
public import RecurrenceMSO.Analytic.Sublevel
public import RecurrenceMSO.Analytic.FourierLift
public import RecurrenceMSO.Analytic.SliceDecay
public import RecurrenceMSO.Analytic.Decay

/-!
# RecurrenceMSO — Lean 4 Formalization Library (`v1.06`)

Root aggregator importing all modules of the formalization of
"The monadic theory of non-degenerate simple linear recurrence values is decidable for three
dominant roots" (Dave Goel, v1.06):

* `RecurrenceMSO.Limits`: **Proposition 1.4** (Parts (1) and (2) complete — Examples 8.1, 8.3, 8.4
  with full `Fin 5` / `Fin 7` dominant-group, connectedness, and `D = 2` surjectivity witnesses,
  plus Lemma 8.2 sharp `r ≤ 4` minimality).
* `RecurrenceMSO.Torus.{Weyl,WeylSets,AveragingCount,Averaging}`: **Theorem 5.3**
  (discrete-to-continuous averaging principle on `𝕋^D` in arbitrary dimension `D`).
* `RecurrenceMSO.Analytic.{Sublevel1D,Directions,Slicing,Sublevel,FourierLift,SliceDecay,Decay}`:
  **Lemma 5.4** (uniform sublevel-set measure decay for finite-dimensional spaces of real-analytic
  functions) and **Corollary 5.5** (exponential slice-set measure decay).
* `RecurrenceMSO.Torus.{Stabilizer,CleanCubes1D}`: **Lemma 5.8(2)** (`|H_bad(V₀)| ≤ s q₀`) and
  **Lemma 5.7** (`D = 1` clean sub-intervals).
* `RecurrenceMSO.Growth.{LogR,OrderTransfer,ClassicalR3}`, `RecurrenceMSO.R3.NoLowerPartner`:
  **Lemma 3.1** (`log R` lower bound), **Corollary 3.4**, **Lemma 3.5**, **Section 4 Step 1**,
  **Section 7** automatic no-lower-resonant-partner analysis for disconnected `r = 3`, and
  **Lemma 3.6 + Proposition 3.7** (classical `r ≤ 3` growth & separation conditional on the
  refereed `MatveevUnitBound` / `OneAngleLowerBound` hypothesis).
-/
