# The monadic theory of non-degenerate simple linear recurrence values is decidable for three dominant roots — Lean 4 Formalization

**Author:** Dave Goel  
**Paper version:** v1.06 (December 9, 2026)  
**Paper DOI:** https://doi.org/10.5281/zenodo.25021287 (v1.06: https://doi.org/10.5281/zenodo.25021288)  
**Hexagon:** https://hexagonmath.org/2612.00956

## Scope of the Lean 4 Formalization

This branch carries the pure Apache-2.0 Lean 4.35.0 formalization of three unconditional core
mathematical engines from the paper, together with a 26-module companion proof library
(`lean/RecurrenceMSO/`):

1. **Proposition 1.4, Parts (1)–(2) complete** (`RecurrenceMSORegistry.prop_1_4_limits_of_method`,
   unconditional, Mathlib-only):
   - **Part (1):** Explicit order-5 simple non-degenerate integer linear recurrence `uOrder5`
     (Example 8.1) with 5 dominant roots of modulus 25, connected identity component (`q0 = 2`),
     one positive component (`a = 0`) and one zero-reaching component (`a = 1`), together with
     sharp minimality (Lemma 8.2) proving no non-degenerate conjugate-closed dominant system with
     `r ≤ 4` roots (hence no simple non-degenerate integer LRS of order `k ≤ 4`) has both a
     positive and a zero-reaching component.
   - **Part (2):** Both explicit order-8 simple non-degenerate integer linear recurrences
     `uOrder8D2` (Example 8.3, `D = 2`, `R = 6500`) and `uOrder8D1` (Example 8.4, `D = 1`,
     `R = 5000`), each with 7 dominant roots, connected identity component (`q0 = 2`, plus explicit
     2-torus surjectivity at `D = 2`), one positive component and one zero-reaching component,
     whose infinite non-negative value sets take both `1` and `3 mod 4` infinitely often while
     never realizing the consecutive block `(1, 1, 1) mod 4` (proving neither increasing
     enumeration is prodisjunctive).
2. **Theorem 5.3 (discrete-to-continuous averaging principle on `𝕋^D`)**
   (`RecurrenceMSORegistry.thm_5_3_averaging_principle`, unconditional, Mathlib-only):
   for any torus dimension `D`, irrational rotation `q0 • θ₀`, continuous component functions
   `F_a` with measure-zero zero sets and level boundaries, sequence growth `|v_m| ≥ R^{(2/3) m}`
   for `m ≥ N0`, and continuous pattern data `(I, b, δ, D0)` satisfying conditions (a)–(d)
   (stated with an `ENNReal` tail sum `< volume I / 10`) together with two Lean-added Haar-null
   frontier hypotheses (`volume (frontier I) = 0` for the open region `I`, and
   `volume (frontier (sliceSet ... d ...)) = 0` for every offset `d ≥ D0`, including offsets
   `d = b_j` excluded from the tail sum; automatic from semialgebraicity in the manuscript and
   added in Lean because Lean generalizes to arbitrary open `I` and continuous `F_a`), proves that
   for all sufficiently large `N` at least `(4/5)(μ(I)/T) N` integers `n ∈ [N, 2N]` with
   `n ≡ t_0 (mod T)` realize `(DPR)` via `n_j = n + b_j`, and hence `(DPR)` holds for every `N ≥ 1`.
3. **Lemma 5.4 (uniform sublevel-set measure decay)**
   (`RecurrenceMSORegistry.lem_5_4_analytic_sublevel`, unconditional, Mathlib-only):
   for any dimension `k0 ≥ 1`, sup-norm compact ball `U_0 = Metric.closedBall x0 r ⊂ ℝ^{k0}`
   (`r > 0`), and finite-dimensional real vector space `V` of functions real-analytic at every
   point of `U_0`, proves there exist uniform constants `C > 0` and `M ≥ 1` such that for every
   `g ∈ V` not identically zero on `U_0` and every `ζ > 0`,
   `vol({x ∈ U_0 : |g(x)| ≤ ζ}) ≤ C (ζ / sup_{U_0} |g|)^{1/M}`.

The companion library `lean/RecurrenceMSO/` additionally proves unconditionally Corollary 5.5
(exponential decay of slice-set measures for trigonometric polynomials), Lemma 5.7 in dimension
`D = 1` (clean open sub-arcs avoiding slice sets), Lemma 5.8(2) (`|H_bad(V_0)| ≤ s q_0`),
Lemma 3.1 (Cauchy root bound and `log R` lower bound), Corollary 3.4 (sign agreement), Lemma
3.5(1)–(2) (order transfer and sparsity), Section 4 Step 1 (bounded sorting window `W`), and
Section 7 (automatic no-lower-resonant-partner structural analysis for disconnected `r = 3`);
and proves conditionally (Lemma 3.6 and Proposition 3.7, existence of classical `r ≤ 3` growth
and separation thresholds) given explicit named `Prop` inequalities on abstract height functions
(`MatveevUnitBound` and `OneAngleLowerBound`, representing Matveev's refereed 2000 theorem, plus
explicit height-compatibility and Liouville lower-bound hypotheses in Lemma 3.6 and explicit
base-height and linear shifted-height-growth hypotheses in Proposition 3.7; companion library only,
never in the Comparator).

All 26 library modules in `lean/RecurrenceMSO/` and `lean/RegistrySolution.lean` build with zero
`sorry`, zero custom Lean axioms, and zero `native_decide`, depending strictly on Lean's three
standard axioms (`propext`, `Classical.choice`, `Quot.sound`). `lean/RegistryChallenge.lean` is
statement-side Comparator scaffolding containing three deliberate `sorry` placeholders.

**Not formalized in Lean:** Theorems 1.1–1.3 (all MSO decidability theorems), Lemma 5.6
(effective Kronecker via ETK), Lemma 5.7 for `D ≥ 2` (Milnor–Thom), Theorem 5.9 (multidimensional
polar-cone continuous pattern induction), and every `"decidable"`, `"effectively computable"`, or
automata/transducer claim in the paper.

## What is in this repository

- `lean/` — Lean 4.35.0 library (`RecurrenceMSO/`), standalone Palomar challenge and solution
  (`RegistryChallenge.lean`, `RegistrySolution.lean`), `comparator.json`, `formalization.yaml`,
  `PrintAxioms.lean`, claim maps (`CLAIM_MAP.tsv`, `PROOF_STEPS.tsv`), audit files (`AUDIT.md`,
  `AUDIT_NOTES.md`), proof guide (`WHAT_TO_READ.md`), and verification scripts (`scripts/`).
- `.github/workflows/palomar-preflight.yml` — Palomar mechanical preflight workflow.
- `LICENSE`, `NOTICE` — Apache License, Version 2.0.

## License

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0. See `LICENSE`
and `NOTICE`.
