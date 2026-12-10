# Lean 4 Formalization (`RecurrenceMSO`)

Lean 4.35.0 (`Mathlib v4.35.0`) formalization for *"The monadic theory of non-degenerate simple
linear recurrence values is decidable for three dominant roots"* (Dave Goel, v1.06, 33 pp.;
Zenodo Concept DOI `10.5281/zenodo.25021287`, Hexagon `2612.00956`).

## Scope

- **Three standalone unconditional Palomar Comparator targets** (`RegistryChallenge.lean` /
  `RegistrySolution.lean` / `comparator.json`, pure Mathlib, zero custom postulates):
  1. `RecurrenceMSORegistry.prop_1_4_limits_of_method` — **Proposition 1.4, Parts (1)–(2)** complete
     (Examples 8.1, 8.3, 8.4 with full dominant-group, connectedness, and `D = 2` surjectivity
     witnesses, plus Lemma 8.2 sharp `r ≤ 4` minimality).
  2. `RecurrenceMSORegistry.thm_5_3_averaging_principle` — **Theorem 5.3** (discrete-to-continuous
     averaging principle on `𝕋^D` in arbitrary dimension `D`, with Lean-added Haar-null frontier
     hypotheses on open `I` and on every slice at offset `d ≥ D0`, including offsets excluded from
     the tail sum).
  3. `RecurrenceMSORegistry.lem_5_4_analytic_sublevel` — **Lemma 5.4** (uniform sublevel-set
     measure decay for finite-dimensional spaces of real-analytic functions on compact sup-norm
     balls `closedBall x0 r ⊂ ℝ^{k0}`).
- **Companion proof library (`RecurrenceMSO/`, 26 modules):**
  - Unconditional: Corollary 5.5 (`Analytic/Decay.lean`), Lemma 5.7 for `D = 1`
    (`Torus/CleanCubes1D.lean`), Lemma 5.8(2) (`Torus/Stabilizer.lean`), Lemma 3.1
    (`Growth/LogR.lean`), Corollary 3.4 + Lemma 3.5(1)–(2) + Section 4 Step 1
    (`Growth/OrderTransfer.lean`), and Section 7 disconnected `r = 3` structural classification
    (`R3/NoLowerPartner.lean`).
  - Conditional on named `Prop` inequalities on abstract height functions (`Defs/Matveev.lean`,
    NEVER in Comparator): Lemma 3.6 (`lem_3_6_one_angle`, assuming `MatveevUnitBound` plus
    height-compatibility and Liouville lower-bound hypotheses) and Proposition 3.7
    (`prop_3_7_classical_r3_growth_sep`, assuming `OneAngleLowerBound` plus base-height and linear
    shifted-height-growth hypotheses) in `Growth/ClassicalR3.lean`.
- **Not formalized in Lean:** Theorems 1.1–1.3 (MSO decidability), Lemma 5.6, Lemma 5.7 for
  `D ≥ 2`, Theorem 5.9, and all `"decidable"`, `"effectively computable"`, and automata/transducer
  claims.

## How to Verify

From `lean/`:

```bash
bash scripts/check.sh          # builds library + solution, runs hygiene & CLAIM_MAP axiom audit
lake env lean PrintAxioms.lean # prints types & standard-only axiom reports for all 3 targets
bash scripts/kernel_replay.sh  # replays all olean modules & export checkers
```

See [WHAT_TO_READ.md](WHAT_TO_READ.md), [CLAIM_MAP.tsv](CLAIM_MAP.tsv),
[PROOF_STEPS.tsv](PROOF_STEPS.tsv), [AUDIT.md](AUDIT.md), and [AUDIT_NOTES.md](AUDIT_NOTES.md)
for full details.
