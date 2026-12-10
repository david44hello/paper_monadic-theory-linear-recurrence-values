# Audit Notes (Paper v1.06)

## Frozen Manuscript Reference

All theorem numbers, labels, and line ranges in `CLAIM_MAP.tsv` refer to the frozen `v1.06`
LaTeX source of *The monadic theory of non-degenerate simple linear recurrence values is decidable
for three dominant roots* (Dave Goel, December 9, 2026; Zenodo `10.5281/zenodo.25021288`,
Concept DOI `10.5281/zenodo.25021287`, Hexagon `2612.00956`):

| File | MD5 |
| --- | --- |
| `B_main.tex` | `dd9bb097e0f42596b25d9e99acfeb7fc` |
| `body_B.tex` | `095787adf1b2b9fdcb844d3ec25affd8` |
| `appendix_B_lemmas.tex` | `01fbb8b0c6af2ea93e4cff33f5493e96` |
| `fig_components_B.tex` | `dc17625f87f2663b75ee92388dc29b1e` |
| `preamble_B.tex` | `0ca44a619a2ea10270843ef3e29aef13` |

## Statement Audit & Pre-Freeze Refinements

- **Frozen statement checksums (`FROZEN_STATEMENTS_SHA256SUMS`):**
  `RegistryChallenge.lean` (`4b6bf6fd...`), `RecurrenceMSO/Defs/Recurrence.lean` (`759dd1a6...`),
  `RecurrenceMSO/Defs/Torus.lean` (`0c4a046c...`), and `comparator.json` (`977c70e7...`) were
  independently audited against the frozen `v1.06` manuscript prior to proof completion.
- **Refinements applied during statement audit:**
  1. Changed `hTail` in `thm_5_3_averaging_principle` from an `ℝ`-valued `tsum` (which evaluates to
     `0` on divergent series in Mathlib) to an `ENNReal` `tsum` (`< volume I / 10`), where
     divergent series evaluate to `⊤`.
  2. Strengthened `prop_1_4_limits_of_method` to include `IsConnected (domOrbitCoset γ 2 0)` in
     Part (1) (`uOrder5`) and full `Fin 7` dominant-group, connectedness, mixed-component, and
     explicit `D = 2` surjectivity witnesses in Part (2) (`uOrder8D2` and `uOrder8D1`).

## External Inputs & Scope Caveats

1. **Three standalone compared targets (`RegistryChallenge.lean` / `RegistrySolution.lean`):**
   `prop_1_4_limits_of_method`, `thm_5_3_averaging_principle`, and `lem_5_4_analytic_sublevel`
   are **unconditional** and depend strictly on Mathlib and Lean's three standard axioms
   (`propext`, `Classical.choice`, `Quot.sound`). In `thm_5_3_averaging_principle`, because Lean
   generalizes from the manuscript's open semialgebraic `I` and real-analytic trigonometric
   polynomials `F_a` to arbitrary open `I` and continuous `F_a`, Lean explicitly adds the Haar-null
   frontier hypotheses `hI_bdry` (`volume (frontier I) = 0`) and `hSliceBdry`
   (`volume (frontier (sliceSet ... d ...)) = 0` for every offset `d ≥ D0`, including offsets
   `d = b_j` excluded from `hTail`), together with `hF_zero` and `hF_bdry` (automatic from
   semialgebraicity in the manuscript, added in Lean for arbitrary open/continuous data).
2. **Conditional companion modules (`Defs/Matveev.lean`, `Growth/ClassicalR3.lean`):**
   Never imported by `RegistryChallenge.lean` or `RegistrySolution.lean`. `MatveevUnitBound` and
   `OneAngleLowerBound` are explicit named `Prop` inequalities on abstract height functions
   (`heightOf : ℂ → ℝ`, `heightPair : ℂ → ℝ → ℝ`) modeling Matveev's refereed `M = 3`
   linear-forms-in-logarithms theorem (*Izv. Math.* 64, 2000). `lem_3_6_one_angle` additionally
   assumes height compatibility (`hHeight_mul`) and a Liouville lower bound (`hLiouville`);
   `prop_3_7_classical_r3_growth_sep` additionally assumes a base height bound (`hH_base`) and
   linear height growth for shifted data (`hH_diff`), proving existence of growth and separation
   thresholds (not effective computability).
3. **Partial paper scope:** Theorems 1.1–1.3 (MSO decidability), Lemma 5.6 (effective Kronecker),
   Lemma 5.7 for `D ≥ 2` (Milnor–Thom), Theorem 5.9 (polar-cone continuous pattern induction),
   and all *"decidable"* / *"effectively computable"* / automata assertions are not formalized in
   Lean and are explicitly marked `NOT FORMALIZED` in `CLAIM_MAP.tsv`.
4. **Kernel & Comparator hygiene:**
   - Zero `sorry`, `admit`, `native_decide`, custom Lean axioms, or bare `import Mathlib` in
     `RecurrenceMSO/` or `RegistrySolution.lean`.
   - `RegistryChallenge.lean` contains strictly the 3 deliberate statement-side `sorry`
     placeholders (276 lines, pure term-mode, `0` `:= by`).
   - `AUDIT.md` is generated directly by `python3 scripts/audit.py --markdown > AUDIT.md`.
