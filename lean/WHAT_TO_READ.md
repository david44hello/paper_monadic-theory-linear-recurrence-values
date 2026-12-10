# What to Read — Proof Guide

This guide explains what `lean/` proves, how its Lean statements relate to the frozen `v1.06`
manuscript (*The monadic theory of non-degenerate simple linear recurrence values is decidable
for three dominant roots*, Dave Goel), where Lean uses a concrete representation, and how the
release is verified.

## 1. Standalone Compared Theorems (`RegistryChallenge.lean` / `RegistrySolution.lean`)

All three declarations in `comparator.json` are **unconditional** and depend strictly on Mathlib
and Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **`RecurrenceMSORegistry.prop_1_4_limits_of_method`** (**Proposition 1.4, Parts (1)–(2)
   complete**, `B_main.tex:135–140`, Section 8 `body_B.tex:797–871`, proved via
   `RecurrenceMSO/Limits.lean` and `RecurrenceMSO/Limits/{GaussPow,Order5,MinimalOrder,Order8D2,Order8D1}.lean`):
   - **Part (1):** Exhibits `γ, α : Fin 5 → ℂ` for the explicit order-5 simple integer LRS
     `uOrder5 n = 5(-25)^n + 4 Re((15+20i)^n) + 2 Re((-7+24i)^n)` (`Example 8.1`), proving
     non-degeneracy (`NonDegenerateDom`), conjugate closure (`ConjClosedDom`), exact value formula,
     connectedness of the identity component `IsConnected (domOrbitCoset γ 2 0)` (certifying
     `q_0 = 2`), positivity of coset `0`, and zero-reachingness of coset `1`. Together with
     `lemma_8_2_minimal_order` (`Lemma 8.2`), proving no non-degenerate conjugate-closed dominant
     system with `r ≤ 4` roots (hence no simple non-degenerate integer LRS of order `k ≤ 4`) has
     both a positive and a zero-reaching component.
   - **Part (2):** For both explicit order-8 simple integer LRS `uOrder8D2` (`Example 8.3`,
     `D = 2`, `R = 6500`) and `uOrder8D1` (`Example 8.4`, `D = 1`, `R = 5000`), exhibits the full
     `Fin 7` non-degenerate conjugate-closed dominant system, exact value formula, connected
     identity component (`q_0 = 2`, plus explicit 2-torus surjectivity at `D = 2` via 2D Kronecker
     density and `ZMod 5`/`ZMod 13` multiplicative independence), one positive and one
     zero-reaching component, infinity of `valueSetNat u`, infinity of both `1` and `3 mod 4`
     residues in `Nat.nth (· ∈ valueSetNat u)`, and impossibility of the consecutive block
     `(1, 1, 1)` modulo `4` (`¬ HasBlock111Mod4 u`).
   - **Comparator bridge:** `RegistryChallenge.lean` defines its own standalone copy of the
     recursive `gaussPow` function; `RegistrySolution.lean` bridges it via a 3-line private
     induction lemma (`gaussPow_eq_lib`).

2. **`RecurrenceMSORegistry.thm_5_3_averaging_principle`** (**Theorem 5.3**, `body_B.tex:482–537`,
   proved via `RecurrenceMSO/Torus/{Weyl,WeylSets,AveragingCount,Averaging}.lean`):
   - Models the `D`-dimensional torus `𝕋^D = (ℝ / 2πℤ)^D` via `Torus D := Fin D → UnitAddCircle`
     (`(ℝ / ℤ)^D`) carrying normalized Haar probability measure `volume`.
   - States the tail-sum hypothesis (d) directly in `ENNReal` (`∑' d, volume (sliceSet ...) <
     volume I / 10`), avoiding Lean's `ℝ`-valued `tsum = 0` convention for divergent series, and
     states the sequence growth bound `|v_m| ≥ R^{(2/3) m}` (`m ≥ N0`) directly as a mathematical
     hypothesis without importing external Diophantine literature.
   - Generalizes from the manuscript's semialgebraic `I` and real-analytic trigonometric
     polynomials `F_a` to arbitrary open `I` and continuous `F_a`; accordingly, Lean explicitly
     adds the Haar-null frontier hypotheses `hI_bdry` (`volume (frontier I) = 0`) and `hSliceBdry`
     (`volume (frontier (sliceSet ... d ...)) = 0` for every `d ≥ D0`, including offsets `d = b_j`
     excluded from `hTail`), together with `hF_zero` and `hF_bdry` (all automatic from
     semialgebraicity in the manuscript, added in Lean for arbitrary open/continuous data).
   - Proves Weyl equidistribution on `Torus D` for continuous functions and Jordan-measurable sets
     along arithmetic progressions, bounds `B_1(N)` and `B_2(N)` with uniform multiplicity `K_I`,
     and deduces both the `(4/5)(μ(I)/T) N` density lower bound for all sufficiently large `N` and
     existence of `(DPR)` realizations for every `N ≥ 1`.

3. **`RecurrenceMSORegistry.lem_5_4_analytic_sublevel`** (**Lemma 5.4**, `body_B.tex:543–548`,
   `appendix_B_lemmas.tex:16–26`, proved via
   `RecurrenceMSO/Analytic/{Sublevel1D,Directions,Slicing,Sublevel}.lean`):
   - Models the compact connected analytic ball `U_0 ⊂ ℝ^{k0}` (`k0 ≥ 1`) via the sup-norm closed
     ball `Metric.closedBall x0 r` in `Fin k0 → ℝ` (a closed axis-parallel cube matching the
     cube-subdivision argument of Appendix A.1).
   - Factors the finite-dimensional space `V` through its image `W ⊆ C(U_0, ℝ)` (so functions
     vanishing on `U_0` are cleanly quotiented out), obtains a nonzero directional derivative at
     every `(w, x) ∈ S_W × U_0` via convexity of `U_0` and the 1D analytic identity theorem, and
     combines Fubini slicing with the 1D iterated-MVT interval sublevel estimate (`6(2^m - 1)`).

## 2. Companion Library Modules (`RecurrenceMSO/`)

All 26 modules in `RecurrenceMSO/` build with zero `sorry` and strictly Lean's three standard
axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Unconditional companion results:**
  - `Analytic/{FourierLift,SliceDecay,Decay}.lean`: **Corollary 5.5** (`cor_5_5_decay`) — uniform
    sublevel decay for finite families of nonzero trigonometric polynomials on `Torus D` and
    exponential slice-set measure decay `R^{-α d}`.
  - `Torus/CleanCubes1D.lean`: **Lemma 5.7 (`D = 1`)** (`lem_5_7_clean_cubes_1D`) — clean open
    sub-arcs avoiding slice sets on `S^1` (covering all of Theorem 1.1 without Milnor–Thom).
  - `Torus/Stabilizer.lean`: **Lemma 5.8(2)** (`lem_5_8_stabilizer_card`) — finiteness and
    cardinality bound `|H_bad(V_0)| ≤ s q_0` for any proper closed subgroup `H_0 ⊊ Torus D`.
  - `Growth/LogR.lean`: **Lemma 3.1** (`cauchy_root_bound`, `lem_3_1_logR_deg1`, `lem_3_1_logR`)
    — Cauchy root bound and effective lower bound `log R ≥ (1/4)(2(H+1)^2)^{-k^2}` via minimal
    polynomial degree `≤ k^2` over `ℚ(z, conj z)` and Galois conjugate bounds.
  - `Growth/OrderTransfer.lean`: **Corollary 3.4** (`cor_3_4_sign_agreement`), **Lemma 3.5(1)–(2)**
    (`lem_3_5_order_transfer`, `lem_3_5_sparsity`), and **Section 4 Step 1**
    (`sec_4_sorting_window`, bounded sorting window `W`).
  - `R3/NoLowerPartner.lean`: **Section 7** (`r3_separated_dichotomy`, `r3_transverse_same_slope`,
    `r3_transverse_no_same_leading_part`, `r3_tangent_no_resonant_partner`) — complete structural
    analysis proving disconnected `r = 3` recurrences automatically have no lower resonant partner.

- **Conditional companion results (NEVER in Comparator):**
  - `Defs/Matveev.lean`: Explicit named `Prop` inequalities on abstract height functions
    (`heightOf : ℂ → ℝ`, `heightPair : ℂ → ℝ → ℝ`) — `MatveevUnitBound` and `OneAngleLowerBound` —
    modeling Matveev's refereed `M = 3` linear-forms-in-logarithms theorem (*Izv. Math.* 64, 2000).
  - `Growth/ClassicalR3.lean`: Proves the unconditional unit-circle chord identity
    (`unit_re_sub_eq_half_mul`), **Lemma 3.6** (`lem_3_6_one_angle`, assuming `MatveevUnitBound`
    plus explicit height-compatibility `hHeight_mul` and Liouville lower-bound `hLiouville`
    hypotheses on the abstract height functions), and **Proposition 3.7**
    (`prop_3_7_classical_r3_growth_sep`, assuming `OneAngleLowerBound` plus explicit base-height
    `hH_base` and linear shifted-height-growth `hH_diff` hypotheses, proving existence of growth
    and separation thresholds for `r ≤ 3`).

## 3. Not Formalized

Recorded honestly in `CLAIM_MAP.tsv`:
- **Theorems 1.1, 1.2, and 1.3** (all MSO decidability theorems, Büchi/Semënov/Shelah
  composition, automata and transducers);
- **Lemma 5.6** (effective Kronecker via Erdős–Turán–Koksma);
- **Lemma 5.7 for `D ≥ 2`** (Milnor–Thom Betti bound);
- **Theorem 5.9** (multidimensional polar-cone continuous pattern induction);
- All *"decidable"* and *"effectively computable"* assertions across the paper.

## 4. Verification and Kernel Checking

The release was verified cold on Lean `v4.35.0` (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) at
commit `16062100b3f31aa85f04c766daf48b9f1c856162` (tree `2f687f1a55521052023a9d19350e3ed8eb1c740f`;
all Lean sources, comparator inputs, claim maps, scripts, and build manifests carry over
byte-identically to the final commit):

1. `bash scripts/check.sh` — **PASS** (`FROZEN_STATEMENTS_SHA256SUMS` 4/4 OK; source hygiene scan
   clean; `3,223` + `3,219` build jobs, `0` errors and `0` warnings across all `26` library
   modules and `RegistrySolution.lean`; `38` distinct mapped declarations across `17` mapped rows,
   `14` unmapped; `AUDIT.md` matches; clean `git status`).
2. `lake env lean PrintAxioms.lean` & full-library axiom scan — **PASS**: all `3/3` Comparator
   targets and all `99/99` public theorems (`96` library + `3` `RegistrySolution`) depend strictly
   on `[propext, Classical.choice, Quot.sound]`.
3. `bash scripts/kernel_replay.sh` + standalone `nanoda 0.4.32` — **PASS (7/7 kernels)**:
   - `leanchecker` olean replay: `26` modules + `1` declaration-free root parent = `27` inventoried
     (`367 s`, peak RSS `2.8 GB`).
   - `leanexport`: `226/226` safe names covered (`missing=0`), `55,976` declaration records
     (`410,631,392` bytes, SHA-256 `7a624fc14fe8e724f0f55e591ee7ef39d312e36e98ccd692fb4c756b6fa2837f`).
   - Accepted by all 6 export checkers (`leanchecker --from-export`,
     `leanchecker-paranoid --from-export`, `lean4lean --import` `55,973` decls, bundled `nanoda`
     `58,079` decls, `con-leche --verified` `55,976` decls, `con-ron --verified` `55,976` decls)
     plus standalone `nanoda 0.4.32` (`58,079` declarations, `0` errors).
4. Sandboxed `lake comparator --config=comparator.json` — **PASS (4/4 runs)**: standard mode
   (`Lean default`), external `nanoda 0.4.32` mode, `--paranoid` mode (all 6 kernels: `Lean
   paranoid`, `lean4lean` `45,163` decls, `nanoda`, `con-leche --verified` `45,166` decls,
   `con-ron --verified` `45,166` decls, `Lean default`), plus a mutated-definition negative control
   (mutating `uOrder5` constant `5 → 6`) rejected cleanly (`exit 1`).
