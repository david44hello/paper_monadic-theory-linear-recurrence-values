# Kernel axiom audit

Lean reported dependencies for 38 distinct declarations in 17 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 14.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `RecurrenceMSO.IsTrigPolynomial.analyticAt_re` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `RecurrenceMSO.cauchy_root_bound` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `RecurrenceMSO.cor_3_4_sign_agreement` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `RecurrenceMSO.cor_5_5_decay` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `RecurrenceMSO.dpr_or_long_slice` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `RecurrenceMSO.even_not_isPosComponent` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `RecurrenceMSO.example_8_1_order5` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `RecurrenceMSO.example_8_3_order8_D2` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `RecurrenceMSO.example_8_4_order8_D1` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `RecurrenceMSO.exists_iteratedDeriv_chord_ne_zero` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `RecurrenceMSO.laurentTrig1D_uniform_grid_incidence` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `RecurrenceMSO.lem_3_1_logR` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `RecurrenceMSO.lem_3_1_logR_deg1` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `RecurrenceMSO.lem_3_5_order_transfer` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `RecurrenceMSO.lem_3_5_sparsity` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `RecurrenceMSO.lem_3_6_one_angle` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `RecurrenceMSO.lem_5_4_analytic_sublevel` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `RecurrenceMSO.lem_5_7_clean_cubes_1D` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `RecurrenceMSO.lem_5_8_stabilizer_card` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `RecurrenceMSO.lemma_8_2_minimal_order` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `RecurrenceMSO.prop_1_4_limits_of_method` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `RecurrenceMSO.prop_3_7_classical_r3_growth_sep` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `RecurrenceMSO.r3_separated_dichotomy` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `RecurrenceMSO.r3_tangent_no_resonant_partner` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `RecurrenceMSO.r3_transverse_no_same_leading_part` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `RecurrenceMSO.r3_transverse_same_slope` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `RecurrenceMSO.sec_4_sorting_window` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `RecurrenceMSO.slice_decay_of_sublevel` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `RecurrenceMSO.sublevel_compact_convex_measure` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `RecurrenceMSO.sublevel_interval_measure` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `RecurrenceMSO.thm_5_3_averaging_principle` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `RecurrenceMSO.unit_re_sub_eq_half_mul` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `RecurrenceMSO.weyl_continuous` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `RecurrenceMSO.weyl_continuous_real` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `RecurrenceMSO.weyl_count_orbitWindow` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `RecurrenceMSORegistry.lem_5_4_analytic_sublevel` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `RecurrenceMSORegistry.prop_1_4_limits_of_method` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `RecurrenceMSORegistry.thm_5_3_averaging_principle` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
