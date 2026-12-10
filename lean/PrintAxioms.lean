/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

import RegistrySolution

/-!
# Headline theorem checks and kernel dependency printout

Run `lake env lean PrintAxioms.lean` from `lean/` to inspect the exact types and kernel
dependencies of the three compared theorems in `RegistrySolution.lean`.
-/

#check @RecurrenceMSORegistry.prop_1_4_limits_of_method
#print axioms RecurrenceMSORegistry.prop_1_4_limits_of_method

#check @RecurrenceMSORegistry.thm_5_3_averaging_principle
#print axioms RecurrenceMSORegistry.thm_5_3_averaging_principle

#check @RecurrenceMSORegistry.lem_5_4_analytic_sublevel
#print axioms RecurrenceMSORegistry.lem_5_4_analytic_sublevel
