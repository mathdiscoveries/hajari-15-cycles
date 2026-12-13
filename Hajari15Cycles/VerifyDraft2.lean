/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Hajari15Cycles.PaperDraft2

/-!
# Complete Unified Pure-Kernel Axiom Verification Audit for `Hajari15Cycles` (Draft 2)

Prints the Lean 4 kernel axioms used by 100% of public theorems across `Hajari15Cycles`
(`Defs`, `ListedCycles`, `CounterexampleK13`, `QuadraticFamily`, `SweepBound`,
`SmallModuliSweeps`, `Main`, and `PaperDraft2` — `126` core theorems + `7` Draft 2
alignment theorems = `133` audited declarations). A clean pure-kernel audit must show ONLY
Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) — NEVER `sorryAx`,
`Lean.ofReduceBool`, `Lean.trustCompiler`, or any custom axiom.
-/

-- Defs.lean (39 public theorems)
#print axioms Hajari15Cycles.hajariMap_def
#print axioms Hajari15Cycles.fdiv_eq_ediv_of_pos
#print axioms Hajari15Cycles.fdiv_eq_iff_of_pos
#print axioms Hajari15Cycles.fdiv_eq_floor_rat
#print axioms Hajari15Cycles.fdiv_linear_add_eq_iff
#print axioms Hajari15Cycles.fdiv_sanity_neg_5544_13
#print axioms Hajari15Cycles.fdiv_sanity_neg_418_13
#print axioms Hajari15Cycles.fdiv_sanity_neg_7_2
#print axioms Hajari15Cycles.fdiv_sanity_pos_7_2
#print axioms Hajari15Cycles.mod_two_ne_zero_iff_odd
#print axioms Hajari15Cycles.mod_two_eq_zero_iff_even
#print axioms Hajari15Cycles.hajariMap_of_odd
#print axioms Hajari15Cycles.hajariMap_of_even
#print axioms Hajari15Cycles.hajariMap_of_even_eq_ediv
#print axioms Hajari15Cycles.hajariMap_of_even_eq
#print axioms Hajari15Cycles.hajariMap_zero
#print axioms Hajari15Cycles.fdiv_neg_of_neg
#print axioms Hajari15Cycles.hajariMap_neg_of_neg
#print axioms Hajari15Cycles.fdiv_strict_descent
#print axioms Hajari15Cycles.hajariMap_even_strict_descent
#print axioms Hajari15Cycles.hajariMap_even_abs_lt
#print axioms Hajari15Cycles.hajariMap_odd_climb
#print axioms Hajari15Cycles.orbit_zero
#print axioms Hajari15Cycles.orbit_succ
#print axioms Hajari15Cycles.orbit_add
#print axioms Hajari15Cycles.orbit_neg_of_neg
#print axioms Hajari15Cycles.mem_cycleSet_self
#print axioms Hajari15Cycles.orbit_mod_eq
#print axioms Hajari15Cycles.orbit_mem_cycleSet
#print axioms Hajari15Cycles.isPrimitiveCycle_iff_pairwise_distinct
#print axioms Hajari15Cycles.primitive_period_dvd
#print axioms Hajari15Cycles.isPrimitiveCycle_of_mem_cycleSet
#print axioms Hajari15Cycles.primitive_cycles_eq_of_mem
#print axioms Hajari15Cycles.disjoint_cycleSet_of_period_ne
#print axioms Hajari15Cycles.disjoint_cycleSet_of_unique_min_abs
#print axioms Hajari15Cycles.parityOf_of_odd
#print axioms Hajari15Cycles.parityOf_of_even
#print axioms Hajari15Cycles.isPrimitiveCycle_15_of_parities
#print axioms Hajari15Cycles.oddCount_add_evenCount

-- ListedCycles.lean (22 public theorems)
#print axioms Hajari15Cycles.matthewsStart_neg
#print axioms Hajari15Cycles.matthewsStart_odd
#print axioms Hajari15Cycles.matthews_step1
#print axioms Hajari15Cycles.matthews_step1_even
#print axioms Hajari15Cycles.matthews_step2
#print axioms Hajari15Cycles.matthews_step2_even
#print axioms Hajari15Cycles.matthews_step3
#print axioms Hajari15Cycles.matthews_isPrimitiveCycle
#print axioms Hajari15Cycles.matthews_unique_odd_mem
#print axioms Hajari15Cycles.matthewsStart_injective
#print axioms Hajari15Cycles.matthews_pairwise_disjoint
#print axioms Hajari15Cycles.onListedCycle_iff_isListedOdd
#print axioms Hajari15Cycles.not_onListedCycle_of_primitive_ne_three
#print axioms Hajari15Cycles.isListedOdd_neg_iff_ediv
#print axioms Hajari15Cycles.onListedCycle_neg_iff_euclidean
#print axioms Hajari15Cycles.mem_matthewsParams_iff
#print axioms Hajari15Cycles.card_matthewsParams
#print axioms Hajari15Cycles.prop_listed
#print axioms Hajari15Cycles.k3_pos_orbit_7
#print axioms Hajari15Cycles.k3_listed_neg3
#print axioms Hajari15Cycles.k3_listed_neg5
#print axioms Hajari15Cycles.listed_counts_selected

-- CounterexampleK13.lean (13 public theorems)
#print axioms Hajari15Cycles.k13_orbit_table
#print axioms Hajari15Cycles.k13_division_remainders
#print axioms Hajari15Cycles.k13_parityWord
#print axioms Hajari15Cycles.k13_isPrimitiveCycle
#print axioms Hajari15Cycles.k13_peak
#print axioms Hajari15Cycles.k13_unique_min_abs
#print axioms Hajari15Cycles.k13_not_listed
#print axioms Hajari15Cycles.prop_k13
#print axioms Hajari15Cycles.k13_refutes_matthews
#print axioms Hajari15Cycles.k13_listed_neg25
#print axioms Hajari15Cycles.k15_orbit_table
#print axioms Hajari15Cycles.k15_division_remainders
#print axioms Hajari15Cycles.k15_smallest_family_witness

-- QuadraticFamily.lean (26 public theorems)
#print axioms Hajari15Cycles.allTenCarryValues_iff_allTenCarries
#print axioms Hajari15Cycles.allTenCarries_iff_familyParam
#print axioms Hajari15Cycles.allTenCarryValues_iff_isFamilyParam
#print axioms Hajari15Cycles.isFamilyParam_k_ge_15
#print axioms Hajari15Cycles.famPoly_zero
#print axioms Hajari15Cycles.famPoly_fifteen
#print axioms Hajari15Cycles.famPoly_parities
#print axioms Hajari15Cycles.family_orbit_eq_famPoly
#print axioms Hajari15Cycles.family_returns_and_parityWord
#print axioms Hajari15Cycles.family_isPrimitiveCycle
#print axioms Hajari15Cycles.family_not_onListedCycle
#print axioms Hajari15Cycles.familyStart_lt_neg_two
#print axioms Hajari15Cycles.family_strict_min_abs
#print axioms Hajari15Cycles.familyStart_injective
#print axioms Hajari15Cycles.family_pairwise_disjoint
#print axioms Hajari15Cycles.int_ceil_sub5_div18
#print axioms Hajari15Cycles.familyCountFormula_eq_rat_floor_ceil
#print axioms Hajari15Cycles.family_window_gap
#print axioms Hajari15Cycles.familyCountFormula_pos
#print axioms Hajari15Cycles.mem_familyPairs_iff
#print axioms Hajari15Cycles.card_familyPairs
#print axioms Hajari15Cycles.familyCount_quadratic_error
#print axioms Hajari15Cycles.familyCount_asymptotic_ratio
#print axioms Hajari15Cycles.familyCount_selected_values
#print axioms Hajari15Cycles.matthews_incomplete_all_odd_ge_13
#print axioms Hajari15Cycles.thm_family

-- SweepBound.lean (6 public theorems)
#print axioms Hajari15Cycles.prod_div_telescope
#print axioms Hajari15Cycles.step_ratio_odd
#print axioms Hajari15Cycles.step_ratio_even_le
#print axioms Hajari15Cycles.base_sq_lt_ratio
#print axioms Hajari15Cycles.prop_sweep_bound
#print axioms Hajari15Cycles.prop_sweep_bound_odd

-- SmallModuliSweeps.lean (15 public theorems)
#print axioms Hajari15Cycles.hajariMap_neg_nat
#print axioms Hajari15Cycles.orbit_neg_nat
#print axioms Hajari15Cycles.isListedNat_sound
#print axioms Hajari15Cycles.runPow2_sound
#print axioms Hajari15Cycles.checkOddRange_sound
#print axioms Hajari15Cycles.cycle_hits_listed_or_extra_of_checkOddRange
#print axioms Hajari15Cycles.classify_balanced_cycles_of_checkOddRange
#print axioms Hajari15Cycles.sweep_k3_complete
#print axioms Hajari15Cycles.sweep_k5_complete
#print axioms Hajari15Cycles.sweep_k7_complete
#print axioms Hajari15Cycles.sweep_k9_complete
#print axioms Hajari15Cycles.sweep_k11_complete
#print axioms Hajari15Cycles.sweep_k13_complete
#print axioms Hajari15Cycles.sweep_k15_complete
#print axioms Hajari15Cycles.small_moduli_threshold_classification

-- Main.lean (5 public theorems)
#print axioms Hajari15Cycles.main_prop_listed
#print axioms Hajari15Cycles.main_prop_k13
#print axioms Hajari15Cycles.main_thm_family
#print axioms Hajari15Cycles.main_prop_sweep_bound
#print axioms Hajari15Cycles.main_threshold_and_incompleteness

-- PaperDraft2.lean (7 public theorems)
#print axioms Hajari15Cycles.family_oddCount_evenCount
#print axioms Hajari15Cycles.familyPairs_card_selected_values
#print axioms Hajari15Cycles.paper_prop1_listed
#print axioms Hajari15Cycles.paper_prop2_k13
#print axioms Hajari15Cycles.paper_thm3_family
#print axioms Hajari15Cycles.paper_prop4_sweep_bound
#print axioms Hajari15Cycles.paper_prop5_threshold_and_witnesses
