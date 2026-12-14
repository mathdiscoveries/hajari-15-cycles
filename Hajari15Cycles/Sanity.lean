/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import Hajari15Cycles

import Mathlib.Tactic

/-!
# Hypothesis-Satisfiability Witnesses and Definition Tests (`Hajari15Cycles.Sanity`)

Exercises every testable definition exposed by `Challenge.lean` with both
affirmative and negative kernel-checked theorems, and supplies exact
`∃ …, True` hypothesis-satisfiability witnesses for every binder-bearing compared theorem
in `Challenge.lean`.
-/

@[expose] public section

namespace Hajari15Cycles

/-! ### Hypothesis-satisfiability witnesses for all binder-bearing compared theorems -/

theorem main_prop_listed_nonvacuous :
    ∃ k : ℤ, ∃ _ : 3 ≤ k, ∃ _ : Odd k, True :=
  ⟨3, by decide, ⟨1, rfl⟩, trivial⟩

theorem onListedCycle_neg_iff_euclidean_nonvacuous :
    ∃ k m : ℤ, ∃ _ : 3 ≤ k, ∃ _ : Odd k, ∃ _ : Odd m, True :=
  ⟨3, 3, by decide, ⟨1, rfl⟩, ⟨1, rfl⟩, trivial⟩

theorem k13_unique_min_abs_nonvacuous :
    ∃ n : ℕ, ∃ _ : 0 < n, ∃ _ : n < 15, True :=
  ⟨1, by decide, by decide, trivial⟩

theorem allTenCarryValues_iff_isFamilyParam_nonvacuous :
    ∃ k j c : ℤ, ∃ _ : Odd k, ∃ _ : 1 ≤ k, ∃ _ : Odd j, ∃ _ : Even c, True :=
  ⟨15, 3, 2, ⟨7, rfl⟩, by decide, ⟨1, rfl⟩, ⟨1, rfl⟩, trivial⟩

theorem allTenCarries_iff_familyParam_nonvacuous :
    ∃ k j c : ℤ, ∃ _ : Odd k, ∃ _ : 1 ≤ k, ∃ _ : Odd j, ∃ _ : Even c, True :=
  allTenCarryValues_iff_isFamilyParam_nonvacuous

private theorem isFamilyParam_15_3_2 : IsFamilyParam 15 3 2 :=
  ⟨⟨7, rfl⟩, ⟨1, rfl⟩, by decide, ⟨1, rfl⟩, by decide, by decide, by decide⟩

private theorem isFamilyParam_25_5_2 : IsFamilyParam 25 5 2 :=
  ⟨⟨12, rfl⟩, ⟨2, rfl⟩, by decide, ⟨1, rfl⟩, by decide, by decide, by decide⟩

private theorem isFamilyParam_25_5_4 : IsFamilyParam 25 5 4 :=
  ⟨⟨12, rfl⟩, ⟨2, rfl⟩, by decide, ⟨2, rfl⟩, by decide, by decide, by decide⟩

theorem family_returns_and_parityWord_nonvacuous :
    ∃ k j c : ℤ, ∃ _ : IsFamilyParam k j c, True :=
  ⟨15, 3, 2, isFamilyParam_15_3_2, trivial⟩

theorem family_isPrimitiveCycle_nonvacuous :
    ∃ k j c : ℤ, ∃ _ : IsFamilyParam k j c, True :=
  family_returns_and_parityWord_nonvacuous

theorem family_strict_min_abs_nonvacuous :
    ∃ k j c : ℤ, ∃ _ : IsFamilyParam k j c, ∃ n : ℕ, ∃ _ : 0 < n, ∃ _ : n < 15, True :=
  ⟨15, 3, 2, isFamilyParam_15_3_2, 1, by decide, by decide, trivial⟩

theorem family_not_onListedCycle_nonvacuous :
    ∃ k j c : ℤ, ∃ _ : IsFamilyParam k j c, ∃ _ : ℕ, True :=
  ⟨15, 3, 2, isFamilyParam_15_3_2, 0, trivial⟩

theorem family_pairwise_disjoint_nonvacuous :
    ∃ k j₁ c₁ j₂ c₂ : ℤ,
      ∃ _ : IsFamilyParam k j₁ c₁,
      ∃ _ : IsFamilyParam k j₂ c₂,
      ∃ _ : (j₁, c₁) ≠ (j₂, c₂), True :=
  ⟨25, 5, 2, 5, 4, isFamilyParam_25_5_2, isFamilyParam_25_5_4, by decide, trivial⟩

theorem mem_familyPairs_iff_nonvacuous :
    ∃ k _j _c : ℤ, ∃ _ : 15 ≤ k, ∃ _ : Odd k, True :=
  ⟨15, 3, 2, by decide, ⟨7, rfl⟩, trivial⟩

theorem card_familyPairs_nonvacuous :
    ∃ k : ℤ, ∃ _ : 15 ≤ k, ∃ _ : Odd k, True :=
  ⟨15, by decide, ⟨7, rfl⟩, trivial⟩

theorem familyCount_quadratic_error_nonvacuous :
    ∃ k : ℤ, ∃ _ : 15 ≤ k, ∃ _ : Odd k, True :=
  card_familyPairs_nonvacuous

theorem familyCount_asymptotic_ratio_nonvacuous :
    ∃ ε : ℚ, ∃ _ : 0 < ε, True :=
  ⟨1, by norm_num, trivial⟩

theorem main_prop_sweep_bound_nonvacuous :
    ∃ k x : ℤ, ∃ L : ℕ,
      ∃ _ : 3 ≤ k,
      ∃ _ : x < 0,
      ∃ _ : IsCycle k x L,
      ∃ _ : 1 ≤ oddCount k x L,
      ∃ _ : 2 * oddCount k x L ≤ evenCount k x L, True :=
  ⟨3, -3, 3, by decide, by decide, ⟨by decide, rfl⟩, by decide, by decide, trivial⟩

/-! ### Affirmative and negative definition tests for every Challenge.lean definition -/

theorem sanity_hajariMap_pos_odd : hajariMap 13 (-33) = -5544 := rfl
theorem sanity_hajariMap_pos_even : hajariMap 13 (-5544) = -427 := rfl
theorem sanity_hajariMap_neg : hajariMap 13 (-5544) ≠ -426 := by decide

theorem sanity_orbit_pos : orbit 3 (-3) 3 = -3 := rfl
theorem sanity_orbit_neg : orbit 3 (-3) 1 ≠ -3 := by decide

theorem sanity_isCycle_pos : IsCycle 3 (-3) 3 := ⟨by decide, rfl⟩
theorem sanity_isCycle_neg : ¬ IsCycle 3 (-3) 1 := by
  rintro ⟨_, h⟩
  exact absurd h (by decide)

theorem sanity_isPrimitiveCycle_pos : IsPrimitiveCycle 3 (-3) 3 := k3_listed_neg3.2.2.2.2
theorem sanity_isPrimitiveCycle_neg : ¬ IsPrimitiveCycle 3 (-3) 6 := by
  rintro ⟨_, _, hmin⟩
  exact hmin 3 (by decide) (by decide) rfl

theorem sanity_cycleSet_pos : (-24 : ℤ) ∈ cycleSet 3 (-3) 3 := ⟨1, by decide, rfl⟩
theorem sanity_cycleSet_neg : (-5 : ℤ) ∉ cycleSet 3 (-3) 3 := by
  rintro ⟨n, hn, hEq⟩
  interval_cases n <;> exact absurd hEq (by decide)

theorem sanity_parityOf_pos : parityOf (-33) = Parity.O := rfl
theorem sanity_parityOf_neg : parityOf (-5544) ≠ Parity.O := by decide

theorem sanity_parityWord_pos : parityWord 3 (-3) 3 = [Parity.O, Parity.E, Parity.E] := rfl
theorem sanity_parityWord_neg : parityWord 3 (-3) 3 ≠ [Parity.E, Parity.E, Parity.E] := by decide

theorem sanity_word3_pos : word3 = [Parity.O, Parity.E, Parity.E] := rfl
theorem sanity_word3_neg : word3 ≠ [Parity.O, Parity.O, Parity.E] := by decide

theorem sanity_word15_pos : word15.length = 15 := rfl
theorem sanity_word15_neg : word15 ≠ word3 := by decide

theorem sanity_oddCount_pos : oddCount 3 (-3) 3 = 1 := by decide
theorem sanity_oddCount_neg : oddCount 3 (-3) 3 ≠ 2 := by decide

theorem sanity_evenCount_pos : evenCount 3 (-3) 3 = 2 := by decide
theorem sanity_evenCount_neg : evenCount 3 (-3) 3 ≠ 1 := by decide

theorem sanity_matthewsStart_pos : matthewsStart 3 1 0 = -3 := rfl
theorem sanity_matthewsStart_neg : matthewsStart 3 1 0 ≠ -5 := by decide

theorem sanity_isMatthewsParam_pos : IsMatthewsParam 3 1 0 :=
  ⟨⟨0, rfl⟩, by decide, by decide, by decide, by decide⟩
theorem sanity_isMatthewsParam_neg : ¬ IsMatthewsParam 3 2 0 := by
  rintro ⟨hodd, _, _, _, _⟩
  exact Int.not_odd_iff_even.mpr ⟨1, rfl⟩ hodd

theorem sanity_onListedCycle_pos : OnListedCycle 13 (-25) := k13_listed_neg25.2.2.2.2
theorem sanity_onListedCycle_neg : ¬ OnListedCycle 13 (-33) := k13_not_listed.1

theorem sanity_matthewsParams_pos : (1, 0) ∈ matthewsParams 3 := by decide
theorem sanity_matthewsParams_neg : (2, 0) ∉ matthewsParams 3 := by decide

theorem sanity_isFamilyParam_pos : IsFamilyParam 15 3 2 := isFamilyParam_15_3_2
theorem sanity_isFamilyParam_neg : ¬ IsFamilyParam 13 3 2 := by
  intro hp
  have := isFamilyParam_k_ge_15 hp
  omega

theorem sanity_familyStart_pos : familyStart 15 3 2 = -43 := rfl
theorem sanity_familyStart_neg : familyStart 15 3 2 ≠ -33 := by decide

theorem sanity_allTenCarries_pos : AllTenCarries 15 3 2 := by
  exact (allTenCarries_iff_familyParam ⟨7, rfl⟩ (by decide) ⟨1, rfl⟩ ⟨1, rfl⟩).mpr
    ⟨by decide, by decide, by decide, by decide⟩
theorem sanity_allTenCarries_neg : ¬ AllTenCarries 13 3 2 := by
  intro h
  have hfp := (allTenCarries_iff_familyParam (k := 13) (j := 3) (c := 2)
    ⟨6, rfl⟩ (by decide) ⟨1, rfl⟩ ⟨1, rfl⟩).mp h
  exact absurd hfp.2.2.1 (by decide)

theorem sanity_allTenCarryValues_pos : AllTenCarryValues 15 3 2 :=
  (allTenCarryValues_iff_isFamilyParam ⟨7, rfl⟩ (by decide) ⟨1, rfl⟩ ⟨1, rfl⟩).mpr
    isFamilyParam_15_3_2
theorem sanity_allTenCarryValues_neg : ¬ AllTenCarryValues 13 3 2 := by
  intro h
  have hp := (allTenCarryValues_iff_isFamilyParam ⟨6, rfl⟩ (by decide) ⟨1, rfl⟩ ⟨1, rfl⟩).mp h
  have := isFamilyParam_k_ge_15 hp
  omega

theorem sanity_familyJCount_pos : familyJCount 15 = 1 := rfl
theorem sanity_familyJCount_neg : familyJCount 15 ≠ 0 := by decide

theorem sanity_familyCCount_pos : familyCCount 15 = 1 := rfl
theorem sanity_familyCCount_neg : familyCCount 15 ≠ 0 := by decide

theorem sanity_familyCountFormula_pos : familyCountFormula 15 = 1 := rfl
theorem sanity_familyCountFormula_neg : familyCountFormula 15 ≠ 0 := by decide

theorem sanity_familyPairs_pos : (3, 2) ∈ familyPairs 15 := by decide
theorem sanity_familyPairs_neg : (3, 4) ∉ familyPairs 15 := by decide

end Hajari15Cycles
