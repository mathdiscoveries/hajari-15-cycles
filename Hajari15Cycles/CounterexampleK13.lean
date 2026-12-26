/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Hajari15Cycles.Defs
public import Hajari15Cycles.ListedCycles

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Proposition 2: The `k = 13` Counterexample (`x_0 = -33`) and Smallest Family Member (`k = 15`)

Formalizes Proposition 2 (`prop:k13`) and the worked examples from Section 2 of
*The 15-step loops of Hajari's maps* (`hajari-15-cycles`):

1. Complete 15-step orbit table of `x_0 = -33` under `t_13` (`k^2 - 1 = 168`), all 10 Euclidean
   division remainders `[7, 11, 7, 5, 0, 12, 6, 4, 12, 11]`, parity word `OEOEOEOEOEEEEEE`
   (5 odd steps, 10 even steps), peak `x_9 = -154,847,784`, and unique strict least magnitude `|-33|`.
2. Primitive period `15`, non-membership in all 42 Matthews listed 3-cycles at `k = 13`, and direct
   refutation of Matthews's completeness claim at `k = 13`.
3. Worked example of the smallest family member `k = 15, j = 3, c = 2` (`x_0 = -43`,
   peak `-479,699,360`, 10 remainders `[13, 13, 3, 5, 10, 12, 12, 6, 4, 13]`) and the listed
   `k = 13` comparison loop through `-25`.
-/

@[expose] public section

namespace Hajari15Cycles

/-! ## Section 1: Complete 15-Step Orbit Table at `k = 13` (`x_0 = -33`) -/

/-- Exact 16-entry trajectory table `x_0, ..., x_15` of `x_0 = -33` under `t_13` (Paper Table 1). -/
def k13OrbitTable : Fin 16 → ℤ
  | ⟨0, _⟩  => -33
  | ⟨1, _⟩  => -5544
  | ⟨2, _⟩  => -427
  | ⟨3, _⟩  => -71736
  | ⟨4, _⟩  => -5519
  | ⟨5, _⟩  => -927192
  | ⟨6, _⟩  => -71323
  | ⟨7, _⟩  => -11982264
  | ⟨8, _⟩  => -921713
  | ⟨9, _⟩  => -154847784
  | ⟨10, _⟩ => -11911368
  | ⟨11, _⟩ => -916260
  | ⟨12, _⟩ => -70482
  | ⟨13, _⟩ => -5422
  | ⟨14, _⟩ => -418
  | ⟨15, _⟩ => -33
  | ⟨_ + 16, h⟩ => absurd h (Nat.not_lt.mpr (Nat.le_add_left 16 _))

/-- Every entry `0 ≤ n ≤ 15` of `orbit 13 (-33) n` matches Paper Table 1 identically. -/
theorem k13_orbit_table (n : Fin 16) :
    orbit 13 (-33) n.1 = k13OrbitTable n := by
  fin_cases n <;> rfl

/-- Exact Euclidean remainders `x_n - 13 * x_{n+1}` on the 10 floor-division steps of `t_13`
from `-33`: `[7, 11, 7, 5, 0, 12, 6, 4, 12, 11]`. -/
theorem k13_division_remainders :
    [1, 3, 5, 7, 9, 10, 11, 12, 13, 14].map
      (fun n => orbit 13 (-33) n - 13 * orbit 13 (-33) (n + 1)) =
    [7, 11, 7, 5, 0, 12, 6, 4, 12, 11] := by
  rfl

/-- Parity word of `-33` under `t_13` is `OEOEOEOEOEEEEEE` (`5` odd steps, `10` even steps). -/
theorem k13_parityWord :
    parityWord 13 (-33) 15 = word15 ∧
    oddCount 13 (-33) 15 = 5 ∧
    evenCount 13 (-33) 15 = 10 := by
  decide

/-- `x_0 = -33` generates a primitive 15-cycle of `t_13`. -/
theorem k13_isPrimitiveCycle : IsPrimitiveCycle 13 (-33) 15 := by
  refine ⟨by decide, rfl, fun n hn hlt => ?_⟩
  interval_cases n <;> decide

/-- Exact peak `x_9 = -154,847,784` and global maximum magnitude bound along the `k = 13` cycle. -/
theorem k13_peak :
    orbit 13 (-33) 9 = -154847784 ∧
    ∀ n < 15, |orbit 13 (-33) n| ≤ 154847784 := by
  refine ⟨rfl, fun n hn => ?_⟩
  interval_cases n <;> decide

/-- `x_0 = -33` is the unique element of strictly smallest absolute value on its 15-cycle. -/
theorem k13_unique_min_abs :
    ∀ n, 0 < n → n < 15 → |(-33 : ℤ)| < |orbit 13 (-33) n| := by
  intro n hn hlt
  interval_cases n <;> decide

/-- Neither `-33` nor any of its iterates lies on any of the 42 Matthews listed 3-cycles at
`k = 13`: the proof applies `not_onListedCycle_of_primitive_ne_three` to the primitive period
mismatch `15 ≠ 3` for `-33` and, via `isPrimitiveCycle_of_mem_cycleSet`, for every iterate
`orbit 13 (-33) n` (separately, for the starting point, `33 = 2 * 13 + 7` fails Proposition 1's
Euclidean membership criterion). -/
theorem k13_not_listed :
    ¬ OnListedCycle 13 (-33) ∧
    (∀ n : ℕ, ¬ OnListedCycle 13 (orbit 13 (-33) n)) := by
  have hk : (3 : ℤ) ≤ 13 := by decide
  have hk_odd : Odd (13 : ℤ) := ⟨6, rfl⟩
  have hnot0 : ¬ OnListedCycle 13 (-33) :=
    not_onListedCycle_of_primitive_ne_three hk hk_odd k13_isPrimitiveCycle (by decide)
  refine ⟨hnot0, fun n => ?_⟩
  have hmem : orbit 13 (-33) n ∈ cycleSet 13 (-33) 15 :=
    orbit_mem_cycleSet ⟨k13_isPrimitiveCycle.1, k13_isPrimitiveCycle.2.1⟩ n
  have hprim_n := (isPrimitiveCycle_of_mem_cycleSet k13_isPrimitiveCycle hmem).1
  exact not_onListedCycle_of_primitive_ne_three hk hk_odd hprim_n (by decide)

/-- **Proposition 2 (`prop_k13`, bundled):** At `k = 13` (`k^2 - 1 = 168`, `42` listed 3-cycles),
`x_0 = -33` generates a primitive 15-cycle with parity word `OEOEOEOEOEEEEEE`, peak `-154,847,784`,
and disjointness from every Matthews listed 3-cycle, refuting Matthews's completeness claim at
`k = 13`. -/
theorem prop_k13 :
    IsPrimitiveCycle 13 (-33) 15 ∧
    parityWord 13 (-33) 15 = word15 ∧
    oddCount 13 (-33) 15 = 5 ∧
    evenCount 13 (-33) 15 = 10 ∧
    orbit 13 (-33) 9 = -154847784 ∧
    (∀ n < 15, |orbit 13 (-33) n| ≤ 154847784) ∧
    (matthewsParams 13).card = 42 ∧
    (∀ n : ℕ, ¬ OnListedCycle 13 (orbit 13 (-33) n)) := by
  exact ⟨k13_isPrimitiveCycle, k13_parityWord.1, k13_parityWord.2.1, k13_parityWord.2.2,
         k13_peak.1, k13_peak.2, listed_counts_selected.2.1, k13_not_listed.2⟩

/-- Explicit refutation of Matthews's completeness claim at `k = 13`: there exists a negative
integer whose orbit under `t_13` never reaches any Matthews listed 3-cycle. -/
theorem k13_refutes_matthews :
    ∃ x : ℤ, x < 0 ∧ IsPrimitiveCycle 13 x 15 ∧ ∀ n : ℕ, ¬ OnListedCycle 13 (orbit 13 x n) :=
  ⟨-33, by decide, k13_isPrimitiveCycle, k13_not_listed.2⟩

/-- Comparison listed 3-cycle at `k = 13` from Figure 2: `-25 → -4200 → -324 → -25`. -/
theorem k13_listed_neg25 :
    orbit 13 (-25) 0 = -25 ∧ orbit 13 (-25) 1 = -4200 ∧
    orbit 13 (-25) 2 = -324 ∧ orbit 13 (-25) 3 = -25 ∧
    OnListedCycle 13 (-25) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨1, 6, ⟨⟨0, rfl⟩, by decide, by decide, by decide, by decide⟩, ?_⟩
  exact mem_cycleSet_self (by decide)

/-! ## Section 2: Worked Example — Smallest Family Member at `k = 15` (`x_0 = -43`) -/

/-- Exact 16-entry trajectory table `x_0, ..., x_15` of `x_0 = -43` (`j = 3, c = 2`) under `t_15`. -/
def k15OrbitTable : Fin 16 → ℤ
  | ⟨0, _⟩  => -43
  | ⟨1, _⟩  => -9632
  | ⟨2, _⟩  => -643
  | ⟨3, _⟩  => -144032
  | ⟨4, _⟩  => -9603
  | ⟨5, _⟩  => -2151072
  | ⟨6, _⟩  => -143405
  | ⟨7, _⟩  => -32122720
  | ⟨8, _⟩  => -2141515
  | ⟨9, _⟩  => -479699360
  | ⟨10, _⟩ => -31979958
  | ⟨11, _⟩ => -2131998
  | ⟨12, _⟩ => -142134
  | ⟨13, _⟩ => -9476
  | ⟨14, _⟩ => -632
  | ⟨15, _⟩ => -43
  | ⟨_ + 16, h⟩ => absurd h (Nat.not_lt.mpr (Nat.le_add_left 16 _))

/-- The 15 explicit symbolic polynomials `x_0, ..., x_14` (and `x_15 = x_0`) from Section 3. -/
def famPoly (k j c : ℤ) : Fin 16 → ℤ
  | ⟨0, _⟩  => -j * k + c
  | ⟨1, _⟩  => -j * k ^ 3 + c * k ^ 2 + j * k - c
  | ⟨2, _⟩  => -j * k ^ 2 + c * k + (j - 1)
  | ⟨3, _⟩  => -j * k ^ 4 + c * k ^ 3 + (2 * j - 1) * k ^ 2 - c * k + (1 - j)
  | ⟨4, _⟩  => -j * k ^ 3 + c * k ^ 2 + (2 * j - 1) * k + (-c - 1)
  | ⟨5, _⟩  => -j * k ^ 5 + c * k ^ 4 + (3 * j - 1) * k ^ 3 + (-2 * c - 1) * k ^ 2 +
               (1 - 2 * j) * k + (c + 1)
  | ⟨6, _⟩  => -j * k ^ 4 + c * k ^ 3 + (3 * j - 1) * k ^ 2 + (-2 * c - 1) * k + (1 - 2 * j)
  | ⟨7, _⟩  => -j * k ^ 6 + c * k ^ 5 + (4 * j - 1) * k ^ 4 + (-3 * c - 1) * k ^ 3 +
               (2 - 5 * j) * k ^ 2 + (2 * c + 1) * k + (2 * j - 1)
  | ⟨8, _⟩  => -j * k ^ 5 + c * k ^ 4 + (4 * j - 1) * k ^ 3 + (-3 * c - 1) * k ^ 2 +
               (2 - 5 * j) * k + (2 * c + 1)
  | ⟨9, _⟩  => -j * k ^ 7 + c * k ^ 6 + (5 * j - 1) * k ^ 5 + (-4 * c - 1) * k ^ 4 +
               (3 - 9 * j) * k ^ 3 + (5 * c + 2) * k ^ 2 + (5 * j - 2) * k + (-2 * c - 1)
  | ⟨10, _⟩ => -j * k ^ 6 + c * k ^ 5 + (5 * j - 1) * k ^ 4 + (-4 * c - 1) * k ^ 3 +
               (3 - 9 * j) * k ^ 2 + (5 * c + 2) * k + (5 * j - 3)
  | ⟨11, _⟩ => -j * k ^ 5 + c * k ^ 4 + (5 * j - 1) * k ^ 3 + (-4 * c - 1) * k ^ 2 +
               (3 - 9 * j) * k + (5 * c + 2)
  | ⟨12, _⟩ => -j * k ^ 4 + c * k ^ 3 + (5 * j - 1) * k ^ 2 + (-4 * c - 1) * k + (3 - 9 * j)
  | ⟨13, _⟩ => -j * k ^ 3 + c * k ^ 2 + (5 * j - 1) * k + (-4 * c - 3)
  | ⟨14, _⟩ => -j * k ^ 2 + c * k + (5 * j - 2)
  | ⟨15, _⟩ => -j * k + c
  | ⟨_ + 16, h⟩ => absurd h (Nat.not_lt.mpr (Nat.le_add_left 16 _))

/-- Every entry `0 ≤ n ≤ 15` of `orbit 15 (-43) n` matches Section 2 identically. -/
theorem k15_orbit_table (n : Fin 16) :
    orbit 15 (-43) n.1 = k15OrbitTable n := by
  fin_cases n <;> rfl

/-- Exact Euclidean remainders on the 10 floor-division steps of `-43` under `t_15`:
`[13, 13, 3, 5, 10, 12, 12, 6, 4, 13]`. -/
theorem k15_division_remainders :
    [1, 3, 5, 7, 9, 10, 11, 12, 13, 14].map
      (fun n => orbit 15 (-43) n - 15 * orbit 15 (-43) (n + 1)) =
    [13, 13, 3, 5, 10, 12, 12, 6, 4, 13] := by
  rfl

/-- Summary theorem for the smallest family member `k = 15, j = 3, c = 2` (`x_0 = -43`):
primitive 15-cycle, parity word `OEOEOEOEOEEEEEE`, peak `-479,699,360`, unique least `|-43|`,
and disjoint from all 56 listed 3-cycles. -/
theorem k15_smallest_family_witness :
    IsPrimitiveCycle 15 (-43) 15 ∧
    parityWord 15 (-43) 15 = word15 ∧
    orbit 15 (-43) 9 = -479699360 ∧
    (∀ n < 15, |orbit 15 (-43) n| ≤ 479699360) ∧
    (∀ n, 0 < n → n < 15 → |(-43 : ℤ)| < |orbit 15 (-43) n|) ∧
    (∀ n : ℕ, ¬ OnListedCycle 15 (orbit 15 (-43) n)) := by
  have hprim : IsPrimitiveCycle 15 (-43) 15 := by
    refine ⟨by decide, rfl, fun n hn hlt => ?_⟩
    interval_cases n <;> decide
  have hk : (3 : ℤ) ≤ 15 := by decide
  have hk_odd : Odd (15 : ℤ) := ⟨7, rfl⟩
  refine ⟨hprim, by decide, rfl, fun n hn => ?_, fun n hn hlt => ?_, fun n => ?_⟩
  · interval_cases n <;> decide
  · interval_cases n <;> decide
  · have hmem : orbit 15 (-43) n ∈ cycleSet 15 (-43) 15 :=
      orbit_mem_cycleSet ⟨hprim.1, hprim.2.1⟩ n
    have hprim_n := (isPrimitiveCycle_of_mem_cycleSet hprim hmem).1
    exact not_onListedCycle_of_primitive_ne_three hk hk_odd hprim_n (by decide)

end Hajari15Cycles
