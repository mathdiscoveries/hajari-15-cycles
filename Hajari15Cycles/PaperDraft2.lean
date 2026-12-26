/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Hajari15Cycles.Defs
public import Hajari15Cycles.ListedCycles
public import Hajari15Cycles.CounterexampleK13
public import Hajari15Cycles.QuadraticFamily
public import Hajari15Cycles.SweepBound
public import Hajari15Cycles.SmallModuliSweeps
public import Hajari15Cycles.Main

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Draft 2 Headline Proposition Bundles for `Hajari15Cycles`

Pure-kernel, 100% additive 1-to-1 theorem bundles aligning Draft 2 Propositions 1--2, Theorem 3,
Proposition 4, and Proposition 5 with the `Hajari15Cycles` library (`126` core theorems + `7`
Draft 2 alignment theorems = `133` audited pure-kernel declarations, `0 sorry`, `0 native_decide`,
standard 3 axioms only). All upstream library modules (`Defs`, `ListedCycles`, `CounterexampleK13`,
`QuadraticFamily`, `SweepBound`, `SmallModuliSweeps`, `Main`) remain untouched.
-/

@[expose] public section

namespace Hajari15Cycles

/-- Every family member `(k, j, c)` has exact step counts `oddCount = 5` and `evenCount = 10`
along its 15-step cycle. -/
theorem family_oddCount_evenCount {k j c : ℤ} (hp : IsFamilyParam k j c) :
    oddCount k (familyStart k j c) 15 = 5 ∧ evenCount k (familyStart k j c) 15 = 10 := by
  have hP := famPoly_parities hp.1 hp.2.1 hp.2.2.2.1
  rcases hP with ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14⟩
  have hodd : ∀ n : Fin 15, Odd (famPoly k j c ⟨n.1, by omega⟩) →
      orbit k (familyStart k j c) n.1 % 2 ≠ 0 := by
    intro n hn
    rw [family_orbit_eq_famPoly hp ⟨n.1, by omega⟩]
    exact (mod_two_ne_zero_iff_odd _).mpr hn
  have heven : ∀ n : Fin 15, Even (famPoly k j c ⟨n.1, by omega⟩) →
      ¬ (orbit k (familyStart k j c) n.1 % 2 ≠ 0) := by
    intro n hn
    rw [not_not, family_orbit_eq_famPoly hp ⟨n.1, by omega⟩]
    exact (mod_two_eq_zero_iff_even _).mpr hn
  have hodd_count : oddCount k (familyStart k j c) 15 = 5 := by
    unfold oddCount
    have hset :
        (Finset.range 15).filter (fun n => orbit k (familyStart k j c) n % 2 ≠ 0) =
          ({0, 2, 4, 6, 8} : Finset ℕ) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hn, hne⟩
        interval_cases n
        · left; rfl
        · exact False.elim (heven ⟨1, by decide⟩ p1 hne)
        · right; left; rfl
        · exact False.elim (heven ⟨3, by decide⟩ p3 hne)
        · right; right; left; rfl
        · exact False.elim (heven ⟨5, by decide⟩ p5 hne)
        · right; right; right; left; rfl
        · exact False.elim (heven ⟨7, by decide⟩ p7 hne)
        · right; right; right; right; rfl
        · exact False.elim (heven ⟨9, by decide⟩ p9 hne)
        · exact False.elim (heven ⟨10, by decide⟩ p10 hne)
        · exact False.elim (heven ⟨11, by decide⟩ p11 hne)
        · exact False.elim (heven ⟨12, by decide⟩ p12 hne)
        · exact False.elim (heven ⟨13, by decide⟩ p13 hne)
        · exact False.elim (heven ⟨14, by decide⟩ p14 hne)
      · rintro (rfl | rfl | rfl | rfl | rfl)
        · exact ⟨by decide, hodd ⟨0, by decide⟩ p0⟩
        · exact ⟨by decide, hodd ⟨2, by decide⟩ p2⟩
        · exact ⟨by decide, hodd ⟨4, by decide⟩ p4⟩
        · exact ⟨by decide, hodd ⟨6, by decide⟩ p6⟩
        · exact ⟨by decide, hodd ⟨8, by decide⟩ p8⟩
    rw [hset]
    decide
  have hsum := oddCount_add_evenCount k (familyStart k j c) 15
  exact ⟨hodd_count, by omega⟩

/-- Exact cardinality `(familyPairs k).card` at the selected moduli of Paper Table 3:
`F(15) = 1`, `F(45) = 8`, `F(61) = 10`, `F(95) = 45`, `F(101) = 36`, `F(201) = 171`,
`F(401) = 702`, and `F(1001) = 4356`. -/
theorem familyPairs_card_selected_values :
    (familyPairs 15).card = 1 ∧
    (familyPairs 45).card = 8 ∧
    (familyPairs 61).card = 10 ∧
    (familyPairs 95).card = 45 ∧
    (familyPairs 101).card = 36 ∧
    (familyPairs 201).card = 171 ∧
    (familyPairs 401).card = 702 ∧
    (familyPairs 1001).card = 4356 := by
  have hval := familyCount_selected_values
  have h15 := (card_familyPairs (k := 15) (by decide) ⟨7, rfl⟩).1
  have h45 := (card_familyPairs (k := 45) (by decide) ⟨22, rfl⟩).1
  have h61 := (card_familyPairs (k := 61) (by decide) ⟨30, rfl⟩).1
  have h95 := (card_familyPairs (k := 95) (by decide) ⟨47, rfl⟩).1
  have h101 := (card_familyPairs (k := 101) (by decide) ⟨50, rfl⟩).1
  have h201 := (card_familyPairs (k := 201) (by decide) ⟨100, rfl⟩).1
  have h401 := (card_familyPairs (k := 401) (by decide) ⟨200, rfl⟩).1
  have h1001 := (card_familyPairs (k := 1001) (by decide) ⟨500, rfl⟩).1
  omega

/-- **Draft 2 Proposition 1 (Matthews's Listed 3-Cycles and Non-Membership Criterion):**
exact 1-to-1 conjunction of all parts of Proposition 1. -/
theorem paper_prop1_listed :
    (∀ k : ℤ, 3 ≤ k → Odd k → ∀ i s, IsMatthewsParam k i s →
      matthewsStart k i s < 0 ∧
      Odd (matthewsStart k i s) ∧
      orbit k (matthewsStart k i s) 1 = -(k * i + 2 * s) * (k ^ 2 - 1) ∧
      orbit k (matthewsStart k i s) 2 = -k ^ 2 * i - 2 * s * k + i ∧
      orbit k (matthewsStart k i s) 3 = matthewsStart k i s ∧
      IsPrimitiveCycle k (matthewsStart k i s) 3 ∧
      parityWord k (matthewsStart k i s) 3 = word3) ∧
    (∀ k : ℤ, 3 ≤ k → Odd k → ∀ i₁ s₁ i₂ s₂, IsMatthewsParam k i₁ s₁ → IsMatthewsParam k i₂ s₂ →
      (i₁, s₁) ≠ (i₂, s₂) →
      Disjoint (cycleSet k (matthewsStart k i₁ s₁) 3)
               (cycleSet k (matthewsStart k i₂ s₂) 3)) ∧
    (∀ k : ℤ, 3 ≤ k → Odd k →
      (∀ i s, (i, s) ∈ matthewsParams k ↔ IsMatthewsParam k i s) ∧
      ((matthewsParams k).card : ℤ) = (k ^ 2 - 1) / 4 ∧
      4 * ((matthewsParams k).card : ℤ) = k ^ 2 - 1) ∧
    (∀ k : ℤ, 3 ≤ k → Odd k → ∀ m : ℤ, 1 ≤ m → Odd m →
      (OnListedCycle k (-m) ↔
        Odd (m / k) ∧ 1 ≤ m / k ∧ m / k ≤ k - 2 ∧ Even (m % k)) ∧
      (OnListedCycle k (-m) ↔
        ∃ i r, m = k * i + r ∧ 0 ≤ r ∧ r ≤ k - 1 ∧
          Odd i ∧ 1 ≤ i ∧ i ≤ k - 2 ∧ Even r)) := by
  refine ⟨fun k hk hk_odd i s hp => ?_,
          fun k hk hk_odd i₁ s₁ i₂ s₂ hp₁ hp₂ hne => matthews_pairwise_disjoint hk hk_odd hp₁ hp₂ hne,
          fun k hk hk_odd =>
            ⟨fun _ _ => mem_matthewsParams_iff hk hk_odd,
             (card_matthewsParams hk hk_odd).1,
             (card_matthewsParams hk hk_odd).2⟩,
          fun k hk hk_odd m hm hm_odd =>
            ⟨(prop_listed hk hk_odd).2.2.2 m hm hm_odd,
             onListedCycle_neg_iff_euclidean hk hk_odd hm_odd⟩⟩
  have h1 : orbit k (matthewsStart k i s) 1 = -(k * i + 2 * s) * (k ^ 2 - 1) := by
    rw [orbit_succ, orbit_zero, matthews_step1 hk_odd hp]
  have h2 : orbit k (matthewsStart k i s) 2 = -k ^ 2 * i - 2 * s * k + i := by
    rw [orbit_succ, h1, matthews_step2 hk hk_odd hp]
  have h3 : orbit k (matthewsStart k i s) 3 = matthewsStart k i s := by
    rw [orbit_succ, h2, matthews_step3 hk hk_odd hp]
  have hprim := matthews_isPrimitiveCycle hk hk_odd hp
  exact ⟨matthewsStart_neg hk hp, matthewsStart_odd hk_odd hp, h1, h2, h3, hprim.1, hprim.2⟩

/-- **Draft 2 Proposition 2 (Counterexample at `k = 13`):**
exact 1-to-1 conjunction of Proposition 2 and Paper Table 1. -/
theorem paper_prop2_k13 :
    IsPrimitiveCycle 13 (-33) 15 ∧
    parityWord 13 (-33) 15 = word15 ∧
    oddCount 13 (-33) 15 = 5 ∧
    evenCount 13 (-33) 15 = 10 ∧
    (∀ n : Fin 16, orbit 13 (-33) n.1 = k13OrbitTable n) ∧
    ([1, 3, 5, 7, 9, 10, 11, 12, 13, 14].map
      (fun n => orbit 13 (-33) n - 13 * orbit 13 (-33) (n + 1)) =
      [7, 11, 7, 5, 0, 12, 6, 4, 12, 11]) ∧
    orbit 13 (-33) 9 = -154847784 ∧
    (∀ n < 15, |orbit 13 (-33) n| ≤ 154847784) ∧
    (∀ n, 0 < n → n < 15 → |(-33 : ℤ)| < |orbit 13 (-33) n|) ∧
    (matthewsParams 13).card = 42 ∧
    (∀ n : ℕ, ¬ OnListedCycle 13 (orbit 13 (-33) n)) :=
  ⟨k13_isPrimitiveCycle, k13_parityWord.1, k13_parityWord.2.1, k13_parityWord.2.2,
   k13_orbit_table, k13_division_remainders, k13_peak.1, k13_peak.2, k13_unique_min_abs,
   listed_counts_selected.2.1, k13_not_listed.2⟩

/-- **Draft 2 Theorem 3 (Quadratic Family of Primitive 15-Cycles for Every Odd `k ≥ 15`):**
exact 1-to-1 conjunction of all three parts of Theorem 3 plus universal incompleteness for every
odd `k ≥ 13`. -/
theorem paper_thm3_family :
    (∀ k j c : ℤ, Odd k → 1 ≤ k → Odd j → Even c →
      (AllTenCarryValues k j c ↔ IsFamilyParam k j c) ∧
      (AllTenCarries k j c ↔ IsFamilyParam k j c)) ∧
    (∀ k j c : ℤ, IsFamilyParam k j c →
      (∀ n : Fin 16, orbit k (familyStart k j c) n.1 = famPoly k j c n) ∧
      IsPrimitiveCycle k (familyStart k j c) 15 ∧
      parityWord k (familyStart k j c) 15 = word15 ∧
      oddCount k (familyStart k j c) 15 = 5 ∧
      evenCount k (familyStart k j c) 15 = 10 ∧
      (∀ n, 0 < n → n < 15 → |familyStart k j c| < |orbit k (familyStart k j c) n|) ∧
      (∀ n : ℕ, ¬ OnListedCycle k (orbit k (familyStart k j c) n))) ∧
    (∀ k j₁ c₁ j₂ c₂ : ℤ, IsFamilyParam k j₁ c₁ → IsFamilyParam k j₂ c₂ →
      (j₁, c₁) ≠ (j₂, c₂) →
      Disjoint (cycleSet k (familyStart k j₁ c₁) 15) (cycleSet k (familyStart k j₂ c₂) 15)) ∧
    (∀ k : ℤ, 15 ≤ k → Odd k →
      (∀ j c, (j, c) ∈ familyPairs k ↔ IsFamilyParam k j c) ∧
      ((familyPairs k).card : ℤ) =
        (⌊((k - 5 : ℚ) / 10)⌋ - ⌈((k - 5 : ℚ) / 18)⌉ + 1) * ⌊((k - 3 : ℚ) / 10)⌋ ∧
      1 ≤ (familyPairs k).card ∧
      |((familyPairs k).card : ℚ) - (k : ℚ) ^ 2 / 225| ≤ (9 / 50 : ℚ) * (k : ℚ) ∧
      |225 * ((familyPairs k).card : ℤ) - k ^ 2| ≤ 41 * k) ∧
    (∀ ε : ℚ, 0 < ε → ∃ K : ℤ, ∀ k : ℤ, K ≤ k → Odd k →
      |((familyPairs k).card : ℚ) / (k : ℚ) ^ 2 - 1 / 225| < ε) ∧
    (∀ k : ℤ, 13 ≤ k → Odd k →
      ∃ x : ℤ, x < 0 ∧ IsPrimitiveCycle k x 15 ∧ ∀ n : ℕ, ¬ OnListedCycle k (orbit k x n)) := by
  refine ⟨fun k j c hk hk1 hj hc => ?_,
          fun k j c hp =>
            ⟨family_orbit_eq_famPoly hp, family_isPrimitiveCycle hp,
             (family_returns_and_parityWord hp).2,
             (family_oddCount_evenCount hp).1, (family_oddCount_evenCount hp).2,
             family_strict_min_abs hp, family_not_onListedCycle hp⟩,
          fun k j₁ c₁ j₂ c₂ hp₁ hp₂ hne => family_pairwise_disjoint hp₁ hp₂ hne,
          fun k hk hk_odd =>
            ⟨fun _ _ => mem_familyPairs_iff hk hk_odd,
             (card_familyPairs hk hk_odd).2.1,
             (card_familyPairs hk hk_odd).2.2,
             (familyCount_quadratic_error hk hk_odd).1,
             (familyCount_quadratic_error hk hk_odd).2⟩,
          familyCount_asymptotic_ratio,
          fun _ hk hk_odd => matthews_incomplete_all_odd_ge_13 hk hk_odd⟩
  have h1 := allTenCarryValues_iff_isFamilyParam hk hk1 hj hc
  have h2 := allTenCarryValues_iff_allTenCarries (k := k) (j := j) (c := c) (by omega)
  exact ⟨h1, h2.symm.trans h1⟩

/-- **Draft 2 Proposition 4 (Magnitude Bound for Balanced and Contracting Negative Cycles):**
for every `k ≥ 3` (in particular every odd `k ≥ 3`), every negative cycle of `t_k` with `a ≥ 1`
odd steps and `b ≥ 2a` even steps contains an even negative element `|y| < 2(k - 1)k^2` and an
odd negative element `|z| < 2(k - 1)k`. -/
theorem paper_prop4_sweep_bound :
    (∀ {k x : ℤ} {L : ℕ}, 3 ≤ k → x < 0 → IsCycle k x L →
      1 ≤ oddCount k x L → 2 * oddCount k x L ≤ evenCount k x L →
      ∃ n < L, Even (orbit k x n) ∧ orbit k x n < 0 ∧ |orbit k x n| < 2 * (k - 1) * k ^ 2) ∧
    (∀ {k x : ℤ} {L : ℕ}, 3 ≤ k → x < 0 → IsCycle k x L →
      1 ≤ oddCount k x L → 2 * oddCount k x L ≤ evenCount k x L →
      ∃ z ∈ cycleSet k x L, Odd z ∧ z < 0 ∧ |z| < 2 * (k - 1) * k) :=
  ⟨fun hk hx hcyc ha hb => prop_sweep_bound hk hx hcyc ha hb,
   fun hk hx hcyc ha hb => prop_sweep_bound_odd hk hx hcyc ha hb⟩

/-- **Draft 2 Proposition 5 (Pure-Kernel Threshold Classification for odd `3 ≤ k ≤ 15` and Worked
Witnesses):** exact classification of all `b ≥ 2a` negative cycles for `k ∈ {3, 5, 7, 9, 11, 13, 15}`
(`E(k) = 0` for `k ≤ 11`, unique `-33` at `k = 13`, unique `-43` at `k = 15`), universal
incompleteness for all odd `k ≥ 13`, and exact pure-kernel verification of the worked `k = 3`,
`k = 13`, and `k = 15` witnesses and Table 3 counts. -/
theorem paper_prop5_threshold_and_witnesses :
    (∀ k ∈ ({3, 5, 7, 9, 11} : Finset ℤ), ∀ x : ℤ, ∀ L : ℕ,
      x < 0 → IsPrimitiveCycle k x L →
      1 ≤ oddCount k x L → 2 * oddCount k x L ≤ evenCount k x L → OnListedCycle k x) ∧
    (∀ x : ℤ, ∀ L : ℕ, x < 0 → IsPrimitiveCycle 13 x L →
      1 ≤ oddCount 13 x L → 2 * oddCount 13 x L ≤ evenCount 13 x L →
      OnListedCycle 13 x ∨ (L = 15 ∧ cycleSet 13 x L = cycleSet 13 (-33) 15)) ∧
    (∀ x : ℤ, ∀ L : ℕ, x < 0 → IsPrimitiveCycle 15 x L →
      1 ≤ oddCount 15 x L → 2 * oddCount 15 x L ≤ evenCount 15 x L →
      OnListedCycle 15 x ∨ (L = 15 ∧ cycleSet 15 x L = cycleSet 15 (-43) 15)) ∧
    (∀ k : ℤ, 13 ≤ k → Odd k →
      ∃ x : ℤ, x < 0 ∧ IsPrimitiveCycle k x 15 ∧ ∀ n : ℕ, ¬ OnListedCycle k (orbit k x n)) ∧
    (orbit 3 7 0 = 7 ∧ orbit 3 7 1 = 56 ∧ orbit 3 7 2 = 18 ∧
      orbit 3 7 3 = 6 ∧ orbit 3 7 4 = 2 ∧ orbit 3 7 5 = 0 ∧ orbit 3 7 6 = 0) ∧
    (orbit 3 (-3) 0 = -3 ∧ orbit 3 (-3) 1 = -24 ∧ orbit 3 (-3) 2 = -8 ∧ orbit 3 (-3) 3 = -3 ∧
      IsPrimitiveCycle 3 (-3) 3) ∧
    (orbit 3 (-5) 0 = -5 ∧ orbit 3 (-5) 1 = -40 ∧ orbit 3 (-5) 2 = -14 ∧ orbit 3 (-5) 3 = -5 ∧
      IsPrimitiveCycle 3 (-5) 3) ∧
    (orbit 13 (-25) 0 = -25 ∧ orbit 13 (-25) 1 = -4200 ∧
      orbit 13 (-25) 2 = -324 ∧ orbit 13 (-25) 3 = -25 ∧ OnListedCycle 13 (-25)) ∧
    (∀ n : Fin 16, orbit 15 (-43) n.1 = k15OrbitTable n) ∧
    ([1, 3, 5, 7, 9, 10, 11, 12, 13, 14].map
      (fun n => orbit 15 (-43) n - 15 * orbit 15 (-43) (n + 1)) =
      [13, 13, 3, 5, 10, 12, 12, 6, 4, 13]) ∧
    (IsPrimitiveCycle 15 (-43) 15 ∧
      parityWord 15 (-43) 15 = word15 ∧
      orbit 15 (-43) 9 = -479699360 ∧
      (∀ n < 15, |orbit 15 (-43) n| ≤ 479699360) ∧
      (∀ n, 0 < n → n < 15 → |(-43 : ℤ)| < |orbit 15 (-43) n|) ∧
      (∀ n : ℕ, ¬ OnListedCycle 15 (orbit 15 (-43) n))) ∧
    ((matthewsParams 3).card = 2 ∧
      (matthewsParams 13).card = 42 ∧
      (matthewsParams 15).card = 56 ∧
      (matthewsParams 101).card = 2550) ∧
    ((familyPairs 15).card = 1 ∧
      (familyPairs 45).card = 8 ∧
      (familyPairs 61).card = 10 ∧
      (familyPairs 95).card = 45 ∧
      (familyPairs 101).card = 36 ∧
      (familyPairs 201).card = 171 ∧
      (familyPairs 401).card = 702 ∧
      (familyPairs 1001).card = 4356) :=
  ⟨main_threshold_and_incompleteness.1,
   main_threshold_and_incompleteness.2.1,
   main_threshold_and_incompleteness.2.2.1,
   main_threshold_and_incompleteness.2.2.2,
   k3_pos_orbit_7, k3_listed_neg3, k3_listed_neg5, k13_listed_neg25,
   k15_orbit_table, k15_division_remainders, k15_smallest_family_witness,
   listed_counts_selected, familyPairs_card_selected_values⟩

end Hajari15Cycles
