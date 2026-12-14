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

import Mathlib.Tactic

/-!
# Main Entry Points for `Hajari15Cycles`

Collects the top-level headline theorems formalizing *The 15-step loops of Hajari's maps*
(`hajari-15-cycles`):

- `main_prop_listed`: Proposition 1 — all `(k^2 - 1)/4` Matthews listed starts generate pairwise
  disjoint primitive 3-cycles with exact Euclidean-division membership criterion.
- `main_prop_k13`: Proposition 2 — at `k = 13`, `x_0 = -33` generates a primitive 15-cycle
  peaking at `-154,847,784` omitted from all 42 listed 3-cycles.
- `main_thm_family`: Theorem 3 — a quadratic family of 15-cycles, converse carry equivalence,
  unique strict least magnitude, pairwise disjointness, exact counting formula `F(k) ≥ 1`, and
  quadratic growth `|F(k) - k^2 / 225| ≤ (9 / 50) * k`.
- `main_prop_sweep_bound`: Proposition 4 — every negative cycle with `a ≥ 1` and `b ≥ 2a` visits
  an even element `|y| < 2(k - 1)k^2` AND an odd element `|z| < 2(k - 1)k`.
- `main_threshold_and_incompleteness`: Matthews's list exhausts all negative `b ≥ 2a` cycles
  for `k ∈ {3, 5, 7, 9, 11}` (`E(k) = 0`), fails uniquely via `-33` at `k = 13` (`E(13) = 1`)
  and `-43` at `k = 15` (`E(15) = 1`), and is incomplete for every odd `k ≥ 13`.
-/

@[expose] public section

namespace Hajari15Cycles

/-- **Headline Theorem 1 (Proposition 1):** Matthews's listed 3-cycles are valid, pairwise
disjoint, numbered `(k^2 - 1)/4`, and characterized by Euclidean division. -/
theorem main_prop_listed {k : ℤ} (hk : 3 ≤ k) (hk_odd : Odd k) :
    (∀ i s, IsMatthewsParam k i s →
      IsPrimitiveCycle k (matthewsStart k i s) 3 ∧
      parityWord k (matthewsStart k i s) 3 = word3) ∧
    (∀ i₁ s₁ i₂ s₂, IsMatthewsParam k i₁ s₁ → IsMatthewsParam k i₂ s₂ →
      (i₁, s₁) ≠ (i₂, s₂) →
      Disjoint (cycleSet k (matthewsStart k i₁ s₁) 3)
               (cycleSet k (matthewsStart k i₂ s₂) 3)) ∧
    ((matthewsParams k).card : ℤ) = (k ^ 2 - 1) / 4 ∧
    (∀ m : ℤ, 1 ≤ m → Odd m →
      (OnListedCycle k (-m) ↔
        Odd (m / k) ∧ 1 ≤ m / k ∧ m / k ≤ k - 2 ∧ Even (m % k))) :=
  prop_listed hk hk_odd

/-- **Headline Theorem 2 (Proposition 2):** The `k = 13` counterexample (`x_0 = -33`). -/
theorem main_prop_k13 :
    IsPrimitiveCycle 13 (-33) 15 ∧
    parityWord 13 (-33) 15 = word15 ∧
    oddCount 13 (-33) 15 = 5 ∧
    evenCount 13 (-33) 15 = 10 ∧
    orbit 13 (-33) 9 = -154847784 ∧
    (∀ n < 15, |orbit 13 (-33) n| ≤ 154847784) ∧
    (matthewsParams 13).card = 42 ∧
    (∀ n : ℕ, ¬ OnListedCycle 13 (orbit 13 (-33) n)) :=
  prop_k13

/-- **Headline Theorem 3 (Theorem 3):** A quadratic family of 15-cycles for odd `k ≥ 15`,
converse carry equivalence, primitivity, unique strict least magnitude, pairwise disjointness,
exact count `F(k)` of the cycles whose parameters satisfy the carry conditions, and linear error
bound for `k^2 / 225`. -/
theorem main_thm_family :
    (∀ k j c : ℤ, Odd k → 1 ≤ k → Odd j → Even c →
      (AllTenCarryValues k j c ↔ IsFamilyParam k j c)) ∧
    (∀ k j c : ℤ, IsFamilyParam k j c →
      (∀ n : Fin 16, orbit k (familyStart k j c) n.1 = famPoly k j c n) ∧
      IsPrimitiveCycle k (familyStart k j c) 15 ∧
      parityWord k (familyStart k j c) 15 = word15 ∧
      (∀ n, 0 < n → n < 15 → |familyStart k j c| < |orbit k (familyStart k j c) n|) ∧
      (∀ n : ℕ, ¬ OnListedCycle k (orbit k (familyStart k j c) n))) ∧
    (∀ k j₁ c₁ j₂ c₂ : ℤ, IsFamilyParam k j₁ c₁ → IsFamilyParam k j₂ c₂ →
      (j₁, c₁) ≠ (j₂, c₂) →
      Disjoint (cycleSet k (familyStart k j₁ c₁) 15) (cycleSet k (familyStart k j₂ c₂) 15)) ∧
    (∀ k : ℤ, 15 ≤ k → Odd k →
      ((familyPairs k).card : ℤ) =
        (⌊((k - 5 : ℚ) / 10)⌋ - ⌈((k - 5 : ℚ) / 18)⌉ + 1) * ⌊((k - 3 : ℚ) / 10)⌋ ∧
      1 ≤ (familyPairs k).card ∧
      |((familyPairs k).card : ℚ) - (k : ℚ) ^ 2 / 225| ≤ (9 / 50 : ℚ) * (k : ℚ)) :=
  thm_family

/-- **Headline Theorem 4 (Proposition 4 + Odd-Element Strengthening):**
Every negative cycle of `t_k` (`k ≥ 3`) with `a ≥ 1` odd steps and `b ≥ 2a` even steps visits an
even negative element `y` with `|y| < 2 * (k - 1) * k^2` and an odd negative element `z` with
`|z| < 2 * (k - 1) * k`. -/
theorem main_prop_sweep_bound {k x : ℤ} {L : ℕ}
    (hk : 3 ≤ k) (hx_neg : x < 0) (hcyc : IsCycle k x L)
    (ha : 1 ≤ oddCount k x L) (hb : 2 * oddCount k x L ≤ evenCount k x L) :
    (∃ n < L, Even (orbit k x n) ∧ orbit k x n < 0 ∧ |orbit k x n| < 2 * (k - 1) * k ^ 2) ∧
    (∃ z ∈ cycleSet k x L, Odd z ∧ z < 0 ∧ |z| < 2 * (k - 1) * k) :=
  ⟨prop_sweep_bound hk hx_neg hcyc ha hb, prop_sweep_bound_odd hk hx_neg hcyc ha hb⟩

/-- **Headline Theorem 5 (Exact Threshold & Universal Incompleteness):**
Matthews's completeness holds for `b ≥ 2a` negative cycles at every `k ∈ {3, 5, 7, 9, 11}`,
fails uniquely at `k = 13` (`-33`) and `k = 15` (`-43`), and fails for every odd `k ≥ 13`. -/
theorem main_threshold_and_incompleteness :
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
      ∃ x : ℤ, x < 0 ∧ IsPrimitiveCycle k x 15 ∧ ∀ n : ℕ, ¬ OnListedCycle k (orbit k x n)) :=
  ⟨small_moduli_threshold_classification.1,
   small_moduli_threshold_classification.2.1,
   small_moduli_threshold_classification.2.2,
   fun _ hk hk_odd => matthews_incomplete_all_odd_ge_13 hk hk_odd⟩

end Hajari15Cycles
