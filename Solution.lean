/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Rat.Floor
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Interval.Finset.Nat
public import Hajari15Cycles.PaperDraft2

import Mathlib.Tactic

/-!
# Palomar Solution: The 15-Step Loops of Hajari's Maps (116 Compared Theorems)

Zero-`sorry`, zero-`native_decide`, pure-kernel Lean 4.35 + Mathlib proofs of all 116
compared theorems in `Challenge.lean`, bridging `Hajari15CyclesChallenge` to the full
`Hajari15Cycles` library (`Defs`, `ListedCycles`, `CounterexampleK13`, `QuadraticFamily`,
`SweepBound`, `SmallModuliSweeps`, `Main`, and `PaperDraft2`).
-/

@[expose] public section

namespace Hajari15CyclesChallenge

open scoped BigOperators

/-! ### Core definitions -/

def hajariMap (k x : ℤ) : ℤ :=
  if x % 2 ≠ 0 then (k ^ 2 - 1) * x else Int.fdiv x k

def orbit (k x : ℤ) (n : ℕ) : ℤ :=
  (hajariMap k)^[n] x

def IsCycle (k x : ℤ) (L : ℕ) : Prop :=
  0 < L ∧ orbit k x L = x

def IsPrimitiveCycle (k x : ℤ) (L : ℕ) : Prop :=
  0 < L ∧ orbit k x L = x ∧ ∀ n, 0 < n → n < L → orbit k x n ≠ x

def cycleSet (k x : ℤ) (L : ℕ) : Set ℤ :=
  {y | ∃ n < L, orbit k x n = y}

abbrev Parity := Bool

def Parity.O : Parity := true

def Parity.E : Parity := false

def parityOf (x : ℤ) : Parity :=
  if x % 2 ≠ 0 then Parity.O else Parity.E

def parityWord (k x : ℤ) (L : ℕ) : List Parity :=
  (List.range L).map (fun n => parityOf (orbit k x n))

def word3 : List Parity :=
  [Parity.O, Parity.E, Parity.E]

def word15 : List Parity :=
  [Parity.O, Parity.E, Parity.O, Parity.E, Parity.O, Parity.E, Parity.O, Parity.E,
   Parity.O, Parity.E, Parity.E, Parity.E, Parity.E, Parity.E, Parity.E]

def oddCount (k x : ℤ) (L : ℕ) : ℕ :=
  ((Finset.range L).filter (fun n => orbit k x n % 2 ≠ 0)).card

def evenCount (k x : ℤ) (L : ℕ) : ℕ :=
  ((Finset.range L).filter (fun n => orbit k x n % 2 = 0)).card

def matthewsStart (k i s : ℤ) : ℤ :=
  -(k * i + 2 * s)

def IsMatthewsParam (k i s : ℤ) : Prop :=
  Odd i ∧ 1 ≤ i ∧ i ≤ k - 2 ∧ 0 ≤ s ∧ 2 * s ≤ k - 1

def OnListedCycle (k x : ℤ) : Prop :=
  ∃ i s, IsMatthewsParam k i s ∧ x ∈ cycleSet k (matthewsStart k i s) 3

def IsListedOdd (k x : ℤ) : Prop :=
  ∃ i s, IsMatthewsParam k i s ∧ x = matthewsStart k i s

def matthewsParams (k : ℤ) : Finset (ℤ × ℤ) :=
  let m := ((k - 1) / 2).toNat
  ((Finset.range m).image (fun a : ℕ => (2 * (a : ℤ) + 1))) ×ˢ
    ((Finset.range (m + 1)).image (fun b : ℕ => (b : ℤ)))

def k13OrbitTable (n : Fin 16) : ℤ :=
  match n.1 with
  | 0  => -33
  | 1  => -5544
  | 2  => -427
  | 3  => -71736
  | 4  => -5519
  | 5  => -927192
  | 6  => -71323
  | 7  => -11982264
  | 8  => -921713
  | 9  => -154847784
  | 10 => -11911368
  | 11 => -916260
  | 12 => -70482
  | 13 => -5422
  | 14 => -418
  | 15 => -33
  | _  => 0

def k15OrbitTable (n : Fin 16) : ℤ :=
  match n.1 with
  | 0  => -43
  | 1  => -9632
  | 2  => -643
  | 3  => -144032
  | 4  => -9603
  | 5  => -2151072
  | 6  => -143405
  | 7  => -32122720
  | 8  => -2141515
  | 9  => -479699360
  | 10 => -31979958
  | 11 => -2131998
  | 12 => -142134
  | 13 => -9476
  | 14 => -632
  | 15 => -43
  | _  => 0

def IsFamilyParam (k j c : ℤ) : Prop :=
  Odd k ∧ Odd j ∧ 3 ≤ j ∧ Even c ∧ 2 ≤ c ∧ max (5 * j) (5 * c + 3) ≤ k ∧ k ≤ 9 * j - 4

def familyStart (k j c : ℤ) : ℤ :=
  -(j * k - c)

def AllTenCarries (k j c : ℤ) : Prop :=
  (-k ≤ -c ∧ -c < 0) ∧
  (-k ≤ 1 - j ∧ 1 - j < 0) ∧
  (0 ≤ c + 1 ∧ c + 1 < k) ∧
  (0 ≤ 2 * j - 1 ∧ 2 * j - 1 < k) ∧
  (-k ≤ -2 * c - 1 ∧ -2 * c - 1 < 0) ∧
  (0 ≤ 5 * j - 3 ∧ 5 * j - 3 < k) ∧
  (0 ≤ 5 * c + 2 ∧ 5 * c + 2 < k) ∧
  (-2 * k ≤ 3 - 9 * j ∧ 3 - 9 * j < -k) ∧
  (-k ≤ -4 * c - 3 ∧ -4 * c - 3 < 0) ∧
  (0 ≤ 5 * j - 2 ∧ 5 * j - 2 < k)

def AllTenCarryValues (k j c : ℤ) : Prop :=
  Int.fdiv (-c) k = -1 ∧
  Int.fdiv (1 - j) k = -1 ∧
  Int.fdiv (c + 1) k = 0 ∧
  Int.fdiv (2 * j - 1) k = 0 ∧
  Int.fdiv (-2 * c - 1) k = -1 ∧
  Int.fdiv (5 * j - 3) k = 0 ∧
  Int.fdiv (5 * c + 2) k = 0 ∧
  Int.fdiv (3 - 9 * j) k = -2 ∧
  Int.fdiv (-4 * c - 3) k = -1 ∧
  Int.fdiv (5 * j - 2) k = 0

def famPoly (k j c : ℤ) (n : Fin 16) : ℤ :=
  match n.1 with
  | 0  => -j * k + c
  | 1  => -j * k ^ 3 + c * k ^ 2 + j * k - c
  | 2  => -j * k ^ 2 + c * k + (j - 1)
  | 3  => -j * k ^ 4 + c * k ^ 3 + (2 * j - 1) * k ^ 2 - c * k + (1 - j)
  | 4  => -j * k ^ 3 + c * k ^ 2 + (2 * j - 1) * k + (-c - 1)
  | 5  => -j * k ^ 5 + c * k ^ 4 + (3 * j - 1) * k ^ 3 + (-2 * c - 1) * k ^ 2 +
          (1 - 2 * j) * k + (c + 1)
  | 6  => -j * k ^ 4 + c * k ^ 3 + (3 * j - 1) * k ^ 2 + (-2 * c - 1) * k + (1 - 2 * j)
  | 7  => -j * k ^ 6 + c * k ^ 5 + (4 * j - 1) * k ^ 4 + (-3 * c - 1) * k ^ 3 +
          (2 - 5 * j) * k ^ 2 + (2 * c + 1) * k + (2 * j - 1)
  | 8  => -j * k ^ 5 + c * k ^ 4 + (4 * j - 1) * k ^ 3 + (-3 * c - 1) * k ^ 2 +
          (2 - 5 * j) * k + (2 * c + 1)
  | 9  => -j * k ^ 7 + c * k ^ 6 + (5 * j - 1) * k ^ 5 + (-4 * c - 1) * k ^ 4 +
          (3 - 9 * j) * k ^ 3 + (5 * c + 2) * k ^ 2 + (5 * j - 2) * k + (-2 * c - 1)
  | 10 => -j * k ^ 6 + c * k ^ 5 + (5 * j - 1) * k ^ 4 + (-4 * c - 1) * k ^ 3 +
          (3 - 9 * j) * k ^ 2 + (5 * c + 2) * k + (5 * j - 3)
  | 11 => -j * k ^ 5 + c * k ^ 4 + (5 * j - 1) * k ^ 3 + (-4 * c - 1) * k ^ 2 +
          (3 - 9 * j) * k + (5 * c + 2)
  | 12 => -j * k ^ 4 + c * k ^ 3 + (5 * j - 1) * k ^ 2 + (-4 * c - 1) * k + (3 - 9 * j)
  | 13 => -j * k ^ 3 + c * k ^ 2 + (5 * j - 1) * k + (-4 * c - 3)
  | 14 => -j * k ^ 2 + c * k + (5 * j - 2)
  | 15 => -j * k + c
  | _  => 0

def familyJCount (k : ℤ) : ℤ :=
  (k - 5) / 10 - (k + 12) / 18 + 1

def familyCCount (k : ℤ) : ℤ :=
  (k - 3) / 10

def familyCountFormula (k : ℤ) : ℤ :=
  familyJCount k * familyCCount k

def familyPairs (k : ℤ) : Finset (ℤ × ℤ) :=
  let mLo := ((k + 12) / 18).toNat
  let mHi := ((k - 5) / 10).toNat
  let uHi := ((k - 3) / 10).toNat
  ((Finset.Icc mLo mHi).image (fun m : ℕ => (2 * (m : ℤ) + 1))) ×ˢ
    ((Finset.Icc 1 uHi).image (fun u : ℕ => (2 * (u : ℤ))))

/-! ### Open questions (Conjecture 6, stated faithfully without proof) -/

def ConjectureLengthDiv3 : Prop :=
  ∀ k x : ℤ, Odd k → 3 ≤ k → x ≠ 0 → ∀ L : ℕ, IsPrimitiveCycle k x L →
    evenCount k x L = 2 * oddCount k x L

def ConjectureGrowthUpper : Prop :=
  ∃ C : ℕ, ∀ k : ℤ, Odd k → 3 ≤ k →
    ∃ S : Finset ℤ, (S.card : ℤ) ≤ (C : ℤ) * k ^ 2 ∧
      ∀ x : ℤ, ∀ L : ℕ, x < 0 → IsPrimitiveCycle k x L → ¬ OnListedCycle k x →
        ∃ y ∈ S, y ∈ cycleSet k x L

def ConjectureMatthewsSmallK : Prop :=
  ∀ k : ℤ, k ∈ ({3, 5, 7, 9, 11} : Finset ℤ) →
    ∀ x : ℤ, ∀ L : ℕ, x < 0 → IsPrimitiveCycle k x L → OnListedCycle k x

def HajariPositiveConjecture : Prop :=
  ∀ k x : ℤ, Odd k → 3 ≤ k → 0 < x → ∃ n : ℕ, orbit k x n = 0


/-! ### Private bridge lemmas to `Hajari15Cycles` -/

private def ofLibParity : Hajari15Cycles.Parity → Parity
  | .O => Parity.O
  | .E => Parity.E

private lemma parityOf_eq (x : ℤ) :
    parityOf x = ofLibParity (Hajari15Cycles.parityOf x) := by
  unfold parityOf Hajari15Cycles.parityOf
  split_ifs <;> rfl

private lemma parityWord_eq (k x : ℤ) (L : ℕ) :
    parityWord k x L = (Hajari15Cycles.parityWord k x L).map ofLibParity := by
  unfold parityWord Hajari15Cycles.parityWord
  rw [List.map_map]
  refine List.map_congr_left fun n _ => ?_
  exact parityOf_eq (orbit k x n)

private lemma word3_eq : word3 = Hajari15Cycles.word3.map ofLibParity := rfl

private lemma word15_eq : word15 = Hajari15Cycles.word15.map ofLibParity := rfl

private lemma parityWord_eq_word3_iff (k x : ℤ) (L : ℕ) :
    parityWord k x L = word3 ↔ Hajari15Cycles.parityWord k x L = Hajari15Cycles.word3 := by
  rw [parityWord_eq, word3_eq]
  constructor
  · intro h
    refine List.map_injective_iff.mpr ?_ h
    intro a b hab
    cases a <;> cases b <;> first | rfl | cases hab
  · intro h
    rw [h]

private lemma parityWord_eq_word15_iff (k x : ℤ) (L : ℕ) :
    parityWord k x L = word15 ↔ Hajari15Cycles.parityWord k x L = Hajari15Cycles.word15 := by
  rw [parityWord_eq, word15_eq]
  constructor
  · intro h
    refine List.map_injective_iff.mpr ?_ h
    intro a b hab
    cases a <;> cases b <;> first | rfl | cases hab
  · intro h
    rw [h]

private lemma k13OrbitTable_eq (n : Fin 16) :
    k13OrbitTable n = Hajari15Cycles.k13OrbitTable n := by
  fin_cases n <;> rfl

private lemma k15OrbitTable_eq (n : Fin 16) :
    k15OrbitTable n = Hajari15Cycles.k15OrbitTable n := by
  fin_cases n <;> rfl

private lemma famPoly_eq (k j c : ℤ) (n : Fin 16) :
    famPoly k j c n = Hajari15Cycles.famPoly k j c n := by
  fin_cases n <;> rfl

private lemma hajariMap_eq : hajariMap = Hajari15Cycles.hajariMap := rfl
private lemma orbit_eq : orbit = Hajari15Cycles.orbit := rfl
private lemma isCycle_eq : IsCycle = Hajari15Cycles.IsCycle := rfl
private lemma isPrimitiveCycle_eq : IsPrimitiveCycle = Hajari15Cycles.IsPrimitiveCycle := rfl
private lemma cycleSet_eq : cycleSet = Hajari15Cycles.cycleSet := rfl
private lemma oddCount_eq : oddCount = Hajari15Cycles.oddCount := rfl
private lemma evenCount_eq : evenCount = Hajari15Cycles.evenCount := rfl
private lemma matthewsStart_eq : matthewsStart = Hajari15Cycles.matthewsStart := rfl
private lemma isMatthewsParam_eq : IsMatthewsParam = Hajari15Cycles.IsMatthewsParam := rfl
private lemma onListedCycle_eq : OnListedCycle = Hajari15Cycles.OnListedCycle := rfl
private lemma isListedOdd_eq : IsListedOdd = Hajari15Cycles.IsListedOdd := rfl
private lemma matthewsParams_eq : matthewsParams = Hajari15Cycles.matthewsParams := rfl
private lemma isFamilyParam_eq : IsFamilyParam = Hajari15Cycles.IsFamilyParam := rfl
private lemma familyStart_eq : familyStart = Hajari15Cycles.familyStart := rfl
private lemma allTenCarries_eq : AllTenCarries = Hajari15Cycles.AllTenCarries := rfl
private lemma allTenCarryValues_eq : AllTenCarryValues = Hajari15Cycles.AllTenCarryValues := rfl
private lemma familyJCount_eq : familyJCount = Hajari15Cycles.familyJCount := rfl
private lemma familyCCount_eq : familyCCount = Hajari15Cycles.familyCCount := rfl
private lemma familyCountFormula_eq : familyCountFormula = Hajari15Cycles.familyCountFormula := rfl
private lemma familyPairs_eq : familyPairs = Hajari15Cycles.familyPairs := rfl

/-! ### Core map, floor-division fidelity, orbits, cycles, and parity lemmas -/

theorem fdiv_eq_ediv_of_pos {x k : ℤ} (hk : 0 < k) :
    Int.fdiv x k = x / k :=
  Hajari15Cycles.fdiv_eq_ediv_of_pos hk

theorem fdiv_eq_iff_of_pos {x k q : ℤ} (hk : 0 < k) :
    Int.fdiv x k = q ↔ 0 ≤ x - k * q ∧ x - k * q < k :=
  Hajari15Cycles.fdiv_eq_iff_of_pos hk

theorem fdiv_eq_floor_rat {x k : ℤ} (hk : 0 < k) :
    Int.fdiv x k = ⌊(x : ℚ) / (k : ℚ)⌋ :=
  Hajari15Cycles.fdiv_eq_floor_rat hk

theorem fdiv_linear_add_eq_iff {k Q R m : ℤ} (hk : 0 < k) :
    Int.fdiv (Q * k + R) k = Q + m ↔ m * k ≤ R ∧ R < (m + 1) * k :=
  Hajari15Cycles.fdiv_linear_add_eq_iff hk

theorem fdiv_sanity_neg_5544_13 : Int.fdiv (-5544) 13 = -427 :=
  Hajari15Cycles.fdiv_sanity_neg_5544_13

theorem fdiv_sanity_neg_418_13 : Int.fdiv (-418) 13 = -33 :=
  Hajari15Cycles.fdiv_sanity_neg_418_13

theorem fdiv_sanity_neg_7_2 : Int.fdiv (-7) 2 = -4 :=
  Hajari15Cycles.fdiv_sanity_neg_7_2

theorem fdiv_sanity_pos_7_2 : Int.fdiv 7 2 = 3 :=
  Hajari15Cycles.fdiv_sanity_pos_7_2

theorem mod_two_ne_zero_iff_odd (x : ℤ) : x % 2 ≠ 0 ↔ Odd x :=
  Hajari15Cycles.mod_two_ne_zero_iff_odd x

theorem mod_two_eq_zero_iff_even (x : ℤ) : x % 2 = 0 ↔ Even x :=
  Hajari15Cycles.mod_two_eq_zero_iff_even x

theorem hajariMap_of_odd {k x : ℤ} (hx : Odd x) :
    hajariMap k x = (k ^ 2 - 1) * x :=
  Hajari15Cycles.hajariMap_of_odd hx

theorem hajariMap_of_even {k x : ℤ} (hx : Even x) :
    hajariMap k x = Int.fdiv x k :=
  Hajari15Cycles.hajariMap_of_even hx

theorem hajariMap_of_even_eq_ediv {k x : ℤ} (hk : 0 < k) (hx : Even x) :
    hajariMap k x = x / k :=
  Hajari15Cycles.hajariMap_of_even_eq_ediv hk hx

theorem hajariMap_of_even_eq {k x q : ℤ} (hk : 0 < k) (hx : Even x)
    (hlo : 0 ≤ x - k * q) (hhi : x - k * q < k) :
    hajariMap k x = q :=
  Hajari15Cycles.hajariMap_of_even_eq hk hx hlo hhi

theorem hajariMap_zero (k : ℤ) : hajariMap k 0 = 0 :=
  Hajari15Cycles.hajariMap_zero k

theorem fdiv_neg_of_neg {k x : ℤ} (hk : 0 < k) (hx : x < 0) :
    Int.fdiv x k < 0 :=
  Hajari15Cycles.fdiv_neg_of_neg hk hx

theorem hajariMap_neg_of_neg {k x : ℤ} (hk : 3 ≤ k) (hx : x < 0) :
    hajariMap k x < 0 :=
  Hajari15Cycles.hajariMap_neg_of_neg hk hx

theorem fdiv_strict_descent {k y : ℤ} (hk : 3 ≤ k) (hy : y ≤ -2) :
    y < Int.fdiv y k ∧ Int.fdiv y k < 0 :=
  Hajari15Cycles.fdiv_strict_descent hk hy

theorem hajariMap_even_strict_descent {k y : ℤ} (hk : 3 ≤ k) (hy_even : Even y) (hy_neg : y < 0) :
    y < hajariMap k y ∧ hajariMap k y < 0 :=
  Hajari15Cycles.hajariMap_even_strict_descent hk hy_even hy_neg

theorem hajariMap_even_abs_lt {k y : ℤ} (hk : 3 ≤ k) (hy_even : Even y) (hy_neg : y < 0) :
    |hajariMap k y| < |y| :=
  Hajari15Cycles.hajariMap_even_abs_lt hk hy_even hy_neg

theorem hajariMap_odd_climb {k x : ℤ} (hk : 3 ≤ k) (hk_odd : Odd k)
    (hx_odd : Odd x) (hx_neg : x < 0) :
    hajariMap k x < x ∧ Even (hajariMap k x) ∧ hajariMap k (hajariMap k x) < x :=
  Hajari15Cycles.hajariMap_odd_climb hk hk_odd hx_odd hx_neg

theorem orbit_succ (k x : ℤ) (n : ℕ) :
    orbit k x (n + 1) = hajariMap k (orbit k x n) :=
  Hajari15Cycles.orbit_succ k x n

theorem orbit_add (k x : ℤ) (m n : ℕ) :
    orbit k x (m + n) = orbit k (orbit k x m) n :=
  Hajari15Cycles.orbit_add k x m n

theorem orbit_neg_of_neg {k x : ℤ} (hk : 3 ≤ k) (hx : x < 0) (n : ℕ) :
    orbit k x n < 0 :=
  Hajari15Cycles.orbit_neg_of_neg hk hx n

theorem mem_cycleSet_self {k x : ℤ} {L : ℕ} (hL : 0 < L) :
    x ∈ cycleSet k x L :=
  Hajari15Cycles.mem_cycleSet_self hL

theorem orbit_mod_eq {k x : ℤ} {L : ℕ} (hc : IsCycle k x L) (n : ℕ) :
    orbit k x n = orbit k x (n % L) :=
  Hajari15Cycles.orbit_mod_eq hc n

theorem orbit_mem_cycleSet {k x : ℤ} {L : ℕ} (hc : IsCycle k x L) (n : ℕ) :
    orbit k x n ∈ cycleSet k x L :=
  Hajari15Cycles.orbit_mem_cycleSet hc n

theorem isPrimitiveCycle_iff_pairwise_distinct {k x : ℤ} {L : ℕ} :
    IsPrimitiveCycle k x L ↔
      0 < L ∧ orbit k x L = x ∧
        ∀ i j, i < L → j < L → orbit k x i = orbit k x j → i = j :=
  Hajari15Cycles.isPrimitiveCycle_iff_pairwise_distinct

theorem primitive_period_dvd {k x : ℤ} {d L : ℕ}
    (hprim : IsPrimitiveCycle k x d) (hret : orbit k x L = x) :
    d ∣ L :=
  Hajari15Cycles.primitive_period_dvd hprim hret

theorem isPrimitiveCycle_of_mem_cycleSet {k x y : ℤ} {L : ℕ}
    (hprim : IsPrimitiveCycle k x L) (hy : y ∈ cycleSet k x L) :
    IsPrimitiveCycle k y L ∧ cycleSet k y L = cycleSet k x L :=
  Hajari15Cycles.isPrimitiveCycle_of_mem_cycleSet hprim hy

theorem primitive_cycles_eq_of_mem {k x₁ x₂ z : ℤ} {L₁ L₂ : ℕ}
    (h₁ : IsPrimitiveCycle k x₁ L₁) (h₂ : IsPrimitiveCycle k x₂ L₂)
    (hz₁ : z ∈ cycleSet k x₁ L₁) (hz₂ : z ∈ cycleSet k x₂ L₂) :
    L₁ = L₂ ∧ cycleSet k x₁ L₁ = cycleSet k x₂ L₂ :=
  Hajari15Cycles.primitive_cycles_eq_of_mem h₁ h₂ hz₁ hz₂

theorem disjoint_cycleSet_of_period_ne {k x₁ x₂ : ℤ} {L₁ L₂ : ℕ}
    (h₁ : IsPrimitiveCycle k x₁ L₁) (h₂ : IsPrimitiveCycle k x₂ L₂)
    (hne : L₁ ≠ L₂) :
    Disjoint (cycleSet k x₁ L₁) (cycleSet k x₂ L₂) :=
  Hajari15Cycles.disjoint_cycleSet_of_period_ne h₁ h₂ hne

theorem disjoint_cycleSet_of_unique_min_abs {k x₁ x₂ : ℤ} {L₁ L₂ : ℕ}
    (h₁ : IsPrimitiveCycle k x₁ L₁) (h₂ : IsPrimitiveCycle k x₂ L₂)
    (hmin₁ : ∀ n, 0 < n → n < L₁ → |x₁| < |orbit k x₁ n|)
    (hmin₂ : ∀ n, 0 < n → n < L₂ → |x₂| < |orbit k x₂ n|)
    (hne : x₁ ≠ x₂) :
    Disjoint (cycleSet k x₁ L₁) (cycleSet k x₂ L₂) :=
  Hajari15Cycles.disjoint_cycleSet_of_unique_min_abs h₁ h₂ hmin₁ hmin₂ hne

theorem parityOf_of_odd {x : ℤ} (hx : Odd x) : parityOf x = Parity.O :=
  by
  rw [parityOf_eq, Hajari15Cycles.parityOf_of_odd hx]; rfl

theorem parityOf_of_even {x : ℤ} (hx : Even x) : parityOf x = Parity.E :=
  by
  rw [parityOf_eq, Hajari15Cycles.parityOf_of_even hx]; rfl

theorem isPrimitiveCycle_15_of_parities {k x : ℤ}
    (hret : orbit k x 15 = x)
    (h0 : Odd (orbit k x 0))
    (h1 : Even (orbit k x 1))
    (h9 : Even (orbit k x 9))
    (h10 : Even (orbit k x 10)) :
    IsPrimitiveCycle k x 15 :=
  Hajari15Cycles.isPrimitiveCycle_15_of_parities hret h0 h1 h9 h10

theorem oddCount_add_evenCount (k x : ℤ) (L : ℕ) :
    oddCount k x L + evenCount k x L = L :=
  Hajari15Cycles.oddCount_add_evenCount k x L

/-! ### Matthews's listed 3-cycles, disjointness, count (k^2 - 1)/4, and k = 3 baseline -/

theorem matthewsStart_neg {k i s : ℤ} (hk : 3 ≤ k) (hp : IsMatthewsParam k i s) :
    matthewsStart k i s < 0 :=
  Hajari15Cycles.matthewsStart_neg hk hp

theorem matthewsStart_odd {k i s : ℤ} (hk_odd : Odd k) (hp : IsMatthewsParam k i s) :
    Odd (matthewsStart k i s) :=
  Hajari15Cycles.matthewsStart_odd hk_odd hp

theorem matthews_step1 {k i s : ℤ} (hk_odd : Odd k) (hp : IsMatthewsParam k i s) :
    hajariMap k (matthewsStart k i s) = -(k * i + 2 * s) * (k ^ 2 - 1) :=
  Hajari15Cycles.matthews_step1 hk_odd hp

theorem matthews_step1_even {k i s : ℤ} (hk_odd : Odd k) :
    Even (-(k * i + 2 * s) * (k ^ 2 - 1)) :=
  Hajari15Cycles.matthews_step1_even hk_odd

theorem matthews_step2 {k i s : ℤ} (hk : 3 ≤ k) (hk_odd : Odd k) (hp : IsMatthewsParam k i s) :
    hajariMap k (-(k * i + 2 * s) * (k ^ 2 - 1)) = -k ^ 2 * i - 2 * s * k + i :=
  Hajari15Cycles.matthews_step2 hk hk_odd hp

theorem matthews_step2_even {k i s : ℤ} (hk_odd : Odd k) :
    Even (-k ^ 2 * i - 2 * s * k + i) :=
  Hajari15Cycles.matthews_step2_even hk_odd

theorem matthews_step3 {k i s : ℤ} (hk : 3 ≤ k) (hk_odd : Odd k) (hp : IsMatthewsParam k i s) :
    hajariMap k (-k ^ 2 * i - 2 * s * k + i) = matthewsStart k i s :=
  Hajari15Cycles.matthews_step3 hk hk_odd hp

theorem matthews_isPrimitiveCycle {k i s : ℤ} (hk : 3 ≤ k) (hk_odd : Odd k)
    (hp : IsMatthewsParam k i s) :
    IsPrimitiveCycle k (matthewsStart k i s) 3 ∧
      parityWord k (matthewsStart k i s) 3 = word3 :=
  by
  simpa only [parityWord_eq_word3_iff, parityWord_eq_word15_iff, k13OrbitTable_eq, k15OrbitTable_eq, famPoly_eq, hajariMap_eq, orbit_eq, isCycle_eq, isPrimitiveCycle_eq, cycleSet_eq, oddCount_eq, evenCount_eq, matthewsStart_eq, isMatthewsParam_eq, onListedCycle_eq, isListedOdd_eq, matthewsParams_eq, isFamilyParam_eq, familyStart_eq, allTenCarries_eq, allTenCarryValues_eq, familyJCount_eq, familyCCount_eq, familyCountFormula_eq, familyPairs_eq] using Hajari15Cycles.matthews_isPrimitiveCycle hk hk_odd hp

theorem matthews_unique_odd_mem {k i s x : ℤ} (hk : 3 ≤ k) (hk_odd : Odd k)
    (hp : IsMatthewsParam k i s)
    (hx_mem : x ∈ cycleSet k (matthewsStart k i s) 3) (hx_odd : Odd x) :
    x = matthewsStart k i s :=
  Hajari15Cycles.matthews_unique_odd_mem hk hk_odd hp hx_mem hx_odd

theorem matthewsStart_injective {k i₁ s₁ i₂ s₂ : ℤ} (hk : 3 ≤ k)
    (hp₁ : IsMatthewsParam k i₁ s₁) (hp₂ : IsMatthewsParam k i₂ s₂)
    (heq : matthewsStart k i₁ s₁ = matthewsStart k i₂ s₂) :
    i₁ = i₂ ∧ s₁ = s₂ :=
  Hajari15Cycles.matthewsStart_injective hk hp₁ hp₂ heq

theorem matthews_pairwise_disjoint {k i₁ s₁ i₂ s₂ : ℤ} (hk : 3 ≤ k) (hk_odd : Odd k)
    (hp₁ : IsMatthewsParam k i₁ s₁) (hp₂ : IsMatthewsParam k i₂ s₂)
    (hne : (i₁, s₁) ≠ (i₂, s₂)) :
    Disjoint (cycleSet k (matthewsStart k i₁ s₁) 3) (cycleSet k (matthewsStart k i₂ s₂) 3) :=
  Hajari15Cycles.matthews_pairwise_disjoint hk hk_odd hp₁ hp₂ hne

theorem onListedCycle_iff_isListedOdd {k x : ℤ} (hk : 3 ≤ k) (hk_odd : Odd k) (hx : Odd x) :
    OnListedCycle k x ↔ IsListedOdd k x :=
  Hajari15Cycles.onListedCycle_iff_isListedOdd hk hk_odd hx

theorem not_onListedCycle_of_primitive_ne_three {k x : ℤ} {L : ℕ}
    (hk : 3 ≤ k) (hk_odd : Odd k) (hprim : IsPrimitiveCycle k x L) (hL : L ≠ 3) :
    ¬ OnListedCycle k x :=
  Hajari15Cycles.not_onListedCycle_of_primitive_ne_three hk hk_odd hprim hL

theorem isListedOdd_neg_iff_ediv {k m : ℤ} (hk : 3 ≤ k) :
    IsListedOdd k (-m) ↔
      Odd (m / k) ∧ 1 ≤ m / k ∧ m / k ≤ k - 2 ∧ Even (m % k) :=
  Hajari15Cycles.isListedOdd_neg_iff_ediv hk

theorem onListedCycle_neg_iff_euclidean {k m : ℤ} (hk : 3 ≤ k) (hk_odd : Odd k)
    (hm_odd : Odd m) :
    OnListedCycle k (-m) ↔
      ∃ i r, m = k * i + r ∧ 0 ≤ r ∧ r ≤ k - 1 ∧ Odd i ∧ 1 ≤ i ∧ i ≤ k - 2 ∧ Even r :=
  Hajari15Cycles.onListedCycle_neg_iff_euclidean hk hk_odd hm_odd

theorem mem_matthewsParams_iff {k i s : ℤ} (hk : 3 ≤ k) (hk_odd : Odd k) :
    (i, s) ∈ matthewsParams k ↔ IsMatthewsParam k i s :=
  Hajari15Cycles.mem_matthewsParams_iff hk hk_odd

theorem card_matthewsParams {k : ℤ} (hk : 3 ≤ k) (hk_odd : Odd k) :
    ((matthewsParams k).card : ℤ) = (k ^ 2 - 1) / 4 ∧
      4 * ((matthewsParams k).card : ℤ) = k ^ 2 - 1 :=
  Hajari15Cycles.card_matthewsParams hk hk_odd

theorem k3_pos_orbit_7 :
    orbit 3 7 0 = 7 ∧ orbit 3 7 1 = 56 ∧ orbit 3 7 2 = 18 ∧
    orbit 3 7 3 = 6 ∧ orbit 3 7 4 = 2 ∧ orbit 3 7 5 = 0 ∧ orbit 3 7 6 = 0 :=
  Hajari15Cycles.k3_pos_orbit_7

theorem k3_listed_neg3 :
    orbit 3 (-3) 0 = -3 ∧ orbit 3 (-3) 1 = -24 ∧ orbit 3 (-3) 2 = -8 ∧ orbit 3 (-3) 3 = -3 ∧
    IsPrimitiveCycle 3 (-3) 3 :=
  by
  simpa only [parityWord_eq_word3_iff, parityWord_eq_word15_iff, k13OrbitTable_eq, k15OrbitTable_eq, famPoly_eq, hajariMap_eq, orbit_eq, isCycle_eq, isPrimitiveCycle_eq, cycleSet_eq, oddCount_eq, evenCount_eq, matthewsStart_eq, isMatthewsParam_eq, onListedCycle_eq, isListedOdd_eq, matthewsParams_eq, isFamilyParam_eq, familyStart_eq, allTenCarries_eq, allTenCarryValues_eq, familyJCount_eq, familyCCount_eq, familyCountFormula_eq, familyPairs_eq] using Hajari15Cycles.k3_listed_neg3

theorem k3_listed_neg5 :
    orbit 3 (-5) 0 = -5 ∧ orbit 3 (-5) 1 = -40 ∧ orbit 3 (-5) 2 = -14 ∧ orbit 3 (-5) 3 = -5 ∧
    IsPrimitiveCycle 3 (-5) 3 :=
  by
  simpa only [parityWord_eq_word3_iff, parityWord_eq_word15_iff, k13OrbitTable_eq, k15OrbitTable_eq, famPoly_eq, hajariMap_eq, orbit_eq, isCycle_eq, isPrimitiveCycle_eq, cycleSet_eq, oddCount_eq, evenCount_eq, matthewsStart_eq, isMatthewsParam_eq, onListedCycle_eq, isListedOdd_eq, matthewsParams_eq, isFamilyParam_eq, familyStart_eq, allTenCarries_eq, allTenCarryValues_eq, familyJCount_eq, familyCCount_eq, familyCountFormula_eq, familyPairs_eq] using Hajari15Cycles.k3_listed_neg5

theorem listed_counts_selected :
    (matthewsParams 3).card = 2 ∧
    (matthewsParams 13).card = 42 ∧
    (matthewsParams 15).card = 56 ∧
    (matthewsParams 101).card = 2550 :=
  Hajari15Cycles.listed_counts_selected

/-! ### Explicit 15-cycle counterexample at k = 13 (-33) and smallest family witness at k = 15 (-43) -/

theorem k13_orbit_table (n : Fin 16) :
    orbit 13 (-33) n.1 = k13OrbitTable n :=
  by
  rw [k13OrbitTable_eq]; exact Hajari15Cycles.k13_orbit_table n

theorem k13_division_remainders :
    [1, 3, 5, 7, 9, 10, 11, 12, 13, 14].map
      (fun n => orbit 13 (-33) n - 13 * orbit 13 (-33) (n + 1)) =
    [7, 11, 7, 5, 0, 12, 6, 4, 12, 11] :=
  Hajari15Cycles.k13_division_remainders

theorem k13_parityWord :
    parityWord 13 (-33) 15 = word15 ∧
    oddCount 13 (-33) 15 = 5 ∧
    evenCount 13 (-33) 15 = 10 :=
  by
  rw [parityWord_eq_word15_iff]; exact Hajari15Cycles.k13_parityWord

theorem k13_isPrimitiveCycle : IsPrimitiveCycle 13 (-33) 15 :=
  Hajari15Cycles.k13_isPrimitiveCycle

theorem k13_peak :
    orbit 13 (-33) 9 = -154847784 ∧
    ∀ n < 15, |orbit 13 (-33) n| ≤ 154847784 :=
  Hajari15Cycles.k13_peak

theorem k13_unique_min_abs :
    ∀ n, 0 < n → n < 15 → |(-33 : ℤ)| < |orbit 13 (-33) n| :=
  Hajari15Cycles.k13_unique_min_abs

theorem k13_not_listed :
    ¬ OnListedCycle 13 (-33) ∧
    (∀ n : ℕ, ¬ OnListedCycle 13 (orbit 13 (-33) n)) :=
  Hajari15Cycles.k13_not_listed

theorem k13_refutes_matthews :
    ∃ x : ℤ, x < 0 ∧ IsPrimitiveCycle 13 x 15 ∧ ∀ n : ℕ, ¬ OnListedCycle 13 (orbit 13 x n) :=
  Hajari15Cycles.k13_refutes_matthews

theorem k13_listed_neg25 :
    orbit 13 (-25) 0 = -25 ∧ orbit 13 (-25) 1 = -4200 ∧
    orbit 13 (-25) 2 = -324 ∧ orbit 13 (-25) 3 = -25 ∧
    OnListedCycle 13 (-25) :=
  Hajari15Cycles.k13_listed_neg25

theorem k15_orbit_table (n : Fin 16) :
    orbit 15 (-43) n.1 = k15OrbitTable n :=
  by
  rw [k15OrbitTable_eq]; exact Hajari15Cycles.k15_orbit_table n

theorem k15_division_remainders :
    [1, 3, 5, 7, 9, 10, 11, 12, 13, 14].map
      (fun n => orbit 15 (-43) n - 15 * orbit 15 (-43) (n + 1)) =
    [13, 13, 3, 5, 10, 12, 12, 6, 4, 13] :=
  Hajari15Cycles.k15_division_remainders

theorem k15_smallest_family_witness :
    IsPrimitiveCycle 15 (-43) 15 ∧
    parityWord 15 (-43) 15 = word15 ∧
    orbit 15 (-43) 9 = -479699360 ∧
    (∀ n < 15, |orbit 15 (-43) n| ≤ 479699360) ∧
    (∀ n, 0 < n → n < 15 → |(-43 : ℤ)| < |orbit 15 (-43) n|) ∧
    (∀ n : ℕ, ¬ OnListedCycle 15 (orbit 15 (-43) n)) :=
  by
  simpa only [parityWord_eq_word3_iff, parityWord_eq_word15_iff, k13OrbitTable_eq, k15OrbitTable_eq, famPoly_eq, hajariMap_eq, orbit_eq, isCycle_eq, isPrimitiveCycle_eq, cycleSet_eq, oddCount_eq, evenCount_eq, matthewsStart_eq, isMatthewsParam_eq, onListedCycle_eq, isListedOdd_eq, matthewsParams_eq, isFamilyParam_eq, familyStart_eq, allTenCarries_eq, allTenCarryValues_eq, familyJCount_eq, familyCCount_eq, familyCountFormula_eq, familyPairs_eq] using Hajari15Cycles.k15_smallest_family_witness

/-! ### Two-parameter quadratic family, 10 carries, primitivity, unique least magnitude, exact count F(k), and linear error -/

theorem allTenCarryValues_iff_allTenCarries {k j c : ℤ} (hk : 0 < k) :
    AllTenCarryValues k j c ↔ AllTenCarries k j c :=
  Hajari15Cycles.allTenCarryValues_iff_allTenCarries hk

theorem allTenCarries_iff_familyParam {k j c : ℤ}
    (hk_odd : Odd k) (hk1 : 1 ≤ k) (hj_odd : Odd j) (hc_even : Even c) :
    AllTenCarries k j c ↔
      3 ≤ j ∧ 2 ≤ c ∧ max (5 * j) (5 * c + 3) ≤ k ∧ k ≤ 9 * j - 4 :=
  Hajari15Cycles.allTenCarries_iff_familyParam hk_odd hk1 hj_odd hc_even

theorem allTenCarryValues_iff_isFamilyParam {k j c : ℤ}
    (hk_odd : Odd k) (hk1 : 1 ≤ k) (hj_odd : Odd j) (hc_even : Even c) :
    AllTenCarryValues k j c ↔ IsFamilyParam k j c :=
  Hajari15Cycles.allTenCarryValues_iff_isFamilyParam hk_odd hk1 hj_odd hc_even

theorem isFamilyParam_k_ge_15 {k j c : ℤ} (hp : IsFamilyParam k j c) : 15 ≤ k :=
  Hajari15Cycles.isFamilyParam_k_ge_15 hp

theorem famPoly_zero (k j c : ℤ) : famPoly k j c (0 : Fin 16) = familyStart k j c :=
  by simp only [famPoly_eq, familyStart_eq]; exact Hajari15Cycles.famPoly_zero k j c

theorem famPoly_fifteen (k j c : ℤ) : famPoly k j c (15 : Fin 16) = familyStart k j c :=
  by simp only [famPoly_eq, familyStart_eq]; exact Hajari15Cycles.famPoly_fifteen k j c

theorem famPoly_parities {k j c : ℤ} (hk : Odd k) (hj : Odd j) (hc : Even c) :
    Odd (famPoly k j c (0 : Fin 16)) ∧
    Even (famPoly k j c (1 : Fin 16)) ∧
    Odd (famPoly k j c (2 : Fin 16)) ∧
    Even (famPoly k j c (3 : Fin 16)) ∧
    Odd (famPoly k j c (4 : Fin 16)) ∧
    Even (famPoly k j c (5 : Fin 16)) ∧
    Odd (famPoly k j c (6 : Fin 16)) ∧
    Even (famPoly k j c (7 : Fin 16)) ∧
    Odd (famPoly k j c (8 : Fin 16)) ∧
    Even (famPoly k j c (9 : Fin 16)) ∧
    Even (famPoly k j c (10 : Fin 16)) ∧
    Even (famPoly k j c (11 : Fin 16)) ∧
    Even (famPoly k j c (12 : Fin 16)) ∧
    Even (famPoly k j c (13 : Fin 16)) ∧
    Even (famPoly k j c (14 : Fin 16)) :=
  by simp only [famPoly_eq]; exact Hajari15Cycles.famPoly_parities hk hj hc

theorem family_orbit_eq_famPoly {k j c : ℤ} (hp : IsFamilyParam k j c) (n : Fin 16) :
    orbit k (familyStart k j c) n.1 = famPoly k j c n :=
  by
  rw [famPoly_eq]; exact Hajari15Cycles.family_orbit_eq_famPoly hp n

theorem family_returns_and_parityWord {k j c : ℤ} (hp : IsFamilyParam k j c) :
    orbit k (familyStart k j c) 15 = familyStart k j c ∧
    parityWord k (familyStart k j c) 15 = word15 :=
  by
  simpa only [parityWord_eq_word3_iff, parityWord_eq_word15_iff, k13OrbitTable_eq, k15OrbitTable_eq, famPoly_eq, hajariMap_eq, orbit_eq, isCycle_eq, isPrimitiveCycle_eq, cycleSet_eq, oddCount_eq, evenCount_eq, matthewsStart_eq, isMatthewsParam_eq, onListedCycle_eq, isListedOdd_eq, matthewsParams_eq, isFamilyParam_eq, familyStart_eq, allTenCarries_eq, allTenCarryValues_eq, familyJCount_eq, familyCCount_eq, familyCountFormula_eq, familyPairs_eq] using Hajari15Cycles.family_returns_and_parityWord hp

theorem family_isPrimitiveCycle {k j c : ℤ} (hp : IsFamilyParam k j c) :
    IsPrimitiveCycle k (familyStart k j c) 15 :=
  Hajari15Cycles.family_isPrimitiveCycle hp

theorem family_not_onListedCycle {k j c : ℤ} (hp : IsFamilyParam k j c) (n : ℕ) :
    ¬ OnListedCycle k (orbit k (familyStart k j c) n) :=
  Hajari15Cycles.family_not_onListedCycle hp n

theorem familyStart_lt_neg_two {k j c : ℤ} (hp : IsFamilyParam k j c) :
    familyStart k j c < -2 :=
  Hajari15Cycles.familyStart_lt_neg_two hp

theorem family_strict_min_abs {k j c : ℤ} (hp : IsFamilyParam k j c) :
    ∀ n, 0 < n → n < 15 → |familyStart k j c| < |orbit k (familyStart k j c) n| :=
  Hajari15Cycles.family_strict_min_abs hp

theorem familyStart_injective {k j₁ c₁ j₂ c₂ : ℤ}
    (hp₁ : IsFamilyParam k j₁ c₁) (hp₂ : IsFamilyParam k j₂ c₂)
    (hEq : familyStart k j₁ c₁ = familyStart k j₂ c₂) :
    j₁ = j₂ ∧ c₁ = c₂ :=
  Hajari15Cycles.familyStart_injective hp₁ hp₂ hEq

theorem family_pairwise_disjoint {k j₁ c₁ j₂ c₂ : ℤ}
    (hp₁ : IsFamilyParam k j₁ c₁) (hp₂ : IsFamilyParam k j₂ c₂)
    (hne : (j₁, c₁) ≠ (j₂, c₂)) :
    Disjoint (cycleSet k (familyStart k j₁ c₁) 15) (cycleSet k (familyStart k j₂ c₂) 15) :=
  Hajari15Cycles.family_pairwise_disjoint hp₁ hp₂ hne

theorem int_ceil_sub5_div18 (k : ℤ) :
    (k + 12) / 18 = ⌈((k - 5 : ℚ) / 18)⌉ :=
  Hajari15Cycles.int_ceil_sub5_div18 k

theorem familyCountFormula_eq_rat_floor_ceil (k : ℤ) :
    familyCountFormula k =
      (⌊((k - 5 : ℚ) / 10)⌋ - ⌈((k - 5 : ℚ) / 18)⌉ + 1) * ⌊((k - 3 : ℚ) / 10)⌋ :=
  Hajari15Cycles.familyCountFormula_eq_rat_floor_ceil k

theorem family_window_gap {j : ℤ} (hj : 3 ≤ j) :
    5 * (j + 2) - (9 * j - 4) ≤ 2 :=
  Hajari15Cycles.family_window_gap hj

theorem familyCountFormula_pos {k : ℤ} (hk : 15 ≤ k) (hk_odd : Odd k) :
    1 ≤ familyJCount k ∧ 1 ≤ familyCCount k ∧ 1 ≤ familyCountFormula k :=
  Hajari15Cycles.familyCountFormula_pos hk hk_odd

theorem mem_familyPairs_iff {k j c : ℤ} (hk : 15 ≤ k) (hk_odd : Odd k) :
    (j, c) ∈ familyPairs k ↔ IsFamilyParam k j c :=
  Hajari15Cycles.mem_familyPairs_iff hk hk_odd

theorem card_familyPairs {k : ℤ} (hk : 15 ≤ k) (hk_odd : Odd k) :
    ((familyPairs k).card : ℤ) = familyCountFormula k ∧
    ((familyPairs k).card : ℤ) =
      (⌊((k - 5 : ℚ) / 10)⌋ - ⌈((k - 5 : ℚ) / 18)⌉ + 1) * ⌊((k - 3 : ℚ) / 10)⌋ ∧
    1 ≤ (familyPairs k).card :=
  Hajari15Cycles.card_familyPairs hk hk_odd

theorem familyCount_quadratic_error {k : ℤ} (hk : 15 ≤ k) (hk_odd : Odd k) :
    |((familyPairs k).card : ℚ) - (k : ℚ) ^ 2 / 225| ≤ (9 / 50 : ℚ) * (k : ℚ) ∧
    |225 * ((familyPairs k).card : ℤ) - k ^ 2| ≤ 41 * k :=
  Hajari15Cycles.familyCount_quadratic_error hk hk_odd

theorem familyCount_asymptotic_ratio :
    ∀ ε : ℚ, 0 < ε → ∃ K : ℤ, ∀ k : ℤ, K ≤ k → Odd k →
      |((familyPairs k).card : ℚ) / (k : ℚ) ^ 2 - 1 / 225| < ε :=
  Hajari15Cycles.familyCount_asymptotic_ratio

theorem familyCount_selected_values :
    familyCountFormula 15 = 1 ∧
    familyCountFormula 45 = 8 ∧
    familyCountFormula 61 = 10 ∧
    familyCountFormula 95 = 45 ∧
    familyCountFormula 101 = 36 ∧
    familyCountFormula 201 = 171 ∧
    familyCountFormula 401 = 702 ∧
    familyCountFormula 1001 = 4356 :=
  Hajari15Cycles.familyCount_selected_values

theorem matthews_incomplete_all_odd_ge_13 {k : ℤ} (hk : 13 ≤ k) (hk_odd : Odd k) :
    ∃ x : ℤ, x < 0 ∧ IsPrimitiveCycle k x 15 ∧ ∀ n : ℕ, ¬ OnListedCycle k (orbit k x n) :=
  Hajari15Cycles.matthews_incomplete_all_odd_ge_13 hk hk_odd

/-! ### Rational telescoping and even/odd magnitude bounds for b >= 2a negative cycles -/

theorem prod_div_telescope {u : ℕ → ℚ} (L : ℕ) (hpos : ∀ n ≤ L, u n ≠ 0) :
    (∏ n ∈ Finset.range L, u (n + 1) / u n) = u L / u 0 :=
  Hajari15Cycles.prod_div_telescope L hpos

theorem step_ratio_odd {k z : ℤ} (hz_odd : Odd z) (hz_neg : z < 0) :
    ((-(hajariMap k z) : ℤ) : ℚ) / ((-(z : ℤ) : ℤ) : ℚ) = ((k ^ 2 - 1 : ℤ) : ℚ) :=
  Hajari15Cycles.step_ratio_odd hz_odd hz_neg

theorem step_ratio_even_le {k y M : ℤ} (hk : 3 ≤ k) (hy_even : Even y) (hy_neg : y < 0)
    (hM_pos : 0 < M) (hM_le : M ≤ -y) :
    ((-(hajariMap k y) : ℤ) : ℚ) / ((-(y : ℤ) : ℤ) : ℚ) ≤
      (1 / (k : ℚ)) * (1 + ((k - 1 : ℤ) : ℚ) / (M : ℚ)) :=
  Hajari15Cycles.step_ratio_even_le hk hy_even hy_neg hM_pos hM_le

theorem base_sq_lt_ratio {k : ℤ} (hk : 3 ≤ k) :
    ((2 * (k : ℚ) ^ 2 + 1) / (2 * (k : ℚ) ^ 2)) ^ 2 <
      (k : ℚ) ^ 2 / ((k : ℚ) ^ 2 - 1) :=
  Hajari15Cycles.base_sq_lt_ratio hk

theorem prop_sweep_bound {k x : ℤ} {L : ℕ}
    (hk : 3 ≤ k)
    (hx_neg : x < 0)
    (hcyc : IsCycle k x L)
    (ha : 1 ≤ oddCount k x L)
    (hb : 2 * oddCount k x L ≤ evenCount k x L) :
    ∃ n < L, Even (orbit k x n) ∧ orbit k x n < 0 ∧ |orbit k x n| < 2 * (k - 1) * k ^ 2 :=
  Hajari15Cycles.prop_sweep_bound hk hx_neg hcyc ha hb

theorem prop_sweep_bound_odd {k x : ℤ} {L : ℕ}
    (hk : 3 ≤ k)
    (hx_neg : x < 0)
    (hcyc : IsCycle k x L)
    (ha : 1 ≤ oddCount k x L)
    (hb : 2 * oddCount k x L ≤ evenCount k x L) :
    ∃ z ∈ cycleSet k x L, Odd z ∧ z < 0 ∧ |z| < 2 * (k - 1) * k :=
  Hajari15Cycles.prop_sweep_bound_odd hk hx_neg hcyc ha hb

/-! ### Pure-kernel exhaustive threshold classification for odd k <= 15 -/

theorem sweep_k3_complete {x : ℤ} {L : ℕ}
    (hx_neg : x < 0) (hprim : IsPrimitiveCycle 3 x L)
    (ha : 1 ≤ oddCount 3 x L) (hb : 2 * oddCount 3 x L ≤ evenCount 3 x L) :
    OnListedCycle 3 x :=
  Hajari15Cycles.sweep_k3_complete hx_neg hprim ha hb

theorem sweep_k5_complete {x : ℤ} {L : ℕ}
    (hx_neg : x < 0) (hprim : IsPrimitiveCycle 5 x L)
    (ha : 1 ≤ oddCount 5 x L) (hb : 2 * oddCount 5 x L ≤ evenCount 5 x L) :
    OnListedCycle 5 x :=
  Hajari15Cycles.sweep_k5_complete hx_neg hprim ha hb

theorem sweep_k7_complete {x : ℤ} {L : ℕ}
    (hx_neg : x < 0) (hprim : IsPrimitiveCycle 7 x L)
    (ha : 1 ≤ oddCount 7 x L) (hb : 2 * oddCount 7 x L ≤ evenCount 7 x L) :
    OnListedCycle 7 x :=
  Hajari15Cycles.sweep_k7_complete hx_neg hprim ha hb

theorem sweep_k9_complete {x : ℤ} {L : ℕ}
    (hx_neg : x < 0) (hprim : IsPrimitiveCycle 9 x L)
    (ha : 1 ≤ oddCount 9 x L) (hb : 2 * oddCount 9 x L ≤ evenCount 9 x L) :
    OnListedCycle 9 x :=
  Hajari15Cycles.sweep_k9_complete hx_neg hprim ha hb

theorem sweep_k11_complete {x : ℤ} {L : ℕ}
    (hx_neg : x < 0) (hprim : IsPrimitiveCycle 11 x L)
    (ha : 1 ≤ oddCount 11 x L) (hb : 2 * oddCount 11 x L ≤ evenCount 11 x L) :
    OnListedCycle 11 x :=
  Hajari15Cycles.sweep_k11_complete hx_neg hprim ha hb

theorem sweep_k13_complete {x : ℤ} {L : ℕ}
    (hx_neg : x < 0) (hprim : IsPrimitiveCycle 13 x L)
    (ha : 1 ≤ oddCount 13 x L) (hb : 2 * oddCount 13 x L ≤ evenCount 13 x L) :
    OnListedCycle 13 x ∨ (L = 15 ∧ cycleSet 13 x L = cycleSet 13 (-33) 15) :=
  Hajari15Cycles.sweep_k13_complete hx_neg hprim ha hb

theorem sweep_k15_complete {x : ℤ} {L : ℕ}
    (hx_neg : x < 0) (hprim : IsPrimitiveCycle 15 x L)
    (ha : 1 ≤ oddCount 15 x L) (hb : 2 * oddCount 15 x L ≤ evenCount 15 x L) :
    OnListedCycle 15 x ∨ (L = 15 ∧ cycleSet 15 x L = cycleSet 15 (-43) 15) :=
  Hajari15Cycles.sweep_k15_complete hx_neg hprim ha hb

theorem small_moduli_threshold_classification :
    (∀ k ∈ ({3, 5, 7, 9, 11} : Finset ℤ), ∀ x : ℤ, ∀ L : ℕ,
      x < 0 → IsPrimitiveCycle k x L →
      1 ≤ oddCount k x L → 2 * oddCount k x L ≤ evenCount k x L → OnListedCycle k x) ∧
    (∀ x : ℤ, ∀ L : ℕ, x < 0 → IsPrimitiveCycle 13 x L →
      1 ≤ oddCount 13 x L → 2 * oddCount 13 x L ≤ evenCount 13 x L →
      OnListedCycle 13 x ∨ (L = 15 ∧ cycleSet 13 x L = cycleSet 13 (-33) 15)) ∧
    (∀ x : ℤ, ∀ L : ℕ, x < 0 → IsPrimitiveCycle 15 x L →
      1 ≤ oddCount 15 x L → 2 * oddCount 15 x L ≤ evenCount 15 x L →
      OnListedCycle 15 x ∨ (L = 15 ∧ cycleSet 15 x L = cycleSet 15 (-43) 15)) :=
  Hajari15Cycles.small_moduli_threshold_classification

/-! ### Manuscript-aligned headline proposition and theorem bundles (Propositions 1-2, Theorem 3, Propositions 4-5) -/

theorem family_oddCount_evenCount {k j c : ℤ} (hp : IsFamilyParam k j c) :
    oddCount k (familyStart k j c) 15 = 5 ∧ evenCount k (familyStart k j c) 15 = 10 :=
  Hajari15Cycles.family_oddCount_evenCount hp

theorem familyPairs_card_selected_values :
    (familyPairs 15).card = 1 ∧
    (familyPairs 45).card = 8 ∧
    (familyPairs 61).card = 10 ∧
    (familyPairs 95).card = 45 ∧
    (familyPairs 101).card = 36 ∧
    (familyPairs 201).card = 171 ∧
    (familyPairs 401).card = 702 ∧
    (familyPairs 1001).card = 4356 :=
  Hajari15Cycles.familyPairs_card_selected_values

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
          Odd i ∧ 1 ≤ i ∧ i ≤ k - 2 ∧ Even r)) :=
  by
  simpa only [parityWord_eq_word3_iff, parityWord_eq_word15_iff, k13OrbitTable_eq, k15OrbitTable_eq, famPoly_eq, hajariMap_eq, orbit_eq, isCycle_eq, isPrimitiveCycle_eq, cycleSet_eq, oddCount_eq, evenCount_eq, matthewsStart_eq, isMatthewsParam_eq, onListedCycle_eq, isListedOdd_eq, matthewsParams_eq, isFamilyParam_eq, familyStart_eq, allTenCarries_eq, allTenCarryValues_eq, familyJCount_eq, familyCCount_eq, familyCountFormula_eq, familyPairs_eq] using Hajari15Cycles.paper_prop1_listed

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
  by
  simpa only [parityWord_eq_word3_iff, parityWord_eq_word15_iff, k13OrbitTable_eq, k15OrbitTable_eq, famPoly_eq, hajariMap_eq, orbit_eq, isCycle_eq, isPrimitiveCycle_eq, cycleSet_eq, oddCount_eq, evenCount_eq, matthewsStart_eq, isMatthewsParam_eq, onListedCycle_eq, isListedOdd_eq, matthewsParams_eq, isFamilyParam_eq, familyStart_eq, allTenCarries_eq, allTenCarryValues_eq, familyJCount_eq, familyCCount_eq, familyCountFormula_eq, familyPairs_eq] using Hajari15Cycles.paper_prop2_k13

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
      ∃ x : ℤ, x < 0 ∧ IsPrimitiveCycle k x 15 ∧ ∀ n : ℕ, ¬ OnListedCycle k (orbit k x n)) :=
  by
  simpa only [parityWord_eq_word3_iff, parityWord_eq_word15_iff, k13OrbitTable_eq, k15OrbitTable_eq, famPoly_eq, hajariMap_eq, orbit_eq, isCycle_eq, isPrimitiveCycle_eq, cycleSet_eq, oddCount_eq, evenCount_eq, matthewsStart_eq, isMatthewsParam_eq, onListedCycle_eq, isListedOdd_eq, matthewsParams_eq, isFamilyParam_eq, familyStart_eq, allTenCarries_eq, allTenCarryValues_eq, familyJCount_eq, familyCCount_eq, familyCountFormula_eq, familyPairs_eq] using Hajari15Cycles.paper_thm3_family

theorem paper_prop4_sweep_bound :
    (∀ {k x : ℤ} {L : ℕ}, 3 ≤ k → x < 0 → IsCycle k x L →
      1 ≤ oddCount k x L → 2 * oddCount k x L ≤ evenCount k x L →
      ∃ n < L, Even (orbit k x n) ∧ orbit k x n < 0 ∧ |orbit k x n| < 2 * (k - 1) * k ^ 2) ∧
    (∀ {k x : ℤ} {L : ℕ}, 3 ≤ k → x < 0 → IsCycle k x L →
      1 ≤ oddCount k x L → 2 * oddCount k x L ≤ evenCount k x L →
      ∃ z ∈ cycleSet k x L, Odd z ∧ z < 0 ∧ |z| < 2 * (k - 1) * k) :=
  Hajari15Cycles.paper_prop4_sweep_bound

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
  by
  simpa only [parityWord_eq_word3_iff, parityWord_eq_word15_iff, k13OrbitTable_eq, k15OrbitTable_eq, famPoly_eq, hajariMap_eq, orbit_eq, isCycle_eq, isPrimitiveCycle_eq, cycleSet_eq, oddCount_eq, evenCount_eq, matthewsStart_eq, isMatthewsParam_eq, onListedCycle_eq, isListedOdd_eq, matthewsParams_eq, isFamilyParam_eq, familyStart_eq, allTenCarries_eq, allTenCarryValues_eq, familyJCount_eq, familyCCount_eq, familyCountFormula_eq, familyPairs_eq] using Hajari15Cycles.paper_prop5_threshold_and_witnesses

end Hajari15CyclesChallenge
