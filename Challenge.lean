/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Rat.Floor
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Palomar Challenge: 15-Step Cycles in Hajari's Maps

Statement-first specification for the 22 compared theorems of `Hajari15Cycles`:
Matthews's `(k^2 - 1)/4` listed 3-cycles and Euclidean membership criterion,
the sporadic `k = 13` unlisted 15-cycle through `-33`, the two-parameter
quadratic family of unlisted 15-cycles for every odd `k ≥ 15` (with converse
carry equivalence, primitivity, strict minimum magnitude, pairwise disjointness,
exact count `F(k) ≥ 1`, explicit linear error bounds, and asymptotic density
`1/225`), the magnitude bounds for negative cycles with `a ≥ 1` and `b ≥ 2a`,
and the exhaustive `k ≤ 15` threshold classification (`k = 13` is the exact
first failure for `b ≥ 2a`, with `-43` unique at `k = 15`).

All theorem bodies carry intentional `sorry` specification placeholders; the
complete zero-`sorry`, zero-`native_decide` proofs live in `Solution.lean` and
the `Hajari15Cycles` library.
-/

@[expose] public section

namespace Hajari15Cycles

/-- Hajari's map `t_k : ℤ → ℤ`: multiplies odd integers by `k^2 - 1` and takes the mathematical
floor quotient `⌊x / k⌋` (`Int.fdiv x k`, rounding toward `-∞`) on even integers. -/
def hajariMap (k x : ℤ) : ℤ :=
  if x % 2 ≠ 0 then (k ^ 2 - 1) * x else Int.fdiv x k

/-- The `n`-th iterate `t_k^[n](x)`. -/
def orbit (k x : ℤ) (n : ℕ) : ℤ :=
  (hajariMap k)^[n] x

/-- `x` lies on a (not necessarily primitive) cycle of length `L > 0` under `t_k`. -/
def IsCycle (k x : ℤ) (L : ℕ) : Prop :=
  0 < L ∧ orbit k x L = x

/-- `x` generates a primitive cycle (least period `L > 0`) under `t_k`. -/
def IsPrimitiveCycle (k x : ℤ) (L : ℕ) : Prop :=
  0 < L ∧ orbit k x L = x ∧ ∀ n, 0 < n → n < L → orbit k x n ≠ x

/-- The set of points visited by a cycle of length `L` starting at `x`. -/
def cycleSet (k x : ℤ) (L : ℕ) : Set ℤ :=
  {y | ∃ n < L, orbit k x n = y}

/-- Parity symbol along an orbit: `O` for odd (multiply by `k^2 - 1`), `E` for even (floor div `k`). -/
inductive Parity where
  | O
  | E
  deriving DecidableEq, Repr

/-- Parity of an integer as `Parity.O` or `Parity.E`. -/
def parityOf (x : ℤ) : Parity :=
  if x % 2 ≠ 0 then Parity.O else Parity.E

/-- The length-`L` parity word of the orbit starting at `x` under `t_k`. -/
def parityWord (k x : ℤ) (L : ℕ) : List Parity :=
  (List.range L).map (fun n => parityOf (orbit k x n))

/-- The canonical 3-cycle parity word `OEE` of Matthews's listed cycles. -/
def word3 : List Parity :=
  [Parity.O, Parity.E, Parity.E]

/-- The canonical 15-cycle parity word `OEOEOEOEOEEEEEE` (`5` odd steps, `10` even steps). -/
def word15 : List Parity :=
  [Parity.O, Parity.E, Parity.O, Parity.E, Parity.O, Parity.E, Parity.O, Parity.E,
   Parity.O, Parity.E, Parity.E, Parity.E, Parity.E, Parity.E, Parity.E]

/-- Number of odd steps `a` along the first `L` states of the orbit from `x`. -/
def oddCount (k x : ℤ) (L : ℕ) : ℕ :=
  ((Finset.range L).filter (fun n => orbit k x n % 2 ≠ 0)).card

/-- Number of even steps `b` along the first `L` states of the orbit from `x`. -/
def evenCount (k x : ℤ) (L : ℕ) : ℕ :=
  ((Finset.range L).filter (fun n => orbit k x n % 2 = 0)).card

/-- Matthews's listed starting point `-(k * i + 2 * s)`. -/
def matthewsStart (k i s : ℤ) : ℤ :=
  -(k * i + 2 * s)

/-- Matthews's parameter domain for odd `k ≥ 3`: `1 ≤ i ≤ k - 2` odd and `0 ≤ s ≤ (k - 1)/2`. -/
def IsMatthewsParam (k i s : ℤ) : Prop :=
  Odd i ∧ 1 ≤ i ∧ i ≤ k - 2 ∧ 0 ≤ s ∧ 2 * s ≤ k - 1

/-- `x` lies on one of Matthews's listed 3-cycles for modulus `k`. -/
def OnListedCycle (k x : ℤ) : Prop :=
  ∃ i s, IsMatthewsParam k i s ∧ x ∈ cycleSet k (matthewsStart k i s) 3

/-- The finite set of all valid Matthews parameter pairs `(i, s)` for modulus `k = 2m + 1`. -/
def matthewsParams (k : ℤ) : Finset (ℤ × ℤ) :=
  let m := ((k - 1) / 2).toNat
  ((Finset.range m).image (fun a : ℕ => (2 * (a : ℤ) + 1))) ×ˢ
    ((Finset.range (m + 1)).image (fun b : ℕ => (b : ℤ)))

/-- The family parameter condition: odd `k`, odd `j ≥ 3`, even `c ≥ 2`, and
`max (5 * j) (5 * c + 3) ≤ k ≤ 9 * j - 4`. -/
def IsFamilyParam (k j c : ℤ) : Prop :=
  Odd k ∧ Odd j ∧ 3 ≤ j ∧ Even c ∧ 2 ≤ c ∧ max (5 * j) (5 * c + 3) ≤ k ∧ k ≤ 9 * j - 4

/-- Starting point `x_0 = -(j * k - c) = -j * k + c` of the `(j, c)` family member. -/
def familyStart (k j c : ℤ) : ℤ :=
  -(j * k - c)

/-- The 10 floor-division carry windows along the symbolic 15-step orbit. -/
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

/-- Equivalent floor-division value formulation of the 10 carries
`(-1, -1, 0, 0, -1, 0, 0, -2, -1, 0)`. -/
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

/-- Closed-form count of valid odd `j` parameters. -/
def familyJCount (k : ℤ) : ℤ :=
  (k - 5) / 10 - (k + 12) / 18 + 1

/-- Closed-form count of valid even `c` parameters. -/
def familyCCount (k : ℤ) : ℤ :=
  (k - 3) / 10

/-- Closed-form total family count `F(k) = J(k) * C(k)`. -/
def familyCountFormula (k : ℤ) : ℤ :=
  familyJCount k * familyCCount k

/-- The finite set of all valid family parameter pairs `(j, c)` for odd `k ≥ 15`. -/
def familyPairs (k : ℤ) : Finset (ℤ × ℤ) :=
  let mLo := ((k + 12) / 18).toNat
  let mHi := ((k - 5) / 10).toNat
  let uHi := ((k - 3) / 10).toNat
  ((Finset.Icc mLo mHi).image (fun m : ℕ => (2 * (m : ℤ) + 1))) ×ˢ
    ((Finset.Icc 1 uHi).image (fun u : ℕ => (2 * (u : ℤ))))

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

/-- **Proposition 1:** Matthews's listed 3-cycles are valid, pairwise disjoint,
numbered `(k^2 - 1)/4`, and characterized by Euclidean division. -/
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
        Odd (m / k) ∧ 1 ≤ m / k ∧ m / k ≤ k - 2 ∧ Even (m % k))) := by
  sorry

/-- Equivalent existential Euclidean-division form of the Matthews membership criterion. -/
theorem onListedCycle_neg_iff_euclidean {k m : ℤ} (hk : 3 ≤ k) (hk_odd : Odd k)
    (hm_odd : Odd m) :
    OnListedCycle k (-m) ↔
      ∃ i r, m = k * i + r ∧ 0 ≤ r ∧ r ≤ k - 1 ∧ Odd i ∧ 1 ≤ i ∧ i ≤ k - 2 ∧ Even r := by
  sorry

/-- **Proposition 1, all parts:** the listed starting points are odd and negative,
the three orbit values are explicit, and the cycles are primitive with parity word `OEE`,
pairwise disjoint, `(k^2 - 1)/4` in number, and characterized by both division criteria. -/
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
  sorry

/-- **Proposition 2:** The `k = 13` counterexample (`x_0 = -33`). -/
theorem main_prop_k13 :
    IsPrimitiveCycle 13 (-33) 15 ∧
    parityWord 13 (-33) 15 = word15 ∧
    oddCount 13 (-33) 15 = 5 ∧
    evenCount 13 (-33) 15 = 10 ∧
    orbit 13 (-33) 9 = -154847784 ∧
    (∀ n < 15, |orbit 13 (-33) n| ≤ 154847784) ∧
    (matthewsParams 13).card = 42 ∧
    (∀ n : ℕ, ¬ OnListedCycle 13 (orbit 13 (-33) n)) := by
  sorry

/-- `x_0 = -33` is the unique element of strictly smallest absolute value on its 15-cycle. -/
theorem k13_unique_min_abs :
    ∀ n, 0 < n → n < 15 → |(-33 : ℤ)| < |orbit 13 (-33) n| := by
  sorry

/-- **Proposition 2, all parts:** the `k = 13` cycle through `-33` with its full orbit table
and the ten division remainders. -/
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
    (∀ n : ℕ, ¬ OnListedCycle 13 (orbit 13 (-33) n)) := by
  sorry

/-- Converse carry-value equivalence for the two-parameter 15-cycle family. -/
theorem allTenCarryValues_iff_isFamilyParam {k j c : ℤ}
    (hk_odd : Odd k) (hk1 : 1 ≤ k) (hj_odd : Odd j) (hc_even : Even c) :
    AllTenCarryValues k j c ↔ IsFamilyParam k j c := by
  sorry

/-- Converse carry-window inequality equivalence for the two-parameter 15-cycle family. -/
theorem allTenCarries_iff_familyParam {k j c : ℤ}
    (hk_odd : Odd k) (hk1 : 1 ≤ k) (hj_odd : Odd j) (hc_even : Even c) :
    AllTenCarries k j c ↔
      3 ≤ j ∧ 2 ≤ c ∧ max (5 * j) (5 * c + 3) ≤ k ∧ k ≤ 9 * j - 4 := by
  sorry

/-- Every family member returns after 15 steps with parity word `OEOEOEOEOEEEEEE`. -/
theorem family_returns_and_parityWord {k j c : ℤ} (hp : IsFamilyParam k j c) :
    orbit k (familyStart k j c) 15 = familyStart k j c ∧
    parityWord k (familyStart k j c) 15 = word15 := by
  sorry

/-- Every family member generates a primitive 15-cycle. -/
theorem family_isPrimitiveCycle {k j c : ℤ} (hp : IsFamilyParam k j c) :
    IsPrimitiveCycle k (familyStart k j c) 15 := by
  sorry

/-- Unique strict least magnitude along each family 15-cycle. -/
theorem family_strict_min_abs {k j c : ℤ} (hp : IsFamilyParam k j c) :
    ∀ n, 0 < n → n < 15 → |familyStart k j c| < |orbit k (familyStart k j c) n| := by
  sorry

/-- No iterate of a family member ever enters any Matthews listed 3-cycle. -/
theorem family_not_onListedCycle {k j c : ℤ} (hp : IsFamilyParam k j c) (n : ℕ) :
    ¬ OnListedCycle k (orbit k (familyStart k j c) n) := by
  sorry

/-- Distinct valid pairs `(j₁, c₁) ≠ (j₂, c₂)` generate pairwise disjoint 15-cycles. -/
theorem family_pairwise_disjoint {k j₁ c₁ j₂ c₂ : ℤ}
    (hp₁ : IsFamilyParam k j₁ c₁) (hp₂ : IsFamilyParam k j₂ c₂)
    (hne : (j₁, c₁) ≠ (j₂, c₂)) :
    Disjoint (cycleSet k (familyStart k j₁ c₁) 15) (cycleSet k (familyStart k j₂ c₂) 15) := by
  sorry

/-- Exact membership characterization of `familyPairs k` for every odd `k ≥ 15`. -/
theorem mem_familyPairs_iff {k j c : ℤ} (hk : 15 ≤ k) (hk_odd : Odd k) :
    (j, c) ∈ familyPairs k ↔ IsFamilyParam k j c := by
  sorry

/-- Exact counting formula `F(k) ≥ 1` for every odd `k ≥ 15`. -/
theorem card_familyPairs {k : ℤ} (hk : 15 ≤ k) (hk_odd : Odd k) :
    ((familyPairs k).card : ℤ) = familyCountFormula k ∧
    ((familyPairs k).card : ℤ) =
      (⌊((k - 5 : ℚ) / 10)⌋ - ⌈((k - 5 : ℚ) / 18)⌉ + 1) * ⌊((k - 3 : ℚ) / 10)⌋ ∧
    1 ≤ (familyPairs k).card := by
  sorry

/-- Explicit linear error bounds for `F(k) = k^2 / 225 + O(k)`. -/
theorem familyCount_quadratic_error {k : ℤ} (hk : 15 ≤ k) (hk_odd : Odd k) :
    |((familyPairs k).card : ℚ) - (k : ℚ) ^ 2 / 225| ≤ (9 / 50 : ℚ) * (k : ℚ) ∧
    |225 * ((familyPairs k).card : ℤ) - k ^ 2| ≤ 41 * k := by
  sorry

/-- Asymptotic limit `F(k) / k^2 → 1 / 225` as odd `k → ∞`. -/
theorem familyCount_asymptotic_ratio :
    ∀ ε : ℚ, 0 < ε → ∃ K : ℤ, ∀ k : ℤ, K ≤ k → Odd k →
      |((familyPairs k).card : ℚ) / (k : ℚ) ^ 2 - 1 / 225| < ε := by
  sorry

/-- **Theorem 3, all parts:** the two-parameter family of primitive 15-cycles with its
explicit orbit polynomials and step counts, disjointness, exact count, error bounds and
density, and an unlisted primitive 15-cycle for every odd `k ≥ 13`. -/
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
  sorry

/-- **Proposition 4:** Every negative cycle of `t_k` (`k ≥ 3`) with `a ≥ 1` odd steps and
`b ≥ 2a` even steps visits an even negative element `|y| < 2 * (k - 1) * k^2` and an odd
negative element `|z| < 2 * (k - 1) * k`. -/
theorem main_prop_sweep_bound {k x : ℤ} {L : ℕ}
    (hk : 3 ≤ k) (hx_neg : x < 0) (hcyc : IsCycle k x L)
    (ha : 1 ≤ oddCount k x L) (hb : 2 * oddCount k x L ≤ evenCount k x L) :
    (∃ n < L, Even (orbit k x n) ∧ orbit k x n < 0 ∧ |orbit k x n| < 2 * (k - 1) * k ^ 2) ∧
    (∃ z ∈ cycleSet k x L, Odd z ∧ z < 0 ∧ |z| < 2 * (k - 1) * k) := by
  sorry

/-- **Proposition 5 (Threshold Classification and Universal Incompleteness):**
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
      ∃ x : ℤ, x < 0 ∧ IsPrimitiveCycle k x 15 ∧ ∀ n : ℕ, ¬ OnListedCycle k (orbit k x n)) := by
  sorry

/-- Smallest family member `k = 15, j = 3, c = 2` (`x_0 = -43`): primitive 15-cycle,
parity word `OEOEOEOEOEEEEEE`, peak `-479,699,360`, unique least `|-43|`, and unlisted. -/
theorem k15_smallest_family_witness :
    IsPrimitiveCycle 15 (-43) 15 ∧
    parityWord 15 (-43) 15 = word15 ∧
    orbit 15 (-43) 9 = -479699360 ∧
    (∀ n < 15, |orbit 15 (-43) n| ≤ 479699360) ∧
    (∀ n, 0 < n → n < 15 → |(-43 : ℤ)| < |orbit 15 (-43) n|) ∧
    (∀ n : ℕ, ¬ OnListedCycle 15 (orbit 15 (-43) n)) := by
  sorry

/-- **Proposition 5, all parts:** the threshold classification for odd `3 ≤ k ≤ 15` with the
worked orbits at `k = 3, 13, 15` and the selected counts. -/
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
      (familyPairs 1001).card = 4356) := by
  sorry

end Hajari15Cycles
