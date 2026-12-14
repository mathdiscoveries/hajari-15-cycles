/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Hajari15Cycles.Defs
public import Hajari15Cycles.ListedCycles
public import Hajari15Cycles.CounterexampleK13
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Tactic

/-!
# Theorem 3: A Quadratic Family of 15-Cycles for Every Odd `k ≥ 15`

Formalizes all three parts of Theorem 3 (`thm:family`) of *The 15-step loops of Hajari's maps*
(`hajari-15-cycles`):

1. **Symbolic 15-step polynomial cascade and converse carry equivalence:**
   For `x_0 = -(j * k - c)` with odd `k ≥ 1`, odd `j`, even `c`, all 10 floor-division carry
   windows (`(-1, -1, 0, 0, -1, 0, 0, -2, -1, 0)`) hold simultaneously iff `j ≥ 3`, `c ≥ 2`, and
   `max (5 * j) (5 * c + 3) ≤ k ≤ 9 * j - 4`. Under this condition, the 15-step orbit follows the
   exact symbolic polynomials `famX0 .. famX15`, has parity word `OEOEOEOEOEEEEEE`, and returns to
   `famX15 = famX0`.
2. **Primitivity, unique strict least magnitude, and pairwise disjointness:**
   Every family member has primitive period `15` (hence never enters Matthews's listed 3-cycles),
   satisfies `|x_0| < |x_n|` for all `1 ≤ n ≤ 14`, and distinct valid pairs `(j, c)` generate
   pairwise disjoint 15-cycles.
3. **Exact counting formula `F(k)`, universal coverage for odd `k ≥ 15`, and quadratic growth:**
   `F(k)` counts the family cycles only, i.e. the starts `-(j * k - c)` whose pair `(j, c)`
   satisfies the carry conditions of part 1; it is not a count of all primitive 15-cycles.
   Proves the exact formula
   `F(k) = (⌊(k - 5)/10⌋ - ⌈(k - 5)/18⌉ + 1) * ⌊(k - 3)/10⌋ ≥ 1`
   for every odd `k ≥ 15`, explicit linear error bounds `|F(k) - k^2 / 225| ≤ (9/50) * k` (and
   `|225 * F(k) - k^2| ≤ 41 * k`), asymptotic ratio `F(k)/k^2 → 1/225`, selected exact values
   `F(15) = 1, F(45) = 8, F(61) = 10, F(95) = 45, F(101) = 36, F(201) = 171, F(401) = 702,
   F(1001) = 4356`, and universal incompleteness of Matthews's list for every odd `k ≥ 13`.
-/

@[expose] public section

namespace Hajari15Cycles

/-! ## Section 1: Family Parameters, Symbolic Polynomials, and the 10 Carry Windows -/

/-- The family parameter condition (Paper Eq. (1)): odd `k`, odd `j ≥ 3`, even `c ≥ 2`, and
`max (5 * j) (5 * c + 3) ≤ k ≤ 9 * j - 4`. -/
def IsFamilyParam (k j c : ℤ) : Prop :=
  Odd k ∧ Odd j ∧ 3 ≤ j ∧ Even c ∧ 2 ≤ c ∧ max (5 * j) (5 * c + 3) ≤ k ∧ k ≤ 9 * j - 4

/-- Starting point `x_0 = -(j * k - c) = -j * k + c` of the `(j, c)` family member. -/
def familyStart (k j c : ℤ) : ℤ :=
  -(j * k - c)

/-- The 10 floor-division carry windows of Paper Table 2. -/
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
`(-1, -1, 0, 0, -1, 0, 0, -2, -1, 0)` from Paper Table 2. -/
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

/-- For `k > 0`, the 10 floor-division carry values hold iff the 10 carry window inequalities hold. -/
theorem allTenCarryValues_iff_allTenCarries {k j c : ℤ} (hk : 0 < k) :
    AllTenCarryValues k j c ↔ AllTenCarries k j c := by
  unfold AllTenCarryValues AllTenCarries
  simp only [fdiv_eq_iff_of_pos hk]
  constructor <;> intro h <;> omega

/-- **Converse Carry Equivalence (Theorem 3, Part 1):**
For any odd `k ≥ 1`, odd `j`, and even `c`, all 10 carry windows hold simultaneously iff
`j ≥ 3`, `c ≥ 2`, and `max (5 * j) (5 * c + 3) ≤ k ≤ 9 * j - 4`. -/
theorem allTenCarries_iff_familyParam {k j c : ℤ}
    (hk_odd : Odd k) (hk1 : 1 ≤ k) (hj_odd : Odd j) (hc_even : Even c) :
    AllTenCarries k j c ↔
      3 ≤ j ∧ 2 ≤ c ∧ max (5 * j) (5 * c + 3) ≤ k ∧ k ≤ 9 * j - 4 := by
  rcases hk_odd with ⟨mk, rfl⟩
  rcases hj_odd with ⟨mj, rfl⟩
  rcases hc_even with ⟨mc, rfl⟩
  unfold AllTenCarries
  constructor
  · intro h
    refine ⟨by omega, by omega, max_le (by omega) (by omega), by omega⟩
  · rintro ⟨hj3, hc2, hmax, hhi⟩
    have h5j : 5 * (2 * mj + 1) ≤ 2 * mk + 1 := le_trans (le_max_left _ _) hmax
    have h5c : 5 * (mc + mc) + 3 ≤ 2 * mk + 1 := le_trans (le_max_right _ _) hmax
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
            ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
            ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
            ⟨by omega, by omega⟩⟩

/-- Combined converse equivalence in terms of `AllTenCarryValues` and `IsFamilyParam`. -/
theorem allTenCarryValues_iff_isFamilyParam {k j c : ℤ}
    (hk_odd : Odd k) (hk1 : 1 ≤ k) (hj_odd : Odd j) (hc_even : Even c) :
    AllTenCarryValues k j c ↔ IsFamilyParam k j c := by
  rw [allTenCarryValues_iff_allTenCarries (by omega),
      allTenCarries_iff_familyParam hk_odd hk1 hj_odd hc_even]
  unfold IsFamilyParam
  exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨hk_odd, hj_odd, h1, hc_even, h2, h3, h4⟩,
         fun ⟨_, _, h1, _, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

/-- Every valid family parameter satisfies `15 ≤ k`. -/
theorem isFamilyParam_k_ge_15 {k j c : ℤ} (hp : IsFamilyParam k j c) : 15 ≤ k := by
  have hj3 : 3 ≤ j := hp.2.2.1
  have h5j : 5 * j ≤ k := le_trans (le_max_left _ _) hp.2.2.2.2.2.1
  omega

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
  | ⟨_ + 16, h⟩ => absurd h (by omega)

theorem famPoly_zero (k j c : ℤ) : famPoly k j c ⟨0, by decide⟩ = familyStart k j c := by
  unfold famPoly familyStart
  ring

theorem famPoly_fifteen (k j c : ℤ) : famPoly k j c ⟨15, by decide⟩ = familyStart k j c := by
  unfold famPoly familyStart
  ring

/-! ## Section 2: Fixed Parities and Exact 15-Step Symbolic Transitions -/

/-- Exact parity of each of the 15 symbolic polynomials `famPoly k j c n` for odd `k`, odd `j`,
and even `c` (independent of the specific values): `OEOEOEOEOEEEEEE`. -/
theorem famPoly_parities {k j c : ℤ} (hk : Odd k) (hj : Odd j) (hc : Even c) :
    Odd (famPoly k j c ⟨0, by decide⟩) ∧
    Even (famPoly k j c ⟨1, by decide⟩) ∧
    Odd (famPoly k j c ⟨2, by decide⟩) ∧
    Even (famPoly k j c ⟨3, by decide⟩) ∧
    Odd (famPoly k j c ⟨4, by decide⟩) ∧
    Even (famPoly k j c ⟨5, by decide⟩) ∧
    Odd (famPoly k j c ⟨6, by decide⟩) ∧
    Even (famPoly k j c ⟨7, by decide⟩) ∧
    Odd (famPoly k j c ⟨8, by decide⟩) ∧
    Even (famPoly k j c ⟨9, by decide⟩) ∧
    Even (famPoly k j c ⟨10, by decide⟩) ∧
    Even (famPoly k j c ⟨11, by decide⟩) ∧
    Even (famPoly k j c ⟨12, by decide⟩) ∧
    Even (famPoly k j c ⟨13, by decide⟩) ∧
    Even (famPoly k j c ⟨14, by decide⟩) := by
  have hk_m : k % 2 = 1 := Int.odd_iff.mp hk
  have hj_m : j % 2 = 1 := Int.odd_iff.mp hj
  have hc_m : c % 2 = 0 := Int.even_iff.mp hc
  have hpow : ∀ n : ℕ, (k ^ n) % 2 = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Int.mul_emod, ih, hk_m]
      rfl
  have hneg2 : ∀ x : ℤ, (-x) % 2 = x % 2 := by intro x; omega
  have hsub2 : ∀ x y : ℤ, (x - y) % 2 = (x + y) % 2 := by intro x y; omega
  simp only [famPoly, Int.odd_iff, Int.even_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Int.add_emod, hsub2, Int.mul_emod, hneg2, hk_m, hj_m, hc_m, hpow]

/-- Exact 15-step symbolic orbit theorem: under `IsFamilyParam k j c`, `orbit k (familyStart k j c) n`
equals `famPoly k j c n` for every `0 ≤ n ≤ 15`, returning to `familyStart k j c` at `n = 15`. -/
theorem family_orbit_eq_famPoly {k j c : ℤ} (hp : IsFamilyParam k j c) (n : Fin 16) :
    orbit k (familyStart k j c) n.1 = famPoly k j c n := by
  have hk15 : 15 ≤ k := isFamilyParam_k_ge_15 hp
  have hk_pos : 0 < k := by omega
  have hcarries : AllTenCarries k j c :=
    (allTenCarries_iff_familyParam hp.1 (by omega) hp.2.1 hp.2.2.2.1).mpr
      ⟨hp.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩
  rcases hcarries with ⟨hC1, hC3, hC5, hC7, hC9, hC10, hC11, hC12, hC13, hC14⟩
  have hP := famPoly_parities hp.1 hp.2.1 hp.2.2.2.1
  rcases hP with ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14⟩
  have s0 : orbit k (familyStart k j c) 0 = famPoly k j c ⟨0, by decide⟩ :=
    (famPoly_zero k j c).symm
  have s1 : orbit k (familyStart k j c) 1 = famPoly k j c ⟨1, by decide⟩ := by
    rw [orbit_succ, s0, hajariMap_of_odd p0]; unfold famPoly; ring
  have s2 : orbit k (familyStart k j c) 2 = famPoly k j c ⟨2, by decide⟩ := by
    rw [orbit_succ, s1]
    apply hajariMap_of_even_eq hk_pos p1
    · have : famPoly k j c ⟨1, by decide⟩ - k * famPoly k j c ⟨2, by decide⟩ = k - c := by
        unfold famPoly; ring
      omega
    · have : famPoly k j c ⟨1, by decide⟩ - k * famPoly k j c ⟨2, by decide⟩ = k - c := by
        unfold famPoly; ring
      omega
  have s3 : orbit k (familyStart k j c) 3 = famPoly k j c ⟨3, by decide⟩ := by
    rw [orbit_succ, s2, hajariMap_of_odd p2]; unfold famPoly; ring
  have s4 : orbit k (familyStart k j c) 4 = famPoly k j c ⟨4, by decide⟩ := by
    rw [orbit_succ, s3]
    apply hajariMap_of_even_eq hk_pos p3
    · have : famPoly k j c ⟨3, by decide⟩ - k * famPoly k j c ⟨4, by decide⟩ = k + 1 - j := by
        unfold famPoly; ring
      omega
    · have : famPoly k j c ⟨3, by decide⟩ - k * famPoly k j c ⟨4, by decide⟩ = k + 1 - j := by
        unfold famPoly; ring
      omega
  have s5 : orbit k (familyStart k j c) 5 = famPoly k j c ⟨5, by decide⟩ := by
    rw [orbit_succ, s4, hajariMap_of_odd p4]; unfold famPoly; ring
  have s6 : orbit k (familyStart k j c) 6 = famPoly k j c ⟨6, by decide⟩ := by
    rw [orbit_succ, s5]
    apply hajariMap_of_even_eq hk_pos p5
    · have : famPoly k j c ⟨5, by decide⟩ - k * famPoly k j c ⟨6, by decide⟩ = c + 1 := by
        unfold famPoly; ring
      omega
    · have : famPoly k j c ⟨5, by decide⟩ - k * famPoly k j c ⟨6, by decide⟩ = c + 1 := by
        unfold famPoly; ring
      omega
  have s7 : orbit k (familyStart k j c) 7 = famPoly k j c ⟨7, by decide⟩ := by
    rw [orbit_succ, s6, hajariMap_of_odd p6]; unfold famPoly; ring
  have s8 : orbit k (familyStart k j c) 8 = famPoly k j c ⟨8, by decide⟩ := by
    rw [orbit_succ, s7]
    apply hajariMap_of_even_eq hk_pos p7
    · have : famPoly k j c ⟨7, by decide⟩ - k * famPoly k j c ⟨8, by decide⟩ = 2 * j - 1 := by
        unfold famPoly; ring
      omega
    · have : famPoly k j c ⟨7, by decide⟩ - k * famPoly k j c ⟨8, by decide⟩ = 2 * j - 1 := by
        unfold famPoly; ring
      omega
  have s9 : orbit k (familyStart k j c) 9 = famPoly k j c ⟨9, by decide⟩ := by
    rw [orbit_succ, s8, hajariMap_of_odd p8]; unfold famPoly; ring
  have s10 : orbit k (familyStart k j c) 10 = famPoly k j c ⟨10, by decide⟩ := by
    rw [orbit_succ, s9]
    apply hajariMap_of_even_eq hk_pos p9
    · have : famPoly k j c ⟨9, by decide⟩ - k * famPoly k j c ⟨10, by decide⟩ = k - 2 * c - 1 := by
        unfold famPoly; ring
      omega
    · have : famPoly k j c ⟨9, by decide⟩ - k * famPoly k j c ⟨10, by decide⟩ = k - 2 * c - 1 := by
        unfold famPoly; ring
      omega
  have s11 : orbit k (familyStart k j c) 11 = famPoly k j c ⟨11, by decide⟩ := by
    rw [orbit_succ, s10]
    apply hajariMap_of_even_eq hk_pos p10
    · have : famPoly k j c ⟨10, by decide⟩ - k * famPoly k j c ⟨11, by decide⟩ = 5 * j - 3 := by
        unfold famPoly; ring
      omega
    · have : famPoly k j c ⟨10, by decide⟩ - k * famPoly k j c ⟨11, by decide⟩ = 5 * j - 3 := by
        unfold famPoly; ring
      omega
  have s12 : orbit k (familyStart k j c) 12 = famPoly k j c ⟨12, by decide⟩ := by
    rw [orbit_succ, s11]
    apply hajariMap_of_even_eq hk_pos p11
    · have : famPoly k j c ⟨11, by decide⟩ - k * famPoly k j c ⟨12, by decide⟩ = 5 * c + 2 := by
        unfold famPoly; ring
      omega
    · have : famPoly k j c ⟨11, by decide⟩ - k * famPoly k j c ⟨12, by decide⟩ = 5 * c + 2 := by
        unfold famPoly; ring
      omega
  have s13 : orbit k (familyStart k j c) 13 = famPoly k j c ⟨13, by decide⟩ := by
    rw [orbit_succ, s12]
    apply hajariMap_of_even_eq hk_pos p12
    · have : famPoly k j c ⟨12, by decide⟩ - k * famPoly k j c ⟨13, by decide⟩ =
          2 * k + 3 - 9 * j := by
        unfold famPoly; ring
      omega
    · have : famPoly k j c ⟨12, by decide⟩ - k * famPoly k j c ⟨13, by decide⟩ =
          2 * k + 3 - 9 * j := by
        unfold famPoly; ring
      omega
  have s14 : orbit k (familyStart k j c) 14 = famPoly k j c ⟨14, by decide⟩ := by
    rw [orbit_succ, s13]
    apply hajariMap_of_even_eq hk_pos p13
    · have : famPoly k j c ⟨13, by decide⟩ - k * famPoly k j c ⟨14, by decide⟩ =
          k - 4 * c - 3 := by
        unfold famPoly; ring
      omega
    · have : famPoly k j c ⟨13, by decide⟩ - k * famPoly k j c ⟨14, by decide⟩ =
          k - 4 * c - 3 := by
        unfold famPoly; ring
      omega
  have s15 : orbit k (familyStart k j c) 15 = famPoly k j c ⟨15, by decide⟩ := by
    rw [orbit_succ, s14]
    apply hajariMap_of_even_eq hk_pos p14
    · have : famPoly k j c ⟨14, by decide⟩ - k * famPoly k j c ⟨15, by decide⟩ = 5 * j - 2 := by
        unfold famPoly; ring
      omega
    · have : famPoly k j c ⟨14, by decide⟩ - k * famPoly k j c ⟨15, by decide⟩ = 5 * j - 2 := by
        unfold famPoly; ring
      omega
  fin_cases n
  · exact s0
  · exact s1
  · exact s2
  · exact s3
  · exact s4
  · exact s5
  · exact s6
  · exact s7
  · exact s8
  · exact s9
  · exact s10
  · exact s11
  · exact s12
  · exact s13
  · exact s14
  · exact s15

/-- Every family member returns after 15 steps with parity word `OEOEOEOEOEEEEEE`. -/
theorem family_returns_and_parityWord {k j c : ℤ} (hp : IsFamilyParam k j c) :
    orbit k (familyStart k j c) 15 = familyStart k j c ∧
    parityWord k (familyStart k j c) 15 = word15 := by
  have h15 : orbit k (familyStart k j c) 15 = familyStart k j c := by
    rw [family_orbit_eq_famPoly hp ⟨15, by decide⟩, famPoly_fifteen]
  refine ⟨h15, ?_⟩
  have hP := famPoly_parities hp.1 hp.2.1 hp.2.2.2.1
  rcases hP with ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14⟩
  unfold parityWord word15
  have hrange : List.range 15 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] := rfl
  rw [hrange]
  simp only [List.map_cons, List.map_nil]
  rw [family_orbit_eq_famPoly hp ⟨0, by decide⟩, parityOf_of_odd p0,
      family_orbit_eq_famPoly hp ⟨1, by decide⟩, parityOf_of_even p1,
      family_orbit_eq_famPoly hp ⟨2, by decide⟩, parityOf_of_odd p2,
      family_orbit_eq_famPoly hp ⟨3, by decide⟩, parityOf_of_even p3,
      family_orbit_eq_famPoly hp ⟨4, by decide⟩, parityOf_of_odd p4,
      family_orbit_eq_famPoly hp ⟨5, by decide⟩, parityOf_of_even p5,
      family_orbit_eq_famPoly hp ⟨6, by decide⟩, parityOf_of_odd p6,
      family_orbit_eq_famPoly hp ⟨7, by decide⟩, parityOf_of_even p7,
      family_orbit_eq_famPoly hp ⟨8, by decide⟩, parityOf_of_odd p8,
      family_orbit_eq_famPoly hp ⟨9, by decide⟩, parityOf_of_even p9,
      family_orbit_eq_famPoly hp ⟨10, by decide⟩, parityOf_of_even p10,
      family_orbit_eq_famPoly hp ⟨11, by decide⟩, parityOf_of_even p11,
      family_orbit_eq_famPoly hp ⟨12, by decide⟩, parityOf_of_even p12,
      family_orbit_eq_famPoly hp ⟨13, by decide⟩, parityOf_of_even p13,
      family_orbit_eq_famPoly hp ⟨14, by decide⟩, parityOf_of_even p14]

/-! ## Section 3: Primitivity, Unique Strict Least Magnitude, and Pairwise Disjointness -/

/-- **Theorem 3, Part 2 (Primitivity):** Every family member generates a primitive 15-cycle. -/
theorem family_isPrimitiveCycle {k j c : ℤ} (hp : IsFamilyParam k j c) :
    IsPrimitiveCycle k (familyStart k j c) 15 := by
  have hP := famPoly_parities hp.1 hp.2.1 hp.2.2.2.1
  rcases hP with ⟨p0, p1, _, _, _, _, _, _, _, p9, p10, _, _, _, _⟩
  apply isPrimitiveCycle_15_of_parities (family_returns_and_parityWord hp).1
  · rw [family_orbit_eq_famPoly hp ⟨0, by decide⟩]; exact p0
  · rw [family_orbit_eq_famPoly hp ⟨1, by decide⟩]; exact p1
  · rw [family_orbit_eq_famPoly hp ⟨9, by decide⟩]; exact p9
  · rw [family_orbit_eq_famPoly hp ⟨10, by decide⟩]; exact p10

/-- No iterate of a family member ever enters any Matthews listed 3-cycle. -/
theorem family_not_onListedCycle {k j c : ℤ} (hp : IsFamilyParam k j c) (n : ℕ) :
    ¬ OnListedCycle k (orbit k (familyStart k j c) n) := by
  have hk15 : 15 ≤ k := isFamilyParam_k_ge_15 hp
  have hprim := family_isPrimitiveCycle hp
  have hmem := orbit_mem_cycleSet ⟨hprim.1, hprim.2.1⟩ n
  have hprim_n := (isPrimitiveCycle_of_mem_cycleSet hprim hmem).1
  exact not_onListedCycle_of_primitive_ne_three (by omega) hp.1 hprim_n (by decide)

/-- Every family starting point satisfies `x_0 < -2` (in fact `5 * x_0 ≤ -(14 * k + 3)`). -/
theorem familyStart_lt_neg_two {k j c : ℤ} (hp : IsFamilyParam k j c) :
    familyStart k j c < -2 := by
  have hk15 : 15 ≤ k := isFamilyParam_k_ge_15 hp
  have h5c : 5 * c + 3 ≤ k := le_trans (le_max_right _ _) hp.2.2.2.2.2.1
  have hj3 : 3 ≤ j := hp.2.2.1
  unfold familyStart
  nlinarith

/-- **Theorem 3, Part 2 (Unique Strict Least Magnitude):**
For every `1 ≤ n ≤ 14`, `|familyStart k j c| < |orbit k (familyStart k j c) n|`
(equivalently `orbit k (familyStart k j c) n < familyStart k j c < 0`). -/
theorem family_strict_min_abs {k j c : ℤ} (hp : IsFamilyParam k j c) :
    ∀ n, 0 < n → n < 15 → |familyStart k j c| < |orbit k (familyStart k j c) n| := by
  have hk15 : 15 ≤ k := isFamilyParam_k_ge_15 hp
  have hk3 : 3 ≤ k := by omega
  have hx0_neg : familyStart k j c < 0 := by linarith [familyStart_lt_neg_two hp]
  have hP := famPoly_parities hp.1 hp.2.1 hp.2.2.2.1
  rcases hP with ⟨p0, _, p2, _, p4, _, p6, _, p8, p9, p10, p11, p12, p13, p14⟩
  set x := familyStart k j c
  have h0_eq : orbit k x 0 = x := rfl
  have hodd0 : Odd (orbit k x 0) := by rw [family_orbit_eq_famPoly hp ⟨0, by decide⟩]; exact p0
  have hodd2 : Odd (orbit k x 2) := by rw [family_orbit_eq_famPoly hp ⟨2, by decide⟩]; exact p2
  have hodd4 : Odd (orbit k x 4) := by rw [family_orbit_eq_famPoly hp ⟨4, by decide⟩]; exact p4
  have hodd6 : Odd (orbit k x 6) := by rw [family_orbit_eq_famPoly hp ⟨6, by decide⟩]; exact p6
  have hodd8 : Odd (orbit k x 8) := by rw [family_orbit_eq_famPoly hp ⟨8, by decide⟩]; exact p8
  have hev9 : Even (orbit k x 9) := by rw [family_orbit_eq_famPoly hp ⟨9, by decide⟩]; exact p9
  have hev10 : Even (orbit k x 10) := by rw [family_orbit_eq_famPoly hp ⟨10, by decide⟩]; exact p10
  have hev11 : Even (orbit k x 11) := by rw [family_orbit_eq_famPoly hp ⟨11, by decide⟩]; exact p11
  have hev12 : Even (orbit k x 12) := by rw [family_orbit_eq_famPoly hp ⟨12, by decide⟩]; exact p12
  have hev13 : Even (orbit k x 13) := by rw [family_orbit_eq_famPoly hp ⟨13, by decide⟩]; exact p13
  have hev14 : Even (orbit k x 14) := by rw [family_orbit_eq_famPoly hp ⟨14, by decide⟩]; exact p14
  -- Climbing half: x_0 > x_2 > x_4 > x_6 > x_8 and x_{2m+1} < x_{2m}
  have c0 := hajariMap_odd_climb hk3 hp.1 hodd0 hx0_neg
  have h1_lt : orbit k x 1 < x := by simpa [orbit_succ, orbit_zero] using c0.1
  have h2_lt : orbit k x 2 < x := by simpa [orbit_succ, orbit_zero] using c0.2.2
  have c2 := hajariMap_odd_climb hk3 hp.1 hodd2 (lt_trans h2_lt hx0_neg)
  have h3_lt : orbit k x 3 < x := lt_trans (by simpa [orbit_succ] using c2.1) h2_lt
  have h4_lt : orbit k x 4 < x := lt_trans (by simpa [orbit_succ] using c2.2.2) h2_lt
  have c4 := hajariMap_odd_climb hk3 hp.1 hodd4 (lt_trans h4_lt hx0_neg)
  have h5_lt : orbit k x 5 < x := lt_trans (by simpa [orbit_succ] using c4.1) h4_lt
  have h6_lt : orbit k x 6 < x := lt_trans (by simpa [orbit_succ] using c4.2.2) h4_lt
  have c6 := hajariMap_odd_climb hk3 hp.1 hodd6 (lt_trans h6_lt hx0_neg)
  have h7_lt : orbit k x 7 < x := lt_trans (by simpa [orbit_succ] using c6.1) h6_lt
  have h8_lt : orbit k x 8 < x := lt_trans (by simpa [orbit_succ] using c6.2.2) h6_lt
  have c8 := hajariMap_odd_climb hk3 hp.1 hodd8 (lt_trans h8_lt hx0_neg)
  have h9_lt : orbit k x 9 < x := lt_trans (by simpa [orbit_succ] using c8.1) h8_lt
  -- Descending half: x_9 < x_10 < x_11 < x_12 < x_13 < x_14 < x_15 = x_0 < 0
  have hneg : ∀ m : ℕ, orbit k x m < 0 := orbit_neg_of_neg hk3 hx0_neg
  have d9  := (hajariMap_even_strict_descent hk3 hev9 (hneg 9)).1
  have d10 := (hajariMap_even_strict_descent hk3 hev10 (hneg 10)).1
  have d11 := (hajariMap_even_strict_descent hk3 hev11 (hneg 11)).1
  have d12 := (hajariMap_even_strict_descent hk3 hev12 (hneg 12)).1
  have d13 := (hajariMap_even_strict_descent hk3 hev13 (hneg 13)).1
  have d14 := (hajariMap_even_strict_descent hk3 hev14 (hneg 14)).1
  have h15_eq : orbit k x 15 = x := (family_returns_and_parityWord hp).1
  rw [← orbit_succ] at d9 d10 d11 d12 d13 d14
  rw [h15_eq] at d14
  have h14_lt : orbit k x 14 < x := d14
  have h13_lt : orbit k x 13 < x := lt_trans d13 h14_lt
  have h12_lt : orbit k x 12 < x := lt_trans d12 h13_lt
  have h11_lt : orbit k x 11 < x := lt_trans d11 h12_lt
  have h10_lt : orbit k x 10 < x := lt_trans d10 h11_lt
  intro n hn hlt
  have hlt_x : orbit k x n < x := by
    interval_cases n
    · exact h1_lt
    · exact h2_lt
    · exact h3_lt
    · exact h4_lt
    · exact h5_lt
    · exact h6_lt
    · exact h7_lt
    · exact h8_lt
    · exact h9_lt
    · exact h10_lt
    · exact h11_lt
    · exact h12_lt
    · exact h13_lt
    · exact h14_lt
  rw [abs_of_neg hx0_neg, abs_of_neg (lt_trans hlt_x hx0_neg)]
  omega

/-- Distinct valid parameter pairs `(j₁, c₁) ≠ (j₂, c₂)` give distinct starting points. -/
theorem familyStart_injective {k j₁ c₁ j₂ c₂ : ℤ}
    (hp₁ : IsFamilyParam k j₁ c₁) (hp₂ : IsFamilyParam k j₂ c₂)
    (hEq : familyStart k j₁ c₁ = familyStart k j₂ c₂) :
    j₁ = j₂ ∧ c₁ = c₂ := by
  have hk15 : 15 ≤ k := isFamilyParam_k_ge_15 hp₁
  have hc1_lo : 2 ≤ c₁ := hp₁.2.2.2.2.1
  have hc2_lo : 2 ≤ c₂ := hp₂.2.2.2.2.1
  have hc1_hi : 5 * c₁ + 3 ≤ k := le_trans (le_max_right _ _) hp₁.2.2.2.2.2.1
  have hc2_hi : 5 * c₂ + 3 ≤ k := le_trans (le_max_right _ _) hp₂.2.2.2.2.2.1
  unfold familyStart at hEq
  have hlin : k * (j₁ - j₂) = c₁ - c₂ := by linarith
  have hj : j₁ = j₂ := by nlinarith
  have hc : c₁ = c₂ := by subst hj; omega
  exact ⟨hj, hc⟩

/-- **Theorem 3, Part 2 (Pairwise Disjointness):** Distinct valid pairs `(j₁, c₁) ≠ (j₂, c₂)`
generate pairwise disjoint 15-cycles. -/
theorem family_pairwise_disjoint {k j₁ c₁ j₂ c₂ : ℤ}
    (hp₁ : IsFamilyParam k j₁ c₁) (hp₂ : IsFamilyParam k j₂ c₂)
    (hne : (j₁, c₁) ≠ (j₂, c₂)) :
    Disjoint (cycleSet k (familyStart k j₁ c₁) 15) (cycleSet k (familyStart k j₂ c₂) 15) := by
  apply disjoint_cycleSet_of_unique_min_abs
    (family_isPrimitiveCycle hp₁) (family_isPrimitiveCycle hp₂)
    (family_strict_min_abs hp₁) (family_strict_min_abs hp₂)
  intro hEq
  have ⟨hj, hc⟩ := familyStart_injective hp₁ hp₂ hEq
  exact hne (Prod.ext hj hc)

/-! ## Section 4: Exact Counting Formula `F(k)`, Coverage for Odd `k ≥ 15`, and Quadratic Growth -/

/-- Closed-form count of valid odd `j` parameters:
`J(k) = ⌊(k - 5) / 10⌋ - ⌈(k - 5) / 18⌉ + 1` (computed in exact integers via `(k - 5 + 17) / 18`). -/
def familyJCount (k : ℤ) : ℤ :=
  (k - 5) / 10 - (k + 12) / 18 + 1

/-- Closed-form count of valid even `c` parameters: `C(k) = ⌊(k - 3) / 10⌋`. -/
def familyCCount (k : ℤ) : ℤ :=
  (k - 3) / 10

/-- Closed-form total family count `F(k) = J(k) * C(k)` (Paper Eq. (3)). -/
def familyCountFormula (k : ℤ) : ℤ :=
  familyJCount k * familyCCount k

/-- Exact agreement between integer ceiling `(k + 12) / 18` and rational ceiling `⌈(k - 5 : ℚ)/18⌉`. -/
theorem int_ceil_sub5_div18 (k : ℤ) :
    (k + 12) / 18 = ⌈((k - 5 : ℚ) / 18)⌉ := by
  symm
  rw [Int.ceil_eq_iff]
  have h1 : (k + 12) % 18 ≥ 0 := Int.emod_nonneg _ (by decide)
  have h2 : (k + 12) % 18 < 18 := Int.emod_lt_of_pos _ (by decide)
  have h3 : 18 * ((k + 12) / 18) + (k + 12) % 18 = k + 12 := Int.mul_ediv_add_emod _ 18
  have hlo : (18 : ℚ) * (((k + 12) / 18 : ℤ) - 1) < (k - 5 : ℚ) := by
    exact_mod_cast (show 18 * ((k + 12) / 18 - 1) < k - 5 by omega)
  have hhi : (k - 5 : ℚ) ≤ (18 : ℚ) * ((k + 12) / 18 : ℤ) := by
    exact_mod_cast (show k - 5 ≤ 18 * ((k + 12) / 18) by omega)
  constructor
  · rw [lt_div_iff₀ (by norm_num : (0 : ℚ) < 18)]; linarith
  · rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 18)]; linarith

/-- Exact rational floor/ceiling form of `familyCountFormula` matching Paper Eq. (3) verbatim. -/
theorem familyCountFormula_eq_rat_floor_ceil (k : ℤ) :
    familyCountFormula k =
      (⌊((k - 5 : ℚ) / 10)⌋ - ⌈((k - 5 : ℚ) / 18)⌉ + 1) * ⌊((k - 3 : ℚ) / 10)⌋ := by
  unfold familyCountFormula familyJCount familyCCount
  have hf1 : (k - 5) / 10 = ⌊((k - 5 : ℚ) / 10)⌋ := by
    rw [← fdiv_eq_ediv_of_pos (by decide : (0 : ℤ) < 10),
        fdiv_eq_floor_rat (by decide : (0 : ℤ) < 10)]
    push_cast; rfl
  have hf2 : (k - 3) / 10 = ⌊((k - 3 : ℚ) / 10)⌋ := by
    rw [← fdiv_eq_ediv_of_pos (by decide : (0 : ℤ) < 10),
        fdiv_eq_floor_rat (by decide : (0 : ℤ) < 10)]
    push_cast; rfl
  rw [hf1, hf2, int_ceil_sub5_div18]

/-- Interval-gap coverage lemma (Paper Section 3): for every odd `j ≥ 3`, the gap between
consecutive `k`-windows `[5j, 9j - 4]` and `[5(j + 2), 9(j + 2) - 4]` is `14 - 4j ≤ 2`, so no
odd `k ≥ 15` is skipped. -/
theorem family_window_gap {j : ℤ} (hj : 3 ≤ j) :
    5 * (j + 2) - (9 * j - 4) ≤ 2 := by
  omega

/-- For every odd `k ≥ 15`, `familyJCount k ≥ 1`, `familyCCount k ≥ 1`, and
`familyCountFormula k ≥ 1`. -/
theorem familyCountFormula_pos {k : ℤ} (hk : 15 ≤ k) (hk_odd : Odd k) :
    1 ≤ familyJCount k ∧ 1 ≤ familyCCount k ∧ 1 ≤ familyCountFormula k := by
  rcases hk_odd with ⟨t, rfl⟩
  unfold familyCountFormula familyJCount familyCCount
  have hC : 1 ≤ (2 * t + 1 - 3) / 10 := by omega
  have hJ : 1 ≤ (2 * t + 1 - 5) / 10 - (2 * t + 1 + 12) / 18 + 1 := by omega
  exact ⟨hJ, hC, by nlinarith⟩

/-- The finite set of all valid family parameter pairs `(j, c)` for odd `k ≥ 15`. -/
def familyPairs (k : ℤ) : Finset (ℤ × ℤ) :=
  let mLo := ((k + 12) / 18).toNat
  let mHi := ((k - 5) / 10).toNat
  let uHi := ((k - 3) / 10).toNat
  ((Finset.Icc mLo mHi).image (fun m : ℕ => (2 * (m : ℤ) + 1))) ×ˢ
    ((Finset.Icc 1 uHi).image (fun u : ℕ => (2 * (u : ℤ))))

/-- Exact membership characterization of `familyPairs k` for every odd `k ≥ 15`. -/
theorem mem_familyPairs_iff {k j c : ℤ} (hk : 15 ≤ k) (hk_odd : Odd k) :
    (j, c) ∈ familyPairs k ↔ IsFamilyParam k j c := by
  unfold familyPairs IsFamilyParam
  simp only [Finset.mem_product, Finset.mem_image, Finset.mem_Icc]
  have hmLo_pos : 1 ≤ (k + 12) / 18 := by omega
  have hmHi_pos : 1 ≤ (k - 5) / 10 := by omega
  have huHi_pos : 1 ≤ (k - 3) / 10 := by omega
  constructor
  · rintro ⟨⟨m, ⟨hm1, hm2⟩, rfl⟩, ⟨u, ⟨hu1, hu2⟩, rfl⟩⟩
    have hm1_z : (k + 12) / 18 ≤ (m : ℤ) := by omega
    have hm2_z : (m : ℤ) ≤ (k - 5) / 10 := by omega
    have hu2_z : (u : ℤ) ≤ (k - 3) / 10 := by omega
    have h18 : k - 5 ≤ 18 * ((k + 12) / 18) := by omega
    have h10j : 10 * ((k - 5) / 10) ≤ k - 5 := by omega
    have h10c : 10 * ((k - 3) / 10) ≤ k - 3 := by omega
    refine ⟨hk_odd, ⟨m, rfl⟩, by omega, ⟨u, by ring⟩, by omega,
            max_le (by omega) (by omega), by omega⟩
  · rintro ⟨_, ⟨m, rfl⟩, hj3, ⟨u, rfl⟩, hc2, hmax, hhi⟩
    have h5j : 5 * (2 * m + 1) ≤ k := le_trans (le_max_left _ _) hmax
    have h5c : 5 * (u + u) + 3 ≤ k := le_trans (le_max_right _ _) hmax
    refine ⟨⟨m.toNat, ⟨by omega, by omega⟩, by omega⟩,
            ⟨u.toNat, ⟨by omega, by omega⟩, by omega⟩⟩

/-- **Exact Counting Formula (Theorem 3, Part 3, Paper Eq. (3)):**
For every odd `k ≥ 15`, `(familyPairs k).card = F(k) ≥ 1`. -/
theorem card_familyPairs {k : ℤ} (hk : 15 ≤ k) (hk_odd : Odd k) :
    ((familyPairs k).card : ℤ) = familyCountFormula k ∧
    ((familyPairs k).card : ℤ) =
      (⌊((k - 5 : ℚ) / 10)⌋ - ⌈((k - 5 : ℚ) / 18)⌉ + 1) * ⌊((k - 3 : ℚ) / 10)⌋ ∧
    1 ≤ (familyPairs k).card := by
  have hpos := familyCountFormula_pos hk hk_odd
  have hcard : ((familyPairs k).card : ℤ) = familyCountFormula k := by
    unfold familyPairs familyCountFormula familyJCount familyCCount
    rw [Finset.card_product]
    have hinj1 : Function.Injective (fun m : ℕ => (2 * (m : ℤ) + 1)) := by
      intro a b h; dsimp only at h; omega
    have hinj2 : Function.Injective (fun u : ℕ => (2 * (u : ℤ))) := by
      intro a b h; dsimp only at h; omega
    rw [Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2,
        Nat.card_Icc, Nat.card_Icc]
    have hmLo_nonneg : 0 ≤ (k + 12) / 18 := by omega
    have hmHi_ge : (k + 12) / 18 ≤ (k - 5) / 10 := by
      have := hpos.1
      unfold familyJCount at this
      omega
    have huHi_nonneg : 0 ≤ (k - 3) / 10 := by omega
    have h1 : ((((k - 5) / 10).toNat + 1 - ((k + 12) / 18).toNat : ℕ) : ℤ) =
        (k - 5) / 10 - (k + 12) / 18 + 1 := by omega
    have h2 : (((k - 3) / 10).toNat : ℤ) = (k - 3) / 10 := by omega
    push_cast
    rw [h1, h2]
  refine ⟨hcard, hcard.trans (familyCountFormula_eq_rat_floor_ceil k), by omega⟩

/-- **Explicit Linear Error Bounds for `F(k) = k^2 / 225 + O(k)`:**
For every odd `k ≥ 15`:
- Over `ℚ`: `|F(k) - k^2 / 225| ≤ (9 / 50) * k`
- Cleared of denominators in `ℤ`: `|225 * F(k) - k^2| ≤ 41 * k`. -/
theorem familyCount_quadratic_error {k : ℤ} (hk : 15 ≤ k) (hk_odd : Odd k) :
    |((familyPairs k).card : ℚ) - (k : ℚ) ^ 2 / 225| ≤ (9 / 50 : ℚ) * (k : ℚ) ∧
    |225 * ((familyPairs k).card : ℤ) - k ^ 2| ≤ 41 * k := by
  have hcard := (card_familyPairs hk hk_odd).1
  have hcard_q : ((familyPairs k).card : ℚ) = (familyCountFormula k : ℚ) := by
    exact_mod_cast hcard
  rw [hcard_q, hcard]
  unfold familyCountFormula familyJCount familyCCount
  set J : ℤ := (k - 5) / 10 - (k + 12) / 18 + 1
  set C : ℤ := (k - 3) / 10
  have hJ_lo : 4 * k - 110 ≤ 90 * J := by omega
  have hJ_hi : 90 * J ≤ 4 * k + 70 := by omega
  have hC_lo : k - 12 ≤ 10 * C := by omega
  have hC_hi : 10 * C ≤ k - 3 := by omega
  have hC_nonneg : 0 ≤ C := by omega
  have hdiff_q :
      |((J * C : ℤ) : ℚ) - (k : ℚ) ^ 2 / 225| ≤ (9 / 50 : ℚ) * (k : ℚ) := by
    have hJq_lo : (4 * (k : ℚ) - 110) / 90 ≤ (J : ℚ) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 90)]
      exact_mod_cast (show 4 * k - 110 ≤ J * 90 by linarith)
    have hJq_hi : (J : ℚ) ≤ (4 * (k : ℚ) + 70) / 90 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 90)]
      exact_mod_cast (show J * 90 ≤ 4 * k + 70 by linarith)
    have hCq_lo : ((k : ℚ) - 12) / 10 ≤ (C : ℚ) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 10)]
      exact_mod_cast (show k - 12 ≤ C * 10 by linarith)
    have hCq_hi : (C : ℚ) ≤ ((k : ℚ) - 3) / 10 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 10)]
      exact_mod_cast (show C * 10 ≤ k - 3 by linarith)
    have hCq_nonneg : (0 : ℚ) ≤ (C : ℚ) := by exact_mod_cast hC_nonneg
    have hk_q : (15 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    have hsplit : ((J * C : ℤ) : ℚ) - (k : ℚ) ^ 2 / 225 =
        ((J : ℚ) - 2 * (k : ℚ) / 45) * (C : ℚ) +
        (2 * (k : ℚ) / 45) * ((C : ℚ) - (k : ℚ) / 10) := by
      push_cast; ring
    rw [hsplit]
    have h1 : |(J : ℚ) - 2 * (k : ℚ) / 45| ≤ 11 / 9 := by
      rw [abs_le]; constructor <;> linarith
    have h2 : |(C : ℚ) - (k : ℚ) / 10| ≤ 12 / 10 := by
      rw [abs_le]; constructor <;> linarith
    have h2k_nonneg : (0 : ℚ) ≤ 2 * (k : ℚ) / 45 := by linarith
    calc
      |((J : ℚ) - 2 * (k : ℚ) / 45) * (C : ℚ) +
          (2 * (k : ℚ) / 45) * ((C : ℚ) - (k : ℚ) / 10)|
          ≤ |((J : ℚ) - 2 * (k : ℚ) / 45) * (C : ℚ)| +
            |(2 * (k : ℚ) / 45) * ((C : ℚ) - (k : ℚ) / 10)| := abs_add_le _ _
      _ = |(J : ℚ) - 2 * (k : ℚ) / 45| * (C : ℚ) +
            (2 * (k : ℚ) / 45) * |(C : ℚ) - (k : ℚ) / 10| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hCq_nonneg, abs_of_nonneg h2k_nonneg]
      _ ≤ (11 / 9) * ((k : ℚ) / 10) + (2 * (k : ℚ) / 45) * (12 / 10) := by
            have hC_le : (C : ℚ) ≤ (k : ℚ) / 10 := by linarith
            nlinarith
      _ ≤ (9 / 50 : ℚ) * (k : ℚ) := by linarith
  refine ⟨hdiff_q, ?_⟩
  have h225 : |((225 * (J * C) - k ^ 2 : ℤ) : ℚ)| ≤ ((41 * k : ℤ) : ℚ) := by
    have hmul : |225 * (((J * C : ℤ) : ℚ) - (k : ℚ) ^ 2 / 225)| ≤
        225 * ((9 / 50 : ℚ) * (k : ℚ)) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 225)]
      exact mul_le_mul_of_nonneg_left hdiff_q (by norm_num)
    have heq : 225 * (((J * C : ℤ) : ℚ) - (k : ℚ) ^ 2 / 225) =
        ((225 * (J * C) - k ^ 2 : ℤ) : ℚ) := by
      push_cast; ring
    rw [heq] at hmul
    have hk_q : (15 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    have hcast : ((41 * k : ℤ) : ℚ) = 41 * (k : ℚ) := by push_cast; ring
    linarith
  exact_mod_cast h225

/-- Asymptotic limit `F(k) / k^2 → 1 / 225` as odd `k → ∞` (epsilon-N form in `ℚ`). -/
theorem familyCount_asymptotic_ratio :
    ∀ ε : ℚ, 0 < ε → ∃ K : ℤ, ∀ k : ℤ, K ≤ k → Odd k →
      |((familyPairs k).card : ℚ) / (k : ℚ) ^ 2 - 1 / 225| < ε := by
  intro ε hε
  refine ⟨max 15 (⌈(1 : ℚ) / ε⌉ + 1), fun k hk hk_odd => ?_⟩
  have hk15 : 15 ≤ k := le_trans (le_max_left _ _) hk
  have hk_big : ⌈(1 : ℚ) / ε⌉ + 1 ≤ k := le_trans (le_max_right _ _) hk
  have hk_pos : (0 : ℚ) < (k : ℚ) := by
    have : (0 : ℤ) < k := by omega
    exact Int.cast_pos.mpr this
  have h1 : (1 : ℚ) / ε < (k : ℚ) := by
    have hceil : (1 : ℚ) / ε ≤ (⌈(1 : ℚ) / ε⌉ : ℚ) := Int.le_ceil _
    have hk_q : (⌈(1 : ℚ) / ε⌉ : ℚ) + 1 ≤ (k : ℚ) := by exact_mod_cast hk_big
    linarith
  have herr := (familyCount_quadratic_error hk15 hk_odd).1
  have hdiv : ((familyPairs k).card : ℚ) / (k : ℚ) ^ 2 - 1 / 225 =
      (((familyPairs k).card : ℚ) - (k : ℚ) ^ 2 / 225) / (k : ℚ) ^ 2 := by
    field_simp
  rw [hdiv, abs_div, abs_of_pos (sq_pos_of_pos hk_pos)]
  have hstep1 : |((familyPairs k).card : ℚ) - (k : ℚ) ^ 2 / 225| / (k : ℚ) ^ 2 ≤
      (9 / 50 : ℚ) / (k : ℚ) := by
    calc
      |((familyPairs k).card : ℚ) - (k : ℚ) ^ 2 / 225| / (k : ℚ) ^ 2
          ≤ ((9 / 50 : ℚ) * (k : ℚ)) / (k : ℚ) ^ 2 :=
            div_le_div_of_nonneg_right herr (le_of_lt (sq_pos_of_pos hk_pos))
      _ = (9 / 50 : ℚ) / (k : ℚ) := by field_simp
  have hstep2 : (9 / 50 : ℚ) / (k : ℚ) < 1 / (k : ℚ) := by
    apply div_lt_div_of_pos_right (by norm_num) hk_pos
  have hstep3 : 1 / (k : ℚ) < ε := by
    rw [div_lt_iff₀ hk_pos]
    rw [div_lt_iff₀ hε] at h1
    linarith
  linarith

/-- Selected exact values of `F(k)` from Paper Table 3 & Proposition 5:
`F(15) = 1, F(45) = 8, F(61) = 10, F(95) = 45, F(101) = 36, F(201) = 171, F(401) = 702,
F(1001) = 4356`. -/
theorem familyCount_selected_values :
    familyCountFormula 15 = 1 ∧
    familyCountFormula 45 = 8 ∧
    familyCountFormula 61 = 10 ∧
    familyCountFormula 95 = 45 ∧
    familyCountFormula 101 = 36 ∧
    familyCountFormula 201 = 171 ∧
    familyCountFormula 401 = 702 ∧
    familyCountFormula 1001 = 4356 := by
  decide

/-- **Universal Incompleteness of Matthews's List for Every Odd `k ≥ 13`:**
Combining Proposition 2 (`k = 13`) and Theorem 3 (`k ≥ 15`), for EVERY odd integer `k ≥ 13`,
there exists a negative odd integer `x < 0` generating a primitive 15-cycle of `t_k` whose orbit
never enters any Matthews listed 3-cycle. -/
theorem matthews_incomplete_all_odd_ge_13 {k : ℤ} (hk : 13 ≤ k) (hk_odd : Odd k) :
    ∃ x : ℤ, x < 0 ∧ IsPrimitiveCycle k x 15 ∧ ∀ n : ℕ, ¬ OnListedCycle k (orbit k x n) := by
  by_cases h13 : k = 13
  · subst h13
    exact k13_refutes_matthews
  · have hk15 : 15 ≤ k := by
      rcases hk_odd with ⟨m, rfl⟩
      omega
    have hcard_pos : 0 < (familyPairs k).card := by
      have := (card_familyPairs hk15 hk_odd).2.2
      omega
    rcases Finset.card_pos.mp hcard_pos with ⟨⟨j, c⟩, hmem⟩
    have hp : IsFamilyParam k j c := (mem_familyPairs_iff hk15 hk_odd).mp hmem
    refine ⟨familyStart k j c, by linarith [familyStart_lt_neg_two hp],
            family_isPrimitiveCycle hp, family_not_onListedCycle hp⟩

/-- **Theorem 3 (`thm_family`, bundled):** Complete formalization of all three parts of
Theorem 3 of the paper. -/
theorem thm_family :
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
      |((familyPairs k).card : ℚ) - (k : ℚ) ^ 2 / 225| ≤ (9 / 50 : ℚ) * (k : ℚ)) := by
  refine ⟨fun k j c hk hk1 hj hc => allTenCarryValues_iff_isFamilyParam hk hk1 hj hc,
          fun k j c hp =>
            ⟨family_orbit_eq_famPoly hp, family_isPrimitiveCycle hp,
             (family_returns_and_parityWord hp).2, family_strict_min_abs hp,
             family_not_onListedCycle hp⟩,
          fun k j₁ c₁ j₂ c₂ hp₁ hp₂ hne => family_pairwise_disjoint hp₁ hp₂ hne,
          fun k hk hk_odd =>
            ⟨(card_familyPairs hk hk_odd).2.1, (card_familyPairs hk hk_odd).2.2,
             (familyCount_quadratic_error hk hk_odd).1⟩⟩

end Hajari15Cycles
