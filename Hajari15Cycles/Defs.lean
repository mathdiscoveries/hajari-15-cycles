/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Rat.Floor
public import Mathlib.Logic.Function.Iterate

import Mathlib.Tactic.ByContra
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.WLOG

/-!
# Core Definitions, Floor-Division Fidelity, Cycles, and Open Questions for `Hajari15Cycles`

Formalizes the foundational definitions for *The 15-step loops of Hajari's maps*
(`hajari-15-cycles`):

1. **Faithful Hajari map `hajariMap` (`t_k : ℤ → ℤ`):** sends odd `x` to `(k^2 - 1) * x` and even
   `x` to mathematical floor division `Int.fdiv x k = ⌊x / k⌋` (rounding toward `-∞`).
2. **Floor-division fidelity lemmas:** exact equivalence with `Int.ediv` for `k > 0`, exact
   Euclidean-remainder characterization `Int.fdiv x k = q ↔ 0 ≤ x - k * q ∧ x - k * q < k`,
   equivalence with rational floor `⌊(x : ℚ) / (k : ℚ)⌋`, and sanity checks (`⌊-5544/13⌋ = -427`,
   `⌊-418/13⌋ = -33`, `⌊-7/2⌋ = -4`, `⌊7/2⌋ = 3`).
3. **Orbits, primitive cycles, cycle sets, parity words, and monotonicity:** climbing and descending
   strict magnitude lemmas, disjointness from unique strict minimum magnitude, and period-divisor
   ruling via parity words.
4. **Open questions (Conjecture 7):** stated faithfully as `Prop` without claiming proofs.
-/

@[expose] public section

namespace Hajari15Cycles

/-! ## Section 1: Hajari's Map and Floor-Division Fidelity -/

/-- Hajari's map `t_k : ℤ → ℤ`: multiplies odd integers by `k^2 - 1` and takes the mathematical
floor quotient `⌊x / k⌋` (`Int.fdiv x k`, rounding toward `-∞`) on even integers. -/
def hajariMap (k x : ℤ) : ℤ :=
  if x % 2 ≠ 0 then (k ^ 2 - 1) * x else Int.fdiv x k

theorem hajariMap_def (k x : ℤ) :
    hajariMap k x = if x % 2 ≠ 0 then (k ^ 2 - 1) * x else Int.fdiv x k := rfl

/-- For `k > 0`, mathematical floor division `Int.fdiv x k` agrees identically with Lean's
Euclidean integer division `x / k` (`Int.ediv x k`). -/
theorem fdiv_eq_ediv_of_pos {x k : ℤ} (hk : 0 < k) :
    Int.fdiv x k = x / k :=
  Int.fdiv_eq_ediv_of_nonneg x (le_of_lt hk)

/-- Exact Euclidean-remainder characterization of floor division (Paper Eq. (2)):
for `k > 0`, `⌊x / k⌋ = q` iff `0 ≤ x - k * q < k`. -/
theorem fdiv_eq_iff_of_pos {x k q : ℤ} (hk : 0 < k) :
    Int.fdiv x k = q ↔ 0 ≤ x - k * q ∧ x - k * q < k := by
  rw [fdiv_eq_ediv_of_pos hk]
  constructor
  · rintro rfl
    have hmod_nonneg : 0 ≤ x % k := Int.emod_nonneg x (ne_of_gt hk)
    have hmod_lt : x % k < k := Int.emod_lt_of_pos x hk
    have hdiv : k * (x / k) + x % k = x := Int.mul_ediv_add_emod x k
    omega
  · rintro ⟨hlo, hhi⟩
    have hmod_nonneg : 0 ≤ x % k := Int.emod_nonneg x (ne_of_gt hk)
    have hmod_lt : x % k < k := Int.emod_lt_of_pos x hk
    have hdiv : k * (x / k) + x % k = x := Int.mul_ediv_add_emod x k
    have hdiff : k * (x / k - q) = (x - k * q) - x % k := by linarith
    have h1 : k * (x / k - q) < k := by omega
    have h2 : -k < k * (x / k - q) := by omega
    have h3 : x / k - q < 1 := by nlinarith
    have h4 : -1 < x / k - q := by nlinarith
    omega

/-- Floor division in `ℤ` agrees identically with the rational floor `⌊(x : ℚ) / (k : ℚ)⌋`
for every `k > 0`. -/
theorem fdiv_eq_floor_rat {x k : ℤ} (hk : 0 < k) :
    Int.fdiv x k = ⌊(x : ℚ) / (k : ℚ)⌋ := by
  have hk_q : (0 : ℚ) < (k : ℚ) := Int.cast_pos.mpr hk
  symm
  rw [Int.floor_eq_iff]
  have hchar := (fdiv_eq_iff_of_pos (x := x) (k := k) (q := Int.fdiv x k) hk).mp rfl
  have hlo_q : (k : ℚ) * (Int.fdiv x k : ℚ) ≤ (x : ℚ) := by
    exact_mod_cast (show k * Int.fdiv x k ≤ x by omega)
  have hhi_q : (x : ℚ) < (k : ℚ) * ((Int.fdiv x k : ℚ) + 1) := by
    exact_mod_cast (show x < k * (Int.fdiv x k + 1) by nlinarith)
  constructor
  · rw [le_div_iff₀ hk_q]
    linarith
  · rw [div_lt_iff₀ hk_q]
    linarith

/-- Floor-division carry shift rule: for `k > 0`, `⌊(Q * k + R) / k⌋ = Q + m` iff
`m * k ≤ R < (m + 1) * k`. -/
theorem fdiv_linear_add_eq_iff {k Q R m : ℤ} (hk : 0 < k) :
    Int.fdiv (Q * k + R) k = Q + m ↔ m * k ≤ R ∧ R < (m + 1) * k := by
  rw [fdiv_eq_iff_of_pos hk]
  constructor <;> intro h <;> constructor <;> nlinarith

/-- Paper Section 2 floor-division sanity witnesses (rounding toward `-∞`, not toward `0`). -/
theorem fdiv_sanity_neg_5544_13 : Int.fdiv (-5544) 13 = -427 := rfl
theorem fdiv_sanity_neg_418_13 : Int.fdiv (-418) 13 = -33 := rfl
theorem fdiv_sanity_neg_7_2 : Int.fdiv (-7) 2 = -4 := rfl
theorem fdiv_sanity_pos_7_2 : Int.fdiv 7 2 = 3 := rfl

/-! ## Section 2: Branch Lemmas and Monotonicity of `hajariMap` -/

theorem mod_two_ne_zero_iff_odd (x : ℤ) : x % 2 ≠ 0 ↔ Odd x := by
  rw [Int.odd_iff]
  omega

theorem mod_two_eq_zero_iff_even (x : ℤ) : x % 2 = 0 ↔ Even x := by
  rw [Int.even_iff]

theorem hajariMap_of_odd {k x : ℤ} (hx : Odd x) :
    hajariMap k x = (k ^ 2 - 1) * x := by
  unfold hajariMap
  have h : x % 2 ≠ 0 := (mod_two_ne_zero_iff_odd x).mpr hx
  simp [h]

theorem hajariMap_of_even {k x : ℤ} (hx : Even x) :
    hajariMap k x = Int.fdiv x k := by
  unfold hajariMap
  have h : x % 2 = 0 := (mod_two_eq_zero_iff_even x).mpr hx
  simp [h]

theorem hajariMap_of_even_eq_ediv {k x : ℤ} (hk : 0 < k) (hx : Even x) :
    hajariMap k x = x / k := by
  rw [hajariMap_of_even hx, fdiv_eq_ediv_of_pos hk]

theorem hajariMap_of_even_eq {k x q : ℤ} (hk : 0 < k) (hx : Even x)
    (hlo : 0 ≤ x - k * q) (hhi : x - k * q < k) :
    hajariMap k x = q := by
  rw [hajariMap_of_even hx, fdiv_eq_iff_of_pos hk]
  exact ⟨hlo, hhi⟩

theorem hajariMap_zero (k : ℤ) : hajariMap k 0 = 0 := by
  unfold hajariMap
  simp [Int.fdiv]

theorem fdiv_neg_of_neg {k x : ℤ} (hk : 0 < k) (hx : x < 0) :
    Int.fdiv x k < 0 := by
  have h := (fdiv_eq_iff_of_pos (x := x) (k := k) (q := Int.fdiv x k) hk).mp rfl
  by_contra hge
  push Not at hge
  have : 0 ≤ k * Int.fdiv x k := mul_nonneg (le_of_lt hk) hge
  omega

theorem hajariMap_neg_of_neg {k x : ℤ} (hk : 3 ≤ k) (hx : x < 0) :
    hajariMap k x < 0 := by
  unfold hajariMap
  split_ifs
  · have h8 : 8 ≤ k ^ 2 - 1 := by nlinarith
    nlinarith
  · exact fdiv_neg_of_neg (by omega) hx

/-- Strict descent on negative even integers: for `k ≥ 3` and every even `y < 0` (hence `y ≤ -2`),
`y < ⌊y / k⌋ < 0`, so `0 < |t_k(y)| < |y|`. -/
theorem fdiv_strict_descent {k y : ℤ} (hk : 3 ≤ k) (hy : y ≤ -2) :
    y < Int.fdiv y k ∧ Int.fdiv y k < 0 := by
  have hk_pos : 0 < k := by omega
  have hchar := (fdiv_eq_iff_of_pos (x := y) (k := k) (q := Int.fdiv y k) hk_pos).mp rfl
  refine ⟨?_, fdiv_neg_of_neg hk_pos (by omega)⟩
  nlinarith

theorem hajariMap_even_strict_descent {k y : ℤ} (hk : 3 ≤ k) (hy_even : Even y) (hy_neg : y < 0) :
    y < hajariMap k y ∧ hajariMap k y < 0 := by
  rw [hajariMap_of_even hy_even]
  rcases hy_even with ⟨t, rfl⟩
  exact fdiv_strict_descent hk (by omega)

theorem hajariMap_even_abs_lt {k y : ℤ} (hk : 3 ≤ k) (hy_even : Even y) (hy_neg : y < 0) :
    |hajariMap k y| < |y| := by
  have ⟨h1, h2⟩ := hajariMap_even_strict_descent hk hy_even hy_neg
  rw [abs_of_neg h2, abs_of_neg hy_neg]
  omega

/-- Strict climb on odd-then-even pairs for negative starts: for odd `k ≥ 3` and negative odd `x`,
`t_k(x) < x < 0` and `t_k(t_k(x)) < x < 0` (so both `|t_k(x)| > |x|` and `|t_k(t_k(x))| > |x|`). -/
theorem hajariMap_odd_climb {k x : ℤ} (hk : 3 ≤ k) (hk_odd : Odd k)
    (hx_odd : Odd x) (hx_neg : x < 0) :
    hajariMap k x < x ∧ Even (hajariMap k x) ∧ hajariMap k (hajariMap k x) < x := by
  have hx1 : hajariMap k x = (k ^ 2 - 1) * x := hajariMap_of_odd hx_odd
  have hk2_even : Even (k ^ 2 - 1) := by
    rcases hk_odd with ⟨m, rfl⟩
    refine ⟨2 * m ^ 2 + 2 * m, ?_⟩
    ring
  have hx1_even : Even (hajariMap k x) := by
    rw [hx1]
    exact hk2_even.mul_right x
  have hx1_lt : hajariMap k x < x := by
    rw [hx1]
    have h8 : 8 ≤ k ^ 2 - 1 := by nlinarith
    nlinarith
  refine ⟨hx1_lt, hx1_even, ?_⟩
  rw [hajariMap_of_even hx1_even, hx1]
  have hk_pos : 0 < k := by omega
  have hchar := (fdiv_eq_iff_of_pos (x := (k ^ 2 - 1) * x) (k := k)
    (q := Int.fdiv ((k ^ 2 - 1) * x) k) hk_pos).mp rfl
  have hk2_gt : k < k ^ 2 - 1 := by nlinarith
  nlinarith

/-! ## Section 3: Orbits, Primitive Cycles, Cycle Sets, and Parity Words -/

/-- The `n`-th iterate `t_k^[n](x)`. -/
def orbit (k x : ℤ) (n : ℕ) : ℤ :=
  (hajariMap k)^[n] x

theorem orbit_zero (k x : ℤ) : orbit k x 0 = x := rfl

theorem orbit_succ (k x : ℤ) (n : ℕ) :
    orbit k x (n + 1) = hajariMap k (orbit k x n) :=
  Function.iterate_succ_apply' (hajariMap k) n x

theorem orbit_add (k x : ℤ) (m n : ℕ) :
    orbit k x (m + n) = orbit k (orbit k x m) n := by
  unfold orbit
  rw [add_comm, Function.iterate_add_apply]

theorem orbit_neg_of_neg {k x : ℤ} (hk : 3 ≤ k) (hx : x < 0) (n : ℕ) :
    orbit k x n < 0 := by
  induction n with
  | zero => exact hx
  | succ m ih =>
    rw [orbit_succ]
    exact hajariMap_neg_of_neg hk ih

/-- `x` lies on a (not necessarily primitive) cycle of length `L > 0` under `t_k`. -/
def IsCycle (k x : ℤ) (L : ℕ) : Prop :=
  0 < L ∧ orbit k x L = x

/-- `x` generates a primitive cycle (least period `L > 0`) under `t_k`. -/
def IsPrimitiveCycle (k x : ℤ) (L : ℕ) : Prop :=
  0 < L ∧ orbit k x L = x ∧ ∀ n, 0 < n → n < L → orbit k x n ≠ x

/-- The set of points visited by a cycle of length `L` starting at `x`. -/
def cycleSet (k x : ℤ) (L : ℕ) : Set ℤ :=
  {y | ∃ n < L, orbit k x n = y}

theorem mem_cycleSet_self {k x : ℤ} {L : ℕ} (hL : 0 < L) :
    x ∈ cycleSet k x L :=
  ⟨0, hL, rfl⟩

theorem orbit_mod_eq {k x : ℤ} {L : ℕ} (hc : IsCycle k x L) (n : ℕ) :
    orbit k x n = orbit k x (n % L) := by
  rcases hc with ⟨hL, hret⟩
  have hmul : ∀ q : ℕ, orbit k x (q * L) = x := by
    intro q
    induction q with
    | zero => simp [orbit_zero]
    | succ q ih =>
      rw [Nat.succ_mul, orbit_add, ih, hret]
  have hdiv : n = (n / L) * L + n % L := by
    have := Nat.div_add_mod n L
    linarith
  conv_lhs => rw [hdiv, orbit_add, hmul]

theorem orbit_mem_cycleSet {k x : ℤ} {L : ℕ} (hc : IsCycle k x L) (n : ℕ) :
    orbit k x n ∈ cycleSet k x L :=
  ⟨n % L, Nat.mod_lt n hc.1, (orbit_mod_eq hc n).symm⟩

/-- Equivalence between `IsPrimitiveCycle` and the paper's definition ("`x_L = x_0` with
`x_0, ..., x_{L-1}` pairwise distinct"). -/
theorem isPrimitiveCycle_iff_pairwise_distinct {k x : ℤ} {L : ℕ} :
    IsPrimitiveCycle k x L ↔
      0 < L ∧ orbit k x L = x ∧
        ∀ i j, i < L → j < L → orbit k x i = orbit k x j → i = j := by
  constructor
  · rintro ⟨hL, hret, hmin⟩
    refine ⟨hL, hret, fun i j hi hj hij => ?_⟩
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this j i hj hi hij.symm (Ne.symm hne) (by omega)
    have hsub : orbit k x (j - i) = x := by
      have h1 : orbit k x (i + (L - i)) = orbit k x (j + (L - i)) := by
        rw [orbit_add, orbit_add, hij]
      have h2 : i + (L - i) = L := by omega
      have h3 : j + (L - i) = L + (j - i) := by omega
      rw [h2, h3, orbit_add, hret] at h1
      exact h1.symm
    exact hmin (j - i) (by omega) (by omega) hsub
  · rintro ⟨hL, hret, hinj⟩
    refine ⟨hL, hret, fun n hn hlt hEq => ?_⟩
    have := hinj n 0 hlt hL (by simpa [orbit_zero] using hEq)
    omega

/-- Any period `L` of `x` is divisible by its primitive period `d`. -/
theorem primitive_period_dvd {k x : ℤ} {d L : ℕ}
    (hprim : IsPrimitiveCycle k x d) (hret : orbit k x L = x) :
    d ∣ L := by
  rcases hprim with ⟨hd, hdret, hmin⟩
  have hmod : orbit k x (L % d) = x := by
    rw [← orbit_mod_eq ⟨hd, hdret⟩ L, hret]
  have hlt : L % d < d := Nat.mod_lt L hd
  have hzero : L % d = 0 := by
    by_contra hne
    exact hmin (L % d) (by omega) hlt hmod
  exact Nat.dvd_of_mod_eq_zero hzero

/-- Every element of a primitive `L`-cycle also generates a primitive `L`-cycle with the same
`cycleSet`. -/
theorem isPrimitiveCycle_of_mem_cycleSet {k x y : ℤ} {L : ℕ}
    (hprim : IsPrimitiveCycle k x L) (hy : y ∈ cycleSet k x L) :
    IsPrimitiveCycle k y L ∧ cycleSet k y L = cycleSet k x L := by
  rcases hy with ⟨m, hm, rfl⟩
  have hc : IsCycle k x L := ⟨hprim.1, hprim.2.1⟩
  have hy_ret : orbit k (orbit k x m) L = orbit k x m := by
    rw [← orbit_add, add_comm, orbit_add, hprim.2.1]
  have hy_prim : IsPrimitiveCycle k (orbit k x m) L := by
    refine ⟨hprim.1, hy_ret, fun n hn hlt hEq => ?_⟩
    rw [← orbit_add] at hEq
    have h1 : orbit k x (m + n + (L - m)) = orbit k x (m + (L - m)) := by
      calc
        orbit k x (m + n + (L - m)) = orbit k (orbit k x (m + n)) (L - m) :=
          orbit_add k x (m + n) (L - m)
        _ = orbit k (orbit k x m) (L - m) := by rw [hEq]
        _ = orbit k x (m + (L - m)) := (orbit_add k x m (L - m)).symm
    have h2 : m + n + (L - m) = L + n := by omega
    have h3 : m + (L - m) = L := by omega
    rw [h2, h3, orbit_add, hprim.2.1] at h1
    exact hprim.2.2 n hn hlt h1
  refine ⟨hy_prim, ?_⟩
  ext z
  constructor
  · rintro ⟨n, _, rfl⟩
    rw [← orbit_add]
    exact orbit_mem_cycleSet hc (m + n)
  · rintro ⟨n, _, rfl⟩
    refine ⟨(n + L - m) % L, Nat.mod_lt _ hprim.1, ?_⟩
    rw [← orbit_mod_eq ⟨hprim.1, hy_ret⟩ (n + L - m), ← orbit_add]
    have hstep : m + (n + L - m) = n + L := by omega
    rw [hstep, add_comm, orbit_add, hprim.2.1]

/-- Two primitive cycles that share any element have the same primitive length and identical
`cycleSet`. -/
theorem primitive_cycles_eq_of_mem {k x₁ x₂ z : ℤ} {L₁ L₂ : ℕ}
    (h₁ : IsPrimitiveCycle k x₁ L₁) (h₂ : IsPrimitiveCycle k x₂ L₂)
    (hz₁ : z ∈ cycleSet k x₁ L₁) (hz₂ : z ∈ cycleSet k x₂ L₂) :
    L₁ = L₂ ∧ cycleSet k x₁ L₁ = cycleSet k x₂ L₂ := by
  have ⟨hz_prim₁, hset₁⟩ := isPrimitiveCycle_of_mem_cycleSet h₁ hz₁
  have ⟨hz_prim₂, hset₂⟩ := isPrimitiveCycle_of_mem_cycleSet h₂ hz₂
  have hdvd₁ : L₁ ∣ L₂ := primitive_period_dvd hz_prim₁ hz_prim₂.2.1
  have hdvd₂ : L₂ ∣ L₁ := primitive_period_dvd hz_prim₂ hz_prim₁.2.1
  have hLeq : L₁ = L₂ := Nat.dvd_antisymm hdvd₁ hdvd₂
  exact ⟨hLeq, by rw [← hset₁, hLeq, hset₂]⟩

/-- Primitive cycles of distinct lengths are disjoint. -/
theorem disjoint_cycleSet_of_period_ne {k x₁ x₂ : ℤ} {L₁ L₂ : ℕ}
    (h₁ : IsPrimitiveCycle k x₁ L₁) (h₂ : IsPrimitiveCycle k x₂ L₂)
    (hne : L₁ ≠ L₂) :
    Disjoint (cycleSet k x₁ L₁) (cycleSet k x₂ L₂) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  exact hne (primitive_cycles_eq_of_mem h₁ h₂ hz₁ hz₂).1

/-- If `x₁` and `x₂` are each the unique element of strictly smallest absolute value on their
respective primitive cycles and `x₁ ≠ x₂`, then their cycles are disjoint. -/
theorem disjoint_cycleSet_of_unique_min_abs {k x₁ x₂ : ℤ} {L₁ L₂ : ℕ}
    (h₁ : IsPrimitiveCycle k x₁ L₁) (h₂ : IsPrimitiveCycle k x₂ L₂)
    (hmin₁ : ∀ n, 0 < n → n < L₁ → |x₁| < |orbit k x₁ n|)
    (hmin₂ : ∀ n, 0 < n → n < L₂ → |x₂| < |orbit k x₂ n|)
    (hne : x₁ ≠ x₂) :
    Disjoint (cycleSet k x₁ L₁) (cycleSet k x₂ L₂) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  have ⟨_, hset⟩ := primitive_cycles_eq_of_mem h₁ h₂ hz₁ hz₂
  have hx₁_in₂ : x₁ ∈ cycleSet k x₂ L₂ := hset ▸ mem_cycleSet_self h₁.1
  have hx₂_in₁ : x₂ ∈ cycleSet k x₁ L₁ := hset.symm ▸ mem_cycleSet_self h₂.1
  rcases hx₁_in₂ with ⟨n₂, hn₂, hn₂_eq⟩
  rcases hx₂_in₁ with ⟨n₁, hn₁, hn₁_eq⟩
  have hn₂_pos : 0 < n₂ := by
    by_contra h0
    have : n₂ = 0 := by omega
    subst this
    exact hne hn₂_eq.symm
  have hn₁_pos : 0 < n₁ := by
    by_contra h0
    have : n₁ = 0 := by omega
    subst this
    exact hne hn₁_eq
  have hlt₁ : |x₁| < |x₂| := hn₁_eq ▸ hmin₁ n₁ hn₁_pos hn₁
  have hlt₂ : |x₂| < |x₁| := hn₂_eq ▸ hmin₂ n₂ hn₂_pos hn₂
  omega

/-- Parity symbol along an orbit: `O` for odd (multiply by `k^2 - 1`), `E` for even (floor div `k`). -/
inductive Parity where
  | O
  | E
  deriving DecidableEq, Repr

/-- Parity of an integer as `Parity.O` or `Parity.E`. -/
def parityOf (x : ℤ) : Parity :=
  if x % 2 ≠ 0 then Parity.O else Parity.E

theorem parityOf_of_odd {x : ℤ} (hx : Odd x) : parityOf x = Parity.O := by
  unfold parityOf
  have h : x % 2 ≠ 0 := (mod_two_ne_zero_iff_odd x).mpr hx
  simp [h]

theorem parityOf_of_even {x : ℤ} (hx : Even x) : parityOf x = Parity.E := by
  unfold parityOf
  have h : x % 2 = 0 := (mod_two_eq_zero_iff_even x).mpr hx
  simp [h]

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

/-- Primitivity criterion for period `15`: if `orbit k x 15 = x` and the parity word matches
`OEOEOEOEOEEEEEE` (specifically `x_0` odd while `x_1, x_9, x_10` are even), then the primitive
period is `15`. -/
theorem isPrimitiveCycle_15_of_parities {k x : ℤ}
    (hret : orbit k x 15 = x)
    (h0 : Odd (orbit k x 0))
    (h1 : Even (orbit k x 1))
    (h9 : Even (orbit k x 9))
    (h10 : Even (orbit k x 10)) :
    IsPrimitiveCycle k x 15 := by
  refine ⟨by decide, hret, fun n hn hlt hEq => ?_⟩
  have hmul : ∀ m : ℕ, orbit k x (m * n) = x := by
    intro m
    induction m with
    | zero => simp [orbit_zero]
    | succ m ih =>
      rw [Nat.succ_mul, orbit_add, ih, hEq]
  have hdvd : ∃ d, d ∣ 15 ∧ d < 15 ∧ 0 < d ∧ orbit k x d = x := by
    refine ⟨Nat.gcd n 15, Nat.gcd_dvd_right n 15, ?_, Nat.gcd_pos_of_pos_left 15 hn, ?_⟩
    · exact lt_of_le_of_lt (Nat.gcd_le_left 15 hn) hlt
    · -- Use Bezout via modular reduction: smallest positive period divides both `n` and `15`.
      have hex : ∃ d, 0 < d ∧ orbit k x d = x := ⟨n, hn, hEq⟩
      let d := Nat.find hex
      have hd_spec : 0 < d ∧ orbit k x d = x := Nat.find_spec hex
      have hd_prim : IsPrimitiveCycle k x d := by
        refine ⟨hd_spec.1, hd_spec.2, fun m hm hmlt hmEq => ?_⟩
        exact Nat.find_min hex hmlt ⟨hm, hmEq⟩
      have hd_n : d ∣ n := primitive_period_dvd hd_prim hEq
      have hd_15 : d ∣ 15 := primitive_period_dvd hd_prim hret
      have hd_gcd : d ∣ Nat.gcd n 15 := Nat.dvd_gcd hd_n hd_15
      rcases hd_gcd with ⟨q, hq⟩
      rw [hq, mul_comm]
      have hdmul : ∀ r : ℕ, orbit k x (r * d) = x := by
        intro r
        induction r with
        | zero => simp [orbit_zero]
        | succ r ih => rw [Nat.succ_mul, orbit_add, ih, hd_spec.2]
      exact hdmul q
  rcases hdvd with ⟨d, hd15, hdlt, hdpos, hdEq⟩
  have hd_cases : d = 1 ∨ d = 3 ∨ d = 5 := by
    rcases hd15 with ⟨q, hq⟩
    have : d ≤ 15 := by omega
    interval_cases d <;> omega
  have hdmul : ∀ m : ℕ, orbit k x (m * d) = x := by
    intro m
    induction m with
    | zero => simp [orbit_zero]
    | succ m ih => rw [Nat.succ_mul, orbit_add, ih, hdEq]
  have hodd_x : Odd x := by simpa [orbit_zero] using h0
  rcases hd_cases with rfl | rfl | rfl
  · have : orbit k x 1 = x := hdEq
    rw [this] at h1
    exact Int.not_odd_iff_even.mpr h1 hodd_x
  · have : orbit k x 9 = x := hdmul 3
    rw [this] at h9
    exact Int.not_odd_iff_even.mpr h9 hodd_x
  · have : orbit k x 10 = x := hdmul 2
    rw [this] at h10
    exact Int.not_odd_iff_even.mpr h10 hodd_x

/-! ## Section 4: Odd and Even Step Counts Along a Cycle -/

/-- Number of odd steps `a` along the first `L` states of the orbit from `x`. -/
def oddCount (k x : ℤ) (L : ℕ) : ℕ :=
  ((Finset.range L).filter (fun n => orbit k x n % 2 ≠ 0)).card

/-- Number of even steps `b` along the first `L` states of the orbit from `x`. -/
def evenCount (k x : ℤ) (L : ℕ) : ℕ :=
  ((Finset.range L).filter (fun n => orbit k x n % 2 = 0)).card

theorem oddCount_add_evenCount (k x : ℤ) (L : ℕ) :
    oddCount k x L + evenCount k x L = L := by
  unfold oddCount evenCount
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.range L) (p := fun n => orbit k x n % 2 ≠ 0)
  simp only [not_not, Finset.card_range] at h
  exact h

/-! ## Section 5: Open Questions (Conjecture 7, Stated Faithfully, Not Claimed Proved) -/

/-- Matthews's listed starting point `-(k * i + 2 * s)`. -/
def matthewsStart (k i s : ℤ) : ℤ :=
  -(k * i + 2 * s)

/-- Matthews's parameter domain for odd `k ≥ 3`: `1 ≤ i ≤ k - 2` odd and `0 ≤ s ≤ (k - 1)/2`. -/
def IsMatthewsParam (k i s : ℤ) : Prop :=
  Odd i ∧ 1 ≤ i ∧ i ≤ k - 2 ∧ 0 ≤ s ∧ 2 * s ≤ k - 1

/-- `x` lies on one of Matthews's listed 3-cycles for modulus `k`. -/
def OnListedCycle (k x : ℤ) : Prop :=
  ∃ i s, IsMatthewsParam k i s ∧ x ∈ cycleSet k (matthewsStart k i s) 3

/-- **Open Question 1 (Conjecture 7(1)):** Every nonzero primitive cycle of `t_k` (odd `k ≥ 3`)
satisfies `b = 2a` (hence has length divisible by `3`). Stated faithfully; NOT claimed proved. -/
def ConjectureLengthDiv3 : Prop :=
  ∀ k x : ℤ, Odd k → 3 ≤ k → x ≠ 0 → ∀ L : ℕ, IsPrimitiveCycle k x L →
    evenCount k x L = 2 * oddCount k x L

/-- **Open Question 2 (Conjecture 7(2)):** For every odd `k ≥ 3`, the number of pairwise disjoint
unlisted negative primitive cycles of `t_k` is finite and bounded by `C * k^2` for a universal
constant `C`. Stated faithfully; NOT claimed proved. -/
def ConjectureGrowthUpper : Prop :=
  ∃ C : ℕ, ∀ k : ℤ, Odd k → 3 ≤ k →
    ∃ S : Finset ℤ, (S.card : ℤ) ≤ (C : ℤ) * k ^ 2 ∧
      ∀ x : ℤ, ∀ L : ℕ, x < 0 → IsPrimitiveCycle k x L → ¬ OnListedCycle k x →
        ∃ y ∈ S, y ∈ cycleSet k x L

/-- **Open Question 3 (Conjecture 7(3), Matthews's completeness restricted to `k ≤ 11`):**
For `k ∈ {3, 5, 7, 9, 11}`, every negative primitive cycle of `t_k` (including any hypothetical
`b < 2a` cycle) belongs to Matthews's list. Stated faithfully; NOT claimed proved. -/
def ConjectureMatthewsSmallK : Prop :=
  ∀ k : ℤ, k ∈ ({3, 5, 7, 9, 11} : Finset ℤ) →
    ∀ x : ℤ, ∀ L : ℕ, x < 0 → IsPrimitiveCycle k x L → OnListedCycle k x

/-- **Hajari's Positive-Start Question (MathOverflow 378293):** for every odd `k ≥ 3` and every
positive integer `x > 0`, the orbit of `x` under `t_k` eventually reaches `0`.
Stated faithfully; NOT claimed proved. -/
def HajariPositiveConjecture : Prop :=
  ∀ k x : ℤ, Odd k → 3 ≤ k → 0 < x → ∃ n : ℕ, orbit k x n = 0

end Hajari15Cycles
