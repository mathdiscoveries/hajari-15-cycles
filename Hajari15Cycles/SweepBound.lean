/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Hajari15Cycles.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proposition 4: Magnitude Bound for Balanced and Contracting Negative Cycles

Formalizes Proposition 4 (`prop:sweep-bound`) and its odd-element strengthening for
*The 15-step loops of Hajari's maps* (`hajari-15-cycles`):

1. **Proposition 4 (`prop_sweep_bound`):** For every odd `k ≥ 3`, every negative cycle of `t_k`
   with `a ≥ 1` odd steps and `b ≥ 2 * a` even steps contains an even negative element `y` with
   `|y| < 2 * (k - 1) * k^2` (hence `y ∈ [-2(k - 1)k^2, -1]`).
   Proved via pure rational telescoping around the cycle and the exact elementary identity
   `(2k^2 + 1)^2 * (k^2 - 1) = 4k^6 - 3k^2 - 1 < 4k^6 = (2k^2)^2 * k^2`.
2. **Odd-Element Strengthening (`prop_sweep_bound_odd`):** Every such cycle also contains an
   **odd** negative element `z` with `|z| < 2 * (k - 1) * k` (obtained by iterating floor division
   from `y`, which strictly decreases `|·|` while even until landing on an odd element `z` with
   `-2(k - 1)k < z < 0`). This sharpens the sweep domain by a factor of `k` and powers our
   pure-kernel exhaustive classifications for small moduli.
-/

@[expose] public section

namespace Hajari15Cycles

open scoped BigOperators

/-! ## Section 1: Telescoping Product Around Any Negative Cycle -/

/-- Monotonicity of finite products of nonnegative rationals. -/
private theorem rat_prod_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f g : ι → ℚ) (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hle a (Finset.mem_insert_self a s)
    have hps : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
    have hih : (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
         (fun i hi => hle i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hih hps (le_trans hfa hga)

/-- Telescoping product of `u (n + 1) / u n` over `Finset.range L` equals `u L / u 0`. -/
theorem prod_div_telescope {u : ℕ → ℚ} (L : ℕ) (hpos : ∀ n ≤ L, u n ≠ 0) :
    (∏ n ∈ Finset.range L, u (n + 1) / u n) = u L / u 0 := by
  induction L with
  | zero =>
    simp [div_self (hpos 0 (le_refl 0))]
  | succ m ih =>
    rw [Finset.prod_range_succ, ih (fun n hn => hpos n (Nat.le_succ_of_le hn))]
    have hm0 : u m ≠ 0 := hpos m (Nat.le_succ m)
    field_simp [hm0]

/-- Ratio `|t_k(z)| / |z|` on an odd negative step equals `k^2 - 1`. -/
theorem step_ratio_odd {k z : ℤ} (hz_odd : Odd z) (hz_neg : z < 0) :
    ((-(hajariMap k z) : ℤ) : ℚ) / ((-(z : ℤ) : ℤ) : ℚ) = ((k ^ 2 - 1 : ℤ) : ℚ) := by
  rw [hajariMap_of_odd hz_odd]
  have hz_ne : ((-(z : ℤ) : ℤ) : ℚ) ≠ 0 := by
    have : 0 < -z := by omega
    exact ne_of_gt (Int.cast_pos.mpr this)
  rw [div_eq_iff hz_ne]
  push_cast
  ring

/-- Ratio `|t_k(y)| / |y|` on an even negative step is at most `(1 / k) * (1 + (k - 1) / M)`
whenever `0 < M ≤ -y`. -/
theorem step_ratio_even_le {k y M : ℤ} (hk : 3 ≤ k) (hy_even : Even y) (hy_neg : y < 0)
    (hM_pos : 0 < M) (hM_le : M ≤ -y) :
    ((-(hajariMap k y) : ℤ) : ℚ) / ((-(y : ℤ) : ℤ) : ℚ) ≤
      (1 / (k : ℚ)) * (1 + ((k - 1 : ℤ) : ℚ) / (M : ℚ)) := by
  have hk_pos : 0 < k := by omega
  have hk_q : (0 : ℚ) < (k : ℚ) := Int.cast_pos.mpr hk_pos
  have hM_q : (0 : ℚ) < (M : ℚ) := Int.cast_pos.mpr hM_pos
  have hy_q : (0 : ℚ) < ((-(y : ℤ) : ℤ) : ℚ) := Int.cast_pos.mpr (by omega)
  have hM_le_q : (M : ℚ) ≤ ((-(y : ℤ) : ℤ) : ℚ) := by exact_mod_cast hM_le
  rw [hajariMap_of_even hy_even]
  set q := Int.fdiv y k
  set r := y - k * q
  have hchar := (fdiv_eq_iff_of_pos (x := y) (k := k) (q := q) hk_pos).mp rfl
  have hr_le : r ≤ k - 1 := by omega
  have hq_eq : (-q) * k = (-y) + r := by linarith
  have hq_q : ((-(q : ℤ) : ℤ) : ℚ) = (((-y : ℤ) : ℚ) + (r : ℚ)) / (k : ℚ) := by
    rw [eq_div_iff (ne_of_gt hk_q)]
    exact_mod_cast hq_eq
  have hratio : ((-(q : ℤ) : ℤ) : ℚ) / ((-(y : ℤ) : ℤ) : ℚ) =
      (1 / (k : ℚ)) * (1 + (r : ℚ) / ((-(y : ℤ) : ℤ) : ℚ)) := by
    rw [hq_q]
    field_simp [ne_of_gt hk_q, ne_of_gt hy_q]
  rw [hratio]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hr_nonneg : (0 : ℚ) ≤ (r : ℚ) := by exact_mod_cast (show (0 : ℤ) ≤ r by omega)
  have hr_le_q : (r : ℚ) ≤ ((k - 1 : ℤ) : ℚ) := by exact_mod_cast hr_le
  have hfrac : (r : ℚ) / ((-(y : ℤ) : ℤ) : ℚ) ≤ ((k - 1 : ℤ) : ℚ) / (M : ℚ) := by
    calc
      (r : ℚ) / ((-(y : ℤ) : ℤ) : ℚ) ≤ (r : ℚ) / (M : ℚ) :=
        div_le_div_of_nonneg_left hr_nonneg hM_q hM_le_q
      _ ≤ ((k - 1 : ℤ) : ℚ) / (M : ℚ) :=
        div_le_div_of_nonneg_right hr_le_q (le_of_lt hM_q)
  linarith

/-! ## Section 2: Elementary Rational Inequality and Proof of Proposition 4 -/

/-- Key algebraic inequality replacing `Real.log`: for every `k ≥ 3`,
`((2k^2 + 1) / (2k^2))^2 < k^2 / (k^2 - 1)` because
`(2k^2 + 1)^2 * (k^2 - 1) = 4k^6 - 3k^2 - 1 < 4k^6 = (2k^2)^2 * k^2`. -/
theorem base_sq_lt_ratio {k : ℤ} (hk : 3 ≤ k) :
    ((2 * (k : ℚ) ^ 2 + 1) / (2 * (k : ℚ) ^ 2)) ^ 2 <
      (k : ℚ) ^ 2 / ((k : ℚ) ^ 2 - 1) := by
  have hk_q : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hd1 : (0 : ℚ) < (2 * (k : ℚ) ^ 2) ^ 2 := by positivity
  have hd2 : (0 : ℚ) < (k : ℚ) ^ 2 - 1 := by nlinarith
  rw [div_pow, div_lt_div_iff₀ hd1 hd2]
  have hpoly : (2 * (k : ℚ) ^ 2 + 1) ^ 2 * ((k : ℚ) ^ 2 - 1) =
      (2 * (k : ℚ) ^ 2) ^ 2 * (k : ℚ) ^ 2 - (3 * (k : ℚ) ^ 2 + 1) := by ring
  nlinarith

/-- **Proposition 4 (`prop_sweep_bound`):**
For every odd `k ≥ 3` (in fact every `k ≥ 3`), every negative cycle of `t_k` with `a ≥ 1` odd
steps and `b ≥ 2 * a` even steps contains an even negative element `y` with
`|y| < 2 * (k - 1) * k^2` (so `-2 * (k - 1) * k^2 < y < 0`). -/
theorem prop_sweep_bound {k x : ℤ} {L : ℕ}
    (hk : 3 ≤ k)
    (hx_neg : x < 0)
    (hcyc : IsCycle k x L)
    (ha : 1 ≤ oddCount k x L)
    (hb : 2 * oddCount k x L ≤ evenCount k x L) :
    ∃ n < L, Even (orbit k x n) ∧ orbit k x n < 0 ∧ |orbit k x n| < 2 * (k - 1) * k ^ 2 := by
  have hneg : ∀ n : ℕ, orbit k x n < 0 := orbit_neg_of_neg hk hx_neg
  set O := (Finset.range L).filter (fun n => orbit k x n % 2 ≠ 0)
  set E := (Finset.range L).filter (fun n => orbit k x n % 2 = 0)
  have hE_nonempty : E.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hEmpty
    have : E.card = 0 := by rw [hEmpty]; simp
    have hE_card : E.card = evenCount k x L := rfl
    omega
  -- Pick the index `n₀ ∈ E` minimizing `-(orbit k x n)` over `E`.
  obtain ⟨n₀, hn₀_mem, hn₀_min⟩ :=
    E.exists_min_image (fun n => -(orbit k x n)) hE_nonempty
  set M : ℤ := -(orbit k x n₀)
  have hn₀_lt : n₀ < L := Finset.mem_range.mp (Finset.mem_filter.mp hn₀_mem).1
  have hn₀_even : Even (orbit k x n₀) :=
    (mod_two_eq_zero_iff_even _).mp (Finset.mem_filter.mp hn₀_mem).2
  have hn₀_neg : orbit k x n₀ < 0 := hneg n₀
  have hM_pos : 0 < M := by omega
  refine ⟨n₀, hn₀_lt, hn₀_even, hn₀_neg, ?_⟩
  rw [abs_of_neg hn₀_neg]
  change M < 2 * (k - 1) * k ^ 2
  by_contra hM_ge
  push Not at hM_ge
  -- Compute telescoping product = 1
  set u : ℕ → ℚ := fun n => ((-(orbit k x n) : ℤ) : ℚ)
  have hu_pos : ∀ n : ℕ, 0 < u n := fun n => Int.cast_pos.mpr (by linarith [hneg n])
  have htel : (∏ n ∈ Finset.range L, u (n + 1) / u n) = 1 := by
    rw [prod_div_telescope L (fun n _ => ne_of_gt (hu_pos n))]
    have hL_eq : u L = u 0 := by
      simp only [u, hcyc.2, orbit_zero]
    rw [hL_eq, div_self (ne_of_gt (hu_pos 0))]
  -- Split the product over O and E
  have hsplit : (∏ n ∈ Finset.range L, u (n + 1) / u n) =
      (∏ n ∈ O, u (n + 1) / u n) * (∏ n ∈ E, u (n + 1) / u n) := by
    have h := Finset.prod_filter_mul_prod_filter_not
      (s := Finset.range L) (p := fun n => orbit k x n % 2 ≠ 0) (f := fun n => u (n + 1) / u n)
    simp only [not_not] at h
    exact h.symm
  -- Evaluate product over O
  have hprod_O : (∏ n ∈ O, u (n + 1) / u n) = ((k ^ 2 - 1 : ℤ) : ℚ) ^ O.card := by
    calc
      (∏ n ∈ O, u (n + 1) / u n) = ∏ _n ∈ O, ((k ^ 2 - 1 : ℤ) : ℚ) := by
        apply Finset.prod_congr rfl
        intro n hn
        have hodd : Odd (orbit k x n) :=
          (mod_two_ne_zero_iff_odd _).mp (Finset.mem_filter.mp hn).2
        simp only [u, orbit_succ]
        exact step_ratio_odd hodd (hneg n)
      _ = ((k ^ 2 - 1 : ℤ) : ℚ) ^ O.card := Finset.prod_const _
  -- Bound product over E
  have hprod_E :
      (∏ n ∈ E, u (n + 1) / u n) ≤
        ((1 / (k : ℚ)) * (1 + ((k - 1 : ℤ) : ℚ) / (M : ℚ))) ^ E.card := by
    calc
      (∏ n ∈ E, u (n + 1) / u n)
          ≤ ∏ _n ∈ E, ((1 / (k : ℚ)) * (1 + ((k - 1 : ℤ) : ℚ) / (M : ℚ))) := by
            apply rat_prod_le_prod
            · intro n _
              exact le_of_lt (div_pos (hu_pos (n + 1)) (hu_pos n))
            · intro n hn
              have hev : Even (orbit k x n) :=
                (mod_two_eq_zero_iff_even _).mp (Finset.mem_filter.mp hn).2
              have hle : M ≤ -(orbit k x n) := hn₀_min n hn
              simp only [u, orbit_succ]
              exact step_ratio_even_le hk hev (hneg n) hM_pos hle
      _ = ((1 / (k : ℚ)) * (1 + ((k - 1 : ℤ) : ℚ) / (M : ℚ))) ^ E.card :=
            Finset.prod_const _
  -- Combine into `1 ≤ (k^2 - 1)^a * k^(-b) * (1 + (k - 1)/M)^b`
  have hk_q : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hk_q_pos : (0 : ℚ) < (k : ℚ) := by linarith
  have hk1_nonneg : (0 : ℚ) ≤ ((k - 1 : ℤ) : ℚ) := by
    exact_mod_cast (show (0 : ℤ) ≤ k - 1 by omega)
  have hM_pos_q : (0 : ℚ) < (M : ℚ) := Int.cast_pos.mpr hM_pos
  have hk2_pos : (0 : ℚ) < ((k ^ 2 - 1 : ℤ) : ℚ) := by
    have : (0 : ℤ) < k ^ 2 - 1 := by nlinarith
    exact Int.cast_pos.mpr this
  have hk2m1_pos : (0 : ℚ) < (k : ℚ) ^ 2 - 1 := by nlinarith
  have hone_le :
      (1 : ℚ) ≤ ((k ^ 2 - 1 : ℤ) : ℚ) ^ O.card *
        ((1 / (k : ℚ)) * (1 + ((k - 1 : ℤ) : ℚ) / (M : ℚ))) ^ E.card := by
    calc
      (1 : ℚ) = ∏ n ∈ Finset.range L, u (n + 1) / u n := htel.symm
      _ = (∏ n ∈ O, u (n + 1) / u n) * (∏ n ∈ E, u (n + 1) / u n) := hsplit
      _ = ((k ^ 2 - 1 : ℤ) : ℚ) ^ O.card * (∏ n ∈ E, u (n + 1) / u n) := by rw [hprod_O]
      _ ≤ ((k ^ 2 - 1 : ℤ) : ℚ) ^ O.card *
            ((1 / (k : ℚ)) * (1 + ((k - 1 : ℤ) : ℚ) / (M : ℚ))) ^ E.card :=
          mul_le_mul_of_nonneg_left hprod_E (pow_nonneg (le_of_lt hk2_pos) _)
  -- Since `M ≥ 2 (k - 1) k^2`, we have `1 + (k - 1)/M ≤ (2k^2 + 1) / (2k^2)`.
  have hM_q : (2 * ((k : ℚ) - 1) * (k : ℚ) ^ 2) ≤ (M : ℚ) := by exact_mod_cast hM_ge
  have hbase_le :
      1 + ((k - 1 : ℤ) : ℚ) / (M : ℚ) ≤ (2 * (k : ℚ) ^ 2 + 1) / (2 * (k : ℚ) ^ 2) := by
    have hfrac : ((k - 1 : ℤ) : ℚ) / (M : ℚ) ≤ 1 / (2 * (k : ℚ) ^ 2) := by
      push_cast
      rw [div_le_div_iff₀ hM_pos_q (by positivity)]
      nlinarith
    have hrhs : (2 * (k : ℚ) ^ 2 + 1) / (2 * (k : ℚ) ^ 2) = 1 + 1 / (2 * (k : ℚ) ^ 2) := by
      field_simp
    linarith
  set B : ℚ := (2 * (k : ℚ) ^ 2 + 1) / (2 * (k : ℚ) ^ 2)
  have hB_pos : 0 < B := by positivity
  have hstep_nonneg : 0 ≤ (1 / (k : ℚ)) * (1 + ((k - 1 : ℤ) : ℚ) / (M : ℚ)) := by positivity
  have hstep_le :
      (1 / (k : ℚ)) * (1 + ((k - 1 : ℤ) : ℚ) / (M : ℚ)) ≤ (1 / (k : ℚ)) * B :=
    mul_le_mul_of_nonneg_left hbase_le (by positivity)
  have h1_le_B :
      (1 : ℚ) ≤ ((k ^ 2 - 1 : ℤ) : ℚ) ^ O.card * ((1 / (k : ℚ)) * B) ^ E.card := by
    calc
      (1 : ℚ) ≤ ((k ^ 2 - 1 : ℤ) : ℚ) ^ O.card *
          ((1 / (k : ℚ)) * (1 + ((k - 1 : ℤ) : ℚ) / (M : ℚ))) ^ E.card := hone_le
      _ ≤ ((k ^ 2 - 1 : ℤ) : ℚ) ^ O.card * ((1 / (k : ℚ)) * B) ^ E.card := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg (le_of_lt hk2_pos) _)
          exact pow_le_pow_left₀ hstep_nonneg hstep_le _
  -- Write `E.card = 2 * O.card + d` and show the RHS is strictly `< 1`.
  set a := O.card
  set d := E.card - 2 * a
  have hE_eq : E.card = 2 * a + d := by
    have hO_card : O.card = oddCount k x L := rfl
    have hE_card : E.card = evenCount k x L := rfl
    omega
  have ha_pos : 1 ≤ a := ha
  have hB2_lt : ((k : ℚ) ^ 2 - 1) * ((1 / (k : ℚ)) * B) ^ 2 < 1 := by
    have hsq : B ^ 2 < (k : ℚ) ^ 2 / ((k : ℚ) ^ 2 - 1) := base_sq_lt_ratio hk
    have hk2p : (0 : ℚ) < (k : ℚ) ^ 2 := by positivity
    rw [lt_div_iff₀ hk2m1_pos] at hsq
    have hrew : ((k : ℚ) ^ 2 - 1) * ((1 / (k : ℚ)) * B) ^ 2 =
        (B ^ 2 * ((k : ℚ) ^ 2 - 1)) / (k : ℚ) ^ 2 := by ring
    rw [hrew, div_lt_one hk2p]
    exact hsq
  have hB1_le : (1 / (k : ℚ)) * B ≤ 1 := by
    have h1 : (1 / (k : ℚ)) * B = (2 * (k : ℚ) ^ 2 + 1) / (2 * (k : ℚ) ^ 3) := by
      dsimp only [B]; field_simp
    rw [h1, div_le_one (by positivity)]
    nlinarith
  have hprod_lt :
      ((k ^ 2 - 1 : ℤ) : ℚ) ^ a * ((1 / (k : ℚ)) * B) ^ E.card < 1 := by
    have hrew :
        ((k ^ 2 - 1 : ℤ) : ℚ) ^ a * ((1 / (k : ℚ)) * B) ^ E.card =
          (((k : ℚ) ^ 2 - 1) * ((1 / (k : ℚ)) * B) ^ 2) ^ a *
            ((1 / (k : ℚ)) * B) ^ d := by
      push_cast
      rw [hE_eq, pow_add, pow_mul, ← mul_assoc, ← mul_pow]
    rw [hrew]
    have hbase2_nonneg : 0 ≤ ((k : ℚ) ^ 2 - 1) * ((1 / (k : ℚ)) * B) ^ 2 := by positivity
    have hpow_a : (((k : ℚ) ^ 2 - 1) * ((1 / (k : ℚ)) * B) ^ 2) ^ a < 1 := by
      calc
        (((k : ℚ) ^ 2 - 1) * ((1 / (k : ℚ)) * B) ^ 2) ^ a
            < 1 ^ a := pow_lt_pow_left₀ hB2_lt hbase2_nonneg (by omega)
        _ = 1 := one_pow a
    have hpow_a_nonneg : 0 ≤ (((k : ℚ) ^ 2 - 1) * ((1 / (k : ℚ)) * B) ^ 2) ^ a := by positivity
    have hpow_d : ((1 / (k : ℚ)) * B) ^ d ≤ 1 := by
      calc
        ((1 / (k : ℚ)) * B) ^ d ≤ 1 ^ d := pow_le_pow_left₀ (by positivity) hB1_le d
        _ = 1 := one_pow d
    have hpow_d_nonneg : 0 ≤ ((1 / (k : ℚ)) * B) ^ d := by positivity
    nlinarith
  linarith

/-! ## Section 3: Odd-Element Strengthening (`|z| < 2 * (k - 1) * k`) -/

/-- Stepping forward from any negative cycle element `w` in `[-2(k - 1)k, -1]` reaches an odd
element `z` on the same cycle with `-2(k - 1)k < z < 0` (so `|z| < 2(k - 1)k`). -/
private theorem descent_to_bounded_odd {k x : ℤ} {L : ℕ}
    (hk : 3 ≤ k) (hcyc : IsCycle k x L) :
    ∀ m : ℕ, ∀ w : ℤ, w ∈ cycleSet k x L →
      -2 * (k - 1) * k ≤ w → w < 0 → (-w).toNat = m →
      ∃ z ∈ cycleSet k x L, Odd z ∧ z < 0 ∧ |z| < 2 * (k - 1) * k := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro w hw hlo hneg hm
    by_cases hodd : Odd w
    · refine ⟨w, hw, hodd, hneg, ?_⟩
      have hne : w ≠ -2 * (k - 1) * k := by
        intro hEq
        have hev : Even w := by
          rw [hEq]
          exact ⟨-(k - 1) * k, by ring⟩
        exact Int.not_odd_iff_even.mpr hev hodd
      rw [abs_of_neg hneg]
      have hstrict : -2 * (k - 1) * k < w := lt_of_le_of_ne hlo hne.symm
      linarith
    · have hev : Even w := Int.not_odd_iff_even.mp hodd
      have hdesc := hajariMap_even_strict_descent hk hev hneg
      rcases hw with ⟨n, _, rfl⟩
      have hw'_mem : hajariMap k (orbit k x n) ∈ cycleSet k x L := by
        rw [← orbit_succ]
        exact orbit_mem_cycleSet hcyc (n + 1)
      have hm' : (-(hajariMap k (orbit k x n))).toNat < m := by omega
      exact ih (-(hajariMap k (orbit k x n))).toNat hm' (hajariMap k (orbit k x n))
        hw'_mem (le_trans hlo (le_of_lt hdesc.1)) hdesc.2 rfl

/-- **Odd-Element Strengthening of Proposition 4 (`prop_sweep_bound_odd`):**
Every negative cycle of `t_k` (`k ≥ 3`) with `a ≥ 1` odd steps and `b ≥ 2 * a` even steps
contains an **odd** negative element `z` with `|z| < 2 * (k - 1) * k`. -/
theorem prop_sweep_bound_odd {k x : ℤ} {L : ℕ}
    (hk : 3 ≤ k)
    (hx_neg : x < 0)
    (hcyc : IsCycle k x L)
    (ha : 1 ≤ oddCount k x L)
    (hb : 2 * oddCount k x L ≤ evenCount k x L) :
    ∃ z ∈ cycleSet k x L, Odd z ∧ z < 0 ∧ |z| < 2 * (k - 1) * k := by
  obtain ⟨n, _, hev, hneg, habs⟩ := prop_sweep_bound hk hx_neg hcyc ha hb
  set y := orbit k x n
  have hy_ge : -2 * (k - 1) * k ^ 2 < y := by
    rw [abs_of_neg hneg] at habs
    linarith
  set w := hajariMap k y
  have hw_mem : w ∈ cycleSet k x L := by
    change hajariMap k (orbit k x n) ∈ cycleSet k x L
    rw [← orbit_succ]
    exact orbit_mem_cycleSet hcyc (n + 1)
  have hw_neg : w < 0 := (hajariMap_even_strict_descent hk hev hneg).2
  have hw_lo : -2 * (k - 1) * k ≤ w := by
    change -2 * (k - 1) * k ≤ hajariMap k y
    rw [hajariMap_of_even hev]
    have hchar := (fdiv_eq_iff_of_pos (x := y) (k := k) (q := Int.fdiv y k) (by omega)).mp rfl
    nlinarith
  exact descent_to_bounded_odd hk hcyc (-w).toNat w hw_mem hw_lo hw_neg rfl

end Hajari15Cycles
