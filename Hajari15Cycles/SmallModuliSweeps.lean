/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Hajari15Cycles.Defs
public import Hajari15Cycles.ListedCycles
public import Hajari15Cycles.CounterexampleK13
public import Hajari15Cycles.SweepBound

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Pure-Kernel Exhaustive Classification of Negative `b ≥ 2a` Cycles for `k ∈ {3, 5, 7, 9, 11, 13, 15}`

Combines Proposition 4's odd-element bound (`|z| < 2 * (k - 1) * k`) with strong induction on
magnitude and a logarithmic-recursion-depth pure-`Nat` kernel reflection checker (using only
standard kernel reduction under default limits) to prove unconditionally in Lean 4's pure kernel:

- `E(3) = 0`: every negative `b ≥ 2a` cycle of `t_3` is one of Matthews's `2` listed 3-cycles.
- `E(5) = 0`: every negative `b ≥ 2a` cycle of `t_5` is one of Matthews's `6` listed 3-cycles.
- `E(7) = 0`: every negative `b ≥ 2a` cycle of `t_7` is one of Matthews's `12` listed 3-cycles.
- `E(9) = 0`: every negative `b ≥ 2a` cycle of `t_9` is one of Matthews's `20` listed 3-cycles.
- `E(11) = 0`: every negative `b ≥ 2a` cycle of `t_11` is one of Matthews's `30` listed 3-cycles.
- `E(13) = 1`: every negative `b ≥ 2a` cycle of `t_13` is either one of Matthews's `42` listed
  3-cycles OR the unique unlisted 15-cycle through `-33`.
- `E(15) = 1`: every negative `b ≥ 2a` cycle of `t_15` is either one of Matthews's `56` listed
  3-cycles OR the unique unlisted 15-cycle through `-43`.

In particular, `k = 13` is proved in pure-kernel Lean 4 to be the exact smallest odd modulus at
which Matthews's completeness claim fails for `b ≥ 2a` negative cycles.
-/

@[expose] public section

namespace Hajari15Cycles

/-! ## Section 1: Pure `Nat` Mirror of `hajariMap` on Negative Integers -/

/-- Exact magnitude transition of `hajariMap k` on negative integers `-(n : ℤ)`:
- odd `n`: `n ↦ (k^2 - 1) * n`
- even `n`: `n ↦ ⌈n / k⌉ = (n + k - 1) / k`. -/
def negStep (k n : ℕ) : ℕ :=
  if n % 2 ≠ 0 then (k ^ 2 - 1) * n else (n + k - 1) / k

/-- Exact correspondence between `hajariMap k (-(n : ℤ))` and `-(negStep k n : ℤ)` for `k > 0`. -/
theorem hajariMap_neg_nat {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    hajariMap (k : ℤ) (-(n : ℤ)) = -(negStep k n : ℤ) := by
  unfold negStep
  by_cases hodd : n % 2 ≠ 0
  · simp only [hodd, ne_eq, not_false_eq_true, ↓reduceIte]
    have hodd_z : Odd (-(n : ℤ)) := by
      rw [Int.odd_iff]
      omega
    rw [hajariMap_of_odd hodd_z]
    have hk2 : 1 ≤ k ^ 2 := by nlinarith
    push_cast [Nat.cast_sub hk2]
    ring
  · simp only [hodd, ↓reduceIte]
    have hev_z : Even (-(n : ℤ)) := by
      rw [Int.even_iff]
      omega
    have h1 : k * ((n + k - 1) / k) + (n + k - 1) % k = n + k - 1 := Nat.div_add_mod _ k
    have h2 : (n + k - 1) % k < k := Nat.mod_lt _ (by omega)
    have h1z : (k : ℤ) * (((n + k - 1) / k : ℕ) : ℤ) + (((n + k - 1) % k : ℕ) : ℤ) =
        (n : ℤ) + (k : ℤ) - 1 := by
      have hge1 : 1 ≤ n + k := by omega
      have hcast : ((k * ((n + k - 1) / k) + (n + k - 1) % k : ℕ) : ℤ) =
          ((n + k - 1 : ℕ) : ℤ) := congrArg (fun t : ℕ => (t : ℤ)) h1
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hge1, Nat.cast_one] at hcast
      exact hcast
    have h2z : (((n + k - 1) % k : ℕ) : ℤ) < (k : ℤ) := by exact_mod_cast h2
    have h0z : (0 : ℤ) ≤ (((n + k - 1) % k : ℕ) : ℤ) := Int.natCast_nonneg _
    apply hajariMap_of_even_eq (by omega) hev_z
    · linarith
    · linarith

/-- Exact correspondence for iterated orbits `orbit k (-(n : ℤ)) t = -((negStep k)^[t] n : ℤ)`. -/
theorem orbit_neg_nat {k : ℕ} (hk : 1 ≤ k) (n t : ℕ) :
    orbit (k : ℤ) (-(n : ℤ)) t = -(((negStep k)^[t] n : ℕ) : ℤ) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [orbit_succ, Function.iterate_succ_apply', ih, hajariMap_neg_nat hk]

/-! ## Section 2: Binary-Depth Pure-Kernel Sweep Checker (Depth `O(log fuel + log count)`) -/

/-- Decidable Boolean check for Matthews's Euclidean membership criterion on magnitude `m : ℕ`. -/
def isListedNat (k m : ℕ) : Bool :=
  (m % 2 == 1) && ((m / k) % 2 == 1) && (1 ≤ m / k) && (m / k ≤ k - 2) && ((m % k) % 2 == 0)

/-- Soundness of `isListedNat`: whenever `isListedNat k m = true`, `-(m : ℤ)` lies on a
Matthews listed 3-cycle of `t_k`. -/
theorem isListedNat_sound {k m : ℕ} (hk : 3 ≤ k) (hk_odd : Odd (k : ℤ))
    (h : isListedNat k m = true) :
    OnListedCycle (k : ℤ) (-(m : ℤ)) := by
  unfold isListedNat at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨hm_odd, hq_odd⟩, hq_lo⟩, hq_hi⟩, hr_even⟩
  have hm_odd_z : Odd (m : ℤ) := by rw [Int.odd_iff]; omega
  rw [onListedCycle_iff_isListedOdd (by omega) hk_odd hm_odd_z.neg,
      isListedOdd_neg_iff_ediv (by omega)]
  have hdiv : ((m : ℤ) / (k : ℤ)) = ((m / k : ℕ) : ℤ) := by exact_mod_cast rfl
  have hmod : ((m : ℤ) % (k : ℤ)) = ((m % k : ℕ) : ℤ) := by exact_mod_cast rfl
  rw [hdiv, hmod]
  refine ⟨by rw [Int.odd_iff]; omega, by omega, by omega, by rw [Int.even_iff]; omega⟩

/-- Stopping predicate for a magnitude `cur` relative to starting odd magnitude `m`:
hits a Matthews listed start, an allowed extra cycle start, or a strictly smaller odd magnitude. -/
def stopCond (k : ℕ) (extra : List ℕ) (m cur : ℕ) : Bool :=
  isListedNat k cur || extra.contains cur || (cur % 2 == 1 && cur < m)

/-- Runs up to `2^e` steps of `negStep k` from `cur` with recursion depth ONLY `e`, returning
`none` as soon as `stopCond k extra m` triggers, or `some nxt` after `2^e` steps otherwise. -/
def runPow2 (k : ℕ) (extra : List ℕ) (m : ℕ) : ℕ → ℕ → Option ℕ
  | 0, cur =>
    if stopCond k extra m cur then none else some (negStep k cur)
  | e + 1, cur =>
    match runPow2 k extra m e cur with
    | none => none
    | some cur' => runPow2 k extra m e cur'

/-- Soundness of `runPow2`: returning `none` certifies a finite iterate hitting `stopCond`;
returning `some nxt` certifies a finite iterate reaching `nxt`. -/
theorem runPow2_sound (k : ℕ) (extra : List ℕ) (m e cur : ℕ) :
    match runPow2 k extra m e cur with
    | none => ∃ t : ℕ, stopCond k extra m ((negStep k)^[t] cur) = true
    | some nxt => ∃ t : ℕ, (negStep k)^[t] cur = nxt := by
  induction e generalizing cur with
  | zero =>
    unfold runPow2
    split_ifs with hstop
    · exact ⟨0, by simpa using hstop⟩
    · exact ⟨1, by simp⟩
  | succ e ih =>
    unfold runPow2
    have h1 := ih cur
    cases hrun : runPow2 k extra m e cur with
    | none =>
      rw [hrun] at h1
      exact h1
    | some cur' =>
      dsimp only
      rw [hrun] at h1
      rcases h1 with ⟨t₁, ht₁⟩
      have h2 := ih cur'
      cases hrun2 : runPow2 k extra m e cur' with
      | none =>
        dsimp only
        rw [hrun2] at h2
        rcases h2 with ⟨t₂, ht₂⟩
        refine ⟨t₂ + t₁, ?_⟩
        rw [Function.iterate_add_apply, ht₁]
        exact ht₂
      | some nxt =>
        dsimp only
        rw [hrun2] at h2
        rcases h2 with ⟨t₂, ht₂⟩
        refine ⟨t₂ + t₁, ?_⟩
        rw [Function.iterate_add_apply, ht₁]
        exact ht₂

/-- Binary-tree range checker verifying `runPow2` for all odd indices `i ∈ [lo, lo + 2^depth)`
satisfying `i < count`, with recursion depth ONLY `depth`. -/
def checkOddRange (k : ℕ) (extra : List ℕ) (e count : ℕ) : ℕ → ℕ → Bool
  | 0, lo =>
    if lo < count then (runPow2 k extra (2 * lo + 1) e (2 * lo + 1)).isNone else true
  | d + 1, lo =>
    checkOddRange k extra e count d lo && checkOddRange k extra e count d (lo + 2 ^ d)

theorem checkOddRange_sound (k : ℕ) (extra : List ℕ) (e count d lo : ℕ)
    (h : checkOddRange k extra e count d lo = true) :
    ∀ i, lo ≤ i → i < lo + 2 ^ d → i < count →
      (runPow2 k extra (2 * i + 1) e (2 * i + 1)).isNone = true := by
  induction d generalizing lo with
  | zero =>
    unfold checkOddRange at h
    intro i hlo hhi hlt
    have hi_eq : i = lo := by omega
    subst hi_eq
    simp only [hlt, ↓reduceIte] at h
    exact h
  | succ d ih =>
    unfold checkOddRange at h
    simp only [Bool.and_eq_true] at h
    intro i hlo hhi hlt
    by_cases hleft : i < lo + 2 ^ d
    · exact ih lo h.1 i hlo hleft hlt
    · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      exact ih (lo + 2 ^ d) h.2 i (by omega) (by omega) hlt

/-- Strong induction on odd magnitudes `m < 2 * count`: every odd negative cycle element `-(m : ℤ)`
with `m < 2 * count` lies on a cycle containing either a Matthews listed start or an element
`-(e : ℤ)` with `e ∈ extra`. -/
theorem cycle_hits_listed_or_extra_of_checkOddRange {k : ℕ} {extra : List ℕ} {e count d : ℕ}
    (hk : 3 ≤ k) (hk_odd : Odd (k : ℤ))
    (hbound : count ≤ 2 ^ d)
    (hchk : checkOddRange k extra e count d 0 = true)
    {x : ℤ} {L : ℕ} (hcyc : IsCycle (k : ℤ) x L) :
    ∀ m : ℕ, m < 2 * count → m % 2 = 1 → -(m : ℤ) ∈ cycleSet (k : ℤ) x L →
      (∃ y ∈ cycleSet (k : ℤ) x L, OnListedCycle (k : ℤ) y) ∨
      (∃ c ∈ extra, -(c : ℤ) ∈ cycleSet (k : ℤ) x L) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hmlt hmod hmem
    have hi : m / 2 < count := by omega
    have hm_eq : 2 * (m / 2) + 1 = m := by omega
    have hnone := checkOddRange_sound k extra e count d 0 hchk (m / 2)
      (Nat.zero_le _) (by omega) hi
    rw [hm_eq] at hnone
    have hsound := runPow2_sound k extra m e m
    cases hrun : runPow2 k extra m e m with
    | some nxt =>
      rw [hrun] at hnone
      simp at hnone
    | none =>
      rw [hrun] at hsound
      rcases hsound with ⟨t, ht⟩
      set v := (negStep k)^[t] m
      have hv_mem : -(v : ℤ) ∈ cycleSet (k : ℤ) x L := by
        rcases hmem with ⟨n, _, hn_eq⟩
        have horb : orbit (k : ℤ) x (n + t) = -(v : ℤ) := by
          rw [orbit_add, hn_eq, orbit_neg_nat (by omega)]
        rw [← horb]
        exact orbit_mem_cycleSet hcyc (n + t)
      unfold stopCond at ht
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
                 List.contains_iff_mem] at ht
      rcases ht with (hlist | hextra) | ⟨hv_odd, hv_lt⟩
      · exact Or.inl ⟨-(v : ℤ), hv_mem, isListedNat_sound hk hk_odd hlist⟩
      · exact Or.inr ⟨v, hextra, hv_mem⟩
      · exact ih v hv_lt (lt_trans hv_lt hmlt) hv_odd hv_mem

/-- **Master Pure-Kernel Sweep Soundness Theorem:**
For odd `k ≥ 3`, if `checkOddRange k extra e ((k - 1) * k) d 0 = true` with `(k - 1) * k ≤ 2^d`,
then EVERY negative primitive cycle of `t_k` with `a ≥ 1` odd steps and `b ≥ 2 * a` even steps
either belongs to Matthews's list of `(k^2 - 1) / 4` 3-cycles OR contains `-(c : ℤ)` for some
`c ∈ extra`. -/
theorem classify_balanced_cycles_of_checkOddRange {k : ℕ} {extra : List ℕ} {e d : ℕ}
    (hk : 3 ≤ k) (hk_odd : Odd (k : ℤ))
    (hbound : (k - 1) * k ≤ 2 ^ d)
    (hchk : checkOddRange k extra e ((k - 1) * k) d 0 = true)
    {x : ℤ} {L : ℕ}
    (hx_neg : x < 0)
    (hprim : IsPrimitiveCycle (k : ℤ) x L)
    (ha : 1 ≤ oddCount (k : ℤ) x L)
    (hb : 2 * oddCount (k : ℤ) x L ≤ evenCount (k : ℤ) x L) :
    OnListedCycle (k : ℤ) x ∨ ∃ c ∈ extra, -(c : ℤ) ∈ cycleSet (k : ℤ) x L := by
  have hcyc : IsCycle (k : ℤ) x L := ⟨hprim.1, hprim.2.1⟩
  obtain ⟨z, hz_mem, hz_odd, hz_neg, hz_abs⟩ :=
    prop_sweep_bound_odd (by omega : (3 : ℤ) ≤ (k : ℤ)) hx_neg hcyc ha hb
  set m : ℕ := (-z).toNat
  have hz_eq : z = -(m : ℤ) := by omega
  have hm_lt : m < 2 * ((k - 1) * k) := by
    rw [abs_of_neg hz_neg] at hz_abs
    have hcast : ((2 * ((k - 1) * k) : ℕ) : ℤ) = 2 * ((k : ℤ) - 1) * (k : ℤ) := by
      have hk1 : 1 ≤ k := by omega
      push_cast [Nat.cast_sub hk1]
      ring
    omega
  have hm_odd : m % 2 = 1 := by
    have := Int.odd_iff.mp hz_odd
    omega
  rw [hz_eq] at hz_mem
  rcases cycle_hits_listed_or_extra_of_checkOddRange hk hk_odd hbound hchk hcyc m hm_lt hm_odd
      hz_mem with ⟨y, hy_mem, ⟨i, s, hp, hy_listed⟩⟩ | hextra
  · left
    have hprim_listed := (matthews_isPrimitiveCycle (by omega) hk_odd hp).1
    have ⟨_, hset⟩ := primitive_cycles_eq_of_mem hprim hprim_listed hy_mem hy_listed
    exact ⟨i, s, hp, hset ▸ mem_cycleSet_self hprim.1⟩
  · exact Or.inr hextra

/-! ## Section 3: Pure-Kernel Exhaustive Classifications for `k = 3, 5, 7, 9, 11, 13, 15` -/

private theorem check_k3 : checkOddRange 3 [] 5 ((3 - 1) * 3) 3 0 = true := by decide
private theorem check_k5 : checkOddRange 5 [] 6 ((5 - 1) * 5) 5 0 = true := by decide
private theorem check_k7 : checkOddRange 7 [] 7 ((7 - 1) * 7) 6 0 = true := by decide
private theorem check_k9 : checkOddRange 9 [] 10 ((9 - 1) * 9) 7 0 = true := by decide
private theorem check_k11 : checkOddRange 11 [] 8 ((11 - 1) * 11) 7 0 = true := by decide
private theorem check_k13 : checkOddRange 13 [33] 10 ((13 - 1) * 13) 8 0 = true := by decide
private theorem check_k15 : checkOddRange 15 [43] 10 ((15 - 1) * 15) 8 0 = true := by decide

/-- **`E(3) = 0` (Pure-Kernel Exhaustive Classification):**
Every negative primitive cycle of `t_3` with `a ≥ 1` and `b ≥ 2a` is one of Matthews's `2`
listed 3-cycles (`-3` or `-5`). -/
theorem sweep_k3_complete {x : ℤ} {L : ℕ}
    (hx_neg : x < 0) (hprim : IsPrimitiveCycle 3 x L)
    (ha : 1 ≤ oddCount 3 x L) (hb : 2 * oddCount 3 x L ≤ evenCount 3 x L) :
    OnListedCycle 3 x := by
  rcases classify_balanced_cycles_of_checkOddRange (k := 3) (extra := []) (e := 5) (d := 3)
    (by decide) ⟨1, rfl⟩ (by decide) check_k3 hx_neg hprim ha hb with h | ⟨_, he, _⟩
  · exact h
  · simp at he

/-- **`E(5) = 0` (Pure-Kernel Exhaustive Classification):**
Every negative primitive cycle of `t_5` with `a ≥ 1` and `b ≥ 2a` is one of Matthews's `6`
listed 3-cycles. -/
theorem sweep_k5_complete {x : ℤ} {L : ℕ}
    (hx_neg : x < 0) (hprim : IsPrimitiveCycle 5 x L)
    (ha : 1 ≤ oddCount 5 x L) (hb : 2 * oddCount 5 x L ≤ evenCount 5 x L) :
    OnListedCycle 5 x := by
  rcases classify_balanced_cycles_of_checkOddRange (k := 5) (extra := []) (e := 6) (d := 5)
    (by decide) ⟨2, rfl⟩ (by decide) check_k5 hx_neg hprim ha hb with h | ⟨_, he, _⟩
  · exact h
  · simp at he

/-- **`E(7) = 0` (Pure-Kernel Exhaustive Classification):**
Every negative primitive cycle of `t_7` with `a ≥ 1` and `b ≥ 2a` is one of Matthews's `12`
listed 3-cycles. -/
theorem sweep_k7_complete {x : ℤ} {L : ℕ}
    (hx_neg : x < 0) (hprim : IsPrimitiveCycle 7 x L)
    (ha : 1 ≤ oddCount 7 x L) (hb : 2 * oddCount 7 x L ≤ evenCount 7 x L) :
    OnListedCycle 7 x := by
  rcases classify_balanced_cycles_of_checkOddRange (k := 7) (extra := []) (e := 7) (d := 6)
    (by decide) ⟨3, rfl⟩ (by decide) check_k7 hx_neg hprim ha hb with h | ⟨_, he, _⟩
  · exact h
  · simp at he

/-- **`E(9) = 0` (Pure-Kernel Exhaustive Classification):**
Every negative primitive cycle of `t_9` with `a ≥ 1` and `b ≥ 2a` is one of Matthews's `20`
listed 3-cycles. -/
theorem sweep_k9_complete {x : ℤ} {L : ℕ}
    (hx_neg : x < 0) (hprim : IsPrimitiveCycle 9 x L)
    (ha : 1 ≤ oddCount 9 x L) (hb : 2 * oddCount 9 x L ≤ evenCount 9 x L) :
    OnListedCycle 9 x := by
  rcases classify_balanced_cycles_of_checkOddRange (k := 9) (extra := []) (e := 10) (d := 7)
    (by decide) ⟨4, rfl⟩ (by decide) check_k9 hx_neg hprim ha hb with h | ⟨_, he, _⟩
  · exact h
  · simp at he

/-- **`E(11) = 0` (Pure-Kernel Exhaustive Classification):**
Every negative primitive cycle of `t_11` with `a ≥ 1` and `b ≥ 2a` is one of Matthews's `30`
listed 3-cycles. -/
theorem sweep_k11_complete {x : ℤ} {L : ℕ}
    (hx_neg : x < 0) (hprim : IsPrimitiveCycle 11 x L)
    (ha : 1 ≤ oddCount 11 x L) (hb : 2 * oddCount 11 x L ≤ evenCount 11 x L) :
    OnListedCycle 11 x := by
  rcases classify_balanced_cycles_of_checkOddRange (k := 11) (extra := []) (e := 8) (d := 7)
    (by decide) ⟨5, rfl⟩ (by decide) check_k11 hx_neg hprim ha hb with h | ⟨_, he, _⟩
  · exact h
  · simp at he

/-- **`E(13) = 1` (Pure-Kernel Uniqueness of the `-33` 15-Cycle at `k = 13`):**
Every negative primitive cycle of `t_13` with `a ≥ 1` and `b ≥ 2a` is EITHER one of Matthews's
`42` listed 3-cycles OR the exact 15-cycle generated by `-33` (`L = 15`, same `cycleSet`). -/
theorem sweep_k13_complete {x : ℤ} {L : ℕ}
    (hx_neg : x < 0) (hprim : IsPrimitiveCycle 13 x L)
    (ha : 1 ≤ oddCount 13 x L) (hb : 2 * oddCount 13 x L ≤ evenCount 13 x L) :
    OnListedCycle 13 x ∨ (L = 15 ∧ cycleSet 13 x L = cycleSet 13 (-33) 15) := by
  rcases classify_balanced_cycles_of_checkOddRange (k := 13) (extra := [33]) (e := 10) (d := 8)
    (by decide) ⟨6, rfl⟩ (by decide) check_k13 hx_neg hprim ha hb with h | ⟨c, hc, hmem⟩
  · exact Or.inl h
  · simp only [List.mem_singleton] at hc
    subst hc
    right
    exact primitive_cycles_eq_of_mem hprim k13_isPrimitiveCycle hmem
      (mem_cycleSet_self k13_isPrimitiveCycle.1)

/-- **`E(15) = 1` (Pure-Kernel Uniqueness of the `-43` 15-Cycle at `k = 15`):**
Every negative primitive cycle of `t_15` with `a ≥ 1` and `b ≥ 2a` is EITHER one of Matthews's
`56` listed 3-cycles OR the exact 15-cycle generated by `-43` (`L = 15`, same `cycleSet`). -/
theorem sweep_k15_complete {x : ℤ} {L : ℕ}
    (hx_neg : x < 0) (hprim : IsPrimitiveCycle 15 x L)
    (ha : 1 ≤ oddCount 15 x L) (hb : 2 * oddCount 15 x L ≤ evenCount 15 x L) :
    OnListedCycle 15 x ∨ (L = 15 ∧ cycleSet 15 x L = cycleSet 15 (-43) 15) := by
  rcases classify_balanced_cycles_of_checkOddRange (k := 15) (extra := [43]) (e := 10) (d := 8)
    (by decide) ⟨7, rfl⟩ (by decide) check_k15 hx_neg hprim ha hb with h | ⟨c, hc, hmem⟩
  · exact Or.inl h
  · simp only [List.mem_singleton] at hc
    subst hc
    right
    have hprim43 := k15_smallest_family_witness.1
    exact primitive_cycles_eq_of_mem hprim hprim43 hmem (mem_cycleSet_self hprim43.1)

/-- **Small-Moduli Threshold Classification (odd `3 ≤ k ≤ 15`):**
For every odd `k ∈ {3, 5, 7, 9, 11}`, Matthews's list exhausts all negative `b ≥ 2a` cycles
(`E(k) = 0`). At `k = 13` and `k = 15`, every negative `b ≥ 2a` cycle is listed or is the unique
unlisted primitive 15-cycle through `-33` (respectively `-43`). Existence of an unlisted primitive
15-cycle for every odd `k ≥ 13` is the separate theorem `matthews_incomplete_all_odd_ge_13`
(`QuadraticFamily.lean`), which combines the `k = 13` witness with the symbolic family for
`k ≥ 15`. -/
theorem small_moduli_threshold_classification :
    (∀ k ∈ ({3, 5, 7, 9, 11} : Finset ℤ), ∀ x : ℤ, ∀ L : ℕ,
      x < 0 → IsPrimitiveCycle k x L →
      1 ≤ oddCount k x L → 2 * oddCount k x L ≤ evenCount k x L → OnListedCycle k x) ∧
    (∀ x : ℤ, ∀ L : ℕ, x < 0 → IsPrimitiveCycle 13 x L →
      1 ≤ oddCount 13 x L → 2 * oddCount 13 x L ≤ evenCount 13 x L →
      OnListedCycle 13 x ∨ (L = 15 ∧ cycleSet 13 x L = cycleSet 13 (-33) 15)) ∧
    (∀ x : ℤ, ∀ L : ℕ, x < 0 → IsPrimitiveCycle 15 x L →
      1 ≤ oddCount 15 x L → 2 * oddCount 15 x L ≤ evenCount 15 x L →
      OnListedCycle 15 x ∨ (L = 15 ∧ cycleSet 15 x L = cycleSet 15 (-43) 15)) := by
  refine ⟨fun k hk x L hx hprim ha hb => ?_,
          fun x L hx hprim ha hb => sweep_k13_complete hx hprim ha hb,
          fun x L hx hprim ha hb => sweep_k15_complete hx hprim ha hb⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact sweep_k3_complete hx hprim ha hb
  · exact sweep_k5_complete hx hprim ha hb
  · exact sweep_k7_complete hx hprim ha hb
  · exact sweep_k9_complete hx hprim ha hb
  · exact sweep_k11_complete hx hprim ha hb

end Hajari15Cycles
