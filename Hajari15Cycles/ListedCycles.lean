/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Hajari15Cycles.Defs
public import Mathlib.Data.Finset.Prod

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Proposition 1: Matthews's Listed 3-Cycles and Exact Euclidean Membership Criterion

Formalizes Proposition 1 (`prop:listed`) and the `k = 3` baseline worked examples of
*The 15-step loops of Hajari's maps* (`hajari-15-cycles`):

1. For every odd `k ≥ 3` and valid Matthews parameters `(i, s)` (`1 ≤ i ≤ k - 2` odd,
   `0 ≤ s ≤ (k - 1) / 2`), the starting point `-(k * i + 2 * s)` generates a primitive 3-cycle
   `-(ki + 2s) ↦ -(ki + 2s)(k^2 - 1) ↦ -k^2 i - 2sk + i ↦ -(ki + 2s)` with parity word `OEE`.
2. Distinct valid pairs `(i, s)` produce pairwise disjoint 3-cycles, and the exact count of valid
   pairs is `(k^2 - 1) / 4`.
3. Exact Euclidean-division membership criterion: for odd `k ≥ 3` and `m ≥ 1` odd, `-m` lies on a
   listed 3-cycle iff `m = k * i + r` (`0 ≤ r ≤ k - 1`) has `i` odd, `1 ≤ i ≤ k - 2`, and `r` even.
4. Worked `k = 3` baseline: `7 → 56 → 18 → 6 → 2 → 0`, listed 3-cycles `-3 → -24 → -8 → -3` and
   `-5 → -40 → -14 → -5`, and listed count `(3^2 - 1) / 4 = 2`.
-/

@[expose] public section

namespace Hajari15Cycles

/-! ## Section 1: Exact 3-Step Orbit of Matthews's Listed Starts -/

/-- A negative odd integer is a Matthews listed starting point for modulus `k`. -/
def IsListedOdd (k x : ℤ) : Prop :=
  ∃ i s, IsMatthewsParam k i s ∧ x = matthewsStart k i s

theorem matthewsStart_neg {k i s : ℤ} (hk : 3 ≤ k) (hp : IsMatthewsParam k i s) :
    matthewsStart k i s < 0 := by
  rcases hp with ⟨_, hi1, _, hs0, _⟩
  unfold matthewsStart
  nlinarith

theorem matthewsStart_odd {k i s : ℤ} (hk_odd : Odd k) (hp : IsMatthewsParam k i s) :
    Odd (matthewsStart k i s) := by
  rcases hk_odd with ⟨a, rfl⟩
  rcases hp.1 with ⟨b, rfl⟩
  unfold matthewsStart
  refine ⟨-(2 * a * b + a + b + s + 1), ?_⟩
  ring

theorem matthews_step1 {k i s : ℤ} (hk_odd : Odd k) (hp : IsMatthewsParam k i s) :
    hajariMap k (matthewsStart k i s) = -(k * i + 2 * s) * (k ^ 2 - 1) := by
  rw [hajariMap_of_odd (matthewsStart_odd hk_odd hp)]
  unfold matthewsStart
  ring

theorem matthews_step1_even {k i s : ℤ} (hk_odd : Odd k) :
    Even (-(k * i + 2 * s) * (k ^ 2 - 1)) := by
  rcases hk_odd with ⟨a, rfl⟩
  refine ⟨-(2 * a * i + i + 2 * s) * (2 * a ^ 2 + 2 * a), ?_⟩
  ring

theorem matthews_step2 {k i s : ℤ} (hk : 3 ≤ k) (hk_odd : Odd k) (hp : IsMatthewsParam k i s) :
    hajariMap k (-(k * i + 2 * s) * (k ^ 2 - 1)) = -k ^ 2 * i - 2 * s * k + i := by
  apply hajariMap_of_even_eq (by omega) (matthews_step1_even hk_odd)
  · have h : -(k * i + 2 * s) * (k ^ 2 - 1) - k * (-k ^ 2 * i - 2 * s * k + i) = 2 * s := by ring
    rw [h]
    exact by linarith [hp.2.2.2.1]
  · have h : -(k * i + 2 * s) * (k ^ 2 - 1) - k * (-k ^ 2 * i - 2 * s * k + i) = 2 * s := by ring
    rw [h]
    exact by linarith [hp.2.2.2.2]

theorem matthews_step2_even {k i s : ℤ} (hk_odd : Odd k) :
    Even (-k ^ 2 * i - 2 * s * k + i) := by
  rcases hk_odd with ⟨a, rfl⟩
  refine ⟨-2 * a ^ 2 * i - 2 * a * i - s * (2 * a + 1), ?_⟩
  ring

theorem matthews_step3 {k i s : ℤ} (hk : 3 ≤ k) (hk_odd : Odd k) (hp : IsMatthewsParam k i s) :
    hajariMap k (-k ^ 2 * i - 2 * s * k + i) = matthewsStart k i s := by
  apply hajariMap_of_even_eq (by omega) (matthews_step2_even hk_odd)
  · unfold matthewsStart
    have h : (-k ^ 2 * i - 2 * s * k + i) - k * -(k * i + 2 * s) = i := by ring
    rw [h]
    linarith [hp.2.1]
  · unfold matthewsStart
    have h : (-k ^ 2 * i - 2 * s * k + i) - k * -(k * i + 2 * s) = i := by ring
    rw [h]
    linarith [hp.2.2.1]

/-- Every valid Matthews starting point generates a primitive 3-cycle of `t_k` with parity word `OEE`. -/
theorem matthews_isPrimitiveCycle {k i s : ℤ} (hk : 3 ≤ k) (hk_odd : Odd k)
    (hp : IsMatthewsParam k i s) :
    IsPrimitiveCycle k (matthewsStart k i s) 3 ∧
      parityWord k (matthewsStart k i s) 3 = word3 := by
  have ho0 : orbit k (matthewsStart k i s) 0 = matthewsStart k i s := rfl
  have ho1 : orbit k (matthewsStart k i s) 1 = -(k * i + 2 * s) * (k ^ 2 - 1) := by
    rw [orbit_succ, ho0, matthews_step1 hk_odd hp]
  have ho2 : orbit k (matthewsStart k i s) 2 = -k ^ 2 * i - 2 * s * k + i := by
    rw [orbit_succ, ho1, matthews_step2 hk hk_odd hp]
  have ho3 : orbit k (matthewsStart k i s) 3 = matthewsStart k i s := by
    rw [orbit_succ, ho2, matthews_step3 hk hk_odd hp]
  have hodd0 : Odd (orbit k (matthewsStart k i s) 0) := matthewsStart_odd hk_odd hp
  have heven1 : Even (orbit k (matthewsStart k i s) 1) := by
    rw [ho1]; exact matthews_step1_even hk_odd
  have heven2 : Even (orbit k (matthewsStart k i s) 2) := by
    rw [ho2]; exact matthews_step2_even hk_odd
  refine ⟨⟨by decide, ho3, fun n hn hlt hEq => ?_⟩, ?_⟩
  · have hcases : n = 1 ∨ n = 2 := by omega
    rcases hcases with rfl | rfl
    · rw [hEq] at heven1
      exact Int.not_odd_iff_even.mpr heven1 hodd0
    · rw [hEq] at heven2
      exact Int.not_odd_iff_even.mpr heven2 hodd0
  · unfold parityWord word3
    have hrange : List.range 3 = [0, 1, 2] := rfl
    rw [hrange]
    simp only [List.map_cons, List.map_nil]
    rw [parityOf_of_odd hodd0, parityOf_of_even heven1, parityOf_of_even heven2]

/-! ## Section 2: Uniqueness, Pairwise Disjointness, and Euclidean Membership Criterion -/

/-- Each Matthews listed 3-cycle contains a unique odd element, namely `matthewsStart k i s`. -/
theorem matthews_unique_odd_mem {k i s x : ℤ} (hk : 3 ≤ k) (hk_odd : Odd k)
    (hp : IsMatthewsParam k i s)
    (hx_mem : x ∈ cycleSet k (matthewsStart k i s) 3) (hx_odd : Odd x) :
    x = matthewsStart k i s := by
  rcases hx_mem with ⟨n, hn, rfl⟩
  have hcases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · rfl
  · rw [orbit_succ, orbit_zero, matthews_step1 hk_odd hp] at hx_odd
    exact False.elim (Int.not_odd_iff_even.mpr (matthews_step1_even hk_odd) hx_odd)
  · rw [orbit_succ, orbit_succ, orbit_zero, matthews_step1 hk_odd hp,
        matthews_step2 hk hk_odd hp] at hx_odd
    exact False.elim (Int.not_odd_iff_even.mpr (matthews_step2_even hk_odd) hx_odd)

/-- Distinct Matthews parameter pairs `(i₁, s₁) ≠ (i₂, s₂)` give distinct starting points. -/
theorem matthewsStart_injective {k i₁ s₁ i₂ s₂ : ℤ} (hk : 3 ≤ k)
    (hp₁ : IsMatthewsParam k i₁ s₁) (hp₂ : IsMatthewsParam k i₂ s₂)
    (heq : matthewsStart k i₁ s₁ = matthewsStart k i₂ s₂) :
    i₁ = i₂ ∧ s₁ = s₂ := by
  unfold matthewsStart at heq
  have hlin : k * (i₁ - i₂) = 2 * s₂ - 2 * s₁ := by linarith
  have h1 : 0 ≤ 2 * s₁ ∧ 2 * s₁ ≤ k - 1 := ⟨by linarith [hp₁.2.2.2.1], hp₁.2.2.2.2⟩
  have h2 : 0 ≤ 2 * s₂ ∧ 2 * s₂ ≤ k - 1 := ⟨by linarith [hp₂.2.2.2.1], hp₂.2.2.2.2⟩
  have hi : i₁ = i₂ := by nlinarith
  have hs : s₁ = s₂ := by subst hi; omega
  exact ⟨hi, hs⟩

/-- Distinct valid Matthews pairs generate pairwise disjoint 3-cycles. -/
theorem matthews_pairwise_disjoint {k i₁ s₁ i₂ s₂ : ℤ} (hk : 3 ≤ k) (hk_odd : Odd k)
    (hp₁ : IsMatthewsParam k i₁ s₁) (hp₂ : IsMatthewsParam k i₂ s₂)
    (hne : (i₁, s₁) ≠ (i₂, s₂)) :
    Disjoint (cycleSet k (matthewsStart k i₁ s₁) 3) (cycleSet k (matthewsStart k i₂ s₂) 3) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  have hprim₁ := (matthews_isPrimitiveCycle hk hk_odd hp₁).1
  have hprim₂ := (matthews_isPrimitiveCycle hk hk_odd hp₂).1
  have ⟨_, hset⟩ := primitive_cycles_eq_of_mem hprim₁ hprim₂ hz₁ hz₂
  have hx₁_in₂ : matthewsStart k i₁ s₁ ∈ cycleSet k (matthewsStart k i₂ s₂) 3 :=
    hset ▸ mem_cycleSet_self (by decide)
  have hstart_eq :=
    matthews_unique_odd_mem hk hk_odd hp₂ hx₁_in₂ (matthewsStart_odd hk_odd hp₁)
  have ⟨hi, hs⟩ := matthewsStart_injective hk hp₁ hp₂ hstart_eq
  exact hne (Prod.ext hi hs)

/-- An odd integer lies on a Matthews listed 3-cycle iff it is a Matthews listed starting point. -/
theorem onListedCycle_iff_isListedOdd {k x : ℤ} (hk : 3 ≤ k) (hk_odd : Odd k) (hx : Odd x) :
    OnListedCycle k x ↔ IsListedOdd k x := by
  constructor
  · rintro ⟨i, s, hp, hmem⟩
    exact ⟨i, s, hp, matthews_unique_odd_mem hk hk_odd hp hmem hx⟩
  · rintro ⟨i, s, hp, rfl⟩
    exact ⟨i, s, hp, mem_cycleSet_self (by decide)⟩

/-- No element of a primitive cycle of length `L ≠ 3` can lie on a Matthews listed 3-cycle. -/
theorem not_onListedCycle_of_primitive_ne_three {k x : ℤ} {L : ℕ}
    (hk : 3 ≤ k) (hk_odd : Odd k) (hprim : IsPrimitiveCycle k x L) (hL : L ≠ 3) :
    ¬ OnListedCycle k x := by
  rintro ⟨i, s, hp, hx_listed⟩
  have hprim_listed := (matthews_isPrimitiveCycle hk hk_odd hp).1
  have hEq := (primitive_cycles_eq_of_mem hprim hprim_listed (mem_cycleSet_self hprim.1) hx_listed).1
  exact hL hEq

/-- **Exact Euclidean-division membership criterion (Proposition 1):**
For `k ≥ 3` and any integer `m`, `-m` is a Matthews listed starting point iff its Euclidean
division `m = k * i + r` (`0 ≤ r ≤ k - 1`) satisfies `Odd i`, `1 ≤ i ≤ k - 2`, and `Even r`. -/
theorem isListedOdd_neg_iff_ediv {k m : ℤ} (hk : 3 ≤ k) :
    IsListedOdd k (-m) ↔
      Odd (m / k) ∧ 1 ≤ m / k ∧ m / k ≤ k - 2 ∧ Even (m % k) := by
  have hk_pos : 0 < k := by omega
  constructor
  · rintro ⟨i, s, ⟨hi_odd, hi1, hi2, hs0, hs2⟩, hEq⟩
    unfold matthewsStart at hEq
    have hm_eq : m = k * i + 2 * s := by omega
    have hdiv : m / k = i := by
      have hchar := (fdiv_eq_iff_of_pos (x := m) (k := k) (q := i) hk_pos).mpr
        ⟨by omega, by omega⟩
      rw [fdiv_eq_ediv_of_pos hk_pos] at hchar
      exact hchar
    have hmod : m % k = 2 * s := by
      have := Int.mul_ediv_add_emod m k
      rw [hdiv] at this
      omega
    rw [hdiv, hmod]
    exact ⟨hi_odd, hi1, hi2, ⟨s, by omega⟩⟩
  · rintro ⟨hi_odd, hi1, hi2, ⟨s, hs_eq⟩⟩
    have hmod_nonneg : 0 ≤ m % k := Int.emod_nonneg m (ne_of_gt hk_pos)
    have hmod_lt : m % k < k := Int.emod_lt_of_pos m hk_pos
    have hdiv_mod : k * (m / k) + m % k = m := Int.mul_ediv_add_emod m k
    refine ⟨m / k, s, ⟨hi_odd, hi1, hi2, by omega, by omega⟩, ?_⟩
    unfold matthewsStart
    omega

/-- Equivalent existential Euclidean-division form of the membership criterion. -/
theorem onListedCycle_neg_iff_euclidean {k m : ℤ} (hk : 3 ≤ k) (hk_odd : Odd k)
    (hm_odd : Odd m) :
    OnListedCycle k (-m) ↔
      ∃ i r, m = k * i + r ∧ 0 ≤ r ∧ r ≤ k - 1 ∧ Odd i ∧ 1 ≤ i ∧ i ≤ k - 2 ∧ Even r := by
  have hneg_odd : Odd (-m) := hm_odd.neg
  rw [onListedCycle_iff_isListedOdd hk hk_odd hneg_odd, isListedOdd_neg_iff_ediv hk]
  have hk_pos : 0 < k := by omega
  constructor
  · rintro ⟨hi_odd, hi1, hi2, hr_even⟩
    refine ⟨m / k, m % k, (Int.mul_ediv_add_emod m k).symm, Int.emod_nonneg m (ne_of_gt hk_pos),
      by have := Int.emod_lt_of_pos m hk_pos; omega, hi_odd, hi1, hi2, hr_even⟩
  · rintro ⟨i, r, hEq, hr0, hr1, hi_odd, hi1, hi2, hr_even⟩
    have hdiv : m / k = i := by
      have hchar := (fdiv_eq_iff_of_pos (x := m) (k := k) (q := i) hk_pos).mpr
        ⟨by omega, by omega⟩
      rw [fdiv_eq_ediv_of_pos hk_pos] at hchar
      exact hchar
    have hmod : m % k = r := by
      have := Int.mul_ediv_add_emod m k
      rw [hdiv] at this
      omega
    rw [hdiv, hmod]
    exact ⟨hi_odd, hi1, hi2, hr_even⟩

/-! ## Section 3: Exact Count `(k^2 - 1) / 4` of Listed 3-Cycles -/

/-- The finite set of all valid Matthews parameter pairs `(i, s)` for modulus `k = 2m + 1`. -/
def matthewsParams (k : ℤ) : Finset (ℤ × ℤ) :=
  let m := ((k - 1) / 2).toNat
  ((Finset.range m).image (fun a : ℕ => (2 * (a : ℤ) + 1))) ×ˢ
    ((Finset.range (m + 1)).image (fun b : ℕ => (b : ℤ)))

theorem mem_matthewsParams_iff {k i s : ℤ} (hk : 3 ≤ k) (hk_odd : Odd k) :
    (i, s) ∈ matthewsParams k ↔ IsMatthewsParam k i s := by
  rcases hk_odd with ⟨m, rfl⟩
  have hm_pos : 1 ≤ m := by omega
  have hdiv : (2 * m + 1 - 1) / 2 = m := by omega
  unfold matthewsParams
  simp only [hdiv, Finset.mem_product, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩
    refine ⟨⟨a, rfl⟩, by omega, by omega, by omega, by omega⟩
  · rintro ⟨⟨a, rfl⟩, hi1, hi2, hs0, hs2⟩
    refine ⟨⟨a.toNat, by omega, by omega⟩, ⟨s.toNat, by omega, by omega⟩⟩

/-- Exact cardinality of Matthews's listed 3-cycles: `card = (k^2 - 1) / 4` (and `4 * card = k^2 - 1`). -/
theorem card_matthewsParams {k : ℤ} (hk : 3 ≤ k) (hk_odd : Odd k) :
    ((matthewsParams k).card : ℤ) = (k ^ 2 - 1) / 4 ∧
      4 * ((matthewsParams k).card : ℤ) = k ^ 2 - 1 := by
  rcases hk_odd with ⟨m, rfl⟩
  have hm_pos : 1 ≤ m := by omega
  have hdiv : (2 * m + 1 - 1) / 2 = m := by omega
  unfold matthewsParams
  simp only [hdiv, Finset.card_product]
  have hinj1 : Function.Injective (fun a : ℕ => (2 * (a : ℤ) + 1)) := by
    intro a b h; dsimp only at h; omega
  have hinj2 : Function.Injective (fun b : ℕ => (b : ℤ)) := by
    intro a b h; dsimp only at h; omega
  rw [Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2,
      Finset.card_range, Finset.card_range]
  have hm_nat : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
  have h4 : 4 * (((m.toNat * (m.toNat + 1) : ℕ) : ℤ)) = (2 * m + 1) ^ 2 - 1 := by
    push_cast
    rw [hm_nat]
    ring
  refine ⟨?_, h4⟩
  omega

/-- **Proposition 1 (`prop_listed`, bundled):** For every odd `k ≥ 3`, the `(k^2 - 1) / 4`
Matthews listed starts `-(k * i + 2 * s)` generate pairwise disjoint primitive 3-cycles with
parity word `OEE` and exact Euclidean-division membership criterion. -/
theorem prop_listed {k : ℤ} (hk : 3 ≤ k) (hk_odd : Odd k) :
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
  refine ⟨fun i s hp => matthews_isPrimitiveCycle hk hk_odd hp,
          fun i₁ s₁ i₂ s₂ hp₁ hp₂ hne => matthews_pairwise_disjoint hk hk_odd hp₁ hp₂ hne,
          (card_matthewsParams hk hk_odd).1,
          fun m _hm hm_odd => ?_⟩
  rw [onListedCycle_iff_isListedOdd hk hk_odd hm_odd.neg, isListedOdd_neg_iff_ediv hk]

/-! ## Section 4: Worked Baseline Examples at `k = 3` (Section 2 of Paper) -/

/-- Positive start `7` under `t_3`: `7 → 56 → 18 → 6 → 2 → 0 → 0`. -/
theorem k3_pos_orbit_7 :
    orbit 3 7 0 = 7 ∧ orbit 3 7 1 = 56 ∧ orbit 3 7 2 = 18 ∧
    orbit 3 7 3 = 6 ∧ orbit 3 7 4 = 2 ∧ orbit 3 7 5 = 0 ∧ orbit 3 7 6 = 0 := by
  decide

/-- First Matthews listed 3-cycle at `k = 3`: `-3 → -24 → -8 → -3`. -/
theorem k3_listed_neg3 :
    orbit 3 (-3) 0 = -3 ∧ orbit 3 (-3) 1 = -24 ∧ orbit 3 (-3) 2 = -8 ∧ orbit 3 (-3) 3 = -3 ∧
    IsPrimitiveCycle 3 (-3) 3 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  exact (matthews_isPrimitiveCycle (k := 3) (i := 1) (s := 0) (by decide) ⟨1, rfl⟩
    ⟨⟨0, rfl⟩, by decide, by decide, by decide, by decide⟩).1

/-- Second Matthews listed 3-cycle at `k = 3`: `-5 → -40 → -14 → -5`. -/
theorem k3_listed_neg5 :
    orbit 3 (-5) 0 = -5 ∧ orbit 3 (-5) 1 = -40 ∧ orbit 3 (-5) 2 = -14 ∧ orbit 3 (-5) 3 = -5 ∧
    IsPrimitiveCycle 3 (-5) 3 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  exact (matthews_isPrimitiveCycle (k := 3) (i := 1) (s := 1) (by decide) ⟨1, rfl⟩
    ⟨⟨0, rfl⟩, by decide, by decide, by decide, by decide⟩).1

/-- Exact listed cycle counts at `k = 3, 13, 15, 101`: `2, 42, 56, 2550`. -/
theorem listed_counts_selected :
    (matthewsParams 3).card = 2 ∧
    (matthewsParams 13).card = 42 ∧
    (matthewsParams 15).card = 56 ∧
    (matthewsParams 101).card = 2550 := by
  have h3 := (card_matthewsParams (k := 3) (by decide) ⟨1, rfl⟩).1
  have h13 := (card_matthewsParams (k := 13) (by decide) ⟨6, rfl⟩).1
  have h15 := (card_matthewsParams (k := 15) (by decide) ⟨7, rfl⟩).1
  have h101 := (card_matthewsParams (k := 101) (by decide) ⟨50, rfl⟩).1
  omega

end Hajari15Cycles
