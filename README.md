# The 15-Step Loops of Hajari's Maps: A Counterexample at k = 13 and a Quadratic Family for Every Odd k >= 15

Pure-kernel Lean 4.35 + Mathlib formalization covering **all 5 of 5 proved main results (100%)** and **all 5 of 5 abstract claims (100%)** (`115` compared theorems in `Challenge.lean` / `Solution.lean`; `133/133` axiom-audited public declarations in the companion verification archive at mathdiscoveries.org, zero `sorry` in `Solution.lean`, zero `native_decide`, standard axioms `propext`, `Classical.choice`, and `Quot.sound` only). Conjecture 6 (whether every nonzero primitive cycle has $b = 2a$, finiteness and $O(k^2)$ growth of $E_{\mathrm{all}}(k)$, completeness for $k \le 11$ when $b < 2a$, and Hajari's positive-start question) remains explicitly open; extended compute-scale sweeps through $k = 101$ and direct replay of 735,691 family members through $k = 1001$ are separated in Section 4 of the companion preprint as secondary external certificates.

- **Companion preprint, interactive Lean 4 Proof Blueprint, and verification archive:** https://mathdiscoveries.org/results/hajari-15-cycles
- **Author:** Tyler B. Hughes (AI-assisted mathematical research and formalization; unrefereed)

## Highlights

- **Matthews's Listed 3-Cycles & Membership Test (`matthews_isPrimitiveCycle`, `matthews_pairwise_disjoint`, `onListedCycle_neg_iff_euclidean`, `card_matthewsParams`, `paper_prop1_listed`):** For every odd $k \ge 3$, all $(k^2 - 1)/4$ starts $-(ki + 2s)$ generate pairwise disjoint primitive 3-cycles with parity word `OEE`, and a negative odd integer $-m$ lies on a listed cycle if and only if its Euclidean division $m = ki + r$ ($0 \le r \le k - 1$) has odd $1 \le i \le k - 2$ and even $r$.
- **Explicit 15-Cycle Counterexample at $k = 13$ (`k13_orbit_table`, `k13_division_remainders`, `k13_isPrimitiveCycle`, `k13_peak`, `k13_unique_min_abs`, `k13_not_listed`, `k13_refutes_matthews`, `paper_prop2_k13`):** At $k = 13$, $x_0 = -33$ generates an unlisted primitive 15-cycle (5 odd, 10 even steps, parity word `OEOEOEOEOEEEEEE`, peak $x_9 = -154847784$, unique least magnitude $|-33|$), disjoint from all 42 listed 3-cycles.
- **Two-Parameter Quadratic Family for Every Odd $k \ge 15$ (`allTenCarryValues_iff_isFamilyParam`, `family_orbit_eq_famPoly`, `family_isPrimitiveCycle`, `family_strict_min_abs`, `family_pairwise_disjoint`, `card_familyPairs`, `familyCount_quadratic_error`, `familyCount_asymptotic_ratio`, `matthews_incomplete_all_odd_ge_13`, `paper_thm3_family`):** Exact equivalence between ten symbolic floor-division carries and $j \ge 3$ odd, $c \ge 2$ even, $\max(5j, 5c + 3) \le k \le 9j - 4$; every valid triple produces a primitive unlisted 15-cycle from $-(jk - c)$ with unique least magnitude, yielding $F(k) \ge 1$ disjoint unlisted 15-cycles for every odd $k \ge 15$ with $|F(k) - k^2/225| \le (9/50)k$ and refuting Matthews's completeness claim for every odd $k \ge 13$.
- **Even and Odd Magnitude Bounds for $b \ge 2a$ Negative Cycles (`prod_div_telescope`, `prop_sweep_bound`, `prop_sweep_bound_odd`, `paper_prop4_sweep_bound`):** Pure rational telescoping and even-step descent prove every negative cycle with $a \ge 1$ odd and $b \ge 2a$ even steps visits an even $|y| < 2(k - 1)k^2$ and an odd $|z| < 2(k - 1)k$.
- **Pure-Kernel Threshold Classification ($k \le 15$) & Worked Witnesses (`sweep_k3_complete`..`sweep_k15_complete`, `small_moduli_threshold_classification`, `k15_smallest_family_witness`, `familyPairs_card_selected_values`, `paper_prop5_threshold_and_witnesses`):** Proved-sound binary-depth `Nat` kernel sweeps establish $E_{\ge 2}(k) = 0$ for $k \in \lbrace 3, 5, 7, 9, 11 \rbrace$, unique unlisted cycle $-33$ at $k = 13$, and unique unlisted cycle $-43$ at $k = 15$, alongside worked witnesses at $k = 3, 13, 15$ and exact counts $F(15), \dots, F(1001)$.

## Verification

```sh
lake build Challenge Solution
```

Conjecture 6 remains open. No human mathematician has yet refereed the proof.

## Prior Work and Antecedents

- **Keith R. Matthews**, *"Conjecture of Pruthviraj Hajari"* ([http://www.numbertheory.org/php/hajari3.html](http://www.numbertheory.org/php/hajari3.html)) — Keith R. Matthews (2020, last modified 16 December 2020) listed the (k^2 - 1)/4 3-cycles for odd k >= 3 and conjectured that every negative start reaches one of them; this formalization proves that list incomplete for every odd k >= 13.
- **Pruthviraj Hajari**, *"Does this iterating process always returns to 0 for positive a_0?"* ([https://mathoverflow.net/questions/378293/](https://mathoverflow.net/questions/378293/)) — Pruthviraj Hajari, MathOverflow Question 378293 (December 2020), posed the original iterating map t_k.
- **Jeffrey C. Lagarias, Keith R. Matthews**, *"The 3x+1 Problem: An Annotated Bibliography and Generalized 3x+1 Mappings"* ([doi:10.1090/mbk/078](https://doi.org/10.1090/mbk/078)) — Jeffrey C. Lagarias (ed.), The Ultimate Challenge: The 3x+1 Problem (AMS, 2010, DOI 10.1090/mbk/078), including Keith R. Matthews, 'Generalized 3x+1 mappings: Markov chains and ergodic theory', pp. 79-103 (author web version consulted).
