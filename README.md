# 15-Step Cycles in Hajari's Maps: Counterexample at k = 13 and Quadratic Family for Every Odd k >= 15

Lean 4 + Mathlib formalization refuting Keith R. Matthews's 2020 negative-start cycle completeness claim for Pruthviraj Hajari's odd-modulus maps `t_k` for every odd `k >= 13`.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/hajari-15-cycles
- **License:** Apache-2.0

## Problem

For an odd modulus `k >= 3`, Hajari's map `t_k : ℤ → ℤ` sends odd `x` to `(k^2 - 1) * x` and even `x` to mathematical floor division `⌊x / k⌋` (`Int.fdiv x k`, rounding toward `-∞`). Pruthviraj Hajari posed the positive-start convergence question on MathOverflow (Question 378293, December 2020); Keith R. Matthews extended `t_k` to negative integers on his odd-modulus web page (`hajari3.html`, 16 December 2020), listed `(k^2 - 1)/4` negative 3-cycles starting at `-(k*i + 2*s)` (`1 <= i <= k - 2` odd, `0 <= s <= (k - 1)/2`), and wrote cautiously that "it seems certain" every negative orbit eventually reaches one of them.

This formalization disproves that negative-start completeness claim for every odd `k >= 13`. Negative cycles leave Hajari's positive-start question untouched.

## Scope

This package proves **22 compared theorems** in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`). `Solution.lean` and the `Hajari15Cycles` library contain zero `sorry` and zero `native_decide` and use only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. `Challenge.lean` holds the 22 theorem statements with intentional `sorry` specification placeholders, as required by the Palomar comparator format.

1. **Matthews's listed 3-cycles and Euclidean membership test (3 theorems):**
   - `main_prop_listed`: all `(k^2 - 1)/4` Matthews starts generate pairwise disjoint primitive 3-cycles with parity word `OEE`, and for odd `m >= 1`, `-m` is on a listed 3-cycle iff `m / k` is odd in `[1, k - 2]` and `m % k` is even.
   - `onListedCycle_neg_iff_euclidean`: equivalent existential Euclidean-division characterization `m = k * i + r` (`0 <= r <= k - 1`, `i` odd in `[1, k - 2]`, `r` even).
   - `paper_prop1_listed`: Proposition 1 of the companion paper as one theorem, with the explicit values of the three orbit steps and the sign and parity of each starting point.
2. **Sporadic counterexample at `k = 13` (3 theorems):**
   - `main_prop_k13`: `x_0 = -33` generates a primitive 15-cycle of `t_13` with parity word `OEOEOEOEOEEEEEE` (`5` odd, `10` even steps), peak `-154,847,784` at step 9, `42` listed cycles at `k = 13`, and no iterate on any listed 3-cycle.
   - `k13_unique_min_abs`: `|-33| < |orbit 13 (-33) n|` for every `0 < n < 15`.
   - `paper_prop2_k13`: Proposition 2 as one theorem, with all 16 orbit values and the ten division remainders.
3. **Quadratic family of primitive 15-cycles for every odd `k >= 15` (12 theorems):**
   - `allTenCarryValues_iff_isFamilyParam` and `allTenCarries_iff_familyParam`: for odd `k >= 1`, odd `j`, and even `c`, exact converse equivalence between the ten symbolic floor-division carry conditions (carry values / linear carry-window inequalities) and `j >= 3`, `c >= 2`, `max(5j, 5c + 3) <= k <= 9j - 4` (equivalently `IsFamilyParam k j c`).
   - `family_returns_and_parityWord`, `family_isPrimitiveCycle`, `family_strict_min_abs`, `family_not_onListedCycle`, and `family_pairwise_disjoint`: every valid `-(j*k - c)` generates an unlisted primitive 15-cycle with parity word `OEOEOEOEOEEEEEE` and unique strict least magnitude, and distinct pairs yield pairwise disjoint 15-cycles.
   - `mem_familyPairs_iff`, `card_familyPairs`, `familyCount_quadratic_error`, and `familyCount_asymptotic_ratio`: exact membership and counting formula `F(k) = (floor((k - 5)/10) - ceil((k - 5)/18) + 1) * floor((k - 3)/10) >= 1`, explicit linear error bounds `|F(k) - k^2/225| <= (9/50)k` and `|225*F(k) - k^2| <= 41k`, and asymptotic limit `F(k)/k^2 -> 1/225`.
   - `paper_thm3_family`: Theorem 3 as one theorem, with the explicit polynomials for the 16 orbit values and the `5` odd and `10` even steps, plus an unlisted primitive 15-cycle for every odd `k >= 13`.
4. **Sweep magnitude bounds and exact odd `3 <= k <= 15` threshold classification (4 theorems):**
   - `main_prop_sweep_bound`: every negative cycle of `t_k` (`k >= 3`) with `a >= 1` odd steps and `b >= 2a` even steps contains an even negative element `|y| < 2(k - 1)k^2` and an odd negative element `|z| < 2(k - 1)k`.
   - `main_threshold_and_incompleteness`: pure-kernel exhaustive classification of all negative primitive cycles with `a >= 1` and `b >= 2a` for `k in {3, 5, 7, 9, 11}` (all listed), `k = 13` (listed or the 15-cycle of `-33`), and `k = 15` (listed or the 15-cycle of `-43`), plus universal incompleteness for every odd `k >= 13`.
   - `k15_smallest_family_witness`: explicit verification of `-43` at `k = 15` (primitive 15-cycle, peak `-479,699,360`, unique least magnitude, unlisted).
   - `paper_prop5_threshold_and_witnesses`: Proposition 5 as one theorem, with the worked orbits at `k = 3`, `k = 13` and `k = 15` and the listed and family counts at selected `k`.

`formalization.yaml` lists the plain-language reading of all 22 compared statements. Four unsettled open questions (`ConjectureLengthDiv3`, `ConjectureGrowthUpper`, `ConjectureMatthewsSmallK`, and `HajariPositiveConjecture`) are stated as `Prop` definitions in `Hajari15Cycles/Defs.lean` and remain open.

### Hypothesis-Satisfiability and Definition Tests

Every binder-bearing compared theorem in `Challenge.lean` has a kernel-bound `∃ …, True` hypothesis-satisfiability witness in `Hajari15Cycles/Sanity.lean`, and every exposed definition carries affirmative and negative kernel-checked tests.

## Build and Check

```bash
lake build
```

`Hajari15Cycles/Verify.lean` prints the axioms of 133 explicitly listed public theorems in the eight modules imported by the root `Hajari15Cycles.lean` (`Defs`, `ListedCycles`, `CounterexampleK13`, `QuadraticFamily`, `SweepBound`, `SmallModuliSweeps`, `Main`, `PaperDraft2`). `Hajari15Cycles/receipt.json` records the kernel check on a cloud build machine, including the local comparison of `Challenge.lean` against `Solution.lean`.

## Prior Work and Antecedents

- **Keith R. Matthews**, *"Conjecture of Pruthviraj Hajari"* (`http://www.numbertheory.org/php/hajari3.html`, 16 December 2020) and `http://www.numbertheory.org/php/hajari.html` (`k = 3`, 5 June 2026). Both read in full from archived copies (together with `collatz.html`, `hajari1.html`, and `hajari2.html`). The first page lists `(k^2 - 1)/4` negative 3-cycles and says it seems certain that every negative orbit enters one of them; the second lists the two at `k = 3`. Neither page gives a proof. `main_prop_listed`, `paper_prop1_listed` and, for `k = 3`, `paper_prop5_threshold_and_witnesses` prove the listed cycles; the membership test for them is not on the pages. The completeness claim is refuted here for every odd `k >= 13`.
- **Pruthviraj Hajari**, *"Does this iterating process always returns to 0 for positive a_0?"*, MathOverflow Question 378293 (`https://mathoverflow.net/questions/378293/`, asked 6 December 2020, edited 16 December 2020). Cached copy read in full (0 answers; comments do not mention negative cycles).
- **Jeffrey C. Lagarias**, *"The 3x+1 problem: An annotated bibliography (1963--1999)"* (`arXiv:math/0309224`, 2003) and *"II (2000-2009)"* (`arXiv:math/0608208`, 2006). Full texts searched during prior-work logging; neither mentions Hajari's map or negative 15-cycles.
- **Jeffrey C. Lagarias (ed.)**, *The Ultimate Challenge: The 3x+1 Problem* (including Keith R. Matthews, *"Generalized 3x+1 mappings: Markov chains and ergodic theory"*, pp. 79-103; AMS, 2010, `doi:10.1090/mbk/078`). Author web version of Matthews's survey chapter read; printed AMS edition unread.
- **Robert Tremblay**, *"Generalized 3x+1 Mappings"* preprints (`arXiv:1907.13302`, `arXiv:1909.00213`, `arXiv:1910.11798`, 2019). Full texts searched during prior-work logging; zero mentions of Hajari's map.
- **G. Venturini**, *"Iterates of Number Theoretic Functions with Periodic Rational Coefficients"* (*Studies in Applied Mathematics* 86 (1992), 185-218, `doi:10.1002/sapm1992863185`). Paywalled journal body unread; zbMATH review `Zbl 0773.11019` and Lagarias (2003) entry 176 read.
- **Clark Kimberling**, *OEIS A050096* (`https://oeis.org/A050096`). Read in full; nearest OEIS relative found in the searches logged, defining a distinct `(8, 3)` greedy permutation recurrence.
- **J. L. Rouet and M. R. Feix**, *"A generalization of the Collatz problem. Building cycles and a stochastic approach"* (`https://doi.org/10.1023/A:1015122111180`, Journal of Statistical Physics, 2002) — a neighbouring result: cycles of generalized Collatz maps; seen as a search snippet only.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. No independent Palomar Comparator replay has been run.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
