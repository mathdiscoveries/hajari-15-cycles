# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact replay of every computed number in `hajari-15-cycles`. | Sections 2, 3, 4, 7 | 44 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

Programs may also serve as cross-checks. A cross-check repeats a result established independently.

| Statement | Proof and assumptions | Program and role |
| --- | --- | --- |
| Prop. 7 (Section 4 secondary): Hermetic stdlib Python replay (compute.py, cross-checked against data/sweeps-k3-101.tsv) certifies from scratch the 473,536-triple converse box (0 disagreements), all 735,691 family 15-cycles (15 <= k <= 1,001), 44,200 listed 3-cycles (3 <= k <= 101), even-range sweeps through k = 25, exhaustive odd-range b >= 2a sweeps across all 50 odd moduli 3 <= k <= 101 (E_{>=2}(101) = 100, lengths 15..135 attained by -211, b = 2a on every cycle found, exact Fraction bounds 64/10000 <= E_{>=2}(k)/k^2 <= 114/10000 for 33 <= k <= 101 with min 24/61^2 at k = 61 and max 102/95^2 at k = 95), [-10^6, -1] negative sweeps (k <= 11) + pure-integer b < 2a length floors (1,565, 821, 1,411, 530, 866), positive-start sweeps [1, 10^5] across all 50 odd 3 <= k <= 101 (0 cycles, 0 unresolved), and 4/4 negative-mutation controls | The full claim relies on a certificate. Secondary external compute-scale replay beyond Lean kernel scale (not in main-result or abstract denominators). Fully replayed from scratch by hermetic stdlib Python compute.py and cross-checked against portable data/sweeps-k3-101.tsv. | `paper/compute.py` (Hermetic standard-library Python verifier independently replaying all secondary Section 4 computations, sweeps through k = 101, b < 2a length floors, positive-start sweeps to 10^5, and cross-checking data/sweeps-k3-101.tsv from scratch.) |

The paper lists these external checks.

- `paper/compute.py` checks the hypothesis Secondary Section 4 external replay (Prop. 7(1)-(3)): hermetic exact floor-division (x // k, exact integer and Fraction predicates, zero floats in predicates) verification of the 473,536-triple converse box (0 disagreements, 19,532 members), all 735,691 family 15-cycles across odd 15 <= k <= 1,001 (5,727 through k = 201; 46,627 through k = 401; 0 failures), all 44,200 Matthews listed 3-cycles across odd 3 <= k <= 101, full even-range negative sweeps over [-2(k-1)k^2, -1] for odd 3 <= k <= 25, exhaustive odd-range negative sweeps over (-2(k-1)k, 0) for all 50 odd moduli 3 <= k <= 101 cross-checked row-by-row against data/sweeps-k3-101.tsv (E_{>=2}(101) = 100, lengths 15..135 with witness -211, b = 2a on every cycle found, exact Fraction bounds 64/10000 <= E_{>=2}(k)/k^2 <= 114/10000 for 33 <= k <= 101 with min 24/61^2 at k = 61 and max 102/95^2 at k = 95), exhaustive negative sweeps over [-10^6, -1] for k in {3, 5, 7, 9, 11} paired with pure-integer b < 2a length floors (1,565, 821, 1,411, 530, 866), exhaustive positive-start sweeps over [1, 10^5] for all 50 odd 3 <= k <= 101 (0 positive cycles, 0 unresolved orbits), 4/4 negative-mutation controls, and the Section 1 Python box.

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
The timed runs used Python 3.11.2.
The Python import scan found no third-party imports.

These files belong to the edition 2026-12-30-v9 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `57ff80b5908b5f8ab91bdedd3c1d324dfcad8ffb0c0ff4b0724aea108d8520ad`; of this copy: `96a24afd537fbf610551361b29ffbe6c30816f3e37af8183caeba34ea0af50ff`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `5578a23615177f555320f150c94aa2c9e13c7e4a982bcbbb709a754b1b91abf1`; of this copy: `5ed4857b29129e76e61fdac0cadfffec920caf0bb12b533b98408cf656c1ee2f`.
