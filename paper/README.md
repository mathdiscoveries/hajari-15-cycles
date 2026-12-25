# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact replay of every computed number in `hajari-15-cycles`. | Sections 2, 3, 4, 7 | 44 s |
| `paper/figures/make_growth_region.py` | Generate Figure 3: Parameter rectangle at k = 101 and cycle-count growth through k = 1,001. | not named in the text | 2 s |
| `paper/figures/make_hero.py` | Generate Page-1 wide-banner Hero Graphic for `hajari-15-cycles` (Draft 1). | not named in the text | 1 s |
| `paper/figures/make_trajectories.py` | Generate Figure 2: 15-step magnitude staircase (k=13) and carry cascade (k=15). | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

| Statement | Proof | Program |
| --- | --- | --- |
| Prop. 7 (Section 4 secondary): Hermetic stdlib Python replay (compute.py, cross-checked against data/sweeps-k3-101.tsv) certifies from scratch the 473,536-triple converse box (0 disagreements), all 735,691 family 15-cycles (15 <= k <= 1,001), 44,200 listed 3-cycles (3 <= k <= 101), even-range sweeps through k = 25, exhaustive odd-range b >= 2a sweeps across all 50 odd moduli 3 <= k <= 101 (E_{>=2}(101) = 100, lengths 15..135 attained by -211, b = 2a on every cycle found, exact Fraction bounds 64/10000 <= E_{>=2}(k)/k^2 <= 114/10000 for 33 <= k <= 101 with min 24/61^2 at k = 61 and max 102/95^2 at k = 95), [-10^6, -1] negative sweeps (k <= 11) + pure-integer b < 2a length floors (1,565, 821, 1,411, 530, 866), positive-start sweeps [1, 10^5] across all 50 odd 3 <= k <= 101 (0 cycles, 0 unresolved), and 4/4 negative-mutation controls | by the program, not in Lean | `paper/compute.py` |

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib, numpy.

These files belong to the edition 2026-12-17-v5 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `4273e5f1df8d45a3102a0c83d71e2eaa7bbc3b9686aff4bb9d05c81d40e969ec`; of this copy: `e730ed16c27804c54ceb84653bad562e9a49a63922b49f17c697cff955ee4b87`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `5578a23615177f555320f150c94aa2c9e13c7e4a982bcbbb709a754b1b91abf1`; of this copy: `5ed4857b29129e76e61fdac0cadfffec920caf0bb12b533b98408cf656c1ee2f`.
