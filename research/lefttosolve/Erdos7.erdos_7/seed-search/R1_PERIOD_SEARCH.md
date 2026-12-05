# Three finite residue searches for Erdős 7

The first reduction asks for a positive number of uncovered residues small enough for a repair with a fresh odd prime. Write $D$ for the number of nonunit divisors of a period $M$ and $p$ for the first odd prime absent from $M$. The budget for the exact uncovered count $h$ is $(p-2)h<D$. Each experiment assigns one residue to each divisor greater than one.

| Period | Nonunit divisors | Fresh prime | Allowed holes | Fewest holes observed | Universal lower bound |
|---|---:|---:|---:|---:|---:|
| 135,135 = 3³ · 5 · 7 · 11 · 13 | 63 | 17 | 1–4 | 13,878 | 6,115 |
| 11,486,475 = 3³ · 5² · 7 · 11 · 13 · 17 | 191 | 19 | 1–11 | 656,385 | 76,392 |

The two smaller periods serve as calibration cases. The first has digit-box size 23,040 and raw mixed weight 6017/7680. The second has box size 1,474,560 and raw weight 169611/163840, which exceeds one. The semiprime intersection bounds for these same factorizations are respectively 3385/4608 and 19419/20480. Multiplying the complementary fractions by the box sizes gives the universal lower bounds in the table. The search evaluated specific assignments and gives no bound on other periods.

The search uses the MT19937 generator, a random initial residue for each divisor, and a shuffled coordinate order in every sweep. Each coordinate changes to a residue maximizing the newly covered points among the candidate residues and its incumbent. For small divisors the candidate list is exhaustive. For larger divisors it samples residues, preferentially from uncovered points. Ties are resolved by the seeded generator. The JSON files record the seeds, search parameters and the best assignment in ascending order of divisor. A separate Python implementation reconstructs the divisors, marks every class in a fresh byte array, checks the incremental count, and hashes the whole coverage bitmap. Byte 0 denotes an uncovered residue, and byte 1 denotes a covered residue, in ascending order from zero.

```bash
g++ -std=c++17 -O3 -Wall -Wextra -pedantic r1_period_search.cpp -o r1search
./r1search 135135 63001 8 12 96 | cmp - r1-calibration.json
./r1search 11486475 63101 2 5 32 | cmp - r1-search.json
python3 verify_r1_search.py r1-calibration.json r1-search.json
```

A repeat produced byte-identical assignments. Both repeat searches and the independent verifier took 9.759 seconds together. For the smaller period, residue 4 is the first hole and the bitmap SHA-256 is `365223902bbdf36a5491695b40e59c89c3b8a73af8b08bf36589b82aa323543c`. For the larger period, residue 3 is the first hole and the SHA-256 is `befecd20e0ca21e2bba35cd6d09492e685fe287e2d5c4be54fd82d97ab315849`.

## An assignment over 1,003,917,915 residue classes

A third run used $M=3^3 · 5 · 7 · 11 · 13 · 17 · 19 · 23 = 1,003,917,915$, with 511 nonunit divisors and fresh prime 29. R1.H1 requires **1 through 18 holes**. The single-star semiprime intersection bound on these eight coordinates is 25134553/24330240, which exceeds one. The assignment tested leaves **52,131,762 holes**, with residue 4 the first. The result applies to this assignment.

The deterministic search used NumPy 2.3.5 and PCG64 seed 63201. It drew 100,000 uniformly sampled integers with replacement and optimized residues for divisors at most 32,768 in seven sweeps. It then assigned each larger divisor a residue covering the maximal number of as-yet-uncovered sample points. The final 2,657 uncovered sample points were measured on the sample used for optimization. The recorded full-period count comes from a separate exact check.

The verifier recovered all divisors directly from the period and marked every congruence class in successive 1 MiB segments. Hashing all 1,003,917,915 coverage bytes in increasing residue order gave SHA-256 `22460b43483ca0838b466b342caa013fc537585c289fab5c1fe9f691d102a7fa`. The segmented check took 2.412 seconds. A second enumeration by CRT fibres found the same cardinality and first hole.

```bash
python3 sample_r1_period.py | cmp - r1-eight-prime.json
python3 verify_r1_segments.py r1-eight-prime.json | cmp - r1-eight-prime-check.json
```

[Exact R1.H1 target](https://lefttosolve.com/p/Erdos7.erdos_7.R1.H1)

A subsequent exact calculation ruled out the entire period 1,003,917,915. For every assignment of its residues at least 341,481 cells of the period stay uncovered. The 18-hole repair budget is therefore unattainable at this period. [Independent counting proof](./LAYERED_STAR_REVIEW.md) · [Exact computation](./layered_star_receipt.json)
