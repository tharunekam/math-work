# Collision bounds for the remaining residue classes

Fix the rows used for the small primes, leaving sites S. Give them nonnegative weights w, with total N. For a remaining modulus p, let cᵣ be the total weight in residue r. Its collision sum is
`Eₚ = ∑ᵣ cᵣ² = ∑_{i,j∈S, p∣i−j} wᵢ wⱼ`.
In particular, for unit weights it is `N + 2∑_{h>0, p∣h} #{(i,j)∈S² : j−i=h}`. Thus the same difference counts supply every modulus.

## A deterministic condition

For each selected row of weight m, Cauchy–Schwarz on the other p−1 rows gives
`(pm−N)² ≤ (p−1)(pEₚ−N²)`.
If the sum over remaining p of `(N + √((p−1)(pEₚ−N²)))/p` falls below N, no assignment covers S. The Lean theorem allows arbitrary nonnegative real weights and partitions, including classes of distinct sizes for each modulus. The proof uses the sum of the weights of the selected rows as an upper bound on covered mass. The test holds for each assignment separately.

## An integer refinement

For integer row counts, `(c−k)(c−k−1) ≥ 0` for every integer k. Summing over the other rows gives
`(m−k)(m−k−1) ≤ Eₚ−(2k+1)N + pk(k+1)`.
When an integer threshold M exceeds k and the right side is smaller than `(M−k)(M−k−1)`, every selected row has mass below M. Equivalently, if a row has mass m and q,r are the quotient and remainder of N−m by p−1, then
`Eₚ ≥ m² + (p−1)q² + (2q+1)r`.
The least possible energy with this m is attained when the other rows have counts q and q+1. This argument only needs the total and the pair count. It avoids evaluating the largest actual congruence class for every modulus.

## Finite check

For the interval from 1 through 40, the benchmark fixes rows for an initial segment of the primes and checks whether the sum of the remaining bounds is below the number of surviving sites. The third column below uses the real inequality rounded down to an integer. The last uses the largest observed size of an actual residue class.

| Fixed primes | Assignments | Real bound certifies | Integer bound certifies | Actual largest classes certify |
| --- | ---: | ---: | ---: | ---: |
| 2, 3, 5 | 30 | 0 | 20 | 26 |
| 2, 3, 5, 7 | 210 | 0 | 206 | 206 |
| 2, 3, 5, 7, 11 | 2,310 | 680 | 2,310 | 2,310 |

This gives another finite obstruction to an interval of length 40 with primes through 23. The earlier W66 work already established the sharp value Y(23)=39. The unresolved asymptotic question is whether useful bounds on these collision sums, or on joint incidences of the selected rows, hold for the worst initial assignments at length x^(1+ε).

The Lean source gives the real row inequality, its expression in pair counts, the all-assignments obstruction, and the integer threshold inequality. Run `check_energy.py` to reproduce the finite results independently of Lean.

Capping each capacity by ⌈40/p⌉ yields the same three rows of benchmark counts. The pre-sieved sites also occupy a single parity, and along a row for odd p the parity alternates. This improves the geometrical cap to ⌈⌈40/p⌉/2⌉. With that cap the real test certifies 2/30, 58/210 and 1,918/2,310 assignments, while the integer test certifies 22/30, 206/210 and 2,310/2,310. The companion paper barrier concerns the uncapped method only.
