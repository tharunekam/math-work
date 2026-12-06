# Six-divisor obstructions below 19

For six distinct divisors at most `n`, the table gives the longest interval of consecutive integer slots containing fewer than six neighbors of those divisors. This completes the six-row classification at the remaining finite arguments. For `n < 6` there are no six distinct admissible divisors.

| n | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Largest bad width | 5 | 9 | 11 | 13 | 15 | 19 | 20 | 21 | 25 | 25 | 29 | 32 | 33 |

`small_six.py` performs an exhaustive monotone threshold search. For a fixed width W≥5 any witness has all its neighboring slots in some five-element subset T of the window. For each candidate T and divisor d, the search computes all possible offset residues modulo d for which every multiple occurs in T. It searches for six distinct divisors and one residue for each such that all pairwise residue differences are divisible by the corresponding pairwise gcd. By the generalized Chinese remainder theorem these conditions are equivalent to simultaneous realization by a common offset. In the successful case the checker reconstructs the offset and tests every slot directly against all six divisors. In the unsuccessful case it exhausts the five-subsets and every choice of compatible divisors and phases. For W<5, the first six divisors immediately give a certificate.

The upper endpoint `2*n` of the search is infeasible throughout this range. If a width of at least `2*n` admitted an obstruction, the midpoint argument in `six-row-extremum.md` would give the normalized shape. The six rows have exactly two hits apiece, and the CRT-compatible span satisfies k≥6. Consequently W≤3n−19<2n for n≤18, a contradiction. The lower endpoint zero is feasible. Shortening any bad window leaves no additional neighbors, giving the monotonicity needed for threshold search.

Each entry can be reproduced as `python3 small_six.py n`. The accompanying JSON stores the resulting integer offsets and six-row subsets. These are extrema in the six-divisor class; other sizes of Hall-obstructing families remain possible in the unrestricted matching problem.
