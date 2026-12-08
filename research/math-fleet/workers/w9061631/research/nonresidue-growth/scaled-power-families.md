# Scaled divisor growth at nineteen canonical prime offsets

Write m=5B−1 where 5B divides 278460, and n=(p+m)/(5B). Then x=Bn is an admissible first denominator whenever p≥m/2. For a factor q of n, consider all powers of its residue times divisors of B. If any two of these scaled powers sum to zero mod m, then multiplying by q strictly grows the divisor-residue set until an actual unweighted witness already exists. The induction starts with every divisor of B, including composite and repeated factors. In the absence of an opposite pair each residue set has at most floor(m/2) members.

For prime m, its nonzero residues form a cyclic group. A subgroup H stabilizing an opposite-free set is impossible if −b/a belongs to H for some a,b dividing B. The script checks every subgroup order d dividing m−1 by the equality (−b/a)^d=1. It supplies explicit a,b for every obstructed prime-order subgroup. Intercepting all prime-order subgroups implies that every nonidentity factor forces strict growth. A zero residue supplies an opposite pair immediately.

| Prime offset m | Initial scale B | Maximal possible subgroup orders | Sufficient nonidentity factor count |
| ---: | ---: | --- | ---: |
| 19 | 4 | 3 | — |
| 29 | 6 | 1 | 11 |
| 59 | 12 | 1 | 24 |
| 89 | 18 | 11 | — |
| 139 | 28 | 3 | — |
| 179 | 36 | 1 | 81 |
| 389 | 78 | 1 | 187 |
| 419 | 84 | 1 | 198 |
| 509 | 102 | 1 | 247 |
| 1019 | 204 | 1 | 498 |
| 1259 | 252 | 1 | 612 |
| 2339 | 468 | 7 | — |
| 2729 | 546 | 11 | — |
| 10709 | 2142 | 1 | 5331 |
| 13259 | 2652 | 7 | — |
| 19889 | 3978 | 11 | — |
| 21419 | 4284 | 1 | 10674 |
| 39779 | 7956 | 1 | 19854 |
| 278459 | 55692 | 29 | — |

At offset 59 the six initial scale residues and all 58 nonidentity cases admit a short native power certificate, including residue 0. The Lean source proves the resulting pointwise divisor witness whenever at least 24 prime factors of (p+59)/60 lie outside 1 mod 59, with multiplicity. This criterion uses only p≡1 mod 278460 and p≥30. The independent exhaustive sorted-multiset computation sharpens 24 to 19 for the original 23 allowed modulus-59 endpoint rows. It leaves exactly 8,847 exceptional profiles, with a unique largest one consisting of nine factors in residue 2 and nine in residue 30. The finite input at offset 29 separately recovers its 60 exact profiles. Both numerical computations test unweighted and weighted pairs using exact modular arithmetic.

The Lean proof covers the generic scaled-growth result and the modulus-59 sufficient count 24. The exact 8,847-profile classification and the nineteen-subgroup catalogue are supplied with their deterministic integer replay.
