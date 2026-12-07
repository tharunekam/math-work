# Exhaustive even-width extensions of A087597 terms

For each positive even width h, this calculation finds every pair of positive A087597 terms (A,A′) such that A′ begins with the digits of A and has exactly h further digits. Leading zeros in the appended block are allowed. The calculation has no separate length cutoff for A. The sharp extension criterion gives 4n+2 < 7q, where A=T(n) and q=10^(h/2). For each qualifying positive n, the integer square root gives the first and last triangular child in [q²A,q²(A+1)−1]. Testing the complete adjacent-digit transform of each child therefore exhausts all pairs at the chosen width. The output records both indices and the exact triangularity witness for the child's digit difference.

| Appended digits | Parents satisfying A087597 in the required index range | Triangular children tested | Pairs with both members in A087597 |
|---:|---:|---:|---:|
| 2 | 12 | 22 | 3 |
| 4 | 20 | 250 | 3 |
| 6 | 32 | 2542 | 6 |
| 8 | 51 | 25450 | 3 |
| 10 | 63 | 254560 | 3 |
| 12 | 73 | 2545585 | 5 |

Run `node enumerate.js 2 4 6 8 10 12` to reproduce the table and all pairs. Independent direct enumeration produced the same counts and all six widths' positive pairs. These are exact finite classifications at specified widths. The digits appended to A are unrestricted. See [the parent bound](../PREFIX_RESULTS.md) and [the complete outputs](through12.json).
