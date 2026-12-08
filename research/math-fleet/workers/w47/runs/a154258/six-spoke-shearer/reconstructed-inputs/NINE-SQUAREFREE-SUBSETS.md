# Complete seven-coordinate obstructions among the first nine coordinates

Let P={7,11,13,17,19,23,29,31,37}. On each of the 36 seven-element subsets U of P, the complete model with state periods dividing 6·product(U) leaves eligible Fibonacci index pairs for both input parities and arbitrary forbidden characteristic residues. Every singleton, pair, triple and higher interaction on U is allowed. The eight cases without 37 use all-seven-eight-cover.md. The 28 cases with 37 add 56 parity certificates here.

For eight-coordinate models containing 37, both parities are certified on U=P minus {7}. The following rows give every passing case for eight coordinates containing 37 in this computation. The model on the original eight coordinates also passed in the earlier result.

| Coordinate removed from P | Input parity | Certified number of surviving pairs | Starting grid |
| --- | --- | ---: | ---: |
| 23 | odd | 3052469421203203922 | 143385495534379868550 |
| 19 | odd | 6080312981101196525 | 208373585739864413250 |
| 17 | odd | 11633162682745291112 | 261406769837046330750 |
| 13 | odd | 36265547924128731077 | 467159195128140862050 |
| 11 | odd | 60953651886630143385 | 640793586237715341750 |
| 7 | even | 90921607068320725837 | 1680291896271365582400 |
| 7 | odd | 277629017607984926029 | 1766089640118581307750 |

## Arithmetic evidence

The 255 new non-singleton supports each contain 37. For both odd order modes m=1,3, the candidate prime has p=1 mod 2mD and divides the integral cyclotomic value P_(mD), where D is the product of the support. Two independently implemented Lucas trace recurrences screen all split candidates to 16,384mD, except for a 4,096mD cutoff whenever the larger integer would exceed the verifier's exact machine-integer range. Actual possible primes above that bound are charged using the ordered progression. If a (known) candidate prime divides P_(mD), its integer binary logarithm rounded downward may be subtracted from the upper bound 2+0.7 phi(mD) for log2 P_(mD). For k residual primes after the BmD screen, a lower bound on their total binary logarithm is the sum of floor(log2(1+2mD(B/2+i))) for 1≤i≤k. The code calculates this sum by counting the integers above each threshold 2^j and binary-searches the maximum k. Every calculation of a factor ceiling is integral.

All eight pairs with 37 also use the stronger 4,294,967,296-multiplier primitive-factor receipts. For every extracted prime the program independently histograms and sorts the sums on the *entire* mixed pair support through full period, for all applicable ordinary and squared phases. These full-support profiles typically improve the geometric bound. Four further unfactored residuals, in both modes for 7×37 and the base mode for 11×37 and 13×37, have full-support discriminant certificates. They establish the same exact fiber bounds for every prime divisor of those residuals. This use of full-support cells differs from the fixed-core 37-digit cells in NINE-COORDINATE-PAIR-LINKS.md.

For larger supports each extracted characteristic gets its explicit split-torus point bound; all unseen characteristics use the monotone, characteristic-dependent bound at the first unchecked size. The paired ordinary-side restrictions give a symmetric upper chain. Adding actual or geometric bounds by side and jointly across sides dominates the two simultaneous counts for every choice of forbidden residues. The starting grids may be shrunk to the certified safe singleton widths before applying these upper bounds.

## Which one-sided subgrids need a positive polynomial

On one side write Q_F for the disjoint-support polynomial of any family of bad events F. Deleting an event e gives partial derivative -Q_Y, with Y consisting only of events using coordinates disjoint from e. Each remaining event has support size at least two after the singleton restriction. Thus Y lives on at most |U|-2 coordinates. For every such coordinate subset the exact verifier checks strict positivity of the union-bound margin, on each side separately. For every subfamily there, the deletion recurrence then gives 1-sum p_i ≤ Q_F ≤ 1. Consequently -Q_Y≤0 for every derivative of the global polynomial throughout the allowed box, including derivatives of arbitrary subfamilies. If a full global value is positive, all subfamilies have positive value and the finite deletion ratio theorem bounds avoidance probability by Q. A nonpositive one-side value is already a valid lower bound. This permits the simultaneous two-side calculation irrespective of the sign of the individual final polynomials.

The empty term and all disjoint pairs of events contribute positively. Single events and triples have negative signs. The per-matching paired objective is affine separately in each support count pair, so its conservative extrema can be computed at the two-sided upper-chain vertices. We drop the positive fourth-order term. No fifth-order matching exists in nine coordinates. Two independent enumerations produce identical integer terms. A tuple-parity is recorded as a theorem only when its complementary subgrid test and final lower bound are both strictly positive. The full nine-coordinate squarefree model remains open under these estimates.

For each fixed even modulus with odd characteristics supported on a successful family, every appropriately paritied class is locally admissible. The established progression-density theorem then gives a positive-density set of actual prime representations in each such class.

Run `node replay-nine-squarefree-subsets.js` here. It repeats the new split-prime screens, all full-support extracted-prime and four unfactored-residual fiber certificates, both matching enumerations and every registered final comparison.
