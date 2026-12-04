# A strict lower bound on the largest denominator prime for affine A087597 endpoints

The original question asks whether infinitely many triangular numbers have triangular decimal adjacent-digit difference. In the affine case, consider an integer phase of \(n=(a10^k+b)/d\), with \(a>0\), \(d>1\), \(\gcd(d,10a)=1\). The leading decimal value of \(T_n\) is \(U=a^2/(2d^2)\). If \(8\Gamma(U)\), the leading coefficient of eight times the adjacent-digit difference, is a positive rational square, write \(e^2\) for the part of its reduced denominator coprime to ten. For such a full-degree affine endpoint, **the largest prime dividing \(de\) must exceed \(Q=56{,}598{,}313\)**. The earlier lower bound allowed equality. The comparisons below examine that equality case. A larger prime in \(e\) can supply the required maximum even when \(d\) is small. [Original sequence](https://oeis.org/A087597) · [Endpoint definitions and previous exclusions](EXCEPTIONAL_FRONTIER.md) · [Prior archive receipt](exceptional-publication-receipt.json)

## If the supplying prime occurs on one side

For each compared prime \(p\) below, a unique other prime \(q\) in the allowable support has decimal order divisible by \(p\). If \(q\) divided only one of the denominators, a shift through one \(p\)-th of the combined period would make the corresponding digit tails on that side describe a specific family of \(p\)-point sets. On the other side the shift would either fix the tail or visit a translated equally spaced grid. A genuine endpoint requires the multiset of two-digit output prefixes to agree with the multiset of adjacent-difference pairs read from three-digit input prefixes. [Mixed-grid theorem](affine-positive/mixed-small-grid.md)

| Compared prime \(p\) | Prime \(q\) supplying \(p\) in its decimal order | Parameter pairs on the mixed side | Orbits under a one-digit shift |
|---:|---:|---:|---:|
| 7 | 127 | 112,014 | 21 |
| 11 | 23 | 5,566 | 11 |
| 13 | 599 | 4,656,626 | 6 |
| 23 | 599 | 8,238,646 | 4 |

The finite checks include every translation of each point set, with equality at digit boundaries treated by a half-open interval. All three computed comparisons failed at the first representative of every orbit. The fourth orientation would turn an invariant input word into a changing output word, which the digit-difference map cannot do. Thus each of 127, 23 and 599 must divide both denominators or neither. Occurrence of 7 in either denominator forces 127 on both sides, occurrence of 11 forces 23 on both sides, and occurrence of 13 or 23 forces 599 on both sides. For instance, \(d=7Q\) is excluded under this joint prime hypothesis. [Four-grid code](affine-positive/mixed_small_grids.py) · [Seven-grid receipt](affine-positive/mixed-grid-p7.json) · [Eleven-grid receipt](affine-positive/mixed-grid-p11.json) · [Thirteen-grid receipt](affine-positive/mixed-grid-p13.json) · [Twenty-three-grid receipt](affine-positive/mixed-grid-p23.json) · [Independent review](independent/affine-mixed-small-grid-review.md)

## If the supplying prime occurs on both sides

There is an additional comparison when both denominators contain the supplying prime \(q\). Give the translated input and output points the same labels using powers of a common generator. A true solution requires each labelled pair of input differences to equal the output block at the same label. Subtract the value at label zero from every other two-digit block modulo 100. The resulting vector removes a common output translation and retains the selected labels. The tests normalize the input by an ordinary decimal shift and compare it with every possible output parameter pair. Any survivor must also pass after the next simultaneous digit shift. [Shared-prime theorem](affine-positive/shared-small-grid.md) · [Ordered-grid program](affine-positive/shared_small_grids.cpp)

| Compared prime \(p\) | Shared prime \(q\) | Labelled joint representatives tested | Survivors after the first position | Survivors after all necessary comparisons |
|---:|---:|---:|---:|---:|
| 7 | 127 | 2,352,294 | 5 | 0 |
| 11 | 23 | 61,226 | 1 | 0 |
| 13 | 599 | 27,939,756 | 0 | 0 |
| 23 | 599 | 32,954,584 | 0 | 0 |

Consequently 127, 23 and 599 are each excluded whether they occur in one denominator or in both. The order condition then removes 7, 11 and 13. The remaining candidate prime factors of \(de\) at joint maximum \(Q\) belong to \(\{3,31,487,Q\}\). [Receipt for 7](affine-positive/shared-grid-p7.json) · [Receipt for 11](affine-positive/shared-grid-p11.json) · [Receipt for 13](affine-positive/shared-grid-p13.json) · [Receipt for 23](affine-positive/shared-grid-p23.json)

The independent audit recompiled the four shared-grid tests and derived the exhaustive comparison separately, including the common ordering and the carry boundaries. [Independent shared-grid review](independent/affine-shared-small-grid-review.md)

## Removing 31 and 487

In the remaining support, 31, 487 and \(Q\) occur to exponent at most one in either of \(d,e\). The three-grid inequality bounds the exponent of 3 by three. For the least common multiple \(L\) of the two decimal periods, a shift through \(L/5\) places isolates the \(31^2\) component, traversing an orbit of length five. If 487 occurs, a shift through \(L/9\) places yields an orbit of length nine on the \(487^2\) component. A \(3^6\) component can then contribute one additional translation \(\ell j/3\) at label \(j\). Both slopes are allowed to range independently over every possibility. [Final order and grid argument](affine-positive/final-suppliers.md)

The calculation compares ordered digit blocks as above, allowing the active prime to occur on the input side only, the output side only or both. Every one-sided placement failed at the first position. The table records the complete progression for shared placements, where surviving pairs must keep their two parameter values associated through every ordinary digit shift. [Program](affine-positive/final_suppliers.cpp)

| Supplier | Starting pairs, output only | Starting pairs, input only | Starting pairs, shared | Shared pairs after each comparison |
|---:|---:|---:|---:|---|
| 31 | 930 | 2 | 1,860 | 3, 2, 2, 1, 1, 1, 0 |
| 487 | 2,130,138 | 4,383 | 1,037,377,206 | 67, 4, 1, 0 |

Removing these two primes leaves only 3 and \(Q\). The orders at smaller primes cannot supply the factor \(2^3\) in \(Q-1\), so if \(Q\) divides the output denominator it must also divide the input denominator. The input would therefore have the form \(3^hQ\). The previous checkpoint excluded every such input when the joint maximum equals \(Q\). Alongside the earlier bound \(\max_{p\mid de}p\ge Q\), this proves the strict inequality. [Independent review of the final exclusions](independent/affine-final-suppliers-review.md) · [Receipt for 31](affine-positive/final-supplier-31.json) · [Receipt for 487](affine-positive/final-supplier-487.json) · [Exclusion for every power of three](affine-positive/three-grid-cycle-obstruction.md) · [Earlier joint lower bound](affine-positive/prime-order-descent.md)

The unrestricted A087597 infinitude question remains open. The archive records ordinary proofs and exact finite calculations. The fields for a new Lean run, official check, publisher-ready proof and canonical upstream merge are false. [Exact new paths](supplier-frontier-allowlist.txt) · [Content manifest](supplier-frontier-manifest.json)
