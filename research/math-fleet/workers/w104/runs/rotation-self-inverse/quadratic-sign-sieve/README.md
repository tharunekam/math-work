# Quadratic mixed-sign sieve: four new even anchors

W104/W23 continuation at c173a33bae3492466dc1eba52a1b1024842c9034. Ordinary proof, not a registered submission or a complete Lean proof. Previous odd-anchor certificates, earlier torus inverse-ground result and original W23 attribution are retained.

## General theorem

Let q=2^m, K=GF(q), L=GF(q^2), d a unit modulo q^2-1. Put a=gcd(d-1,q-1), b=gcd(d+1,q-1), c=gcd(d-1,q+1), t=gcd(d+1,q+1). If the differential uniformity of x^d is at most four, then

    a+b+c+t-2 <= 4 (q-1)/a.                         (1)

This requires no involution hypothesis. For an involution, ab=q-1 and ct=q+1, hence

    a+c+t-2 <= 3b.                                  (2)

Proof: write G,H for the ground subgroups of orders a,b, and U for the norm-one group of order q+1. All selected direction-one translation pairs have outputs in I={r^(1-d): r in K*}, of size (q-1)/a.

First take all unordered pairs of distinct fixed points in G union {0}. Normalizing {x,y} by r=x+y gives derivative output r^(1-d). Two such original pairs yield the same normalized pair exactly when they differ by multiplication by an element of G: take a nonzero endpoint to see that the multiplier belongs to G. The action is free because its order is odd and a permutation of two points cannot have odd order other than one; fixing a nonzero endpoint forces the multiplier to be one. There are a(a+1)/2 original pairs, so exactly (a+1)/2 normalized pairs.

Second, for each inversion class of h in H without 1, take {h,h^(-1)} and normalize by h+h^(-1), a nonzero ground element. Its d-th powers exchange, so its output is again in I. The ratio of its two endpoints determines h^2 up to inversion, so the normalized pairs are distinct (squaring is bijective). There are (b-1)/2 such pairs. None is a first-type pair: for nonzero endpoints the ratio would have to be both in G and in H, whose intersection is {1}; zero endpoints cannot occur here.

Third take the union of the subgroups of U of orders c and t, omitting 1. They intersect trivially because q+1 is odd. Normalize {u,u^(-1)} by s=u+u^(-1), which lies in K* since u^q=u^(-1). On this subgroup the d-th power either fixes or exchanges the endpoints, so the normalized output is s^(1-d), in I. The same ratio argument yields (c+t-2)/2 distinct pairs. These lie outside K since each normalized endpoint has relative trace one, whereas ground elements have trace zero. Hence all three families are disjoint.

Every output of uniformity at most four accommodates at most two translation pairs; the three families give (a+b+c+t-2)/2 distinct pairs in I. Counting proves (1), and ab=q-1 in the involution case proves (2). A violation gives at least six distinct actual field inputs, not just a formal moment inequality.

## Application to the unfinished odd anchors

The preceding odd census (b5a28d02d9f8c8b99536bbe17e6eff42bb916de2, 4959a4c11e5f41409da945d5d8add03ad00f8026, 37ff7f1af6a154bba403887ed0af947fdf089eb3) leaves 18 odd involution classes in half-degrees 67,71,73,79,81,87,91,95. Every rotation-self-inverse unit in even degree can be rotated to a literal involution: its square is 2^j modulo the ambient order, and reduction mod 3 forces j even, so rotate by 2^(-j/2). Ground restrictions already excluded in odd degree remain excluded by subfield restriction. Inverse-ground restrictions are covered by the earlier inverse-ground torus theorem (also referenced in odd-diagonal-anchors/DIAGONAL.md); those give only the inverse orbit, not two distinct orbits. For each unresolved ground sign, factor q+1 into prime powers and enumerate all possible fixed torus orders c. Each prime power is assigned one sign because the two factors of d^2-1 are coprime at odd primes.

For the remaining lifts apply (2), then the earlier ambient diagonal bound A<=3B with A=ac,B=bt, then proper even-subfield descent. The last test is valid for each proper odd divisor k>1 of m: the earlier anchors through 63 force the restriction in dimension 2k to an inverse rotation. A literal involution within that orbit is either -1 or -2^k (order of 2 is 2k). Therefore its torus signs modulo 2^k+1 are constant; equivalently gcd(c,2^k+1) is 1 or 2^k+1. These are necessary tests only.

The independent integer enumerations (Python and BigInt) agree:
| half-degree | residual ground signs x torus signs | (2) | ambient | descent | remaining |
|---|---:|---:|---:|---:|---:|
| 67 | 8 | 8 | 0 | 0 | 0 |
| 71 | 8 | 6 | 0 | 0 | 2 |
| 73 | 8 | 8 | 0 | 0 | 0 |
| 79 | 12 | 12 | 0 | 0 | 0 |
| 81 | 192 | 118 | 2 | 56 | 16 |
| 87 | 16 | 16 | 0 | 0 | 0 |
| 91 | 256 | 170 | 3 | 61 | 22 |
| 95 | 128 | 118 | 1 | 6 | 3 |
| total | 628 | 456 | 6 | 123 | 43 |

Consequently degrees 134,146,158,174 are now ordinary complete in the rotation-self-inverse sector, and so are their dyadic multiples by the existing inverse-ground transfer theorem. This does NOT close odd degrees 67,73,79,87 themselves, does not classify unrestricted a(n), and does not solve universal H4. The other four even anchors retain 43 literal sign choices in total; they are not asserted to be distinct rotation orbits or actual four-uniform powers.

The local Python primality audit verified complete recursive Lucas certificates for 138 primes including 2, and exact prime-power products and coprimality. The independent small-field replay checked all literal involutions plus deterministic unit samples in half-degrees 2..7: 241 exponents, 2683 normalized pair outputs, with every violated inequality confirmed by three distinct pairs. No direct high-degree six-input witness is claimed; the high-degree exclusion is by the counting theorem. The Lean candidate checks the finite cardinality argument and explicit arithmetic at the four completed anchors, but the selected-pair construction and full field transfer are not yet formalized. The previous upstream parent paths are still absent; do not file any of the held dependents.

Run python3 audit.py (SymPy is used only to propose p-1 factorizations; all primality claims are verified recursively by modular exponentiation and gcd). The independent small-field replay and original local certificate data are preserved in the local research packet.
