# Multi-sector cyclotomic descendant-forest deficit at level 18

The exact arithmetic replay gives the relaxed minimum for each of the 16 sector counts. The pinned Lean kernel verifies the minimum for all sixteen counts. It also verifies the strict individual dyadic gap for small deficits and proves positive deficit from each ordinary forest's cancellation and coefficient upper bound. [All sixteen minima](../../../../../lemmas/MultiSectorMinimum.lean) · [Positive deficit](sector-positivity-kernel.json) The arbitrary-multiplier theorem remains a research result. [Three-sector kernel receipt](three-deficit-kernel.json) · [Discreteness kernel receipt](sector-discreteness-kernel.json)

Let n be unitary perfect with unique repeated odd prime 53, a=v2(n) congruent to 2 mod 4, and 3 dividing a. Set k=2^18, A=53^k, e=v53(n). Let d be any odd positive divisor of e/k, with e/k odd and d<=1000. Define r=tau(d). Factor

    F=(A^d+1)/2 = ((A+1)/2) * product_{j|d,j>1} Phi_{2j}(A).

Every factor F_j is odd, greater than 1, coprime to 53, and divides the odd part of the 53-component. Since 53 is the only repeated odd prime, F is squarefree and all F_j are pairwise coprime. They are >1 because each cyclotomic factor is a product of |A-zeta| over its roots (in conjugate pairs), each modulus >= A-1. Each sector has its own nonempty root set, all supplied by the 53-component. By uniqueness of ordinary suppliers and decreasing ordinary edges, their complete ordinary descendant forests are disjoint. The four binary anchors 3,5,7,13 lie outside every sector (as in ../binary-anchor-complement/README.md); the same argument applies to any roots supplied by the 53-component. Every vertex of each forest is >=7.

Put m_j=k*phi(2j) (so sum m_j=kd), B_j=sum v2(p+1), V_j=sum v53(p+1), E_j=product (p+1)/p over its forest, and D_j=m_j-V_j. Exact cancellation gives

    2^B_j * 53^V_j = F_j E_j.

Write h_1=1 and h_j=0 for j>1. Normalize the sector factors using C_j=2^h_j F_j / 53^m_j. Thus C_j=Phi_{2j}(A)/A^phi(2j) for every j, including j=1. Then

    t_j=2^(B_j+h_j)/53^D_j = C_j E_j.

## Each deficit is positive, and bounded deficits force positive dyadic gaps

All roots of Phi_{2j} have modulus one. Since phi(2j)<=d<=1000, the product of their distances to A gives

    1-1000/A <= (1-1/A)^phi(2j) <= C_j
             <= (1+1/A)^phi(2j) <= 1/(1-1000/A) < 7/4.

The lower inequality is Bernoulli; the upper geometric bound follows by bounding each binomial coefficient by 1000^i. Also E_j <= (8/7)^B_j because each vertex >=7 and consumes at least one binary valuation unit. In particular E_j<2^B_j; since F_j < 53^(m_j+1), the cancellation identity forces V_j<=m_j. If V_j=m_j, then (7/4)^B_j <= C_j/2^h_j <7/4, impossible as B_j>=1. Hence all D_j>=1.

If the total D=sum D_j is <=k-3, each individual D_j<=k-3. Then

    C_j >= 1-1000/A > 1-53^(-D_j)

because 1000 < 53^3. Since E_j>1, t_j>1-53^(-D_j). If t_j were <=1, the integer power 2^(B_j+h_j) would be <=53^D_j-1 (53^D_j is odd and >1), giving t_j<=1-53^(-D_j). Contradiction. Thus each t_j>1, even in sectors whose normalized coefficient is below one. This avoids needing the least-root compensation used for the cubic sector.

The product of normalized coefficients is exactly 1+A^(-d). From the four binary anchors and the unitary product, product E_j <65/64. Thus the joint upper bound is

    product t_j < (65/64)(1+53^(-10)) = cap < 2.

Each sector independently has t_j>=R(D_j)=2^bit_length(53^D_j)/53^D_j. So a necessary condition is product R(D_j)<cap.

## Exact minimum total deficit

For fixed r, minimize sum D_j over positive integers with product R(D_j)<cap. The verifier enumerates all totals through 12000 via min-plus dynamic programming on the integer binary exponents. It discards a partial product only if it exceeds or equals the cap, which is safe because every future factor is >1. For each total S the strict cutoff exponent is bit_length(floor((cap_num*53^S-1)/cap_den))-1. The smallest exponent above one is bit_length(53^S), so since cap<2 at most one power can be feasible for a positive S. A second reverse reachability recurrence uses this uniqueness rather than minimizing exponents. Both computations agree on the exact relaxed minima for all sector counts 1 through 16. The arithmetic also exhausts every odd d<=1000 to check the maximum divisor count 16.

For r in the realized set of divisor counts, the result is:

| r | minimum total D | minimum sum B_j | necessary a (a=6 mod 12) |
|---:|---:|---:|---:|
| 1 | 114 | 652 | 666 |
| 2 | 250 | 1431 | 1446 |
| 3 | 397 | 2273 | 2286 |
| 4 | 533 | 3052 | 3066 |
| 5 | 669 | 3831 | 3846 |
| 6 | 816 | 4673 | 4686 |
| 7 | 952 | 5452 | 5466 |
| 8 | 1371 | 7852 | 7866 |
| 9 | 2073 | 11873 | 11886 |
| 10 | 2492 | 14273 | 14286 |
| 12 | 3896 | 22315 | 22326 |
| 16 | 6704 | 38399 | 38406 |

Let M_r be the listed minimum. If D>=k-2, the claimed lower bound follows trivially because M_r<=6704<k-2. Otherwise the individual positive-gap argument applies, and the DP excludes D<M_r. Consequently the union supplies at most kd-M_r copies of 53, so the outside contribution is at least e-kd+M_r. For all D (even those outside the small-gap regime), the joint ratio is (1+A^(-d))*product E_j>1, giving 2^(1+sum B_j)>53^D>=53^M_r. The four anchors consume seven more binary valuation units. All ordinary binary valuations sum to a, as in the split-cyclotomic packet. This yields the last column after rounding to a=6 mod 12.

For example d=15 has four sectors and conditional deficit >=533, rather than the two-sector bound 250 for the d=3 divisor. d=105 has eight sectors and deficit >=1371. These are conditional necessary bounds, not claims that any of the multiplier choices survive all other exclusions or that the relaxed minimizing tuples are realized. They do not bound the outside contribution from above or solve the root.

## Reproduction

Run python3 -I verify.py. Both DP recurrences execute in the same script and use exact integer arithmetic; see stdout.txt and receipt.json. `threeDeficit` proves the r=3 minimum 397 and shows that equality forces (125,136,136) up to order. `threeDeficitWitness` checks the attaining integer tuple without axioms. `threeSectorExponents` gives 2273 binary units and the resulting valuation bound 2286 under the stated anchor hypotheses. `sectorGapOfEuler` proves the strict lower gap from the coefficient lower bound and Euler improvement. `ordinarySectorPositiveDeficit` proves positivity from ordinary primes at least 3, without a minimum-prime search. `sectorPartition` constructs the union and complement for any finite, pairwise-disjoint root selection. `sectorAnchorBounds` derives the joint 65/64 Euler estimate and reserves seven binary units outside the union. `divisorGroupBounds` constructs these selections from the actual prime factors of any odd product dividing 53^e+1. The proof recovers each root product with multiplicity, so pairwise coprimality is a consequence of the supplier data. `cyclotomicCoefficientBounds` proves the degree-uniform bounds for Mathlib's actual polynomial evaluation; `oddDivisorSectorGap` specializes the discrete comparison for every odd divisor index at most 1000 under its strict Euler improvement. [Six-declaration cyclotomic receipt](cyclotomic-coefficient-kernel.json). The outstanding assembly connects the exact cyclotomic factor product and its ordinary-sector Euler increase. [Prime-root receipt](factor-groups-kernel.json) [Partition and anchor receipt](many-selections-kernel.json) The separate [finite theorem](../../../../../lemmas/MultiSectorMinimum.lean) covers every sector count through sixteen. [Three-sector Lean source](../../../../../lemmas/SplitForestThreeDeficit.lean) · [Discreteness Lean source](../../../../../lemmas/SplitForestSectorDiscreteness.lean)
