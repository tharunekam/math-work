# A smaller sufficient threshold from the restricted far range

Every integer pair c>m≥32,188,945,707 admits an exact c-edge-coloring of the countably infinite complete graph in which no infinite induced complete subgraph uses exactly m colors. The [preceding deterministic field bound](field-directions.md) already covers m≥59,005,785,927. We give the argument on the interval between these two endpoints.

## The far range

Write T(k)=k(k−1)/2, taking k least with T(k)≥m. The [balanced four-role construction](../affine-grid/direction-cycle/quantitative-1500.md) only requires c≥T(36(k+1)−1)+2, after the already proved triangular exceptions. In the remaining cases m≥T(k−1)+3. The separately verified restricted far-range estimate is

    1300 (T(k−1)+3) − 648 (k+1)² − 2 = 2k² − 3246k + 4550.

This polynomial is positive and increasing at and beyond k=1623. Throughout the new interval m>T(1622). Thus c≥1300m suffices there. This polynomial refinement and its independent native proof checks were first recorded in the concurrent [sieve support packet](https://github.com/tharunekam/math-work/commit/765ccb1d8824acdf361bda49107a762be47fddb2).

## The near range

Suppose m<c≤1300m and put g=c−m. One of the primes 1301,1303,1307,1319 and 1321 does not divide g, because their product 3,860,512,055,680,079 exceeds 1300·59,005,785,927. Choose such an a. Take W=18,432 and select b in the last W consecutive integers at or below floor((c−2)/a). The same common-shift argument as in the preceding field bound applies. For the first eight primes through 19, the cyclic period is 9,699,690. The maximum single-residue losses are summed over the 207 primes 19<p<1321. Every cyclic start leaves at least one candidate. The first minimizing start, s=2,412, has 3,157 eligible indices and summed losses of 3,156. The maximum lower bound is 77. Choose a surviving b and define r=c−1−ab and L=ab−g. Then 1≤r≤aW and L is coprime to a!.

Take q=24,348,673, a prime exceeding 1321W=24,348,672. Its square exceeds the upper endpoint of this interval and b<1300m/a<m, so b vertices embed in its affine plane. At M=1321(q+W)+2=32,188,945,707 we obtain L≥M−1−1321W=1321q+1>aq. For every candidate prime a the integer (a−1300)M−a(aW+1) is positive. Its smallest value, 990,922,774, occurs at a=1301. It follows that L>1300m/a>b. These are precisely the hypotheses of the finite-plane coloring. The resulting exact c-coloring avoids m.

The [verifier](reduced-band.mjs) recomputes the entire cyclic scan, checks specific windows by direct residue counts, verifies the primes and integer margins, and checks the quadratic bound. Run `node reduced-band.mjs` to reproduce [the results](reduced-band.json). This range has a mathematical proof and finite arithmetic verification. Native Lean formalization is pending.
