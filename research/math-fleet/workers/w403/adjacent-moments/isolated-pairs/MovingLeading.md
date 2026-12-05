# How large a stationary minimum could permit an infinite moving family?

For all high-cluster sizes d≤1,000,000 and every stationary base with minimum exponent R≥25, the logarithmic sparsity conclusion of MovingClusters.md holds without any condition on representability of the base value. The stationary and moving supports can have arbitrary prescribed shapes. For 332,557 distinct sizes d≤1,000,000 this conclusion holds for every positive R. For a represented base with no polynomial family, the stronger bound after the base stabilizes is a constant depending only on d.

To test the leading condition from MovingClusters.md, an ordinary moving cardinality r must be one less than a power of two and lie between 1 and d. A top monomial of slope d and each slope 1 through d must occur, hence d≤2^r−1. The case r=1 forces d=1, already ruled out by the mod-four affine obstruction. For each remaining r let U_n be the odd part of n!. Then v₂(F−1)=v₂(U_(d+2)−U_r), as U_r is odd. An infinite family requires

R ≤ v₂(U_(d+2)−U_r)−min(v₂(r+1),v₂(d+3)).

The direct integer program calculates U_n modulo 2^64 and aborts whenever the difference is zero at that precision. It encountered no such difference. The independent C++ replay loops in the opposite order, using exact unsigned machine reduction, and reproduced every row below.

| Number of moving marks up to | Largest surviving R | First (d,r) attaining it | Sizes excluding identities at every R | Admissible pairs checked |
|---:|---:|---:|---:|---:|
| 100 | 6 | (56, 31) | 33 | 293 |
| 1,000 | 13 | (360, 15) | 326 | 5,130 |
| 10,000 | 22 | (6462, 511) | 3,286 | 83,778 |
| 100,000 | 22 | (6462, 511) | 33,384 | 1,101,863 |
| 1,000,000 | 24 | (448920, 65535) | 332,557 | 13,984,365 |

The pairs displayed in the table only satisfy the leading necessary condition. The tests establish no polynomial identity or collision at the remaining small minima. The bound concerns an arbitrary fixed base and offset pattern; their high translation and ordinary supports are unbounded.
