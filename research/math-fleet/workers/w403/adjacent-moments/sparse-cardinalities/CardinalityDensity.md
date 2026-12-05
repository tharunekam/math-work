# Sparse cardinalities for every fixed larger order

Let p be the smaller and q the larger of the ordinary terminal factorial order s and the exceptional terminal factorial order t+2. For each q, fewer than 1,000 q^(2/3) values of p≤q can admit a collision, regardless of supports, translations, parity or distance q−p. Consequently at most O(X^(5/3)) terminal pairs within X can admit a collision; the fraction tends to zero. This estimate is uniform in the larger order. It is independent of the exponential estimate in support width, and leaves individual cardinality pairs unresolved.

For p≥2 the normalized leading ratios from SparseCardinalities.md lie between 1 and p/(p−1). The products of dyadic weights and the denominator 2 of the exceptional leading coefficient have integer base-two logarithms. Thus F(p)=log₂(p!) must differ from F(q) by an integer to within log₂(p/(p−1)). On an interval N≤p<2N, N≥16, this tolerance is at most 4/N.

Put H=floor(N^(1/3)). If two allowed smaller orders lie at p and p+d for 1≤d≤H, then G_d(p)=F(p+d)−F(p) differs from some integer by at most 8/N. Its increments are explicit:
```
G_d(p+1)−G_d(p) = log₂(1+d/(p+1)).
```
For N≤p<2N these are between d/(4N) and 2d/N. For the lower inequality use ln(1+x)≥x/(1+x) and ln 2<1. For the upper inequality use ln(1+x)≤x and ln 2>1/2. Across this interval G_d ranges over length at most 2d, hence meets at most 2d+3 integer-centered windows of radius 8/N. Each window contains at most 1+64/d starting integers p because consecutive G_d values are separated by at least d/(4N). Altogether a fixed difference d occurs for at most 325d starts, without reference to q.

Order the admissible p in the interval increasingly. At most N/H consecutive gaps exceed H. The number of shorter gaps is at most the sum of 325d for d≤H. Therefore the number of allowed p is below 329 N^(2/3). Smaller N satisfy the same bound by simply counting the interval. Summing the geometric series over dyadic N≤q, and using 1/(1−2^(−2/3))<3, proves the stated bound including p=1.

## Certified counting on finite boxes

cardinality-density.py computes an upper bound without floating-point logarithms or enormous factorials. Starting with mantissa 2^60 for 0!, multiply by each integer n and round downward to the normalized binary interval [2^60,2^61), retaining 61 leading bits. With its associated integer exponent the rounded factorial is at most n! and the ratio of the exact to rounded factorial is at most (1+2^(−60))^n≤1+2n/2^60 for n≤X in the tested range. This follows from a loss of less than one mantissa unit at each stage and the geometric bound on the binomial expansion.

For N≤p≤q≤X, replacing the admissible multiplicative tolerance p/(p−1) by (N+1)/(N−1) encloses all possible ratios of the two rounded factorials provided 2X²≤2^60. For N≥8 this tolerance is below 2, and normalized mantissas are within a factor two, so only power adjustments 1/2, 1, 2 are needed. The program uses exact integer endpoints and binary searches in each sorted mantissa block. It may count excess entries from the upper end of the block containing q; the output is a rigorous upper bound. The three smallest dyadic blocks are counted in full. The program independently checks that every actually eligible near-power pair from exact factorials up through 256 belongs to its enclosing windows.

For X=100,000 the certified superset has at most 8,030,104 of 5,000,050,000 terminal pairs; no fixed larger order has more than 120 possible smaller orders. For X=1,000,000 the bounds are 99,843,682 of 500,000,500,000 and at most **148** smaller orders in any single row. Thus over 99.98% of pairs through one million are excluded before applying parity, adjacency, any restriction on indices or the stronger exact prefix test.
