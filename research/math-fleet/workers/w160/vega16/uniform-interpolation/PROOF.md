# A certified neighborhood of the uniform Vega weighting

Let P be the 15-dimensional closed outer capacity polytope in the sibling capacity-polytope directory. Let u put mass 1/16 at every vertex. For every v in P and every 0 ≤ t ≤ 437/1000, the point (1−t)u+tv has a fractional half whose paired ordered energy is at most 2/25. The smaller of the two individual energies is then at most 1/25. Choosing an extreme minimizer for that individual energy gives the form needed by the registered case.

All 193,818,516 vertex pairs pass at 437/1000. At 438/1000 the polarized coefficient for rows 17,070 and 7,100 exceeds 2/25 by exactly 689,670,720 / 15,360,000,000,000. This witness limits the certificate. It does not give a counterexample to sparse halves. A shorter argument below already certifies 239/1000 using just the first-order vertex computations.

## Reference and target policies

Choose the 8-of-16 reference half with masks 21191, 23235, 26127, 30215, 37575, 37827, 46095, 46599 with probabilities (27,12,18,43,43,18,12,27)/200, respectively. Its mean paired energy is A=83/1280. For a target vertex v and each reference half, minimize mixed paired energy by sorting the sixteen differences between the neighbor sums of the two reference halves. Fill the target half to total mass 1/2 in increasing order, breaking ties by increasing vertex label. This greedily minimizes the linear mixed objective over the box. For arbitrary v interpolate its vertex policies using the same convex coefficients for all eight masks. Thus target halves stay feasible and complementary.

Every one of the 19,688 vertices has mean cross energy C(v) ≤ 99/1280, with equality at some vertices. This is an integer computation in verify.py, which checks the hashes of the original tables first. Linearity extends the inequality to all of P.

For any nonnegative weights x of total mass m in a triangle-free graph, its ordered energy Q(x) is at most m²/2. To see this, write d_i for the sum of the neighbors' weights. For each edge ij the neighborhoods are disjoint, so d_i+d_j ≤ m. Multiplying by x_i x_j and summing over ordered edges gives 2∑x_i d_i² ≤ m Q(x). Weighted Cauchy–Schwarz gives Q(x)² ≤ m ∑x_i d_i². Dividing when Q(x)>0 gives the claim, and zero energy satisfies it directly. Applying this to both target halves gives terminal cost at most 1/4. The full interpolant is bounded by (1−t)² A + 2t(1−t) (99/1280) + t²/4. This convex quadratic is below 2/25 at both 0 and 239/1000.

## Exact pair computation

For a target v with integer mass d, store v and the eight centered vectors y=2h−v, where h has mass d/2. Between capacities i,j the terminal mixed paired energy is the sum of the whole-capacity adjacency product and the mean of the eight centered products, divided by 2d_i d_j. The reference-to-target coefficients are also recorded as integers. The d_i are at most 180. Dot products are bounded in absolute sum by 400×180² before normalization. The final integer comparison uses signed 64-bit arithmetic.

uniform.cpp checks all 193,818,516 unordered pairs including the diagonal. For each it bounds the quadratic interpolant at a common rational radius, starting at 1/2 and decreasing by 1/1000 on any violation. A bound already proved for one pair stays valid at the smaller radius because its left and first mixed Bernstein coefficients are at most 2/25. More explicitly, on the segment from zero to r the middle control coefficient is (1−r)A+r(C_i+C_j)/2. Bounding all three Bernstein coefficients bounds the entire interval. Expanding the quadratic energy of any convex combination in vertex pairs then proves the same radius for every v in P. The next-grid witness only limits this specific coefficient test and choice of policies.

Run `python3 verify.py` from this directory to reproduce the full integer calculation. The sibling checker reconstructs the capacity-polytope vertex list from its 48 inequalities. UniformInterpolation.lean contains the real interval and convex combination lemmas.

## Testing a weighting directly

The homothetic region has an explicit test in the original coordinates. Assume total mass one, the original core mass at least one half and the original crown orientation. Each coordinate must be at least 563/16000. For the 30 maximal independent sets, the upper bounds are 6311/20000 on each of the two sets of size four, 28059/80000 on each of the 24 sets of size five, and 15437/40000 on each of the four sets of size six. These conditions are both necessary and sufficient for membership in (563/1000)u+(437/1000)P. Indeed the only possible preimage is v=(1000w−563u)/437. Applying the 48 defining linear inequalities to v gives exactly the listed tests; the right sides for an independent set I are (563/1000)|I|/16 + (437/1000)(2/5).

For example, put 9807/80000 on indices 2, 4, 5, 7, 9 and 2815/80000 on the other eleven vertices. This is the endpoint for polytope row 6. Its core mass is 50488/80000, its crown orientation gap is 6992/80000 and its largest independent-set mass is 30874/80000. The mask 28024 with pivot 15 uses 681/80000 of that pivot and attains individual ordered energy 122441240/80000². The checked optimal paired value is 326810158/80000², attained by mask 4743 and pivot 14. All 83,280 feasible mask–pivot pairs were considered for these two pointwise minima.
