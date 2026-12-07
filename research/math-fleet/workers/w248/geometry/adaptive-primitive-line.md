# A subcubic exact marked-distance query on every parabolic translate through the median

For each n≥2, arbitrary L,R∈SL₂(ℤ/n), and cutoff M, compute all n truncated values min(M+1, |L t^k R|) in the projective marked quotient. The [primitive-row join](primitive-line-join.md) admits the deterministic bit-complexity bound

    Õ(n + B_a + B_b + √(n(M+1) B_a B_b)),    a=⌊M/2⌋,  b=⌈M/2⌉,

where B_j is the size of the integral projective marked ball. The tilde suppresses factors polynomial in the input word size and logarithmic factors from sorting and exact integer multiplication; matrix operations during enumeration may be performed modulo n. Since B_j=Θ(φ^j), for M=O(log n) the bound is Õ(n+√n φ^(M/2)). This is uniformly subcubic for M≤c log n and c<5/log φ.

In particular a deterministic single-line census through every original median or mode costs n^(2.71911+o(1)) time, uniformly in L,R. The [uniform rank bound](volume-profile/circle-average-and-logarithmic-radius.md) gives a cutoff (9.223+o(1))log n containing every such rank. To get actual signed distances on the line, nonpure projective targets have equal signed lengths for both lifts. For a projective pure translation t^j, the signed positive length is its projective length, and the negative length is 1+|st^j|. One companion census on sL t^k R supplies the latter values. At n=2 both signs coincide. These costs concern a single specified line, not an entire Cayley graph.

## An exact algebraic join within each row

For each matched normalized primitive bottom row choose one reference top row (a,b) completing it to determinant one. The affine position of another valid top row (x,y) is t=ya−xb mod n. For each half independently keep the least cost at each position. If the left positions i and the inverse-right positions j are matched, the exponent of the product is i−j, and its cost bound is the sum of the stored costs. The previous derivation proves that the least such sum over all rows is the exact truncated quotient distance.

If p and q positions occur on the respective sides, the sparse row algorithm costs Õ(pq). For the other algorithm form polynomials whose monomials are x^i y^h and x^(−j mod n)y^k. A nonzero product coefficient at exponent i−j modulo n and total cost h+k supplies an exact match. An ordinary product before cyclic reduction has x-degree at most 2n−2. Encode x-position and cost by position+(2n−1)cost. Each ordinary coefficient is at most n: at a given sum of positions a choice of the first position determines the second, and each position occurs only once on each side. Pack coefficients into integer digits in a base greater than n. One exact integer product gives the complete ordinary coefficient grid without carries. For each residue collect the two admissible position sums and retain the first cost with a positive coefficient. The grid has O(n(M+1)) places with O(log n) bits each. Deterministic quasi-linear bit multiplication and unpacking cost Õ(n(M+1)); the [Harvey–van der Hoeven multiplication theorem](https://annals.math.princeton.edu/2021/193-2/p04) is more than sufficient. The implementation uses the runtime's exact BigInt multiplication; this abstract worst-case bound is for a quasi-linear multiplication implementation.

Choose the cheaper method per row. For C=n(M+1),

    Σ_r min(p_r q_r,C) ≤ √C Σ_r√(p_r q_r)
                          ≤ √(C (Σ_r p_r)(Σ_r q_r))
                          ≤ √(C B_a B_b).

Construct the two row tables by deterministic sorting of normalized bottom row, affine position and cost. Only matched rows need dense grids, and they can reuse the same temporary memory. The sparse path updates the global n-coordinate answer directly. The claimed bit-time allowance follows. For the Fibonacci size estimate, the positive-core edge recurrence has two child costs whose minima exceed the parent's minimum by one and two, respectively. The remaining endpoint differs by one. This gives Fibonacci growth from the finitely many initial orientations.

## Short fixed input charts

For fixed integral representatives L,R one also has a separate bound on sparse work. Let K bound the entries of L,L⁻¹,R,R⁻¹, and let H_a be a valid integral entry bound for words of length a. For an occupied modular bottom row there are O((1+K H_a/n)²) integral bottom rows up to sign, by counting the two residue classes in the coordinate box. Within a single literal integral row, all top rows differ by left multiplication by a power t^j. Between two entries the integral distance of t^j is |j| and is at most 2a+2|L|. Thus the number of left entries is O((1+K H_a/n)² (a+|L|+1)), and the analogous right estimate uses b,R. In particular at fixed L,R and K H_b=O(n), the ordinary sparse join costs Õ(B_a+B_b+n) for logarithmic M. Under the sharp integral norm bound H_b≪α^b, this holds for M≤(2/log α)log n−O_{L,R}(1).

## Independent computations

The verifier compares packed exact convolution against direct pair totals on 472 deterministic cost-row pairs, 14,632 output coordinates. On actual marked projective lines it compares the pure sparse, forced dense, and adaptive implementations at thirteen levels 2 through 90. Finally two real instances exercise both branches in the same run. At n=47 and cutoff 40 the heuristic selects 130 dense and 974 sparse modular rows; at n=61 and cutoff 42 it selects 264 and 1,594. Both reproduce every coordinate of the independent literal-pair join. Run:

    node geometry/verify-adaptive-primitive-line.mjs

The mathematical estimate uses deterministic sorting. The provided JavaScript reference uses maps and normally minimizes measured work by choosing dense precisely when pq>n(M+1).
