# Trimmed regular boxes and weighted two-curve incidences

For A154258 let T_p be the full Fibonacci pair period and d_p=T_p/gcd(T_p,6). The established regular prime characteristics are those with d_p a power of two, an odd prime power, or twice an odd prime power, with d_p=1 included. Assume that a modular cover on all admissible pairs of Fibonacci indices has precisely two exceptional characteristics. The certified census in this directory gives an unordered pair of normalized periods (a,b), a≤b. The following refinements leave 1,170 possible period pairs. In particular a≤720 and b≤138,240. If a factor 7 is present, both periods have that factor, and the remaining 312 possibilities satisfy a≤504 and b≤6,720. The census concerns modular covers with arbitrarily prescribed residues and arbitrarily many regular prime characteristics. It is a necessary condition for such covers, and supplies no proof of the unrestricted additive-prime conjecture.

## Trimming with specified projection sizes

Work on an admissible even-index phase that attains at least the proved mean for the regular binary survival. The proven odd-primary survival bounds hold separately on every allowed phase. Regular survivors are a product of sets in the independent primary coordinate pairs. Denote the lower bounds on their densities by s_i. At normalized period b, a primary projection has A_i elements, with A_i=H_i² on odd coordinates; for binary coordinates A_i=H_i²/2 if H_i>1 and A_i=1 otherwise. Here H_i is the order of the ordinary coordinate after taking the fixed phase step. Each projection is a uniform quotient of the entire grid. Hence retained density strictly greater than (m_i−1)/A_i forces at least m_i projected elements.

Choose an orientation of a,b, calling the exception that will be treated first B and the other A. Choose nonempty axes U where A has strictly higher ordinary order than B. Let c be an upper bound on A's absolute hit fraction in the product of these extra digit fibers, with all other digits fixed. For a vector of coarse density thresholds t_i guaranteeing escape from B, assume 0<t_i≤s_i for every i and

    c < product_{i in U} (s_i−t_i).

On a varying axis i retain the B-coarse fibers with regular mass strictly greater than s_i−t_i in that fiber. The retained coarse fraction is at least t_i, by averaging: the discarded fibers contribute at most s_i−t_i to the unconditional mean, while the retained fibers contribute at most their fraction. All the regular fibers or coordinates needed on the other axes are retained. The coarse thresholds then supply a choice avoiding B. The product of the surviving fine densities at that choice exceeds c, so some fine completion misses A as well. In the binary fine fiber the two torus subgroup sizes are equal when a nontrivial binary prefix was already fixed. Otherwise the available unconditional factor-two version of the curve bound is used.

There are two sources of valid t. In a product projection for B, two genuinely distinct translates of its curve have at most four common points in the torus. Its stabilizer has at most two elements, and a purely odd-order coordinate product contains no nontrivial stabilizer. Thus any split with more represented points than the stabilizer bound on the first side and at least five on the other side rules out coverage. Independently, for each previously completely factored small B, the finite one-curve enumeration may be repeated at each choice of the three odd-axis projection sizes. Its binary output threshold is the greatest binary fraction of any fully covered box, maximized over characteristics, residues and both parities. Strictly exceeding this fraction guarantees an escape. All strict thresholds in the replay are rounded up and then increased by one unit before they are used. The fourteen complete period supports and the code serving these projections are inherited from the earlier one-exception certificate.

The 3,096 pairs allowed by the ordered-census input lose 765 pairs to geometric box certificates and 515 to arithmetic ones. This leaves 1,816.

## Weighted translate intersections

Choose a random point with independent, uniformly chosen regular survivors in each primary pair. For an exception choose disjoint nonempty coordinate blocks U,V, fixing the other coordinates. Put A_U equal to the cardinality of the projected U torus subgroup, and let s_U be the product of the regular lower bounds on U. Every individual torus point in this projection has probability at most 1/(A_U s_U). The same holds on V.

Take U independently twice. The probability that the two translates give the identical curve is at most w=min(1,k/(A_U s_U)), where k bounds the intersection of the U subgroup with the curve stabilizer. Otherwise the two curves have at most l common points in the V projection. Thus the probability that both random U choices hit for a shared choice of V is at most w+(1−w)z, with z=min(1,l/(A_V s_V)). By Jensen's inequality the square of the individual hit probability is at most this expression.

For nonzero constant term k=1, l=4. At zero constant term, the only additional possible stabilizer is simultaneous negation, so one may always take k=2 and take k=1 without a nontrivial binary coordinate in U. The torus common points come in involutive negation pairs. When the V subgroup lacks simultaneous negation, any V coset meets at most one point from each pair; then l=2. The replay takes the larger bound of the two constant-term cases before minimizing across splits. The independent curve/subgroup estimate from the earlier files bounds the absolute hit density on each coordinate subset, giving another valid upper bound after division by the regular survivor density. All arithmetic rounds in the unfavorable direction on a 60-bit fixed-point scale, including a ceiling for the square root. If the resulting upper bounds for the two exceptions sum to less than one, a regular survivor misses both.

This second step eliminates 646 further cases. Of the remaining 1,170, 858 have no factor seven and 312 have that factor. The full two-stage lists appear in the machine-readable output; they are not assertions that any of the listed pairs covers.

## Reproduce

From this directory, using the one-exception and ordered-census source and output already tracked on W47, run the following commands and compare the generated JSON with the adjacent receipts.

```sh
node two-exception-trimmed-boxes.mjs at-least-two-exceptional.mjs at-least-two-exceptional.json two-exception-census.json two-ordered-exceptions.json
node two-weighted-exceptions.mjs two-exception-census.json two-exception-trimmed-boxes.json
```

The first command verifies the Git blob identity of the reused finite one-curve enumerator before evaluating it. Both replays use the standard Node runtime without third-party dependencies.
