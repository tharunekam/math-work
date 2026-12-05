# Sharp relative size of the least admissible odd residual

For each sufficiently large n let d(n) be the least *positive odd integer* n−F_s−F_t² over s,t≥2 with at least one of F_s,F_t odd. The candidates here do not have to be prime. Put φ=(1+√5)/2. Then

    limsup over even n of d(n)/n = (12−7φ)/3 = 0.22458735958…,
    limsup over odd n of d(n)/n  = 7φ−11     = 0.32623792125….

On each parity d(n)≤c n+O(1) with its corresponding constant, and d(n)≥c n−O(1) on an infinite subsequence of that parity. In particular on the latter subsequence **every** prime summand in a Sun representation is at least c n−O(1). For each fixed ε>0 a positive lower density of integers of the specified parity has this necessary lower bound with c−ε in place of c. The upper bounds are on the least arithmetic candidate, without asserting its primality.

## Normalized allowable shifts

Take the scale L=φ^(2k)/5. Write i=s−2k and j=t−k. By Binet each true shift differs in absolute size, uniformly in the two actual indices, by O(1) from

    L (√5 φ^i + φ^(2j)).

Indeed the discarded term in F_s has absolute value <1, and in F_t² the cross-term and the conjugate square are bounded absolutely. There are three phases k modulo 3. The parity of the input determines which pairs are usable. An odd input requires both Fibonacci values odd. An even input requires exactly one odd. Use F_m even if and only if 3 divides m. Thus the eligibility of a fixed offset pair depends only on the phase and input parity. Allow an axis term 0 by formally taking one exponent to minus infinity. For each admissible axis point in a *finite* test set, replace its zero term by a fixed Fibonacci value of the required parity, using index 2 or 3. Its normalized error remains O(1/L). The finite exponents in a test set correspond to indices ≥2 once k is large.

## Exact finite upper bound

For each phase and parity take the finite set of allowed points with i∈{−∞,−10,…,4}, j∈{−∞,−10,…,3}. Sort the exact positive values in Q(φ). For each consecutive pair x<y meeting the test slab [1,φ²], with x<φ² and y≥1, compute 1−x/min(y,φ²). Every point of the slab has a finite candidate immediately below it subject to this bound; at a test endpoint one may use its predecessor. Including the axis approximants and the absolute Binet error only costs a constant in the unnormalized statement. More explicitly choose k with (n−C)/L∈[1,φ²) for an absolute C larger than all the finite reconstruction errors plus two. The selected shift with normalized value x becomes an admissible actual shift strictly less than n. Its difference from n is a positive odd integer and is at most c n+O(1).

The pairs x,y* with the largest deficit in each finite calculation are shown as integer pairs (a,b) denoting a+bφ; y*=min(y,φ²).

| k mod 3 | even-input x | even y* | odd-input x | odd y* |
|---|---:|---:|---:|---:|
| 0 | (16,−9) | (−3,3) | (5,−2) | (1,1) |
| 1 | (37,−22) | (5,−2) | (12,−7) | (1,0) |
| 2 | (5,−2) | (−1,2) | (−2,2) | (8,−4) |

Taking the maximum over phases gives the two constants stated above. The odd phase-one result at the lower boundary is the same physical gap as the phase-zero result at the preceding upper boundary. The finite program uses only integer arithmetic in the quadratic field, including all ordering and cross-multiplication comparisons. The affine number a+bφ has the sign of (2a+b)+b√5; opposite-signed terms are compared by squaring.

## The two gaps attaining the bound

Take k≡0 modulo 3 for both parities. In the even case put x=16−9φ and y=−3+3φ. They are the allowed points at offsets (−1,−3) and (−2,0). In the odd case put x=5−2φ and y=1+φ, from (−1,−1) and the squared-axis offset (−∞,1). The full infinite set of allowed normalized points has no point strictly between x and y in either case. The finite list above already tests all offsets in the test rectangle. A discarded large index i≥5 or j≥4 makes the term at least y. For i≤−11 the linear contribution is between 0 and √5 φ^(−11); for j≤−11 the squared contribution is between 0 and φ^(−22). For each retained offset of the other coordinate compatible with some parity of the discarded index, the program checks that the entire resulting closed interval is disjoint from (x,y). If both indices are in their lower tails, their combined upper bound is below x. The tail test is an enclosure valid for all exponents.

All actual shifts in this phase therefore lie below Lx+C₀ or above Ly−C₀, for an absolute C₀. Choose n of the required parity immediately below Ly−C₀−1. Every positive odd residual at that input is at least L(y−x)−O(1) = (1−x/y)n−O(1). This proves sharpness. Taking a short interval of width proportional to εL just below Ly instead gives the bound (c−ε)n on a positive fraction of that slab. Consecutive selected scales, k advancing by 3, have fixed ratio φ⁶. Such intervals have positive lower density among all integers of the specified parity. All arguments are unconditional. No prime-distribution estimate enters this candidate-gap theorem.

Run `node sharp-relative-gaps.mjs` for the field calculations, all six finite maxima, and the two infinite-tail certificates. The paper and these exact computations are separate from the pinned Lean assertions about the individual even- and odd-index gaps.
