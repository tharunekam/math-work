# The largest genuine B₃ subrows of an almost uniquely represented cubic row

For every ε>0 the integer row A in [the near-uniqueness theorem](NearUniqueCriticalIntegerFibres.md) can have all the following properties simultaneously.

* A(X) is between positive ε-dependent multiples of X^(1/3) at every sufficiently large X. At least a proportion 1−ε of both its ordinary and uncancelled signed triple rows have unique labels at every sufficiently large endpoint. It satisfies the exact four-site exclusions, the uniform logarithmic bound on actual ordinary and uncancelled signed multiplicities, and the moving compact-phase convolution bounds proved there. One can also impose [the sparse prescribed-label exclusions](PrescribedSparseTripleAvoidance.md).
* Let F(X) be the maximum cardinality of a genuine B₃ subset of A∩[1,X], with repetitions included in the B₃ definition. Then F(X)=X^(1/5+o(1)).
* For each fixed b>2/5 there is one infinite B₃ subrow B⊂A with B(X) ≫ X^(1/5)/(log X)^b at every sufficiently large X. In particular its counting exponent has a limit equal to 1/5.

The upper bound applies even when the maximizing finite set varies with X. Thus any genuinely B₃ subrow of this model retains at most X^(−2/15+o(1)) of its vertices by endpoint X.

## Upper bound from the enumeration of finite B₃ sets

Use Theorem 1.4 of Dellamonica, Kohayakawa, Lee, Rödl, and Samotij, *The number of B₃-sets of a given cardinality*, J. Combin. Theory A 142 (2016), 44–76, [doi:10.1016/j.jcta.2016.03.004](https://doi.org/10.1016/j.jcta.2016.03.004). For each fixed δ>0 and sufficiently large integer N, the number of s-element B₃ subsets of an interval of N consecutive integers is at most (N/s^(3−δ))^s for N^(1/5+δ)≤s≤3N^(1/3). Translation preserves the three-term equality.

The independent candidate host C from [the integer construction](AlmostBoundedIntegerTripleFibres.md) has one-site probabilities p_x≤C₀(1+x)^(−2/3+θ) with θ=1/100 and Σ_(x≤N)p_x≪N^(1/3). Fix any small δ∈(0,1/100). On [N,2N), with s=ceil(N^(1/5+δ)), the expected number of selected B₃ s-sets is bounded by

    [ C₀ N^(1/3+θ)/s^(3−δ) ]^s ≤ N^(−s/5)

for all sufficiently large N. This estimate is summable on dyadic N. The countable intersection over δ→0 yields an almost-sure exponent ≤1/5 in all large dyadic shells. Summing geometrically gives the same exponent for F(X) on all prefixes, and it persists after every deletion from C.

## One infinite B₃ subrow

Start with the random A⊂C obtained after the earlier deletions, so A(X)≍X^(1/3) almost surely (or on the positive probability realization used for those results). Independently of C and all its deletions take independent secondary coins of success probabilities

    q_x = (1+x)^(−2/15) [log(e+x)]^(−b).

Write A' for the retained sites of A. Conditional on A, the expected number in [1,Y] is ≫Y^(1/5)/(log Y)^b by using the sites in a fixed multiplicative last portion of [1,Y]. For instance choose Λ so large that the upper bound for A(Y/Λ) is less than half the lower bound for A(Y). The probability of falling below half its expectation is exponentially small in that expectation, by the independent Bernoulli bound. This gives the same lower bound simultaneously at all large dyadic endpoints.

An ordinary unequal-multiset triple collision in A involves exactly five or six distinct integers. Four-site and smaller collisions were excluded. A genuine five-site or six-site conflict has disjoint supports across the two sides, since cancellation in a common element would leave a false two-term equality in the Sidon set A. Thus the five-site pattern is 2a+b=c+d+e up to exchanging the two sides, and the six-site pattern is a+b+c=d+e+f. Remove the largest vertex in every conflict contained in A'. It suffices to bound the number whose largest vertex is at most Y.

For five sites, dominate A' by the full independently thinned candidate C'. The probability of retaining x is p_x q_x ≪(1+x)^(−4/5+θ), and its total up to Y is ≪Y^(1/5) by a dyadic sum of (sup q_x)Σp_x. For a conflict with largest site in [D,2D), specify the other four sites. There are only finitely many coefficient assignments, each of which determines the remaining site. All five distinct site choices are independent. The expected conflict count in this shell is ≪D^(−4/5+θ)(D^(1/5))⁴=D^θ. Sum dyadically to Y. By Markov's inequality and Borel–Cantelli, this is o(Y^(1/5)/(log Y)^b) almost surely along dyadic Y.

For six sites condition on an A obeying the conclusions above. Sort the six distinct values by size into dyadic intervals [D_i,2D_i) with D₁≤⋯≤D₆=D. Once the three smallest values and their signs are chosen, the other three solve a specified ordinary or uncancelled signed triple equation, possibly after negating both sides. There are O_A(log(e+D)) ways to complete them, including all orderings, because its label has magnitude ≤6D and all sites are distinct. The number of candidate triples of smaller vertices is O_A((D₁D₂D₃)^(1/3)). Multiplying the six independent secondary probabilities bounds the expected number with these shells by a constant times

    log(e+D) (D₁D₂D₃)^(1/5) (D₄D₅D₆)^(−2/15) ∏ᵢ [log(e+Dᵢ)]^(−b).       (1)

Put D_i=2^(k_i) and k=k₆. The monomial equals 2^(k/5) multiplied by ∏_(i=1)^5 2^(−u_i (k_(i+1)−k_i)), where u_i are the prefix sums of (1/5,1/5,1/5,−2/15,−2/15,−2/15). Every one of these five prefix sums is ≥1/5. Summing over the five nonnegative shell gaps therefore costs an absolute constant. If k₁≥k/2, the six log factors together are O_b((1+k)^(−6b)). If k₁<k/2, the sum has an additional exponential saving in k, by taking half the geometric decay first. It follows from (1), then summing over the maximal shell, that the conditional expectation of the number of six-site conflicts up to Y is

    O_(A,b)(Y^(1/5) [log(e+Y)]^(1−6b)).

After comparison with Y^(1/5)/(log Y)^b the dyadic Markov bounds are O_(A,b)((1+log Y)^(1−5b)), summable exactly when b>2/5. Applying this for each positive rational error threshold proves that the lost count is little-o of the available lower bound almost surely, conditionally on every such A. The five-site almost-sure statement from the joint space applies on the intersection by conditioning. Deleting largest vertices consequently leaves a single infinite B₃ set with the asserted size. Monotonicity extends the lower bound from dyadic to all real X. One may intersect the probability-one choices of A over countably many b decreasing to 2/5 and use the corresponding stronger subrow for any larger b.

The bound for F(X), the near-unique row A, and its thinner genuine B₃ subset B are mathematical existence results. They neither supply a cubic-counting genuine B₃ row nor prove that every genuine B₃ row has subcubic counting density.
