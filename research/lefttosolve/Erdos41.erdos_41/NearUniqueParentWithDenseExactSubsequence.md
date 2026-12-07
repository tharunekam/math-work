# A nearly three-sum-unique Sidon parent with a genuinely dense subsequence of exact finite prefixes

For every η>0 there is an infinite ordinary Sidon set A⊂N with c_η N^{1/3}≤A(N)≤C_η N^{1/3} at all sufficiently large N. At each such N at least a proportion 1−η of the unordered triples in the prefix have their ordinary sum represented uniquely in the entire infinite A. This same A contains an infinite ordinary B₃ subset F' with

    limsup F'(N)/N^{1/3}>0,        liminf F'(N)/N^{1/3}=0.

In fact, if M_h(N) is the maximum cardinality of any ordinary B_h subset of A∩[1,N], then, for each fixed h≥3,

    liminf log M_h(N)/log N = 1/(2h−1).

For h=3, limsup M₃(N)/N^{1/3}>0. There are nested true B_h subsets inside the background with counting functions comparable to N^{1/(2h−1)} at all large horizons; each is contained in A. This exhibits strong oscillation even in the *best* possible exact B₃ subset of each prefix of a single nearly unique parent. It also identifies the need for a lower-density conclusion in the original problem. The theorem concerns ordinary sums, including repetitions; the signed global uniqueness assertion of the critical-dimensional construction is not asserted for this uniformly sampled background.

## The exact upper-density skeleton and its differences

Use the infinite ordinary B₃ block union F in PrimeScaleSimultaneousGuards.md. At step i its prime p=p_i may be taken arbitrarily large after all past choices. Choose p_{i+1}≥2p_i and log(p_i)/log(p_{i+1})→0. A block has between (p−1)/2 and p sites, all in [60000p³,70000p³], with spacing greater than 4000p². For the spacing, the high digit in the construction is a distinct centred parameter with place value (64p)². The middle digit difference has modulus at most 64p(p−1) and the low difference has modulus below 6p. Translation into the positive interval preserves spacing. The earlier block construction proves the actual infinite joint ordinary B₃ property, including mixed triples. Thus F(N)≪N^{1/3} and F(70000p³)≫p.

Let D be the set of positive differences of F. Uniformly in x≥1,

    |D∩[1,x]|≪x^{2/3}.

All blocks p≤x^{1/3} together have O(x^{1/3}) sites by geometric growth. All cross-block differences involving a larger p exceed x, because even the preceding block ends at most at 70000(p/2)³. Inside a block with p>x^{1/3} its spacing gives at most p·floor(x/(4000p²)) ordered increasing pairs of difference at most x. The reciprocals of these doubling primes sum to O(x^{-1/3}). This proves the claim. Taking every k-th site of F in increasing order produces another infinite B₃ set F_k with F(N)/k−1≤F_k(N)≤F(N)/k+1. Using the larger, original D below makes all estimates independent of k.

## A cubic-sized true Sidon background with no differences in D

Let w_n=n^{-2/3} and sample independent integer sites with probabilities θw_n for a fixed sufficiently small θ>0. In the raw sample flag all nontrivial two-sum collisions (after cancelling common sites), and all pairs having difference in D. In each flagged support delete its maximum site from the raw sample to make B. Earlier decisions depend only on the corresponding prefix. Then B is ordinary Sidon and its positive differences avoid D.

We verify B(N)≍θ N^{1/3} at every large N almost surely, with comparison constants independent of small θ. The raw expectation is comparable to θN^{1/3}. For a pure Sidon violation use the elementary estimates

    Σ_{a+b=s} a^{-2/3}b^{-2/3} ≪ s^{-1/3},
    Σ_{a≥1} a^{-2/3}(a+v)^{-2/3} ≪ v^{-1/3}.

Split the first sum at s/2; split the second at v. The expected four-distinct-site collision count is O(θ⁴Σ_{s≤2N}s^{-2/3})=O(θ⁴N^{1/3}). The three-distinct progression a+b=2c costs O(θ³(1+log N)) on summing c^{-2/3}(2c)^{-1/3}. For mixed forbidden pairs the expected count is

    O(θ² Σ_{v∈D, v≤N}v^{-1/3}) = O(θ² N^{1/3})

by the counting bound on D and geometric shells. Counting with roles costs only an absolute constant.

For variance, condition on at least one forced site of a flagged support. In a four- or three-site pure collision at most three coefficient-weighted sites remain on a nonzero linear equation. If there are exactly three, specify the dyadic shell [R,2R) of the largest, sum up to two others freely, and use the remaining equation to determine that largest variable of weight O(R^{-2/3}); the bound is O(1+log N). With at most two remaining unknowns the same argument is bounded by O(1+log N). For a forbidden pair with a vertex fixed there are at most 2|D∩[1,N]|=O(N^{2/3}) choices of the other vertex through N. Even if these are the heaviest such weights, their sum is O(N^{2/9}). The exact-intersection variance bound therefore gives variance O((N^{2/9}+log(2N)) times the expected flagged count). Compared to N^{2/3} this has a dyadically summable ratio O(N^{-1/9}(1+log(2N))). The raw count has variance at most its expectation. Dyadic Chebyshev and Borel–Cantelli, first at any fixed tolerance and then along tolerances tending to zero, give the all-horizon lower and upper count after deletion for θ small enough. Constants are deterministic; interpolation uses monotonicity of raw counts and of flagged counts.

## Nearly all ordinary sums, even after adjoining F_k

In the raw background the ordinary three-variable convolution of the weights is bounded uniformly in s. This follows from the first two-sum estimate and Σ_{c<s}c^{-2/3}(s−c)^{-1/3}=O(1), by splitting at s/2. The two-weight equations for a repeated positive summand also have bounds O(s^{-1/3}) by the same split (an integer dilation changes only the constant). One-weight completions have bound O(s^{-2/3}). When B is Sidon, any distinct competing ordinary triple for the same sum as a base triple cannot share a site with that triple: cancellation would give a two-sum collision. Consequently the number of bad base triples of distinct sites through N is at most the raw count Y_N of disjoint ordinary comparisons, with the base through N and competitor through 3N automatically.

The six-distinct mean is O(θ⁶ N), by summing the three base weights then applying the uniform ordinary triple bound. A repeated-site competitor contributes o_θ(N) for fixed θ: its absolute target is the sum of the positive base triple, and the one- or two-weight completion bound tends to zero with that sum. Bounded targets involve only finitely many triples. Conditional on at least one prescribed site in any comparison through 3N, at most five sites remain. Pay freely for enough of them (at most two) to leave at most three unknowns, then use the signed prefix bound O(1+log N) from the variance argument. Thus Var(Y_N)≪_θ N^{5/3}(1+log N). Dyadic Chebyshev and Borel–Cantelli give Y_N≤Cθ⁶ N+o_θ(N) for all sufficiently large N. Compared to the cubic number of triples in B(N), the bad proportion is at most C'θ³+o_θ(1).

Now set

    A = {4b : b∈B} ∪ {4f+1 : f∈F_k}.

An ordinary two- or three-sum modulo 4 determines the number of skeleton sites in the representation. For two-sums, the two pure families are Sidon. A nontrivial mixed equality would give a common positive difference of B and F_k, which the deletion removed. Thus A is truly Sidon. Every globally unique pure background three-sum remains globally unique in A, since its residue requires zero skeleton sites. Among all unordered triples up to N those involving any skeleton site have proportion O(1/(kθ))+o(1) by the all-horizon count comparison; repeated-site triples have vanishing proportion. Choose θ sufficiently small for the desired proportion of pure violations, then k sufficiently large for the proportion involving skeleton sites. This proves the near-uniqueness assertion. The designated tagged skeleton is an infinite exact B₃ row whose upper cubic density is positive. Its lower cubic density vanishes by lacunarity.

## The lower and upper exponents at the sparse cuts

Within the retained B the higher-order nested lower-row proof in NestedSharpHigherOrderSubrows.md applies with the same deterministic lower count. On three specified positive dyadic shells R≥b≥a the bound for any fixed nonzero-coefficient target is O(R^{-2/3}b^{1/3}a^{1/3})=O(1); determine the largest variable. One- and two-free-variable bounds on any prefix are O(1) by a largest-shell geometric sum (for two the shell cost is O(R^{-1/3})). The independent raw sample dominates the retained B. Tapering independent thinnings by n^{−(1/3−1/(2h−1))} gives precisely the previous geometric estimates and the prefix-local primitive deletion. Hence M_h(N)≫_h N^{1/(2h−1)} on all sufficiently large N.

At dyadic X, raw background site probabilities in [X/2,X] are O(X^{-2/3}). The Dellamonica–Kohayakawa–Lee–Rödl–Samotij enumeration estimate used in NestedSharpHigherOrderSubrows.md gives almost surely an upper bound X^{1/(2h−1)+o(1)} on the maximum B_h subset of the background through X, simultaneously at every fixed order. Changing X by a fixed factor to account for the tag preserves this bound. Take N_i=p_{i+1}; no site of the next enlarged skeleton block has entered A by N_i and the number of old skeleton sites is O(p_i)=N_i^{o(1)}. An arbitrary B_h subset of A through N_i restricts to a B_h subset of the background and contributes at most this many further sites. This proves the liminf equality; the fixed tagged skeleton proves the stated positive limsup at h=3. The original unrestricted positive-lower-density obstruction remains undecided.
