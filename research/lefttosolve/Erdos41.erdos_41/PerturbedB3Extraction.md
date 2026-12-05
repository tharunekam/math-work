# Robust failure of B₃ extraction under integer displacements and smooth changes of scale

The near-unique critical row in [NoDenseB3Extraction.md](NoDenseB3Extraction.md) can be chosen to satisfy the following simultaneous stronger conclusions. A match consists of a subset of A∩[1,X] and an injective assignment of its sites to a genuine integer B₃ set. The assignments, target, and deformations can all depend on the whole realization of A.

* If every site moves by at most X^(β+o(1)), with 0≤β≤1, the number of matches is at most X^(max(1/5,1/9+β/3)+o(1)). One may also use the trivial bound A(X)≪X^(1/3). In particular even adversarial displacements up to X^(4/15+o(1)) leave the sharp maximum exponent 1/5.
* For an absolute finite K depending only on the fixed Salem shell, matching a fixed positive proportion of A∩[1,X] requires displacements of at least c X^(2/3)/(log X)^K for a fixed positive proportion of those sites. The positive constants may depend on the requested proportion and A.
* On each dyadic shell [N,2N) one may instead first choose an arbitrary common smooth change of scale x↦Nφ(x/N). Assume φ maps [1,2] to a fixed bounded interval, has fixed C^r bound, and satisfies |φ(u)−φ(v)|≥c|u−v| for a fixed c>0. The map may be chosen anew on every shell. Allow integer rounding by any uniformly bounded error. For r≥2 integer, the maximum number of matches below X has exponent at most max(1/5,4/[3(r+3)]). Thus the sharp exponent remains 1/5 for every such class with r≥4. The bound is 2/9 for r=3 and 4/15 for r=2. The same upper formula holds for r=1+α, 0<α≤1, assuming that the first derivative has a fixed α-Hölder norm.

There is no independence requirement on the choices made after seeing A. The probability arguments concern the original independent candidate host.

## A smaller loss in the upper envelope of the site probabilities

Use the positive Fourier slack α₀=γ−1/3 from [AlmostBoundedIntegerTripleFibres.md](AlmostBoundedIntegerTripleFibres.md). Fix K>8/α₀ and use jitter width h_j=R_j/(1+j)^K at R_j=4096^j. Its absolute width grows and h_j/R_j→0. The interval smoothing and rounding immediately give

    p_x ≪ (1+x)^(−2/3) [log(e+x)]^K,       Σ_(x≤N) p_x ≪ N^(1/3).       (1)

The old near-scale variance and the compact phase proof retain their bounds because every polylogarithmic loss is eventually smaller than the earlier R_j^(1/100) loss. The four-site and prescribed-label estimates can still use their original weaker pointwise bounds. Here are the two estimates in which the width specifically enters the bounded-fibre and near-unique-row arguments.

For a fixed output label t and largest, middle and smallest shell indices j≥k≥l, put b=j−l. The triple-weight estimate is at most Cc³·4096^(−α₀b), independent of the jitter intervals by the translated Fourier bound. If 4h_j+4≤R_l/2, the original support separation implies R_l/2≤|t|≤10R_j. For a fixed b,t this permits at most b+C choices of j and then b+1 choices of k. In the complementary case b≥K log_4096(1+j)−C, absorbing the initial finitely many shells. Summing over b and the at most b+1 choices for k costs O((1+j)^(−Kα₀/2)) at a fixed j, by geometric convergence. The sum over j is finite, giving uniform bounded expected multiplicities of both types.

For the near-uniqueness argument truncate vertices at T^d, d=11/10, with |t|≤T. When a remote largest shell j occurs, R_j≥T^d/4. The separated case has b≥(1−1/d)j−C, which has an exponentially summable tail. The complement just bounded costs O((1+log T)^(1−Kα₀/2)) per label after summing j≥log_4096(T^d/4). On any geometric progression of T, this is summable since Kα₀/2>4. Markov and Borel–Cantelli therefore give o(T) remote signed rows on those progressions, exactly as required by [the near-uniqueness proof](NearUniqueCriticalIntegerFibres.md). All its remaining estimates use the weaker x^(−2/3+1/100) envelope, as does the lower subrow construction. This gives (1) on the same type of realization with all prior properties.

## Counting possible matches

Fix the host shell I=[N,2N), an integer 0≤W≤N, and integer targets in a fixed interval of O(N) sites. Suppose a given target vertex has at most C(1+W) possible preimage sites in I, in a deterministic system of allowed matches. For any s-element target, the probability of finding s distinct selected host preimages is at most

    [C'(1+W)N^(−2/3)(log(e+N))^K]^s.                              (2)

Indeed enumerate all possible injective assignments. Each involves s independent Bernoulli site choices and the upper envelope (1). Enlarging the count of assignments to the product of the separate list sizes is harmless.

Two enumeration results of Dellamonica, Kohayakawa, Lee, Rödl, and Samotij apply. [Theorem 1.4 for h=3](https://doi.org/10.1016/j.jcta.2016.03.004) bounds the number of s-element integer B₃ targets by (C N/s^(3−δ))^s for every fixed small δ>0 once (CN)^(1/5+δ)≤s≤3(CN)^(1/3). [Theorem 2.2 for general h, here h=3](https://www.math.tau.ac.il/~samotij/papers/B_h-sets-revised.pdf) bounds it by (C N/s³)^s once s≥(CN)^(1/4)(log(CN))², with absolute constants. Larger s outside the stated upper range can be ruled out by discarding sites, or by the elementary cubic triple-sum packing bound.

For unrestricted displacements take the preimages of y inside [y−W,y+W]. Multiplying either enumeration bound by (2) and summing probabilities over integer W≤N yields the following almost-sure bounds simultaneously for all large dyadic N:

    F_I(W) ≪ N^(1/4)(log N)² + [(1+W)N^(1/3)(log N)^K]^(1/3);
    F_I(W) ≤ N^(max(1/5, (1/3+β)/3)+o(1)) when 1+W≤N^(β+o(1)).

For the first display choose the implicit constant so that the expected number of targets of the indicated size is ≤2^(−s). For the second use s larger by any fixed power than each limiting threshold, and then a small enough δ. The probability bound is then ≤N^(−cδs). There are only N+1 widths and the estimates are summable on dyadic N. Countable rational parameters suffice.

To pass to [1,X] with a single W, the small shells N<W together have O((1+W)^(1/3)) available sites. For larger N sum the first displayed shell estimate as a geometric series, giving the same first bound with X replacing N. For the sharp power statement use a uniform shell form of the first enumeration estimate,

    F_I(W) ≤ C_δ N^(1/5+2δ)
             + C_δ [(1+W) N^(1/3)(log N)^K]^(1/(3−δ)),

and sum it in exactly the same way. If a fixed proportion of the ≍X^(1/3) original sites had displacements smaller than cX^(2/3)/(log X)^K, the explicit first bound would be at most O(c^(1/3))X^(1/3)+o(X^(1/3)). Take c small enough. In particular any matching of a fixed positive proportion has a fixed positive fraction with displacements above that threshold.

## Nets for simultaneous smooth changes of coordinates

Let 0<β<1 and set W=ceil(N^β). There is a uniform-norm net for the scaled functions x↦Nφ(x/N) of error C'W and logarithmic cardinality O((N/W)^(1/r)log N). For integer r subdivide [1,2] into O((N/W)^(1/r)) intervals of length at most (W/N)^(1/r). Use the Taylor polynomial of degree r−1 at each left endpoint, whose remainder is O(W/N). Quantize the bounded derivatives at the partition points to mesh W/N. The propagated perturbation of each polynomial is still O_r(W/N) and each coefficient has O_r(N) choices. For r=1+α use the first Taylor polynomial and the α-Hölder remainder. Nets can be centered on actual functions in the family at the cost of doubling their radius: keep one representative per nonempty quantization cell. Consequently each net center preserves the common lower Lipschitz bound.

For a given center and integer target y, every site whose actual image rounds to y lies in the preimage of [y−C''W,y+C''W], giving at most O_c(W) integer possibilities by the lower Lipschitz bound. Use (2) and the s-element count, and now multiply by the net cardinality. Thus any exponent strictly larger than

    max(1/5, (1/3+β)/3, (1−β)/r)

is almost surely impossible in every large dyadic shell. The gap in the exponents absorbs the log-cardinality constants, and a union bound on dyadic N proves simultaneity over the entire function class. If r<9 the second and third terms balance at β=(9−r)/(3(r+3)), with common value 4/[3(r+3)]. For r≥4 one can alternatively use the class inclusion into C⁴, which already gives exponent 1/5. Summing over physical shells proves the stated full-prefix estimate. The identity map and the infinite extracted B₃ subrow give the lower exponent 1/5 for classes containing the identity. The constants defining the function classes and r may also range over a countable exhaustion.

The bounds restrict attempts to produce a cubic-density genuine B₃ row from this particular near-unique model. They do not settle the unrestricted existence problem.
