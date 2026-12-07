# Logarithmically typical forward gaps in arbitrary ordinary B₃ sets

Let A range over all finite or infinite ordinary B₃ subsets of the nonnegative integers. Repetitions are allowed in the definition of unique three-sums. Write A(x) for its count through x. Let h(x)>0 be any measurable function with h(x)=o(x), and fix η>0. Then

    lim_(L→∞) sup_(A,U≥1) (1/L) ∫_[U,exp(L)U]
      1{A(x+h(x))−A(x) ≥ η h(x) / x^(2/3)} dx/x  =  0.                 (1)

The supremum varies the parent A and the initial location U independently. In particular set h(x)=Kx^(2/3) and η=1/K. For every fixed K>0 the fraction of logarithmic locations x with a site of A in (x,x+Kx^(2/3)] tends to zero uniformly on all long logarithmic windows and over all parents. Thus any putative row satisfying A(x)≥c x^(1/3) at every large x must meet the cumulative-count lower bound by concentrating its sites on a negligible fraction of local starting locations in this precise sense.

The mechanism is a finite critical energy for measures obtained by averaging the rescaled rows over consecutive scales. It applies without a lower bound on A(x). A proof of the unrestricted cumulative lower-density conjecture would still need to exclude the concentration allowed by (1).

## Measures seen at large scales

For R≥1 write µ_(A,R)=R^(−1/3) Σ_(a∈A) δ_(a/R). If an integer interval of diameter H contains m sites of A, then binom(m+2,3)≤3H+1, since all unordered three-sums lie in one interval of that length. This gives uniform bounds on every compact interval for all these measures. Their vague closure in the space of Radon measures on [0,∞) is a compact metrizable space K (use weak compactness and a diagonal exhaustion on bounded intervals). The map Tµ(E)=2^(−1/3)µ(2E) is continuous there and sends µ_(A,R) to µ_(A,2R). The intersection of the closed, nested tail closures for R≥R₀ is the nonempty compact space of limiting measures at unbounded scales. Every such limit µ is atomless, by the interval estimate µ(I)≤C|I|^(1/3). This estimate follows by applying the interval bound before passage to limits on slightly enlarged intervals.

For each limiting µ the pushforward of µ³ by (x,y,z)↦x+y−z satisfies the global domination

    (µ*µ*µ̃)(E) ≤ 2 |E|                                                   (2)

for every Borel E, with Lebesgue measure on the right. Indeed, an output a+b−c from the integer row with c different from both a and b determines c and the unordered pair {a,b}. Any second such representation gives equality of the positive three-sums after transposing negative terms. Three-sum uniqueness first forces the two negative sites to agree, since c is distinct from the two positive sites in its own representation. Thus the ordered proper outputs have multiplicity at most two. When all input variables are restricted to a fixed compact interval after scaling, the omitted cancelling diagonals have at most twice the square of the site count, hence mass O(R^(−1/3)) under the cubic normalization R^(−1). Majorize the remaining sum against any nonnegative continuous, compactly supported output function by twice its mesh-1/R Riemann sum. Insert a continuous compact input cutoff, bounded by one on each variable, before taking the vague limit; products converge on compact sets. Let increasing input cutoffs tend to one. Monotone convergence proves (2) even when the signed-sum preimage of a bounded output interval is unbounded.

For an arbitrary sequence of parents A_i, integers b_i≥0, and lengths n_i→∞, the empirical probabilities

    P_i = (1/n_i) Σ_(b_i≤j<b_i+n_i) δ_(µ_(A_i,2^j))

have weak limit points on K. Every limit P is supported on the limiting measures at unbounded scales, since each fixed initial range of scales contributes O(1/n_i). Also P is T-invariant by telescoping bounded continuous test functions. For a single hypothetical cubic-priced A with A(x)≥c x^(1/3) eventually, each limit along its scales obeys µ([0,r])≥c r^(1/3) for every r>0 by the closed-interval limit inequality. Its empirical limit laws therefore give probability one to nonzero measures with this lower bound. For a general invariant law the zero measure may occur. On its nonzero part almost surely inf supp µ=0, because T divides this infimum by two and no dilation-invariant probability has mass in (0,∞). Hence each (0,δ) has positive µ-mass there.

## Critical energy and singularity under a stationary law

For a limiting measure µ denote by ν_µ the pushforward under x+y−z with y restricted to [1,2) and x,z unrestricted. The half-open intervals [2^j,2^(j+1)) are pairwise disjoint. For each j≥0, the contribution with y in this jth interval and output in [−1,1] equals 2^j ν_(T^jµ)([−2^(−j),2^(−j)]), by the cubic scaling. Their sum is at most 4, by (2). Invariance and Tonelli give

    E_P Σ_(j≥0) 2^j ν_µ([−2^(−j),2^(−j)]) ≤ 4.                          (3)

All integrands are measurable, by compact cutoff followed by monotone approximation of Borel indicators. On 0<|s|≤1 the dyadic kernel on the left is ≥1/(2|s|), and it diverges at zero. In particular almost every µ obeys

    ∫_(1≤y<2, |x+y−z|≤1) dµ(x)dµ(y)dµ(z) / |x+y−z| < ∞,                  (4)

with its expectation at most 8. Invariance gives the corresponding finiteness on every dyadic y-shell, including negative exponents (the scaling map is invertible on the ambient space of Radon measures).

Suppose that µ has a nonzero absolutely continuous component on [1,2). Select a nonzero bounded nonnegative L² density f supported there with f dx≤µ there. Its autocorrelation g=f*f̃ is continuous and satisfies g(0)=∫f²>0. As y and z both may range over this shell in (4), ν_µ dominates the convolution of g with µ restricted to a sufficiently small interval [0,δ]. This latter convolution is bounded below by a positive constant throughout a neighborhood of zero. Indeed, µ([0,δ])>0 almost surely on nonzero measures and g stays uniformly positive near zero. This contradicts (4). Applying this argument on the countably many shells shows that P-almost every µ is purely singular with respect to Lebesgue measure. They have no atoms by the interval estimate.

There is additional smoothing at order two. For any compact restriction σ of a limiting µ, σ*σ and σ*σ̃ have L² densities with squared norms at most 2σ(ℝ). Indeed the measure σ*σ*σ̃ is ≤2 dx by (2). One further convolution with σ̃ gives a measure bounded by 2σ(ℝ)dx. Smoothing the pair convolution by an approximate identity, its squared L² norm is this fourfold convolution evaluated at zero after smoothing by the autocorrelation of the approximate identity. This gives the stated uniform norm, and weak compactness of the L² ball gives the claim. The fourfold product is identical for the autocorrelation σ*σ̃. In particular singular one-site limits and absolutely continuous two-site limits coexist as necessary conditions.

## From singular limiting measures to uniform local counts

We use a basic small-interval maximal estimate. If σ_i converge vaguely to a singular locally finite σ and δ_i↓0, let E_i consist of s∈[1,2] for which at least one interval [s,s+u], 0<u≤δ_i, has σ_i-mass at least βu, where β>0 is fixed. Then |E_i|→0. To see this, choose a compact Lebesgue-null set F⊂[1/2,3] carrying all but ε of the σ-mass on that compact interval. Choose an open set O containing F with |O|<ε, and a smaller open V containing F whose closure is inside O with positive separation from O-complement. For i large all tested intervals starting outside O avoid V and are inside [1/2,3]. The compact set [1/2,3] outside V has limsup σ_i-mass at most ε. On that restricted measure the one-sided interval maximal inequality bounds the length of the exceptional starting locations by Cε/β. For completeness, a tested one-sided interval gives a centered interval of twice its length and at least its mass. The covering lemma selects disjoint such intervals whose fivefold dilates cover their centers, giving the bound (or directly use the standard weak (1,1) inequality for the maximal function of a finite positive measure). Adding |O| and then sending ε to zero proves the estimate. The proof works for any δ_i→0.

On a dyadic shell x=2^j s with 1≤s≤2, a violation of the desired small-increment conclusion yields a tested interval for σ=µ_(A,2^j) of length h(2^j s)/2^j at starting coordinate s, with mass at least β times its length, β=2^(−2/3)η. The largest possible length tends to zero as j→∞ since h(x)=o(x). Logarithmic length ds/s is at most Lebesgue length on this shell.

If (1) failed, after removing at most two end shells there would be arbitrarily long consecutive dyadic windows, possibly with changing parents, on which a fixed positive fraction of the shells have exceptional sets of length at least some fixed γ>0. In each such window form the empirical law P_i above and the subprobability Q_i counted only over those bad shells, still normalized by the full window length. Pass to weak limits Q≤P with Q(K)>0. Every point µ of supp Q is the limit of measures along a subsequence of bad shells with j→∞: for each shrinking neighborhood use positive Q-mass and discard the finitely many early scales, which carry vanishing empirical mass. The preceding small-interval estimate implies that µ cannot be singular. But Q≤P and P is supported in measure on singular µ, a contradiction. This proves (1).

## Endpoint spatial energy at positive lower cubic density

Assume A(x)≥c x^(1/3) eventually for the single row generating the stationary law. Almost every limiting µ then has finite Riesz energy of order 2/3 on every compact interval I⊂(0,∞):

    ∫_I ∫_I |y−z|^(−2/3) dµ(y)dµ(z) < ∞.

It suffices to restrict y to one dyadic shell and z to I, then sum over finitely many shells. At the unit shell let d=|y−z|≤1/2 and integrate (4) over 0≤x≤d. The bound |x+y−z|≤2d and the mass µ([0,d])≥c d^(1/3) show that this integral dominates (c/2)d^(−2/3). The diagonal in µ² has zero mass by atomlessness. Distances larger than 1/2 cost only a bounded multiple of the compact masses. The same proof after dilation applies on other shells. In particular µ charges no Borel set of Hausdorff dimension less than 2/3, although µ is singular. For the dimension implication, restrict the measure to subsets where the local potential ∫_I |y−z|^(−2/3)dµ(z) is at most M. The energy makes their union full measure, and each restriction satisfies the radius bound M r^(2/3) on balls centered in that subset.

There is also a direct constraint on consecutive integer gaps. If a_n is the increasing enumeration of such a putative row, finite three-sum counting and the cubic-price assumption give a_n comparable to n³. For each fixed η>0, the integers n with a_(n+1)−a_n≥η n² have logarithmic index density zero. Take a terminal segment of length (η/2)n² immediately before a_(n+1) for each such n. These intervals are disjoint, every location in them is comparable to n³, and its forward distance to the next site is at most K x^(2/3) with a common K. Their logarithmic lengths are bounded below by a fixed positive multiple of 1/n. Applying (1) through x comparable to N³ proves that their index sum through N is o(log N).

## Relation to earlier distribution results

Martin Helm proved in 1996 that A(x) cannot be asymptotic to αx^(1/3) for α>0. Such an asymptotic would give the absolutely continuous limiting measure with density (α/3)x^(−2/3), which also contradicts the stationary singularity proved here. The present argument explicitly treats varying finite parents, arbitrary consecutive logarithmic windows, and the local counts in (1). The publisher abstract also records other necessary conditions; this comparison makes no assertion of priority over its undisplayed contents. See Martin Helm, *On the Distribution of B₃-Sequences*, J. Number Theory 58 (1996), 124–129, [DOI](https://doi.org/10.1006/jnth.1996.0069).

The companion finite checker tests the ordered proper coefficient and the disjoint dyadic shell charge independently on 28 actual integer B₃ parents and 392 scale choices. The analytic limiting steps are given above.
