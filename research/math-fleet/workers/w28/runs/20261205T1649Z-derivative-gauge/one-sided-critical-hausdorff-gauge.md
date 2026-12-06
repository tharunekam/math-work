# One-sided upper slopes and the critical logarithmic Hausdorff gauge

Let μ be the limiting distribution of φ(n)/n, let F be its CDF, and let g(h)=h log(1/h) near zero. All centres below are interior.

1. The set where either specified one-sided density has positive liminf and finite limsup is a countable union of classes with covering numbers O_n(1/g(h)). The opposite upper slope can be unbounded.
2. The entire set where the symmetric density liminf is positive is σ-finite for Hausdorff g-measure. The subset where the symmetric density liminf is infinite has Hausdorff g-measure zero. In particular the points with F′=+∞ have zero critical g-measure, including the dimension-one set constructed in joint-local-dimension-spectrum.md.
3. For each fixed real q, replace the density by μ([x−h,x+h])/[h(log(1/h))^q] and the gauge by h(log(1/h))^(q+1). The positive-liminf and infinite-liminf conclusions in (2) still hold.

The countable covering-number conclusion is stronger than a Hausdorff-measure estimate and is proved separately.

## Approximation seen from a single side

Write r_d=φ(d)/d for squarefree d. With finite upper right slope, every strict approximant r_d>x satisfies

    (r_d−x) d log(2d) ≫_x 1.

Indeed at g=r_d−x prescribe d and no further primes through Z=max(d,g^(−2)). The probability is ≫1/[d log(2Z)]; afterwards the expected loss is O(1/Z). A fixed fraction lies above x in an interval of length O(g). If d≳1/g the conclusion is immediate. Otherwise log Z≍log(1/g), and g log(1/g)≳1/d implies g≳1/[d log(2d)] by monotonicity or substitution. The finitely many macroscopic exceptions are absorbed into the constant. The identical proof with a left-side cylinder works if r_d<x and the upper left slope is finite. Equality r_d=x itself rules out a finite upper left slope: its fixed cylinder has ≫_d 1/log(1/h) mass immediately below x.

A finite upper left slope also controls approximants *above* x, with one extra logarithm:

    (r_d−x) d (log(2d))² ≫_x 1,     r_d>x.

For small g=r_d−x take all primes in [r_d/(3g),r_d/(2g)]. If d≥x/(4g) there is nothing to prove. Otherwise every such p is new. Each r_dp lies between x−2g and x−g. Prescribe d and exactly one of these primes with all others absent through g^(−2), and use Markov's inequality on the independent tail. The prime number theorem and Mertens' theorem give total mass ≫_x 1/[d(log(1/g))²] in [x−3g,x). The left upper bound O_x(g) and monotonic inversion give the claim. The bounds can be made uniform on countably many classes by controlling the centre's compact interval, the one-sided upper constant and its threshold.

## Fixed-scale packing for one-sided bounds

On one uniform class let the lower one-sided density be bounded below by c>0 at all sufficiently small scales. Set h=1/H and Z=H³. For the finite prefix R_Z and full product X one has 0≤R_Z−X and E(R_Z−X)≤∑_{p>Z}p^(−2)≪H^(−3). Thus, for each centre, a window of radius 2h for R_Z has mass ≥ch−O(h²). In the right-sided case the contributing prefixes can be required strictly above the centre because X>x. This argument uses the unconditional tail bound and does not use an opposite-side upper slope.

Put W=√H. For a left-sided class, the preceding two separations give |r_d−x|≳1/[d log²(2d)] on both sides. For a right-sided class the selected terminal ratio is strictly above x, and all earlier ratios also exceed x, so the strict above-centre separation suffices. In both cases every earlier prefix d<W has r_d−r_terminal ≳1/[d log²(2d)] for large H, because its separation dominates 2/H. The final product must cross W. The argument of critical-hausdorff-gauge.md, after its last exceptional dyadic bin, therefore bounds each next selected prime by C d log³(2d). The uniform independent-prime prefix bound in dense-prefix-stopping.md applies with k=3, for any terminal cutoff. In particular the total probability of paths able to witness any centre of the class is O(1/log H). This also follows directly by summing over the last bad bin j as in critical-hausdorff-gauge.md: the conditional restart cost is O(log(2d_j)/log W), and the sum of E[1_bad(j) log(2d_j)] is bounded. A maximal 5h-separated family has disjoint 2h-balls, each costing ≥ch/2, so its size is O(H/log H).

## No upper bound needed for the Hausdorff estimate

Fix real q and choose an integer k>max(2,q+2). Remove the countably many attained ratios and the set of x lying within 1/[d(log(2d))^k] of r_d for infinitely many d. This exceptional set is null for g_q(h)=h(log(1/h))^(q+1), since the sum of the gauge costs is bounded by a constant times ∑_{d≥2} 1/[d(log d)^(k−q−1)]<∞.

Every remaining centre belongs to some closed D_n specified by |r_d−x|≥1/[n d(log(2d))^k] for all squarefree d. For any fixed B the actual mass of the Bh-neighbourhood of D_n is O_{n,B,k}(1/log(1/h)). This is the neighborhood estimate in full-exceptional-set-and-sparse-digits.md with a general fixed logarithmic power: the next-prime threshold is C d(log(2d))^(k+1), allowed by dense-prefix-stopping.md. Taking Z=H³ transfers the same bound to the full law by Markov.

For M>0 let E_N be the centres in D_n satisfying μ([x−h,x+h])≥M h(log(1/h))^q for all 0<h<1/N. These are Borel sets, since the law is atomless and it suffices to test rational h. Maximal separated centres at a common scale have disjoint h-balls and cover E_N after dilation by a fixed factor. The neighborhood bound gives a covering cost in g_q at most C_{n,q}/M, uniformly for all h sufficiently small and all N. Hence H^{g_q}(E_N)≤C_{n,q}/M. Continuity from below for the increasing measurable E_N gives the same bound for their union; no uniform onset across all centres is needed. Any positive normalized liminf belongs to that union for some M=1/j, which proves σ-finiteness. An infinite liminf belongs to the union for every M; taking M→∞ and then taking the countable union over n proves nullity. These measure statements also apply if a one-sided lower density alone meets the hypothesis, by inclusion in its symmetric counterpart.

These conclusions concern the geometry of prospective derivatives. They leave the finite-positive derivative question open.
