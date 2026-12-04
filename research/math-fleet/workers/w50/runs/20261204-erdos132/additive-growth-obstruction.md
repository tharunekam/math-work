# A subquadratic planar sumset forces increasingly many rare distances

Let P be n≥2 distinct points in the Euclidean plane. Let R(P) count the positive distances realized by at most n unordered pairs. For **every** set B of n distinct planar translation vectors, there is an absolute constant c>0 such that

    R(P) ≥ c (n² / |P+B|)^(1/3).

No representation of P by an arithmetic progression and no fixed doubling constant are required. Taking B=P covers the sumset, and B=−P covers the difference set. If K=|P+P|/n, the lower bound is c(n/K)^(1/3). Thus K=o(n) suffices for divergence. A sequence with R(P)≤r would have |P+B|≥c³n²/r³ for **every** choice of B of size n, with the same c. In particular the restriction applies to B=−L(P) for arbitrary invertible linear maps L, uniformly in those maps.

## Proof

Peel the convex hull vertices, retaining collinear nonvertices for later layers. Let H be the largest number of vertices on any one layer. If d_j is the j-th largest distinct distance and s_j counts sites in the first j layers, the convex-depth inequality gives m_P(d_j)≤(2j−1)s_j. Its useful contrapositive, including the existence of the requisite distances, is H>n/((r+1)(2r+1)) when R(P)≤r. This is equations (3.2), (3.3), and (3.5) in the independent Erdős 132 research note, Sections 2–3. For n≥2 the diameter is rare, so inserting r=R(P)≥1 gives H>n/(6R(P)²). [Depth bound and proof](https://erdosproblems.ai/wiki/research/erdos_132/independent/large_distance_graph_and_convex_extension)

Choose a largest layer C. A strictly convex closed curve Γ can be drawn through the H points of C. There are n distinct translated curves Γ+b for b∈B, since a bounded closed curve has no nonzero translational period. Each curve is incident to at least H of the M=|P+B| points of P+B, namely C+b. For translates of a common strictly convex closed planar curve, the point–curve incidence bound gives

    nH ≤ C₀(M^(2/3) n^(2/3) + M + n).

The constant is absolute. Distinct translates meet in at most two points, and at most two translates pass through a given pair of distinct points. These facts, the uniform incidence estimate, and the existence of the curve through a convexly independent set appear in Eisenbrand, Pach, Rothvoß and Sopher, Section 2, equation (1) and the proof of Theorem 2. Layers of cardinality 1 or 2 can be put on a circle. [Published paper](https://doi.org/10.37236/883) · [Author manuscript, p. 2](https://math.nyu.edu/~pach/publications/main031808.pdf)

The elementary bounds n≤M≤n² give M≤M^(2/3)n^(2/3) and n≤M^(2/3)n^(2/3). Hence H≤3C₀ M^(2/3) n^(−1/3). Combining the two estimates for H gives the claimed result, for instance with c=(18C₀)^(−1/2).

There is a shorter proof of the qualitative self-sum conclusion. On a convexly independent h-point set C, each fixed nonzero directed displacement occurs at most twice, by the two-translate intersection fact. The additive energy E(C)=Σ_v r_{C−C}(v)² is consequently at most h²+2h(h−1)≤3h². It also equals Σ_s r_{C+C}(s)² by rearranging a+b=c+d. Cauchy–Schwarz gives |P+P|≥|C+C|≥h²/3. Together with the depth estimate this yields R(P)≥(n²/(108|P+P|))^(1/4). The incidence argument supplies the stronger one-third exponent and arbitrary B.

## What remains

For an odd regular n-gon, |P+P|=n(n+1)/2, the largest possible sumset of n points, yet R(P)=(n−1)/2. Indeed an unordered pair on its circumcircle is uniquely determined by its nonzero midpoint: the endpoints are the intersections of the circle with its reflection across that midpoint, with tangency covering a doubled vertex. An odd polygon has no antipodal pairs, so no zero-midpoint exception occurs (take the circumcenter as origin). Each of its (n−1)/2 chord lengths occurs n times. Thus maximal additive growth can coexist with the smallest convex distance spectrum and a diverging rare-distance count. A putative bounded-R family must additionally avoid all positive-density bounded-degree curves and satisfy the existing matching and convex-layer restrictions. The argument supplies no implication excluding that remaining intersection of conditions.

These are ordinary mathematical deductions from the cited results. This note does not include a Lean verification of the convex-depth or incidence theorems.
