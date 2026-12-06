# The regular Vega limit has exact sparse-half density 1/54

Let qᵢ be the normalized positive regular weighting of Υᵢ⁰⁰ specified in Uniform-regular-segments.md, and let mᵢ be its minimum unordered half energy. The strict upper bound 1/54 for the uniform–regular segments is best possible uniformly over the index. More precisely, as i→∞ one has mᵢ→1/54. For every i≥2, writing T=27i−19, the following quantitative bounds hold:

    1/54 − (60i−38)/(18iT) − (7i−5)/(486i(i−1))
          ≤ mᵢ ≤ (3i−2)(9i−7)/(2T²) < 1/54.

## The limit graphon

Use nine classes of mass 1/9 each. Three core classes A,B,C are copies of the interval [0,1] with their ordinary uniform coordinate. On a core pair A→B, B→C or C→A join the two points exactly when the first coordinate is smaller than the second. Each of the six remaining classes represents a ring vertex of the original hexagon; take all consecutive ring pairs as complete and attach each opposite ring pair completely to its assigned core class. This graphon is triangle-free and its degree is 1/3 almost everywhere. Indeed a core point at t has earlier neighbors in the predecessor class and later neighbors in the successor class of total measure 1/9, together with two ring classes. Every ring point sees two ring classes and one core class.

In units of one class, a half selects masses a,b,c and r₀,…,r₅ in [0,1] totaling 9/2. On two ordered core classes with selected masses a,b the minimum possible contribution is at least (a+b−1)₊²/2, in units of 1/81. For a point at t of the second class, at least (a+t−1)₊ of the first selected class lies before it. The integral of this increasing function over mass b is minimized by the first interval of length b. This proves the bound, including for measurable fractional selections.

Consequently 81 times the half energy is bounded below by

    L = ½ Σ_{pairs in {a,b,c}} (a+b−1)₊²
        + Σ_{j=0}² aⱼ(rⱼ+rⱼ₊₃) + Σ_{j=0}⁵ rⱼ rⱼ₊₁,

where the a,b in each summand of the first sum denote the indicated pair, a₀=a,a₁=b,a₂=c, and the ring indices are modulo six. The simultaneous bound is valid even if different core pairs would require different rearrangements to attain their individual minima.

The minimum of this three-variable piecewise-quadratic relaxation, after the ring reduction below, is exactly 3/2. A physical half attains it: take B, ring vertices 0,2,3, and half of ring vertex 5. Its only positive contributions are from the pairs 2–3 and 0–5. The resulting limit half density is (3/2)/81=1/54.

## Exact lower certificate

For fixed core masses, transferring ring mass between two interior ring coordinates is a concave or affine quadratic along the transfer line. Choose the cheaper endpoint until at most one ring coordinate is interior. The expression for L is invariant under cyclic rotation of the ring and corresponding permutation of core masses, so take the possible partial ring coordinate to be r₀. Enumerate the other five binary choices. With X=(2a,2b,2c), the remaining doubled ring capacity is R₀=9−2Σ_{j=1}⁵rⱼ−ΣX. All six doubled ring coordinates lie in [0,2].

Split the cube 0≤Xⱼ≤2 by the three planes Xⱼ+Xₖ=2, additionally imposing the two bounds on R₀. On each closed region Q=8L is an integer-coefficient quadratic. Its minimum over every feasible region is at least 12. The exact standard-library verifier enumerates 30 feasible exterior patterns and 170 nonempty quadratic regions. It checks 740 polytope vertices and 911 feasible isolated stationary points on faces, counted with multiplicity. Six exterior patterns give the exact value 12. All individual minima are in the accompanying receipt.

For justification of exhaustiveness, take a minimizer in the relative interior of a face of smallest possible dimension. If the face is positive-dimensional, the gradient is orthogonal to its tangent space. The restricted Hessian is positive semidefinite. If it is singular, a nonzero null tangent direction has zero linear and quadratic terms, so moving along it reaches the boundary at the same minimum, contradicting minimality of that dimension. Hence at least one minimizer is a vertex or is the unique stationary point of the restriction to the affine hull of a positive-dimensional face. Every nonempty face of a bounded polytope contains a vertex. Its affine hull is specified by independent active facet planes; the verifier considers all subsets of up to two such planes at all vertices, plus the ambient space. The remaining zero-dimensional cases are all intersections of three independent planes. Every solve, feasibility comparison and objective evaluation uses rational arithmetic.

## Comparing the finite regular graphs

Temporarily put total mass 1/9 uniformly on each of the three finite core classes and mass 1/9 on each ring vertex, with poles of mass zero. Call this capacity vᵢ. The total variation distance to qᵢ is

    dᵢ = (60i−38)/(9iT).

For a direct calculation, the positive qᵢ−vᵢ differences occur on the 2(i−1) ordinary vertices of A,B, the four heavier ring vertices, and the two poles. Their differences are respectively 19/(9iT), 1/(9T), and 1/T per vertex. The finite-host half minimum is 1/2-Lipschitz in total variation, by trimming and refilling a half. In particular |m(qᵢ)−m(vᵢ)|≤dᵢ/2.

Represent vᵢ and the limit graphon on the same nine equal intervals. Partition A and B into i equal cells and C into i−1 equal cells. All ring-related edges agree exactly. For the pair A→B, the finite rule includes all same-column edges, while the limit includes one triangle within each same-column square. The conditional disagreement area is 1/(2i).

For B→C write k for the column of a C point at t. Conditional on t the finite threshold in the B coordinate is (k+1)/i instead of t. For C→A it is the same threshold with the inequality reversed. The threshold lies within [k/(i−1),(k+1)/(i−1)]. The total conditional disagreement on each pair is

    Σ_{k=0}^{i−2} [(i−1−k)²+(k+1)²]/[2i²(i−1)²]
       = (2i−1)/(6i(i−1)).

Counting both orders of each core pair and the class factors gives ordered L¹ distance (7i−5)/(243i(i−1)). The half density changes by at most half that number since each test integrates on a subset of the square. On the finite step graphon, measurable halves and feasible fractional vertex halves have the same set of energies. The claimed lower bound follows by combining the two comparisons with the exact limit value. The explicit finite upper bound comes from the original induced matching on the uniform–regular segment and tends to the same limit.
