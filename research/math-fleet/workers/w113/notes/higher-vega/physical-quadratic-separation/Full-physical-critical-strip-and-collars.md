# An explicit upper independence interval on the full Vega16

Give the 16 physical sites arbitrary nonnegative real weights of total one. Write α for the largest weight of an independent set and β for the minimum unordered edge weight of a feasible half. Then
\[
 \alpha\ge 2/5-2^{-108984795143}\quad\Longrightarrow\quad\beta\le1/50.
\]
Equality throughout this interval holds precisely when the occupied graph is a complete blow-up of the five-cycle with mass 1/5 in each class. The width is an explicit lower bound and is very small in absolute terms.

| Source domain | Additional conclusion |
|---|---|
| Either twelve-site target 22526 or 24542 | The same upper interval and equality classification hold with width 2^(−251658247). |
| Any of the 65,420 previously proved rigid faces | Its full sixteen-site total variation neighborhood of radius 2^(−105226698759) satisfies the sharp bound and equality classification. |
| Any of the 91 wholly certified signed regions of 24542 | Its full sixteen-site neighborhood of radius 2^(−1153433607) satisfies both conclusions. |
| Any generator triangle in one of the 94 original signed regions of 24542 | Its full sixteen-site neighborhood of radius 2⁻¹²⁴¹ satisfies both conclusions. This includes all 3,996,248,946 triangles in the three outstanding whole regions. |

## Endpoint and rigidity inputs

At α=2/5, exact physical equality rigidity is known on the 65,420 Vega13 or Andrásfai domains. The remaining 116 occupied supports comprise 35 induced isomorphism types. Their complete integer ledger verifies 6,253 signed price cases and 20 tied-neighbour subcases, using 35,434 positive integer terms with no open case. The multiplier packet has SHA-256 7f9b7a2632a6484d99165bfc54f467b4786b5c6d3553f31f332a69645fa045ec. A separate replay of the original maps and exact identities has SHA-256 be0b89967b6648240b88676cfe04dc3111c9fa8b8d6d78dbb35a3d07f9b17eb6. For α>2/5, Razborov's large-independent-set estimate gives strict saving below α=1/2, and an independent half exists at and above 1/2. The weighted use of Razborov follows by rational blow-up and continuity. The two twelve-site critical slices also have separate proofs. [Full Vega16 endpoint and original multiplier ledger](https://github.com/tharunekam/math-work/blob/785ca35c7d2e27be79102205e04439d65a4b4a3a/research/math-fleet/workers/w113/notes/higher-vega/target-22526/Original-Vega16-at-two-fifths.md) · [Target 22526](https://github.com/tharunekam/math-work/commit/dc4bea6b41cb6ae45278f93b3d8e3ea7dd6fa461) · [Target 24542](https://github.com/tharunekam/math-work/commit/3f7cecaca3abcb210d2412cc3897329f427c3ef2) · [Razborov, Theorem 3.6](https://arxiv.org/abs/2104.09406)

Call a weighting thin if every five-tuple of disjoint nonempty sets completely joined on consecutive cyclic pairs has some class of mass at most 1/6. A balanced complete pentagon has five classes of mass 1/5. Thus a thin weighting has strict slack on each domain in the table and on each critical slice, by the corresponding equality theorem. At other source points there are five classes of mass greater than 1/6. After a perturbation of total variation less than 1/690 their masses exceed 19/115, so the physical thick-core theorem gives the bound and equality classification. [The 31 maximal rigid faces](../target-22526/Full-Vega16-rigid-face-collars.md) · [Whole regions](../target-24542/zero-fibre/Equality-on-91-original-price-cones.md) · [Triangles](../target-24542/three-generator-cones/Equality-on-original-generator-triangles.md) · [Thick pentagon theorem](https://github.com/tharunekam/math-work/commit/ab193554dc168e53c14ac59281f02310ee8cff73)

## Compact quadratic programs for the strict slack

Fix an independent set I maximizing the weight at α=2/5. Scale the site weights to v=5w. Eliminate one coordinate in I using v(I)=2 and one in its complement using v(V−I)=3. This leaves fourteen real variables on the full template and ten on either twelve-site target. On a whole signed region or proper face, eliminate one coordinate using total mass five. There are eleven free variables on a whole original 24542 region. Proper rigid faces have at most fifteen sites and at most fourteen free variables.

Partition the physical simplex by the signs of w(B)−1/2 for all subsets B, keeping one wall from each complementary pair. Take the closed chambers incident to generic positive weights. They cover the simplex, so their intersections also cover any lower-dimensional source. In each chamber each order of the sites fully takes a fixed prefix B and finishes at a fixed pivot j. On chamber boundaries the same formula stays feasible, including at ties. Its doubled scaled half Y equals 2vᵢ on B, 5−2v(B) at j, and zero elsewhere. Some order attains the minimum. Move two unfinished coordinates oppositely until one reaches a bound. The edge cost is linear or concave quadratic on this line, so some endpoint costs no more. Iterate until at most one coordinate is unfinished.

The number of distinct templates (B,j) in a generic chamber is at most k times the largest binomial coefficient in row k−1 for k sites. In a uniform ordering the probability of crossing half with this particular prefix set and next vertex is the reciprocal of k times the binomial coefficient of k−1 choose |B|. These events partition the orders. Thus at most 102,960 templates are needed on sixteen sites and 5,544 on twelve.

Write Q for the sum of YᵢYⱼ on unordered edges. Its physical cost is Q/100. Fix a cheapest template Q₀ by imposing all the closed inequalities Q≥Q₀, and let g=2−Q₀. The physical slack is g/100. Express thinness as a finite union of closed pieces by choosing, for each pentagon of classes, one class C satisfying 6v(C)≤5. Such a class is independent because all its vertices share a neighbour in an adjacent nonempty class. Deduplicating these rows requires at most 443 independent sets in the full graph, including the empty set, and 131 on either twelve-site target. Every resulting piece is a compact basic closed semialgebraic set. On every nonempty thin piece the quadratic polynomial g has a strictly positive minimum.

For n variables, m closed quadratic or linear constraints and integer matrices, linear terms and constants of magnitude at most H, every positive minimum on a nonempty compact feasible set is at least
\[
   \bigl(2^{4+n/2}\max(H,2n+2m)\bigr)^{-n4^n}.
\]
This is the quadratic-programming specialization of Theorem 1.1, Example 5, in the published article of Jeronimo, Perrucci and Tsigaridas (Theorem 1, Example 18 in their preprint). It applies to each piece independently of the number of pieces. [Jeronimo, Perrucci and Tsigaridas, SIAM Journal on Optimization 23 (2013)](https://doi.org/10.1137/110857751)

Put K=n·4ⁿ·(4+ceil(n/2)+ceil(log₂ max(H,2n+2m))). Every thin point then has slack at least 2^(−K)/100. The minimum changes by at most half the total variation distance. Clip an old half to the new capacities and refill the lost mass. The amount moved is at most the total variation, and each physical marginal cost on the transfer segment lies in [0,1/2]. At distance at most 2^(−K−7), strict slack therefore persists. At the other source points use the thick-core theorem as above.

## Counts and transport to the upper interval

The affine entries of the scaled endpoint have constant of magnitude at most ten and variable coefficients of magnitude at most two. A coefficient of any product of two entries has magnitude at most 100. Differences of two sums on at most 41 edges and the objective fit the replay height bound, including doubling for a symmetric quadratic matrix. Original signed linear rows have coefficients of magnitude at most 140 before substitution. There are at most 60 base and signed rows together. The upper slice uses at most 30 maximal-independent-set inequalities, or 19 on either twelve-site target. For a fixed generic chamber one needs only the inequalities w(L)≤1/2 for its inclusion-maximal losing subsets L. Every losing subset is contained in one of them, while the complement of each winning subset loses. Nonnegative weights of total one therefore satisfy all closed chamber signs. The maximal losing subsets form an antichain of size at most the largest binomial coefficient in row k. For a direct count, each maximal chain of the Boolean lattice contains at most one of them. A uniformly random chain hits a prescribed size-j set with probability one divided by the binomial coefficient of k choose j. The [integer bounds](constants.json) give K=108984795136 on the full critical slice and K=251658240 on either twelve-site slice.

For α=2/5−t with t in the claimed range, choose a maximum independent set I. Rescale its weights to total 2/5 and the outside weights to 3/5. The total variation is t. For every independent competitor J, the mass of I−J was at least that of J−I. The former mass scales up and the latter scales down. The rescaled point is therefore on the genuine critical slice, with I still maximizing. The neighborhood estimate proves the assertion. Likewise, if a proper rigid face carries mass 1−t, normalizing the restriction to the face gives total variation t. It suffices to apply this argument to the 31 maximal rigid faces, of size fourteen or fifteen, since every rigid face is contained in one of them.

## Original generator triangles

Write v for an unnormalized affine barycentric combination of three primitive rays, with affine total mass T. Then 1≤T≤H₀=300. The doubled physical half before normalization equals 2vᵢ on the selected prefix and T−2v(B) at its pivot. For a cheapest quadratic Q₀ the integer slack numerator is 4T²−50Q₀, with physical slack this quantity divided by 200T². The [original ray-height calculation](../target-24542/three-generator-neighborhoods/Ambient-neighborhoods-of-generator-triangles.md) bounds the coefficient one-norm of the objective by 43,236H₀²+4. The comparisons need only the unscaled differences Q−Q₀, each of norm at most 2·24·(6H₀)². The chamber walls, thinness and parameter constraints obey the same bound. Doubling for quadratic matrices gives H≤7,782,480,008. Triangles contained in ambient walls are covered using the same closed generic chambers of the original twelve-site simplex. Here n=2 gives K=1,216. The cost denominator 200H₀² is at most 2²⁵, yielding the radius 2⁻¹²⁴¹. Degenerate triangles and repeated rays are covered.

Run the accompanying constants.py with NumPy and Node to regenerate the integer table from the original adjacency and price rows. Its calculation of numerical constants is separate from the endpoint, triangle and whole-region proofs cited above.

## Three critical intervals at higher Vega indices

The same physical calculation applies to the three larger minimal induced obstructions to a map into Vega13 or an Andrásfai graph. Each proper induced subset is in the known rigid union. On the full positive supports the independently verified higher-model multiplier packet has SHA-256 ba689329e25f5474c6007010c64a72e27bed2992ed2a9877c6e67032788f35de. Across all eight minimal model types this packet eliminates 1,274 signed cases on 169 owners. The critical slice on each of the three larger graphs consequently has the exact equality characterization used above. [Original models, domains, and certificate](https://github.com/tharunekam/math-work/commit/785ca35c7d2e27be79102205e04439d65a4b4a3a)

| First Vega index | Core word | Exterior mask | Sites | Edges | Critical band width |
|---:|---|---:|---:|---:|---:|
| 6 | ACBACBACB | 63 | 15 | 36 | 2^(−24427626503) |
| 8 | CBACBACBACBA | 87 | 17 | 43 | 2^(−499289948167) |
| 9 | ACBACBACBACBA | 85 | 17 | 42 | 2^(−499289948167) |

For each row, arbitrary real weights of total one with α at least 2/5 minus the tabulated width have β≤1/50, with equality precisely on the physical balanced complete pentagon blow-ups. The program constructs the actual graph from the listed core and exterior sites, checks triangle-freeness, enumerates every independent set and validates the number of maximizing-set candidates. The two 17-site models have 755 and 723 independent sets and 29 and 30 maximal owners, respectively for the index-nine and index-eight rows. These statements apply to weightings on the specified physical models.
