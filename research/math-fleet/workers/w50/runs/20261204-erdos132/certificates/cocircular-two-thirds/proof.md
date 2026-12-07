# Two rare distances when more than two thirds of the points lie on a circle

**Theorem.** Let A be a set of n≥5 distinct points in the Euclidean plane. Suppose that a circle of positive radius contains h of them, with 3h>2n. At least two different positive distances occur between at most n unordered pairs of A.

This is a proof with finite exact calculations. It treats every cardinality. It neither presumes the five-colour catalogue nor uses a large unspecified threshold in n. A stock Lean grade is being prepared for the group and counting lemmas and the small-order tables. The geometric specialization and the complete assertion have separate formalization obligations.

### 1. A frequent-distance budget and the angular group

Take B to be *all* the sites on the specified circle, normalize it to radius 1 with center 0, and suppose at most one distance is rare. Denote the total number of realized positive lengths by D. Every frequent length uses ≥n+1 pairs. The pair budget gives D≤floor(n/2) for n≥5. Indeed floor(binom(n,2)/(n+1))=floor(n/2)−1. At even n=2m, if D=m, all m−1 frequent lengths require at least (m−1)(2m+1) pairs, leaving at most **one** pair for the remaining label; a configuration with m frequent labels alone is impossible. Thus one label is a singleton.

Write Q=B/B in the multiplicative unit circle. The ratios x and 1/x give the same chord length and these are the only identifications, since the squared length is 2−x−1/x. Hence |Q|≤2D+1. Moreover every g=u/v∈Q has at least 2h−|Q| representations as a quotient of labelled elements of B: the translates u/B and v/B of size h lie in Q, and each element of their intersection gives a distinct representation.

In fact |Q|≤n. This follows immediately for odd n. If n is even and |Q|=n+1, all n/2 distances appear in B and −1 is absent from Q (inversion fixes only 1 in a set of odd size). Each realized chord thus has at least 2h−n−1 unordered occurrences: for a fixed g≠g⁻¹ a representation counts each unordered pair at most once. Since 3h>2n and n≥6 is even, 2h−n−1≥2. This contradicts the singleton just proved.

We now have |Q|<3h/2. For g∈Q, more than h/2 choices of z∈B satisfy gz∈B. Applying this to both g and h'⁻¹ for h'∈Q yields a common z; (gz)/(h'⁻¹z)=gh' belongs to Q. As Q contains 1 and is inverse closed, it is a finite subgroup. A subgroup of order t in the unit circle is exactly μ_t, by Lagrange's theorem and the t roots of X^t−1. After a rotation B⊆μ_t, with h≤t≤n, and B realizes **all** floor(t/2) old polygon chord lengths, since Q=μ_t. Let k=n−h and s=floor(n/2)−floor(t/2); there are at most s new realized lengths.

If A is on the circle, it has ≥floor(n/2) realized lengths and each is rare since every site has degree ≤2 per length. If the center is the only outsider, the only potentially frequent old label is the circumradius. For t≥6 there are ≥3 old labels, leaving at least two rare. For t<6 no old chord is the circumradius: this would require a root of unity of order 6 in μ_t. There are at least two old labels because h=n−1≥4, and they are all rare.

### 2. A noncentral off-circle site would hit many old chords

Take another outsider p. At any fixed distance from p, at most two vertices of μ_t occur. Among its h spokes to B, at least h−2s have old chord length. Let E count *all* the old spokes from p to the whole μ_t. Then

    E ≥ h−2s ≥ t−k−1 ≥ floor(t/2).

Here h>2k and t≥h were used with integer rounding. Let β=|p|>0, β≠1, and write its polar angle as γ. A match is exactly

    cos θ = (1−β²)/2 + β cos φ,
    θ=2πa/t in (0,π],  φ=2πj/t−γ modulo 2π.

There is one old-angle representative θ per matching spoke. On each of the two half-periods of φ, the domain of θ=acos(A+βcosφ) is an interval and the function is monotone. Its second derivative in the interior has the sign of β[−Aβc²+(1−A²−β²)c−Aβ], c=cosφ. Here A=(1−β²)/2≠0, so at most two critical values split a half into at most three strictly convex/concave arcs. Endpoints are included by continuity, and isolated domains cost at most a single point each.

After scaling both coordinates by t/(2π), matching points lie in a translated integer grid. In each of the ≤6 arcs, consecutive vertices have strictly ordered slopes. Their horizontal and absolute vertical increments are positive integers. There are at most ten possible such increments with L¹ norm ≤5; increments with larger norm cost ≥6. Summed over the two halves and all arcs, the total horizontal variation is ≤t, and the total vertical variation is ≤t. Counting a starting point per arc gives

    E ≤ 6 + 6·10 + floor(2t/6) = 66+floor(t/3).

Together with E≥floor(t/2) this forces t≤399. This elementary cutoff replaces the Beukers–Smyth input that gave the shorter preliminary check up to t=47.

A sharper curvature and slope calculation in [order-at-most-51.md](order-at-most-51.md) lowers this cutoff to 51. All remaining orders then fit in the small-prime Lean rows.

### 3. Reduction to a split finite field, including exceptional residues

Let ζ be a primitive t-th root. In split coordinates write a site as (X,Y)=(z,conjugate(z)); each polygon vertex is (ζ^j,ζ^(−j)), and the squared distance to it is (X−ζ^j)(Y−ζ^(−j)). The off-circle site is not assumed to be algebraic. The required old hits imply **at least three** distinct old anchor vertices (immediate for t≥6 and checked for all small tuples below). Subtract the squared-distance equations at anchor one from those at two and three to obtain a linear system in X,Y. Its right sides are differences of old squared chords. Its determinant is, up to a unit, a product of the three differences of the three anchor roots. This follows from the Vandermonde determinant for rows (z,z⁻¹,1). Consequently X,Y belong to the cyclotomic field and the unique solution reduces unambiguously modulo any split prime p>3, p≡1 mod t, at a chosen primitive t-th root w∈F_p. The required denominators stay invertible because three distinct vertices of the nonsingular conic XY=1 are not collinear. The first checker additionally takes p≡1 mod 4 and operates in Cartesian coordinates.

Old squared lengths 2−w^j−w^(−j) stay distinct up to j↔−j, and nonzero, in F_p. If the reduced site is a polygon vertex, its distances to the three old anchors uniquely lift: their old lengths agree modulo p and the old-length list embeds injectively. These three equalities force the original site to be that same characteristic-zero vertex. If the residue is the center, 1 must be an old residue. A primitive root of some order dividing t satisfies x+x⁻¹=1, so it has order 6 (p>3). The corresponding complex old chord is exactly 1. The three real distances therefore all equal 1, forcing the original site to be the center. Both cases are excluded. No other special residue is discarded. A true collection of at most s new values can reduce to at most s additional residue values, even if a new length coincides with an old residue.

### 4. Exhaustive finite checks

For 4≤t≤44 we enumerate every two-pin candidate after rotation and reflection. The algorithm uses both intersections of circles at two polygon vertices with specified old radii, examining a single root for a tangent. It then counts the number of old spokes and the largest possible number of spokes covered by s additional residue labels. There are 2,714 tuples (n,h,t) with n≥11, 3h>2n and h≤t≤n, h<n; none reaches h. The smallest exclusion margin is one. For 5≤n≤10 there are 28 tuples; the sole capacity exception is (8,6,6).

At that exception the six sites form the entire regular hexagon. Its three old lengths already have 6,6,3 unordered occurrences. Each genuine noncentral off-circle site hits at most four old spokes (finite table), so it introduces at least two nonold edges. There is at least one such site among the two outsiders. If D=3, no new labels are available. If D=4, the even pair budget forces a singleton, and it must be the only new label because every old one has at least three occurrences. The two new edges contradict that singleton.

For 45≤t≤399, if E≥floor(t/2), some cyclic window of five vertices contains ≥3 hits: otherwise summing window sizes would give 5E≤2t, impossible for these orders. Rotate so the first of those hits is at vertex zero. The second lies at index 1,2 or 3, and the third has an index between the second and 4. The two-pin Cartesian checker examined every such candidate and then counted its old spokes on the complete polygon. Its 355 tables contain 15,855,260 candidate visits before the third-hit filter and 42,582 distinct candidates passing it, across their respective orders. Their largest old-spoke count was 15, and every order fell short of its own required threshold. An independent split-coordinate checker uses the single pin (1,1): for each old λ, enumerate every X≠1 and set Y=1+λ/(X−1). It tested 377,558,696 candidates on independent primes, retained 439,454 with at least two more hits in positions 1 through 4, and again excluded every order. It uses no quadratic-root search. These two exhaustive computations prove the contradiction and complete the claimed circle theorem.

**Reproduction.** Run `node spoke-tables.mjs small`, `node spoke-tables.mjs windows`, and `node spoke-tables.mjs one-pin`; a second argument may name an output file. Complete per-order results and source are adjacent. The small-domain Lean checker uses independently selected small primes to verify the older-spoke *count alone* suffices except for the same hexagon; its finite arithmetic grade and the physical transfer remain explicitly separated. The unrestricted Erdős 132 root has a verified external asymptotic proof by Dwij Mehta and a remaining all-cardinality part.
