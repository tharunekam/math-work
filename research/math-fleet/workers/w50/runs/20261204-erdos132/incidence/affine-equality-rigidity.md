# Equal-distance comparisons that determine the affine metric

Let A be a finite subset of the Euclidean plane, n its cardinality, and R the number of realized lengths of unordered multiplicity at most n. The research targets concern the range R < floor(n/2). They impose no lattice, convexity, or general-position assumption on A.

## Projection and orthogonal axes

For finitely many real numbers S, a rational linear functional on the real vector space over the rationals can be chosen nonzero on all nonzero differences of S. Its restriction to S is injective. Clearing the finitely many rational denominators gives integer labels that preserve every equality of signed differences between four members of S. Swapping the last two members shows that all equalities of squared differences are also preserved.

Consider any injective chart of A in two real coordinates for which each realized physical length determines the two squared coordinate displacements. The integer labels above produce an integer chart with the same property. In that chart, the maximum displacement norm for each reflected direction gives a rare distance. Ungar's direction bound and the separately handled one-direction case give R ≥ floor(n/2). Only the integer direction theorem currently has its full two-platform receipt, at db9d2edb1994f79fb6201239b75a542a16d3263a.

## An affine deformation forces rare lengths

Write E(x,y)=x²+y² and Q(x,y)=a x²+bxy+c y². Suppose Q assigns the same value to every two displacement vectors of equal Euclidean length in A. If b=0 and a≠c, equality of E and Q gives the two coordinate squares directly.

If b≠0, put k=c−a+√((c−a)²+b²). Then k²=b²+2k(c−a), and the first coordinate of the orthogonal frame (bx+ky,kx−by) satisfies

    (bx+ky)² = (b²−2ka) E(x,y) + 2k Q(x,y).

The sum of the squared frame coordinates is (b²+k²)E(x,y). The frame is injective because b²+k²>0. Both squared frame coordinates are therefore fixed by the original physical distance, so R ≥ floor(n/2).

For an affine map with linear part [[a,b],[c,d]], its transformed squared norm has coefficients a²+c², 2(ab+cd), b²+d². If R < floor(n/2), preservation of all equal-distance comparisons forces a²+c²=b²+d² and ab+cd=0. A nonsingular map consequently scales every distance in the whole plane by the positive number √(a²+c²). The translation is unrestricted.

## Seven sites containing two independent comparisons

For an equal-length comparison between vectors u and v, form the row

    (uₓ²−vₓ², uₓuᵧ−vₓvᵧ).

The missing ordinate-square difference is the negative of its first entry. A nonzero linear functional vanishing on all these rows would supply a nonscalar preserved Q, so the rows span the plane whenever R < floor(n/2). Two independent rows already force a scalar Gram matrix. Without controlling their endpoints their union uses at most eight sites.

If every site has at most two neighbors of each length, the sum of degrees makes every realized length rare. Counting the neighbors of a single site gives n−1 ≤ 2R. Hence a below-threshold set has a center with at least three neighbors at some common length. Two of those neighbors represent different unoriented displacement vectors, since at most two distinct vectors are equal up to sign. Their equal-length comparison has a nonzero row and uses three sites. Some other row is independent of this one. The union of their supports contains at most seven sites, and the determinant of the two displayed rows is a direct numerical certificate.

The independent integer replay at e57ef2224be46e460dd59af665d94eeeaffed285 exhausts all 65,536 subsets of the four-by-four square grid. It finds 152 below the threshold. All 152 have a four-site support containing two independent rows with the first comparison pinned. The full grid has 16 sites, six rare lengths, and a four-site certificate of determinant −2. This census covers that finite grid.

## Pinned source manifests

* The integer-chart rare-distance bound uses the 33 sources in ef9886e99edf26d0d0b73577200bb2248ab882ae.
* The complete affine-similarity statement uses the 37 sources in f3580eb715eb7bc7f3b8f630673ea674a3c47960.
* The seven-site witness uses the 46 sources in 610136e53d488bc696df18788544447f666d12fa.
* The latest source for the seven-site endpoint is 0b4113f9a5e7c37bf167c2f7281f824d38fb533d. The endpoint-specific kernel runs were pending when this note was committed.
