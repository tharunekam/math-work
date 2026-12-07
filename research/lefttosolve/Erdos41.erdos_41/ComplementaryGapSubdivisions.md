# Complementary subdivisions of integer gaps

Let A⊂ℤ be ordinary B₃. Let X=A∩I be all its sites in any bounded interval I, with n=|X|, and let D be the full positive site-difference set of A. For any real 0<α<1, all but at most 8 n^(4/3) of the binom(n,2) positive X-gaps d satisfy

    αd∉D  or  (1−α)d∉D.

The constant is uniform in α, the position and diameter of I, and all sites of A outside I. Thus if M_α(R)=|{d∈D∩[1,R] : αd∉D}| and I has diameter at most R, then

    M_α(R)+M_(1−α)(R) ≥ binom(n,2)−8 n^(4/3).

At α=1/2 every gap fails both tests, since D has no two-term doubling relation. For general α the statement gives a simultaneous pointwise restriction on the errors in *RationalGapDilation.md*. It does not assume that a scale is close to an affine symmetry.

## How a simultaneous hit determines an old vertex

If αd and (1−α)d are old gaps, the Schur relation αd+(1−α)d=d is a concatenation of the two ascending old edges at an intermediate old vertex. Indeed the three directed old edges (two ascending and the d edge descending) form a circuit: equality of the endpoint multisets follows from B₃, and the balanced directed three-edge multigraph without loops must be a single triangle. The unique endpoints of the edge d are the given X-sites by B₂. Its intermediate vertex lies between them and hence belongs to X. With x,y the ordered endpoints in one of their two possible orders this vertex is

    z=(1−α)x+αy ∈ X.

In particular the number of exceptional gaps is bounded by the number of ordered affine incidences (x,y)∈X² with z∈X. This remains true when very distant A-pairs can realize other short gaps, since d itself has fixed old endpoints.

## A uniform three-path estimate for affine incidences

On a left and a right copy of X join x to y exactly when z=(1−α)x+αy belongs to X. At each vertex the labels z of its incident edges are distinct. For a proper three-edge path x,y₁,x₁,y with edge labels z₁,z₂,z₃,

    z₁−z₂+z₃=(1−α)x+αy.

Both z₁ and z₃ differ from z₂. For given x,y a primitive signed label has a unique negative vertex z₂ and a unique unordered positive multiset {z₁,z₃}: cross-add two representations and invoke B₃. For either ordering, z₁ determines y₁ at x and z₃ determines x₁ at y. Hence at most two such paths connect each ordered pair (x,y), giving at most 2n² paths.

Write e for the edge count. For e≥8n and n>0, repeatedly delete any vertex of current degree less than e/(4n). Fewer than e/2 edges are deleted in total (allow equality if a trivial terminal case); at least e/2 survive. Each surviving middle edge extends to at least (e/(4n)−1)²≥(e/(8n))² proper three-edge paths from left to right. Consequently e³≤256 n⁴. If e<8n the bound e≤8 n^(4/3) is immediate. The empty case is automatic. More generally the same incidence bound holds for any nonzero coefficients u,v and target values z=u x+v y in an n-site B₃ label set, with arbitrary n-site input classes.

## Simultaneous finite palettes

For any finite collection T⊂(0,1), at most 8|T|n^(4/3) of the X-gaps have a complementary double hit for some α∈T. For all the remaining gaps, at most one member of each complementary pair {j/k,1−j/k} has its multiple of d in D. With all reduced fractions of denominator at most K the exceptional bound is O(K²n^(4/3)). Thus K=o(n^(1/3)) is allowed while retaining the exclusion on a 1−o(1) proportion of all gaps. For a single denominator k the exceptional fraction is O(k n^(−2/3)).
