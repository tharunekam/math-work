# Every four-site B₃ row of diameter at most 216 has a faithful quadratic chart

For every ordinary integer B₃ set of four sites of diameter at most 216, there is a prime p≤193 and a nonscalar x∈ℱ_(p²) such that the four powers indexed by the sites are distinct members of one affine ℱ_p-line. Translation to a least site 0 preserves the property by multiplying every power by one nonzero scalar. There are exactly **1,529,890** increasing normalized quadruples with the B₃ property in this range.

The prime bound 193 is sharp for prime base fields within this catalogue. The last two normalized quadruples unrepresented over every smaller prime are

| Exponents | p | Trace of x | Norm of x |
|---|---:|---:|---:|
| 0,40,192,201 | 193 | 5 | 113 |
| 0,9,161,201 | 193 | 12 | 41 |

These two stencils are reflections within [0,201]. A generator is a root of Z²−Tr(x) Z+Norm(x). This theorem allows arbitrary nonscalar quadratic elements; it does not impose full multiplicative order. Together with the [five-site universal obstruction](UniversalFiveLogLine.md), it establishes the exact minimum of five sites for universal affine line exclusion among ordinary B₃ configurations of diameter at most 216. Two or three sites are covered as well: if a normalized triple cannot be enlarged while keeping diameter at most 216, the direct three-anchor construction in FourSiteQuadraticRealizations.md gives a faithful quadratic model after adding a sufficiently large fourth exponent. For one or two sites any sufficiently large quadratic finite field can supply distinct powers.

## Exhaustive checking

The [standalone source](catalog_four_site_quadratics.js) first enumerates every 0<a<b<c≤216, keeping exactly the triples of site indices whose twenty three-multiset sums from {0,a,b,c} are distinct. In each prime field all conjugacy classes of nonscalar quadratic elements are represented by irreducible Z²−sZ+n with n≠0. The program tests the quadratic discriminant criterion in odd characteristic and the single irreducible quadratic in characteristic two. In the basis (1,x), multiplication by x takes (A,B) to (−nB,A+sB). Enumerate all powers to the diameter, discard those equal to 1, and group the others by the direction of x^j−1. Three powers of different values in one group give precisely a faithful four-site line with the origin exponent included.

Before accepting a quadruple, a separately implemented binary exponentiation routine recomputes all its powers by full quadratic field multiplication, checks two projective direction determinants and checks the four coordinate vectors are distinct. The [machine receipt](receipts/four-site-quadratics-216.json) records counts at every prime and both final witnesses. The exact replay command is

    node catalog_four_site_quadratics.js 216 311

The upper prime limit in the command is only a search ceiling; the search terminates when the last row is witnessed at 193. The catalogue complements the unbounded theorem at prescribed first three sites and leaves open a possible unrelated four-site universal obstruction beyond the finite diameter range.
