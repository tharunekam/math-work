# The all-index block geometry of the degree-one-third Vega cone

Let n≥20 denote the graph index. The original Andrásfai core has blocks
B0,B1,B2 of lengths n,n,n−1, with offset r starting at zero in each block.
The original core edge inequalities, with the smaller block listed first, are

* B0 to B1 and B1 to B2: the second offset is at least the first.
* B0 to B2: the second offset is strictly smaller than the first.

There are no edges inside a block. Each exterior ring vertex sees a whole
block. These assertions follow directly from the interval of allowed cyclic
differences [n,2n−1] modulo 3n−1. A deleted vertex can throughout be left in
the graph with zero weight.

## Which pairs have to be tested?

In the signed inverse D, a nonspecial single core donor at offset 1≤r≤n−3
in any of the three blocks has exactly three core marks of weight one, all
six ring masses one, and no other mass. The offsets of its marks in the
three successive blocks are

| donor | B0 | B1 | B2 |
|---|---|---|---|
| B0 | r | r | r−1 |
| B1 | r | r | r |
| B2 | r+1 | r | r |

They are the residues j, j+n, j−n on the original core circle. The only
negative pairs in D concern 0 and 2n−1, and the two hubs. Each available
supplement from a negative pair attaches at a hub/ring donor or at core
offset 0 or n−1. Deleting either of the distinguished vertices subtracts
its outer product, with zero coupling between the two possible deletions.
This leaves the displayed ordinary columns intact.

All remaining donors have constant core weight in each block (bulk value
zero or one), with exceptions only among offsets 0,1,n−3,n−2,n−1. Indeed,
a remaining core donor starts at 0,n−2,n−1, and shifting by ±n changes an
offset by at most one at an end. A ring column is constant one on the core
apart from the two distinguished entries. A hub column is zero there.
The possible added or deleted columns of 0 and 2n−1 are supported at the
same fixed ends. Ring entries on every exceptional ray are affine in n;
core and hub entries at fixed offset types are independent of n. All
coefficients in a supplemented donor are constants, since positive entries
in the negative-pair rows are one.

For two ordinary rays at offsets r,s, the group masses and all exterior
data are fixed. Each core-core contribution uses one of the three displayed
order comparisons with integer shifts of size at most one on each side.
Replace (r,s) by (4,4+max(−3,min(3,s−r))). All raw group-pair counts
agree exactly: thresholds at differences −2 through 2 remain literal,
and differences of magnitude at least three have the same strict signs.
Both replacement rays are ordinary, with offsets between one and seven.

For an ordinary ray against an exceptional ray, on 3≤r≤n−5 the comparison
of each of r−1,r,r+1 with all exceptional sites is fixed. The neighbor
count against a constant block is the length of a prefix or suffix,
hence affine in r. All core-exterior, exterior-core and exterior-exterior
contributions are fixed. Every block total of the ordinary ray is fixed
as r varies. Consequently every groupwise clipped selector, its normalized
mass denominator and every whole mixed energy are exactly interpolated
between r=3 and r=n−5. The other ordinary offsets 1,2,n−4,n−3 are kept
literally. Transposition proves the same claim when the ray order is reversed.
All exceptions are retained literally. Keeping core donors at 0,…,7 and
n−5,…,n−1 in all three blocks therefore suffices to bound every mixed energy.

## Why the retained polynomial has degree at most two

For fixed tracked labels, expand each core block as a bulk constant plus
finitely many fixed-end point masses. The number of edges between complete
blocks is a triangular sum, hence quadratic in n. More explicitly the
ordered edge counts B0→B1, B1→B2 and B0→B2 are respectively n(n+1)/2,
n(n−1)/2 and n(n−1)/2. One point against a bulk block counts a prefix or
suffix of affine length. Two points give a constant comparison because
their offsets are either bounded or n minus a fixed bounded offset and the
two endpoint bands are separated for every n≥20. Original ring/core
incidence multiplies an affine core total by an affine ring mass; the
fixed exterior incidence multiplies two affine masses. Thus each raw
group adjacency matrix entry P(n) is of degree at most two. Both source
normalizers and every group capacity are affine.

For each fixed priority order, a selected group fraction is zero, one,
or a clipped quotient (Z−2·prior)/(2G) of two affine functions. Positive
G at n=20 with nonnegative slope stays positive, and an identically empty
group has no contribution. Every untruncated quotient is monotone or
constant before clipping, so its interval supremum is at an endpoint,
including its genuine limiting quotient at infinity. In particular the
final normalized group-selected energy need not itself be a polynomial.

The independent projective verifier constructs the original graph, inverse,
negative pairs, supplemented rays and block sums itself. It checks finite
indices 4,…,19 directly. For the tail it constructs quadratic polarizations
from the integer matrices at indices 20,21,23 and checks the extrapolation
at 29. With projective coordinate (u,v), original index is 20+v/u and the
actual point at infinity is (0,1). The affine mass follows the same rule.
The verifier bounds each selector product on the specified closed interval,
forms an upper polynomial, and checks its signed difference against the
target on all three endpoint pairings. The copositive expansion in the
two nonnegative endpoint coordinates then bounds every intermediate real
index. Dyadic outward rounding on grids 2^18 and 2^22 uses integer
arithmetic. Every division by a positive bound is outward. The signed
bit-width tests bound the complete integer matrix arithmetic.

Run `python independent_projective_degree.py` for the original full
portfolio and `python degree_compact_geometry.py` to test every full
ordered sparse/sparse and sparse/exception pair at six sample indices.
Their sample checks complement the all-index argument given above.
