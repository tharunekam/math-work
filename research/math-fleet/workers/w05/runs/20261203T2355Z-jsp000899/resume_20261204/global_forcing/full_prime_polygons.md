# Five full regular prime polygons at the critical site count

For p in {11,13,17,19,23}, every 2p-site general-position real planar set containing all vertices of a regular p-gon has at least p distinct positive distances. The argument counts global distances. It uses a reduction of the complete configuration after restricting possible radial coordinates, with no requirement that different real radii have distinct residues.

Normalize the given vertices to the pth roots of unity, and write h=(p−1)/2. Let ζ=exp(2πi/p), T_j=ζ^j+ζ^(−j) for 0≤j≤h, and C={2−T_k:1≤k≤h}. The old positive squared chord palette C has h elements. Suppose the complete squared palette has at most p−1=2h elements.

For any additional site, at least two of its p spokes to the anchors have equal length. Hence it lies on the perpendicular bisector of a pair of anchors. These bisectors are the p lines through the center and one grid vertex; that there is a grid vertex on the axis follows since 2 is invertible modulo p. Each such line can contain at most one additional site by no three collinear. If the center itself were an additional site, the axes could accommodate no further site. Therefore the p additional sites consist of exactly one noncentral point on each line, with signed position r_i ζ^i on the line through ζ^i. Distinctness of sites yields r_i≠0,1.

For each nonzero signed radius r, the p anchor spokes give h+1 distinct squared values

    S_r = {1+r²−r T_j : 0≤j≤h}.

At most h values of the full palette are external to C. At least one spoke is thus an old value, so r solves r²−T_j r+1−(2−T_k)=0 for some j between 0 and h and k between 1 and h. In particular all signed radii are algebraic integers.

## Simultaneous finite-field certificate

In each row the [checker](verify_full_prime_polygons.py) uses the prime q≡1 modulo p and an element w in F_q of order p given in the table. Sending ζ to w defines a homomorphism on its integer ring, since w is a root of the pth cyclotomic polynomial. Take a prime above its kernel in the ring of integers of a number field containing ζ and all r_i; such a prime exists by lying over. The resulting simultaneous residue map gives each radius in the common algebraic closure of F_q. Every radius solves one of the above monic quadratics with coefficients in F_q, so all their images lie in the same F_(q²). All squared distances used below are integral expressions in these data.

The h nonzero old residues are distinct and none is 1, as checked. The traces also remain different. Therefore a genuine radius cannot reduce to 0, since then an old chord hit would reduce to 1. If a radius reduces to 1 then its old hit reduces to 2−T_j=2−T_k, forcing j=k by trace separation. In characteristic zero its exact polynomial then factors as (r−1)(r−(T_j−1))=0. The second root has residue different from 1, since j=k≥1 and the trace at j differs from T_0=2. The genuine radius would be 1, duplicating an anchor. The checker thus retains both roots of all the reduced quadratics except the excluded anchor residue 1.

For each retained radius u let F_u be its reduced spoke set with the old residues removed. Exact enumeration checks both that every F_u has h elements and that no two different candidate residues have the same F_u. Since there are already h distinct old residues in the global reduced palette, all actual u must have the same F_u: distinct such sets of size h would exceed the 2h budget. They thus all have **one common residue u**. Nothing requires the original real radii to equal one another.

For two distinct occupied axes of indices a,b, the reduced squared distance between their extra sites is the reduction of r_a²+r_b²−r_a r_b T_(a−b) with the trace interpreted modulo p and inversion. It equals u²(2−T_(a−b)). Because every axis is occupied, all h values u² C occur in the reduced palette. Hence that palette contains C, the spoke values at u, and u² C (all three read in the residue field). Their computed union exceeds 2h for every retained u.

| p | q | w | candidates u | least reduced union size |
|---:|---:|---:|---:|---:|
| 11 | 10099 | 792 | 55 | 15 |
| 13 | 10037 | 5992 | 78 | 18 |
| 17 | 10099 | 4343 | 136 | 24 |
| 19 | 10223 | 2301 | 171 | 27 |
| 23 | 10259 | 4778 | 253 | 32 |

A residue homomorphism cannot increase the number of distinct squared lengths, so these inequalities contradict the hypothesis in each row. The larger table entries bound the conditional reduced unions; the unconditional conclusion proved here is at least p distances. The [complete receipt](full_prime_polygons.txt) gives every union-size multiplicity. Replay with ordinary Python and enabled assertions:

    python -B verify_full_prime_polygons.py
