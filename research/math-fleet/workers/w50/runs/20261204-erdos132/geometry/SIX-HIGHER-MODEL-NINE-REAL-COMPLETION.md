# Rank-zero completion for the eight-distance antipodal host

For the higher host 1,u,v,uv,−u,−v, there is no one-rare eight-distance board with 17 or more sites. This closes 11 of the 144 higher angular sections with eight generic host chords, on their locus of eight distinct chord squares. Here one-rare means that at most one distance occurs on at most n unordered pairs in the n-site board.

The sum argument and its 175 nonvertical projection curves are proved in `SIX-HIGHER-MODEL-NINE-ANTIPODAL-OBSERVER.md`. Of these, 16 lie entirely in the zero or coincident squared-chord locus. The others and the vertical contents were processed over the integers, with 60,867 exact projected root-union operations. By exchanging u and v, every one of their two unit complex coordinates must have a zero in the same finite collection of univariate polynomials.

A unit complex root z of an integral polynomial p has its reciprocal equal to its complex conjugate. Both p and its reciprocal polynomial vanish at z. Take their primitive gcd after passing to the squarefree part. The roots z=±1 coincide with another model pin or its antipode. The roots ±i make the distances from 1 to ±z equal and violate eight distinct old hues. Remove these factors exactly. Every remaining reciprocal polynomial of degree 2m becomes a degree-m polynomial in t=z+z⁻¹ after division by z^m, using T₀=2, T₁=t, T_{j+1}=tT_j−T_{j−1}. Gcd splitting across every output gives 25 pairwise coprime cosine polynomials, each of degree at most two. Sturm sign counts give exactly 24 distinct real values of t in (−2,2). Their pairwise disjoint dyadic isolating intervals and their defining polynomials are in the census receipt.

Write a=Re u and b=Re v. Exchange u,v to choose an unordered cosine pair and conjugate the whole plane to take Im u positive. Both signs of Im v are tested. The 24 cosines therefore give 600 cases. In 72, a=±b, proved either by identical root identity or by an exact negated defining polynomial and identical reflected isolation interval. These cases repeat a chord. In each of the remaining 528, rotate by u⁻¹ to put the anchor pins at ±(1,0). If a further point has squared distances h,k∈H to those pins, its first coordinate is (k−h)/4 and the square of its second coordinate is h−((k−h)/4−1)². Enumerate both square-root signs and test its four other distances to the rotated pins. The value zero is also accepted in these four tests so that a candidate coinciding with one of the pins is counted safely. Add the two anchors. The computation uses outward-rounded signed integer intervals at denominator 2¹⁰⁰. Interval overlap is accepted. Each physical point is counted at least once, including points on the line of the anchors. No compatibility between added points is needed.

| Upper bound on all compatible sites | Number of sign and cosine cases |
|---:|---:|
| 6 | 416 |
| 7 | 88 |
| 8 | 4 |
| 10 | 8 |
| 12 | 4 |
| 15 | 8 |

The maximum in this table is an upper bound on the finite cases forced by the one-rare and large-board hypotheses; no matching lower-bound construction is asserted. The ordinary proof uses W50's geometric closures for five collinear and seven concyclic sites. The chart classification and the integer program are independent of any numerical floating-point root list. Run `node six-higher-model-nine-real-census.js` after generating the 18 per-curve receipt shards.
