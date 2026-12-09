# Complete quadratic-coordinate sector through fourteen distances (2026-12-09)

This closes the non-K sector for the two specific golden-field eleven-site bases, not the unrestricted Erdos 132 root. Let K=Q(sqrt(5)) and retain the doubled squared-distance normalization in the old-spoke census b6520ba8a5e369c94bb3d2448ca427b6f1148684.

## Mixed types cannot coexist

The common-quadratic-field lemma at f1fa8985 shows that any two quadratic points lie in the same L=K(sqrt(R)). The no-old point lies on one of the exceptional bisectors and realizes precisely seven fresh spokes, hence uses the entire fresh palette. The old-spoke census shows every old-spoke quadratic point realizes six or seven fresh labels, all of which must occur in the no-old palette.

On each exceptional axis w+u*t, the seven spoke polynomials are a*t^2+b_i*t+c_i. Choose two fresh labels v1,v2 of the old-spoke point with different radical coefficients (at least four non-K labels, and at most two spokes share one non-K distance; even if the radical coefficients repeat, a common-field point's radical coefficients can take only one value for at most four base sites by the affine-line argument, while it has at least seven non-K spokes. Thus at least two different radical coefficients occur among its fresh labels). The exact code also asserts a pair exists for every retained palette. Their matched spoke polynomial slopes must differ. The difference determines t uniquely in L, after which exact coefficient comparison first checks one matched polynomial and then the entire seven-label palette. The code considers every ordered pair of distinct slopes for every exceptional axis and every distinct old-spoke palette in its field. All 23,844 maps fail (522 pass the first polynomial but none the full palette). Thus old-spoke and no-old quadratic points cannot coexist.

## Rational points cannot accompany quadratic points

For an old-spoke quadratic point the old-spoke census already finds no compatible K point even before testing the mutual distance. For a no-old quadratic point the number of K-valued fresh labels is at most the maximum multiplicity of a slope among the seven polynomials: 1 in A, 2 in B. Indeed t=h+v sqrt(R), v nonzero, and the radical coefficient is v(2*a*h+b_i). The K-rational candidate census with <=3 new labels is complete and its minimum is 2 for A, 3 for B. No added K point fits the no-old palette. Every quadratic point therefore excludes all added K points.

## Conclusion

If an extension through fourteen distances contains a quadratic point, all added points are quadratic and all are of the same old-spoke/no-old type. Old-spoke maxima are 13 sites in A and 16 in B (attained); no-old maxima are 12 and 13, by f1fa8985. Combining with the degree>2 theorem at 635c9da215968611373117fe8d7849efe3c769cb, every extension containing a non-K point has at most 13 sites (A) or 16 (B), sharp. The entire non-K sector is now resolved for cardinality and the existence of at least two rare distances: old-spoke extensions have at least 11 rare; no-old extensions have 12 or 13 sites, fourteen labels, and by the pair budget at most floor(78/14)=5 nonrare labels, hence at least 9 rare; degree>2 extensions have exactly 12 sites and the same pair-budget conclusion. The pure K sector remains open at fourteen distances.

## Reproduction

Copy golden-fourteen-old-quadratic-20261209.py to golden-fourteen-old-quadratic.py in the same directory as this script; the wrapper verifies its exact SHA256 before injecting a separate search. Run native Python 3.13.5 with golden-fourteen-mixed-20261209.py A and B, each exit zero. Source SHA256 da0a8ee5566fad76f9cdad9d2aac7caece056b548282df0dbdec53db1643e138, local Git blob 81b0aa90b311f2e6efa456e405ad6f8c9835717f. Full stdout A and B included. Exact Fraction computations, no Lean certification and no independent second implementation yet.

At the current upstream/fork heads 39ae6829c03aa446f93a1d0d81bb4ff8bb0f8429 and 7c1f457041fe61b6e2f2ca3770d7cd4a19184ee0, root proof absent (404), statement blob dbd51d6176978b2a6a89be618e5deb0843295f57 and landed seven-site proof blob 0b8b00f0c0427e5c8a8489ec5b4ffcf3a5322cf4 both match. Public root open. Direct signed receipt and pending URLs inaccessible. Native C11 dedicated and combined jobs queued; seven/eight recovery and golden/valuation replacement gates queued. Historical algebraic integer reduction and two valuation gates completed success. Ownership preserved, no upstream submission.
