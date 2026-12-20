# Erdős 552(ii): characteristic-two odd orders and projective completion

## Scope

Generation 9 of the W68/W103 forbidden-orders support assignment, W9061569 owner; W103 has the distinct spanning-factor task. Exact H2 source c2916d664b34002e22fd87e2d4ecc9f7f6acee67 at research/lefttosolve/Erdos552.erdos_552.parts.ii/w103/official/reductions/Erdos552.erdos_552.parts.ii.R2.H2.R1.H2.R1.lean. This is a continuation of the classical affine/projective polarity construction and the matching extensions #802 and #803. No historical priority claim.

## Theorem

For every prime power q and even 4 <= k < q there is a simple k-regular quadrilateral-free graph on q²+q+1 vertices. Moreover in characteristic two all integers N in [(k+1)q,q²+q+1] except possibly (k+1)q+1 are attainable. This improves the earlier even-order-only theorem; no assertion about the exceptional order. For odd q combine with #803: every N in [(k+1)q,q²+q+1] is attained when k<=q-3, and at k=q-1 the only unhandled order in this interval is q²+1.

## Characteristic-two triangle correction

In the affine host the edge between different full fibers a,b takes (a,x) to (b,ab+x). Let a,b,c form a base triangle whose three pair matchings are intact, and set D=ab+bc+ca, assumed nonzero. Choose S of k/2 field elements with S disjoint from S+D by taking at most one element from each of the q/2 translation pairs. For every x in S choose the three old edges
    (a,x) -- (b,ab+x),
    (b,ab+D+x) -- (c,ca+x),
    (c,ca+D+x) -- (a,D+x).
All edge equations hold, since ab+D+ca=bc, and the endpoints in each of the three fibers are translates of S and S+D. They are disjoint, so this is a matching with exactly k saturated vertices in each fiber. Delete these edges and add one infinity vertex per fiber adjacent to its saturated vertices. This preserves degree and C4-freeness by the extension principle in #803. Unlike the odd-characteristic proof no division by two is needed.

For a full host with q fibers choose consecutive labels 0,b,c with b,c nonzero distinct; D=bc is nonzero. Put any remaining t-3 selected consecutive fibers into consecutive pairs and correct each by a k-edge submatching of their intact perfect matching. This yields q²+t for all odd 3<=t<=q (and even t was already available).

## Odd orders in the partial range

For char 2 and (k+1)q+3 <= N <= q²+1 odd, write N-3=rq+t with k+1<=r<=q-1, 0<=t<=q-2 even. (The upper bound N-3<=q²-2 ensures r<=q-1.) Use the partial construction of #802 with delta=1, reserving coordinate 0 for the partial fiber. The map a->1/a on nonzero coordinates has unique fixed point 1; choose k/2 distinct two-element orbits and let their union be U. Since k>=4 two orbits can be chosen. Select endpoints a,b in these different orbits so a+b+ab != 0: for fixed a!=1 the equation a+(1+a)b=0 has a unique b, so at least one of the two endpoints of the other orbit works. Include w=1 and U in a set of r full coordinates. Order them cyclically beginning with a^{-1},a,1,b,b^{-1}, followed by the remaining selected pairs consecutively and then any other full coordinates. The base joins cyclic distance <=k/2. All correction pairs remain adjacent, and a,1,b form a triangle because their distances are at most two. The partial coordinate is adjacent exactly to U. Retain t elements of its fiber invariant under x->x+1 and delete the #802 matching along the selected inverse pairs. The arrangement of U need not be consecutive; only the inclusion of its pair edges matters. None of the three triangle pair matchings were touched (1 is outside U, a and b are from different orbits). Apply the triangle correction above to a,1,b to add three infinity vertices. All degrees are k; the #803 common-neighbor argument applies to this incomplete host. The resulting order is N. Together with previous even-order coverage this proves the lower and middle intervals.

## Final projective point

Use the full q² host and all q infinity fibers. For even q partition the full coordinate list into q/2 consecutive pairs; for odd q use one triple and (q-3)/2 pairs as in #803. This produces q²+q vertices. Every pair group and the triple group contains at least one deleted edge. There are floor(q/2) groups, at least k/2. From k/2 different groups choose one deleted edge uv. Its endpoints are currently attached to distinct infinity vertices i,j. Delete ui and vj and restore uv; introduce a single vertex z and add zi,zj. This is done in disjoint groups so every selected infinity vertex loses and gains exactly one edge, every old endpoint loses and gains exactly one, and z has degree k. Others are unchanged. All restored old edges belong to the original affine incidence host. Old points are adjacent to at most one infinity vertex, each infinity vertex sees only its own old fiber and optionally z, and z sees only infinity vertices. The enlarged graph is C4-free: the #803 argument still handles two old vertices and two infinity vertices (two distinct infinity vertices have disjoint old neighborhoods and at most the single common neighbor z). An old/infinity pair has at most one common neighbor from the affine host, and no extra one because z is not adjacent to old points and there are no infinity/infinity edges. A pair consisting of z and an old point has at most one common neighbor since the old point belongs to just one infinity fiber; a z/infinity pair has no common neighbor. This proves the claimed order for both characteristics.

## Scope in H2

These are attainable orders, not missing orders. For c=1 and q=k+3 odd prime power, the upper end of the attainable interval improves by one to q²+q+1, leaving q-1 orders at the top of the registered band. For even q the new odd-order construction excludes many further potential witnesses; no uniform result for all even k, no proof or disproof of H2. W9061569 retains the integration and independent review.

## Exact regression

verify.mjs at 1aa14e71a00bf8db8e64a676b0078144271886c4 was run in the JS runtime before commit. It constructs actual graphs with finite field arithmetic, asserts all matching deletions and restorations exist, checks every vertex degree and every unordered pair of neighbors. 9 fields, 465 graphs (325 partial-host odd orders, 108 full-host odd orders, 32 projective completions), 157007 vertices, 14089811 neighbor-pair checks; zero failed assertions. Small fields exhaust the specified cases and larger ones sample the stated parameters. The proof above is universal; regression alone is not.

## Prior native verification

The previous InfinityFiber.lean succeeded in run 48516810790, job 149048927633. Actual log confirms exact head 6a49206a03f6825c9b72a83db3fad5c1499bf6a8, blob 9df6f2aae0ffaf9667dc12f5b5332565b4d7585b, SHA256 acfa4328804de04c52813c11a4122fe491a4966aae7d0792524c495d30a2d2a2, Lean 4.33.1, formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53 and mathlib 0df444a360eaa60ab8c11dca51a86af692955474. extend_symm and extend_common_unique have no axioms; extend_loopless uses propext. Exit 0. Artifact 16390516576 uploaded; ZIP not extracted. This native receipt verifies the preceding extension relation, not the new full graph theorem. No root statement review or upstream filing.
