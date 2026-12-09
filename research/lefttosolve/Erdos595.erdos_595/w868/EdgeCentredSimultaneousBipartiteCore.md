# Simultaneous edge-centred robust bipartite core

Written ZFC supporting lemma, 2026-12-09 UTC. Not a proof of the original existence problem, and not Lean-verified. It uses the endpoint-conflict splitter and finite-blocker thinning in [RobustBipartiteLinkSupports.md](RobustBipartiteLinkSupports.md), but operates on edge sets, rather than arbitrary families of faces. This distinction is needed to combine countably many different tests.

## Definition and theorem

For an edge set E' of a simple graph on V, let G' be the graph with edge set E'. For an edge e=yz of G', a centre x is a page of e when xyz is a triangle of G'. For a test j=(t,r,s), with t>=2 and r,s nonnegative finite integers, call a page x good for e if, in the link graph of x in G', the edge yz is contained in a K_{t,aleph1} after deletion of ANY at most r other link vertices and at most s other link edges. The blockers may not delete y,z or yz. In particular, the protected bipartite graph uses yz as an edge, not merely its endpoints. Goodness is monotone with enlargement of E'.

There is a largest edge subset C of any G satisfying the following condition simultaneously for all its edges and all tests j:

    Every e in C has infinitely many distinct good pages for j in (V,C).

The graph on C is countably triangle-free-coverable if and only if G is. More precisely, the graph on E(G) minus C is countably triangle-free-coverable. No bound on |V| is required. The family of tests may be replaced by any countable collection of the finite-blocker tests above, including finite K_{t,t} support tests.

## Construction and proof

Starting with E_0=E(G), delete at each successor every edge e having only finitely many good pages for at least one of the tests, using the current graph E_alpha. At limit ordinals intersect. By monotonicity any subset satisfying the condition is contained in every stage. If the process strictly decreased at each stage below |E(G)|^+, choosing a deleted edge from each successor difference would contradict cardinality. Thus the stationary set C is the largest such subset. For each deleted edge e choose one failing test j(e) and denote its removal stage by alpha(e), so e belongs to E_alpha(e) but not E_(alpha(e)+1). The set of its good pages for this chosen test at its removal stage is finite.

Fix a test j=(t,r,s), and let R_j be the edges removed and assigned j. Consider ONLY the triangles of the graph with edge set R_j. For each such triangle xyz choose its edge e=yz of minimum removal ordinal (break ties by any fixed well-order of edges), and call the remaining vertex x its centre. All three edges of the triangle are still present in E_alpha(e). Tag this face by e if x was good for e at that stage. Otherwise tag it by x, recording blockers Z_e,D_e at that stage which witness failure of goodness. These choices can depend on the face. For a fixed e the edge-tagged faces are at most its finitely many good pages.

For each x define B_x to be the graph of opposite edges of the x-tagged faces. We claim B_x excludes K_{N,aleph1}, where N=(2(r+s)+1)t. Suppose instead there is such a bipartite subgraph with left set L of size N and right set R of size aleph1. Every one of its edges ab corresponds to a unique face xab, tagged by x, whose chosen minimum-stage edge is ab. The recorded blockers exclude the endpoints a,b and the protected edge ab.

For each b in R form a directed conflict graph on L, putting a->a' for a' distinct from a if a' belongs to Z_ab or a'b belongs to D_ab. The outdegree is at most r+s. Its underlying graph is (2(r+s)+1)-colourable by the finite degeneracy argument; take an independent t-subset. On an uncountable subset R' of R the chosen t-set is a single L', since there are finitely many choices. On R' put b->b' for b' distinct from b if for some a in L', b' belongs to Z_ab or some edge a'b', a' in L', belongs to D_ab. The outdegree is at most t(r+s). Finite degeneracy and compactness give a (2t(r+s)+1)-colouring of its underlying graph. Some colour class R'' is uncountable. Thus the complete bipartite graph on L',R'' avoids, for every one of its edges ab, all of that edge's recorded blockers. The same-right blockers were removed by the first thinning and different-right blockers by the second; the protected endpoints and edge were never blocked.

Choose a selected edge e0 of minimum removal ordinal beta. At E_beta every selected opposite edge is present. Moreover, BOTH spokes of each selected face are present: the face's chosen opposite edge had minimum removal ordinal among its three edges. Thus the entire selected K_{t,aleph1} is in the link of x in E_beta, not merely in the union over stages. It avoids the blockers for e0 and contains e0, contradicting the recorded failure at E_beta. This proves the claim. For finite K_{t,t} tests the same argument starts with the rectangular bound K_{N,M} of RobustBipartiteLinkSupports.md, and chooses a t-element right subset in the last thinning. Consequently B_x also excludes K_{N,aleph1} in that case.

Apply the endpoint-conflict splitting lemma from Section 2 of RobustBipartiteLinkSupports.md to the triangles of R_j. For clarity: tag-by-centre conflicts between spokes form a graph on R_j whose fixed-label induced graphs exclude K_{m,aleph1} (take labels m=max(5,N,d(e)), where d(e) is the finite number of edge tags). Pairwise intersecting left spokes in a hypothetical K_{m,aleph1} share a unique endpoint, forcing the excluded pattern in B_x. They have countable vertex colourings by the closure argument there. Edge-tag conflicts have bounded outdegree within each label, hence finite colourings by compactness. Combining these countably many labels and finite/countable coordinates gives a countable colouring of R_j without a monochromatic triangle. This proves R_j coverable.

Finally take the union of the covers for all R_j. These are disjoint EDGE classes, so the countable union is valid; no countable product of face splitters is being assumed. If C is coverable, add its cover. Conversely restricting a cover of G gives a cover of C. This proves the theorem.

## Consequences and scope

In any countable edge colouring of a hypothetical Erdős 595 witness some colour class is not countably coverable. Applying the theorem within that graph gives a single noncoverable monochromatic subgraph C in which every edge has infinitely many robust centres for every finite test, all at once. The distinct good centres may depend on the test. We do not deduce a centre working for every test, uncountably many good centres per edge, or a K_{aleph0,aleph1} link support. Nor does finite-compactness imply the existence of a finite subgraph carrying an uncountable support. This is a necessary structural restriction in the original universe; it is not a construction of an uncovered K4-free graph.

The key difference from the earlier face erosion is the selection of a minimum-stage opposite edge, which guarantees the survival of its two spokes at the minimum rank of any selected support. This makes the countably many test choices compatible through an edge partition, without the countable-order palette product.

Status: written proof; independent review and formal verification outstanding. No claim of root solution, submission or site credit.
