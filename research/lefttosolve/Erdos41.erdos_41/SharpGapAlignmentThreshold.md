# The sharp one-quarter threshold for recovering an alignment

Fix an ordinary n-site B₃ row F and any ordinary B₃ row B (finite or infinite). Form the preserved-distance graph on F, joining x and y when |x−y| is a positive old difference of B. Let P be its number of edges and e=binom(n,2)−P the number of internal distances missing from B. If
$$
 P>n^2/4+3n^{3/2},
$$
one translate or reflection of B contains more than n/2 sites of F. The leading 1/4 cannot be improved, even for growing prefixes of a single fixed pair of infinite rows. In fact every countable triangle-free graph is exactly the preserved-distance graph of two genuine integer B₃ rows when the graph has infinitely many edges.

For infinite one-sided rows enumerate A increasingly and let e_n count the missing distances of its first n sites. If limsup e_n/n²<1/4, one fixed translate C of B contains a strict majority with a uniform positive margin in every sufficiently long prefix. With k_n missing vertices,
$$
 k_n(n-k_n-2)\le e_n\le k_n n-\binom{k_n+1}{2}.
$$
In particular e_n=o(n²) is equivalent to vertex loss k_n=o(n) for a single translate. When k_n>0 and k_n=o(n), e_n/(k_n n)→1. Also, if liminf e_n/n<∞ then k_n is eventually a fixed integer k and e_n=kn+C₀ **exactly** from some rank onward. Otherwise e_n/n→∞.

## Graph estimate

A preserved edge p<q determines at most two alignments of B on this exact ordered pair of sites: use its unique representing pair in B and choose one of the two orientations. Every preserved triangle on this edge belongs to one of these alignments, by the two-anchor reflection identity in InfiniteGapReconstruction.md. A site outside an aligned copy has preserved distances to at most two vertices of the copy, by the three-anchor identity. Two different aligned sets intersect in at most two points: distinct translations of a Sidon set intersect in at most one, and opposite orientations at a common site give a representation of one fixed pair sum, with at most two choices for the vertex.

Put s=ceil(sqrt(n)). While a translate or reflection contains more than s vertices of the current graph, remove all vertices of that copy from the current graph as one clique. There are at most n/s removals, and at each removal at most 2n edges join the removed clique to remaining sites. If no alignment originally contained more than n/2 sites, each removed clique of size t contributes at most nt/4 internal edges.

Write m for the size of the final residual graph. Each preserved edge in it belongs to at most two possible aligned sets of size ≤s there, so has at most 2s common neighbors. For each edge xy, deg(x)+deg(y)≤m+2s. Summing gives Σ_x deg(x)²≤P_r(m+2s), where P_r is the residual edge count. Cauchy gives P_r≤m²/4+sm/2 (also valid for the empty graph). Therefore the total would be at most
$$
 n(n-m)/4+m^2/4+sm/2+2n^2/s\le n^2/4+3n^{3/2}.
$$
This proves the finite implication.

## Stability across successive prefixes

A missing-edge fraction below 1/4 by a fixed positive margin gives a preserving alignment in every sufficiently large prefix by the finite implication. For any alignment with n−k sites, at most 2k of the k(n−k) cross pairs are preserved; all internal pairs of the aligned sites are preserved. This gives the two displayed bounds. Since k<n/2 and e_n/n²≤1/4−ε eventually, (k/n)(1−k/n)≤1/4−ε+1/n. Hence k/n is below 1/2 by a uniform positive margin. The alignments for two successive prefixes meet on more than two common sites eventually, so they are identical. A reflection of a nonnegative row is bounded above after any fixed translation and cannot contain a strict majority of every growing prefix. The stabilized alignment is therefore a translation. The little-oh equivalence and the ratio when k_n=o(n) follow immediately.

For the finer claim at scale n use the degree selection argument of InfiniteGapReconstruction.md, replacing e(H) there by e_n: the sum of all counts of missing edges to a later prefix vertex equals e_n exactly. A subsequence with bounded e_n/n gives a translate containing all but finitely many sites, by the same two-anchor limit and the exclusion from three anchors. For each of the k excluded sites at most two edges to aligned sites can be preserved in all of A. After a finite rank every newly added site is aligned and has exactly k missing edges to earlier sites, proving the eventual affine formula.

## Exact triangle-free realization on integer rows

Given a simple graph G on countably many vertices indexed i≥1, set a_i=32^(2i). For every edge e={i,j}, i<j, choose a distinct odd exponent h_e greater than 2j and let b_e=32^(h_e). This choice is possible recursively for a countable list of edges. In B place the two vertices b_e and b_e+a_j−a_i. A is the positive integer row of all a_i.

All bounded-coefficient identities used here can be read digit by digit: in the difference of two triple sums of B the absolute value of every coefficient is ≤6. If the largest nonzero digit has exponent h, all lower contributions together have absolute value less than 6·32^h/31<32^h. The same argument proves A is B₃.

In a triple equality of B, the b_e digits therefore determine the same edge-index multiset on both sides. The remaining equality is a signed sum of at most three edge vectors a_j−a_i. Cancel equal terms with opposite signs. Balanced incidence at every a_i would leave a directed cycle decomposition of this simple underlying graph. A two-edge cycle would already have canceled, and a nonempty three-edge cycle requires a graph triangle. If G is triangle-free, no terms remain. Thus the original choices of upper endpoints were identical and B is B₃. A difference from two distinct edge blocks cannot equal an A-gap since two distinct b_e digits would remain; the gaps within the blocks are exactly the prescribed edges. Hence the preserved-distance graph is precisely G.

Choosing the complete bipartite graph on even- and odd-ranked vertices yields P_n=floor(n²/4) for every prefix and no three-point alignment at all, since an aligned triple would give a graph triangle. Both rows are fixed infinite ordinary B₃ sets. For finite n the same construction works, or the sum-free realization of the selected edge gaps can be used. The positive-gap triangle fact used throughout is also recorded in Girão et al., *Induced subgraphs of induced subgraphs of large chromatic number*, Claim 1.

The independent finite audit `node verify_preserved_gap_graphs.js` checks the complete bipartite examples through 72 actual B sites and 64,824 triple sums, a five-cycle, and a negative triangle control.
