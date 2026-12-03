# Nikoghosyan's longest-cycle bound

The exact child is `OMA.R_Arxiv_2606_03696_bondy_conjecture_R1_H1_R1.H1`. Write C for a longest cycle, H for the graph induced off its support, P for a longest simple path in H, p for its number of edges, m=p+1 for its number of vertices, and δ for the minimum degree of G. The registered statement supplies P, even when p=0. It asks for |C| ≥ (p+2)(δ−p), with subtraction in the reals. The case δ≤p follows from nonnegativity.

## The two graph assertions

Index the vertices of P in order v₀,…,vₚ. A family of legs consists of disjoint simple paths in H from vᵢ to tᵢ. Each intersects P in the singleton vᵢ. Allow legs of length zero.

1. There exists a family with ∑ᵢ deg_H(tᵢ) ≤ p(p+1).
2. For any such family, write Zᵢ = N_G(tᵢ)∩V(C). Then ∑ᵢ|Zᵢ| + |⋃ᵢZᵢ| ≤ |C|. In fact this uses only distinct terminals with, for i≠j, a simple path in H between tᵢ,tⱼ of length ≥ |i−j|. The reverse of leg i, the segment of P from i to j, and leg j concatenate to such a path. When i=j use the trivial path.

As deg_H(tᵢ)+|Zᵢ|=deg_G(tᵢ)≥δ, assertion 1 gives ∑ᵢ|Zᵢ| ≥ (p+1)(δ−p). Each Zᵢ lies in its union, whence (p+1)|⋃ᵢZᵢ| ≥ ∑ᵢ|Zᵢ|. Since p+1>0, the union has at least δ−p elements. Adding these two inequalities and applying assertion 2 finishes the proof.

## Proving assertion 1

Select a leg family with the maximum number of positive-length legs. Among these, maximize total covered vertices. The trivial family is admissible and both objectives are bounded by the finite order of H, so both maxima are attained. Every neighbor of a terminal belongs to some leg because an uncovered neighbor extends its leg, improving at least one objective.

Write sᵢ for the first vertex after vᵢ on a positive-length leg. A trivial root x cannot be adjacent to a vertex at depth ≥2 on another leg. Indeed, truncate all positive legs after their first edge, preserving their number. A neighbor at depth at least two is now uncovered, so appending the edge to the trivial leg strictly increases the number of positive legs. Thus every neighbor of a trivial terminal x is either another base vertex or the first vertex sᵢ of a positive leg. Let bᵢ be the number of trivial bases adjacent to sᵢ, and eₓ the number of first vertices adjacent to x. The degree of x is at most p+eₓ, since the base has p other vertices. Counting the same pairs twice gives ∑ₓ eₓ = ∑ᵢ bᵢ. It suffices to prove deg_H(tᵢ)+bᵢ ≤ p individually for every positive leg.

Fix such a leg with base u, first vertex s, terminal t, and edge length L≥1. The path P is longest, so its two path-end distances d₁,d₂ from u both dominate L. Indeed, append the leg backwards to the longer portion of P (or use each portion in turn). Therefore 2L≤p. The own leg contains at most L neighbors of t, since the leg has L+1 vertices including t, and loops are excluded.

The following gap rule will be used repeatedly. Suppose distinct contacts at indices a<b on P are joined by a simple detour D of positive length d, internally outside P. Replacing the a-to-b segment of P gives a simple path, hence b−a≥d. Removing b from the detour and following P from a to its final endpoint gives a simple path of length (d−1)+(p−a), so a≥d−1. Similarly p−b≥d−1 by deleting a from D. The wrap gap p−b+a+1 is consequently at least 2d−1≥d. For at least two ordered contacts the ordinary gaps plus this wrap gap sum to p+1.

Suppose first L≥2. For every foreign leg containing neighbors of t, mark its base A, with positive weight equal to their number. Along that leg the last such neighbor has depth at least weight−1. The route from the base to that neighbor and then to t consequently has length at least weight. Mark u and all bᵢ trivial bases adjacent to s as B with weight 1. Each of them has a one-edge route to s. The two classes are disjoint. Indeed a trivial base cannot be adjacent to t, which is at depth ≥2 on the chosen leg.

For two distinct A contacts their routes to t combine to form a detour of length at least the sum of their weights. Their legs are disjoint and avoid the fixed leg; their routes intersect only at t. Two B contacts join by a two-edge detour through s. For one A and one B, join the routes by the fixed leg segment t-to-s of length L−1. Its vertices avoid both contact legs except the stipulated endpoints. This is still true if the B contact is u, since s-to-t omits u. Thus every ordinary or wrap gap between consecutive contacts is at least the sum of the adjacent weights, plus L−1 whenever their types differ.

If at least one A exists, the circular sequence of contacts contains both types. It changes type at least twice, counting the last→first transition. Writing A_total for the sum of the foreign A weights, the sum of all gap lower bounds proves
    p+1 ≥ 2(A_total + bᵢ + 1) + 2(L−1) = 2(A_total + bᵢ + L).
The type changes can occur around only two contacts, when both directed gaps are still separately bounded. Since deg_H(t)≤A_total+L and this latter quantity is positive, the desired deg_H(t)+bᵢ≤p follows. If there are no A contacts, deg_H(t)≤L. The bᵢ+1 B contacts give bᵢ ordinary gaps of size ≥2, hence 2bᵢ≤p, including bᵢ=0. Together with 2L≤p this yields L+bᵢ≤p.

Finally let L=1, so s=t. Mark every base whose leg contains a neighbor of t. Its weight is that neighbor count. The base u is marked with weight 1. For any other marked base the last neighbor on its leg again yields a route of length at least its weight to t. The route from u to t is the one edge. Each pair of distinct marked bases thus has a simple detour via t of length at least the sum of their weights. If there are at least two contacts, adding the gap inequalities gives p+1≥2deg_H(t), as the weights count all neighbors exactly once. The bᵢ trivial neighbors of t exclude its own base u, so bᵢ+1≤deg_H(t), proving deg_H(t)+bᵢ≤p. If u is the only contact, deg_H(t)=1, bᵢ=0 and 2L≤p applies. This completes assertion 1, without a DFS tree or any unproved graph input.

## Proving assertion 2

Mark on C the vertices in ⋃ᵢ Zᵢ. For each marked x let Fₓ={i : x∈Zᵢ}, nonempty. The sum of their sizes is the number of incidences ∑ᵢ |Zᵢ|. If no vertices are marked the result is immediate. Suppose exactly one x is marked. For |Fₓ|=1 the result follows from |C|≥3. Otherwise let i=min Fₓ, j=max Fₓ. The simple outside path between their distinct terminals has length ≥j−i≥|Fₓ|−1. Adding its two edges to x makes a genuine simple cycle in G, hence |C|≥|Fₓ|+1.

Now take distinct successive marked cycle vertices x,y in cyclic order. For nonempty finite sets A=Fₓ and B=Fᵧ, there exist i∈A and j∈B with 2|i−j| ≥ |A|+|B|−2. Indeed, take the better of the two pairs (max A,min B) and (min A,max B). The sum of the two signed cross-spans (max A−min B)+(max B−min A) equals the sum of the spans within A and B, each of which is at least its cardinality minus one. The signed differences here are integers. Add the edges from x to tᵢ and tⱼ to y to the connecting outside path. When i=j use x,tᵢ,y. The resulting simple x-to-y detour is disjoint from C internally. Replacing the marked arc by the detour produces a genuine simple cycle (the retained complement has ≥1 edge, the detour ≥2; their interiors are disjoint). Longestness implies that this directed arc has length at least |i−j|+2. Thus twice its length is ≥ |Fₓ|+|Fᵧ|+2. Summing over the cyclic order counts each |Fₓ| twice and each marked vertex twice in the constant term. This gives the desired incidence bound, including the case of just two marked vertices.

## Source and relation to the original argument

Zh. G. Nikoghosyan, *On Longest Cycle C of a Graph G via Structures of G−C*, Theorem 1, arXiv:0905.1394v1 (2009), <https://arxiv.org/abs/0905.1394>. Definitions 1–5 introduce the disjoint rooted paths. Lemma 1 is the cycle–incidence bound. Lemma 3 and the proof of Theorem 1 give the terminal-degree argument. The two-type detour calculation above is a direct proof of the needed path version, resolving the case distinctions without invoking the paper's longest-cycle Lemma 2. The paper's second theorem is independent of the requested conclusion. The Lean formulation always provides a path in the complement, so the paper's artificial empty-path length −1 and degenerate cycles are unnecessary.
