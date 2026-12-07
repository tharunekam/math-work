# A sharp finite majority threshold for reconstruction from integer gaps

Let B be any ordinary B₃ subset of the integers, including finite sets. On an n-point set X join two different sites when their difference belongs to B−B. Call a translate of B or −B a template. For n≥20, minimum degree δ>n/2+1 forces X into one template. If n is even and δ=n/2+1, the only other case has two disjoint cliques of size n/2. If the two templates have the same sign the edges between the cliques form disjoint four-cycles. If they have opposite signs they form disjoint six-cycles. Both possibilities occur at arbitrarily large n. In the same-sign case X itself can be B₃.

## Triangles, intersections, and degrees

Any directed nonzero old gap determines its ordered pair of endpoints by B₂. Any triangle is in a template. Indeed, express the three directed gaps around its cycle as three directed B-edges. Their sum is zero, so the multisets of the three heads and three tails agree by B₃. The resulting balanced three-edge multigraph with no loops consists of a directed triangle. Reading the three gaps in their actual order yields either a translation or a reflection of this old triangle. This is the Triangle Fact of Girão, Illingworth, Powierski, Savery, Scott, Tamitegama and Tan, §3.1, arXiv:2203.03612 (in that paper the fact is used in the additive construction). The following argument uses only the preceding elementary proof. 

Every edge is contained in exactly one template for each sign by directed-gap uniqueness. The two templates intersect only in its endpoints by uniqueness of the underlying unordered B-pair having the given sum. Every point outside a fixed template has at most two neighbours in it. For a translate B+t an aligned neighbour w+t gives x−t=w+p−q with w,p,q in B. Cancellation would put x−t in B. A primitive signed label w+p−q fixes q and the multiset {w,p}: cross-add another representation and apply B₃, using that the negative entry cannot equal its two positive entries. There are at most two choices for w. Reflecting proves the claim for a negative template. In particular a clique on three or more points is contained in one template.

Write K for the largest template intersection with X. On an edge every common neighbour is in one of its two templates, so there are at most 2(K−2). At δ≥n/2+1 a triangle exists, since adjacent points have at least 2δ−n common neighbours. Summing the degrees of a triangle gives

    3δ ≤ n+6(K−2).

Indeed j≤1+binom(j,2) for j=0,1,2,3 and the three pair codegrees each contribute at most 2(K−2). For n≥20 this forces K≥5. From the outsiders' two-neighbour bound at a largest template,

    Kδ ≤ K(K−1)+2(n−K),       K(δ+3−K) ≤ 2n.

If 5≤K≤δ−2 the left side is at least 5(δ−2) by concavity, which exceeds 2n for n≥20 and δ≥n/2+1. Thus K≥δ−1. If there is an outsider, its degree is at most n−K+1, giving 2δ≤n+2. This proves the strict threshold. At equality K=n/2 and outsiders must see every other outsider and exactly two inside points. The edge count across the partition forces exactly two outside neighbours per inside point as well. The complementary clique lies in a second template. No site of either clique can belong to the other's template, since its cross degree is exactly two and each clique has more than two points.

## Determining the cross edges

For equal signs write the two cliques as U and t+V with U,V⊆B, after translating and reflecting the entire configuration. Here t≠0, U is disjoint from t+B, and (t+V)∩B is empty. An edge x to t+v gives

    x+q−v−p=t,       p,q∈B, p≠q.

The cancellations x=p and q=v contradict the disjointness just noted. Cancellation x=v produces a vertical edge and forces t to be an old directed gap. If t is an old directed gap then a primitive pair-comparison for t is impossible by adding its sites to the two pairs and using B₃. Thus in that case every edge would be vertical, incompatible with degree two. We may therefore assume every cross comparison is primitive. For fixed x, the signed label t−x=q−v−p fixes q and the multiset {v,p}. Its two neighbours must be the distinct points v,p of V. At fixed v, t+v=x+q−p likewise fixes p and {x,q}, with x,q distinct and both in U. The same equation then contains all four edges on these two pairs of endpoints, filling all four degrees. The components are copies of K₂,₂, so 4 divides n.

For opposite signs write the cliques as U and t−V with U,V⊆B. A cross edge has

    x+v+q−p=t,       p,q∈B, p≠q.

At fixed x the label t−x is outside B, so it fixes p and {v,q}. Its two neighbours are distinct v,q∈V. At fixed v the same proof gives distinct x,q∈U. Following either new edge gives x∈V and v∈U, and all three sites x,v,q are distinct. For example x=v would make the only possible neighbour of q on the opposite side the doubled point x, contradicting degree two there. The three sites occur on each side, and each connects to exactly the two other sites across. Thus the components are six-cycles and 6 divides n. This alternative forces X to fail B₂, since every pair of paired positions z and t−z has sum t.

## Sharp examples

For equal signs plant k disjoint packages of four old sites P₁,P₂,N₁,N₂ with P₁+P₂−N₁−N₂=1. Use the explicit coarse gadget in *SaturatedPrimitiveGapPartition.md*, always taking a fresh scale so every ordinary gap stays above 1. Let X contain the P sites and the N sites shifted by +1. The same coarse construction verifies B₃ for X: its offset relation has opposite discrepancy −1 and no old gap 1 can compensate it. Each clique has 2k sites and each package gives the four cross edges by the displayed identity. Since no shifted N belongs to B and no P belongs to B+1, no further edges are possible. For k≥2 neither clique can share a template with the other: such a template would make the graph complete. This gives n=4k and δ=n/2+1.

For opposite signs set t=−1. In each of k packages choose three fresh widely spaced positive coarse places x,v,q and adjoin p=x+v+q+1. For a fully explicit induction use x=T, v=20T, q=400T and take T>20(1+max old B). In an equal triple sum, large-radix comparison forces every unmatched coarse relation to be a multiple of x+v+q versus the coarse part of p. Only multiplicities ±1 can fit three slots. The side with three lows fills all slots, and the opposite side must have the single high and two old entries. Their positive sum cannot be −1. A common new entry is incompatible with the three-low side here, and when all new entries cancel one recovers old B₃. Thus the union is B₃. Take U=V to be all 3k low sites, use X=U∪(−1−U), and translate X afterwards if positive sites are desired. The two cliques lie on opposite sides of zero; the planted equation gives all six edges of one six-cycle per package. The outsider bound precludes more. This gives n=6k and δ=n/2+1.

This is a finite reconstruction statement. It supplies no unconditional conclusion about the cubic counting liminf of an infinite B₃ sequence.
