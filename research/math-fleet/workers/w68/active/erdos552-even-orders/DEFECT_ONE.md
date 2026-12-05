# The first two orders above the two-step count

Let G be a nonempty simple k-regular graph, k≥3, with no (possibly non-induced) quadrilateral. Then

    |V(G)| ≥ k(k−1)+3.

The bound is attained at degree four by the archived graph on 15 vertices. This finite-defect statement supplies a lower bound on the order; the registered intervals in H2 begin much later.

W103's [nontriangular-edge analysis](https://github.com/tharunekam/math-work/blob/0b7325110d0397fbc9fbd993280497b7078e04fd/research/lefttosolve/Erdos552.erdos_552.parts.ii/w103/factor-h2/NONTRIANGULAR_EDGES.md) already proves the even-degree exclusion and verifies the signs on the two classified quotients at k=6. Kaski and Östergård record the nonexistence of the size-six configuration on 32 points in [their paper](https://ajc.maths.uq.edu.au/pdf/38/ajc_v38_p273.pdf). The local hexagon argument here avoids the external graph classification. The odd-degree exclusion likewise has a [published online proof](https://github.com/zach7036/c4-star-ramsey/blob/86a1c5055eea5e3891b2eeaea6c7ee1b3977bd33/R_C4_K1_39.md#5-lemma-3--the-key-exclusion); below is the signed-matrix derivation. The new work concerns the direct local argument and Lean formalizations of these known obstructions.

The classical two-step count gives n≥k(k−1)+1. At equality every two distinct vertices have exactly one common neighbor. The friendship theorem excludes regularity of degree ≥3 (Mathlib, Archive.Wiedijk100Theorems.FriendshipGraphs). MooreOrder.lean connects the exact graph predicate to this theorem via W18's codegree identity.

## One missing two-step endpoint

First suppose k is even and n=k(k−1)+2. Join distinct vertices with no common G-neighbor in the leave D. Every vertex has exactly one D-neighbor. Denote its partner by T(u), write P for the matching permutation matrix, A for the adjacency matrix, and J for the all-ones matrix. W18's identity gives A²=(k−1)I+J−P. Regularity makes A commute with J and hence with P. Thus T is an involutory automorphism of G. The neighbors of a vertex induce a matching, since any path of length two among them gives a quadrilateral with that vertex. Of its k incident edges, at most one lacks a triangle, as only its partner has zero codegree with it. The uncovered count is even, so every edge is in exactly one triangle. In particular no pair u,T(u) is adjacent.

Quotient G by the partner pairs to obtain a simple graph Q. Between two pairs there are either no edges or a two-edge perfect matching. This uses T-invariance and the fact that the partners have no common neighbor. In particular Q is k-regular. For two different quotient vertices X,Y, hold fixed u∈X and count the two-step paths to the two elements of Y. Each has a unique intermediary. They project to distinct intermediate pairs, since u meets each pair in at most one neighbor. Conversely every common neighbor of X and Y in Q lifts to one of those two paths. Thus each pair of distinct quotient vertices has exactly two common neighbors in Q.

Let B be the symmetric adjacency matrix of Q. Then B²=(k−2)I+2J. On the all-ones vector it has eigenvalue k; on its orthogonal complement its eigenvalues are ±√(k−2). Since tr B=0, k=h√(k−2) for a positive integer h. Consequently k−2 divides k² and hence divides 4. With k even and ≥4 this leaves k=4 or k=6; k=4 would give h²=8.

## The last case needs no classification of strongly regular graphs

At k=6 the quotient has 16 vertices. Label the two points in each pair arbitrarily, and let the bit on a quotient edge indicate the crossing matching. Around every simple quotient square the sum of the four bits is 1 modulo 2: an even sum would lift to a quadrilateral of G. In a K₄ the three squares use every edge twice, so Q has no K₄.

Fix v in Q. Every neighbor has exactly two neighbors inside N(v), since v and that neighbor have two common neighbors. The induced graph on the six neighbors is a hexagon: it is 2-regular and a triangle would complete a K₄. Write its vertices in cyclic order a,b,c,d,e,f. Vertices outside this hexagon and v have exactly two neighbors in the hexagon, because they and v have two common neighbors. A pair of hexagon vertices at cyclic distance one or three has v and exactly one outside common neighbor. At distance two its other common neighbor is already in the hexagon.

Write x,y,z,w for the outside common neighbors of (a,b),(a,d),(b,e),(d,e), respectively. They are distinct since each sees exactly two hexagon vertices. The three outside neighbors of a correspond to the pairs (a,b),(a,f),(a,d). The adjacent vertices a,y share two neighbors, and none belongs to the closed neighborhood of v: y sees only a,d there, and a is not adjacent to d. Both outside neighbors of a other than y are therefore adjacent to y. In particular x∼y. The same argument at d with y, and at b,e with z, gives w∼y, x∼z and w∼z.

The following nine simple squares are now forced. Strings give their four vertices in order.

    vaxb   vayd   vbze   vdwe
    abxy   abzx   dezw   dewy   xywz

Their 36 edge occurrences use exactly 18 distinct undirected edges, each twice. Adding the nine required odd sums in the field of two elements gives 0=1. This excludes the last quotient. The local proof does not need the classification of the two graphs with parameters (16,6,2,2).

## Odd degree

With k odd each vertex has exactly one incident edge outside the triangles. The matching partner must be its other endpoint. Write n=2m and label each partner pair arbitrarily. Restrict A to the m-dimensional space of real functions that change sign under T, identifying a function with its first value in each pair. Its matrix S has diagonal −1 since partner edges are present and G has no loops. In this space J=0 and P=−I, so S²=kI. The trace is −m and the eigenvalues of S are ±√k. It follows that m²=k t² for an integer t. But m=k((k−1)/2)+1 is coprime to k. This contradicts k≥3.

The proof of the partner involution and the neighborhood matching count is identical in both parities. For the minimum-degree variant at n=k(k−1)+2, every degree is at most k because the nonreturning two-step endpoints from a vertex of degree d number at least d(k−1), which cannot exceed n−1. Thus a putative minimum-degree-k counterexample would already be regular.

The source [DefectOneParity.lean](spectral/DefectOneParity.lean) states the two finite parity impossibilities independently of the labeling argument. The graph and quotient arguments above are paper proofs except where a separate kernel receipt is supplied.
