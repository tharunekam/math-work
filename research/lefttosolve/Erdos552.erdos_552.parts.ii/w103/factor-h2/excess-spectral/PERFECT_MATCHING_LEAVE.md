# Regular graphs with a perfect matching as zero-codegree leave

**Theorem.** For every integer k≥2, a simple undirected k-regular graph on k(k−1)+2 vertices contains a four-cycle.

Let A denote the adjacency matrix of a putative counterexample. Two distinct vertices share at most one neighbor. From any vertex the k(k−1) nonreturning two-step walks therefore reach distinct vertices other than their origin. Exactly one other vertex shares no neighbor with it. This symmetric relation is a perfect matching with matrix P. Write n=k(k−1)+2 and m=n/2. The diagonal and off-diagonal entries give A²+P=(k−1)I+J. Regularity gives AJ=JA=kJ, hence AP=PA.

The neighbors of each vertex induce a graph of maximum degree one: a neighbor joined to two other neighbors would complete a four-cycle with the original vertex. Thus the incident edges belonging to triangles are paired. The number of incident edges lying in no triangle has the parity of k. All such edges at a vertex must go to its unique P-mate. Consequently no pair of mates is adjacent for even k, and every pair of mates is adjacent for odd k.

Choose an orientation of each pair and label its two vertices + and −. The commutation AP=PA means that between any two distinct pairs the adjacency block is invariant under simultaneously interchanging both signs. Each block is zero or a 2×2 permutation matrix: the remaining possibility, an all-ones block, contains a four-cycle. An off-diagonal nonzero block is thus a signed edge on the m pairs, positive for the identity permutation and negative for the transposition. The original adjacency action respects vectors constant on each pair and vectors with opposite values on each pair. On these subspaces write B and D, respectively, for the restrictions, in the standard pair-sum and pair-difference bases. Let l=0 for even k and l=1 for odd k. Matrix B has row sums k, entries 0 or 1 and diagonal l. Matrix D has the signed off-diagonal entries and diagonal −l. Restricting the Gram identity yields

    B² = (k−2)I+2J,     D² = kI,
    tr B = lm,           tr D = −lm.

For odd k>1 every mate pair is an edge. Commutation with P says that the mate map preserves adjacency. If x–y is an edge between two distinct pairs, then x,y,mate(y),mate(x) form a four-cycle. Thus every vertex could have only its mate as a neighbor, contradicting k>1. This argument is formalized in MatchingOdd.lean.

For an independent spectral check of the same case, the eigenvalues of the symmetric matrix D are ±√k. If their signed multiplicity difference is t, squaring its trace gives m²=k t². But m=k((k−1)/2)+1, so k divides both m² and m−1 and hence divides 1. This contradiction settles every odd k>1.

For even k≥4 matrix B is symmetric with zero diagonal. On the all-ones line it acts by k. On the perpendicular space its square is (k−2)I. Subtracting the principal eigenvalue from its zero trace and squaring gives k²=(k−2)t² with an integer signed multiplicity difference t. Thus k−2 divides k²=(k−2)(k+2)+4, so k−2 divides 4 and k≤6. All edges of the graph lie in exactly one triangle. For k=4 the graph would have 28 edges, contrary to divisibility by three. For k=2 it would have four edges, again contrary to divisibility by three. Only k=6 remains.

## Degree six

Here m=16 and B is a simple 6-regular graph in which every two distinct vertices have exactly two common neighbors. Every four-cycle of B has negative sign product: a positive four-cycle lifts to two four-cycles of the original graph. In particular B contains no K₄. The three Hamiltonian four-cycles of K₄ use every edge twice and would have combined sign product both −1 and +1.

The six neighbors of each vertex induce a triangle-free 2-regular graph. The degree-two statement counts common neighbors with the central vertex. A triangle would make a K₄ with that vertex. The induced graph is therefore a single six-cycle.

Fix a vertex O and label its six neighbors U₀,…,U₅ in cyclic order, with subscripts modulo six. Two consecutive neighbors Uᵢ,Uᵢ₊₁ have a unique second common neighbor Vᵢ other than O. Two opposite neighbors Uᵢ,Uᵢ₊₃ have a unique second common neighbor Wᵢ, with the W subscripts taken modulo three. These nine vertices lie outside the closed neighborhood of O: consecutive and opposite vertices in a six-cycle have no common neighbor on that cycle. Each such vertex has exactly two neighbors in N(O), since it shares exactly two neighbors with O. The nine labels are therefore distinct, and they exhaust the remaining vertices.

The six neighbors of Uᵢ are O,Uᵢ₋₁,Uᵢ₊₁,Vᵢ₋₁,Vᵢ,Wᵢ. Their induced six-cycle already contains the five-vertex path Vᵢ₋₁,Uᵢ₋₁,O,Uᵢ₊₁,Vᵢ. The remaining Wᵢ joins the two endpoints to close the cycle. It follows that Vᵢ meets Wᵢ and Wᵢ₊₁.

Number O as 0, Uᵢ as 1+i, Vᵢ as 7+i, and Wⱼ as 13+j. The preceding forced edges give these nine four-cycles:

    (0,1,7,2)     (0,1,13,4)     (0,2,14,5)
    (0,4,10,5)    (1,2,7,13)     (1,2,14,7)
    (4,5,10,13)   (4,5,14,10)    (7,13,10,14)

Each of the eighteen underlying edges occurs twice. Thus multiplication of the nine negative cycle signs gives +1, a contradiction. This completes the proof using only the finite symmetric-matrix spectral theorem and elementary graph arguments.

## Scope and prior results

The order k(k−1)+2 is strictly below k² for k>2. In particular these obstructions do not show that a degree is missing at any of the higher square bands required in the registered unbounded-deficit question. Parsons proved R(C₄,K_{1,q²+1})≤q²+q+2 for every integer q≥1 in 1975; here the subscript of the star denotes q²+1 leaves. With q=k−1 the order is q²+q+2, and the complement of a k-regular graph at that order has degree q², so the Ramsey upper bound already implies this entire graph theorem. The local-parity, signed-cover and nine-cycle arguments above give another proof.

The interval and parity restrictions are related to older nonexistence results for symmetric incidence configurations. Such configurations permit a binary square incidence matrix with no symmetry or diagonal restriction on the matrix. Gropp's deficiency-one determinant obstruction for them is reproved by Philbrook and Peet, who state the exact square-and-parity alternatives. Kaski and Östergård record the known nonexistence of the stronger 32₆ configuration and cite the original proofs. The nine-cycle argument above uses the graph's extra symmetry to treat the k=6 case directly. A public proof for odd k also appears in the companion for R(C₄,K₁,₃₉).

There is a separate short consequence of Füredi's equality characterization for all k≥15. Put q=k−1 and delete any vertex. The result has q²+q+1 vertices and exactly q(q+1)²/2 edges, the upper bound in Theorem 3.8 of the Füredi–Simonovits survey. Equality at q>13 gives a polarity graph of a projective plane. Its degree-q vertices are the absolute points and form an independent set: if two distinct absolute points were adjacent, the two corresponding distinct lines would contain both of them. The degree-q vertices here are precisely the former neighbors of the removed vertex. As the vertex was arbitrary, the original graph is triangle-free. The k neighbors and k(k−1) distinct second neighbors then require at least k²+1 vertices. This contradicts n=k²−k+2. The survey distinguishes the published numerical bound from the longer argument for the equality structure.

- [Parsons, Ramsey Graphs and Block Designs I (1975)](https://doi.org/10.1090/S0002-9947-1975-0396317-X)
- [Statement of Parsons's universal square-plus-one Ramsey bound, Theorem 3](https://www.intlpress.com/site/pub/files/_fulltext/journals/joc/2016/0007/0002/JOC-2016-0007-0002-a013.pdf)
- [Philbrook and Peet, 2024 preprint and 2026 journal reference](https://arxiv.org/abs/2404.17514)
- [Kaski and Östergård, Australasian Journal of Combinatorics 38, 2007, p. 274](https://ajc.maths.uq.edu.au/pdf/38/ajc_v38_p273.pdf)
- [Füredi and Simonovits, Theorem 3.8 and discussion](https://www.renyi.hu/~miki/FurediSimW.pdf)
- [Existing odd-degree argument in the R(C₄,K₁,₃₉) companion](https://github.com/zach7036/c4-star-ramsey/blob/main/R_C4_K1_39.md)

## Computational scope

Lean 4.33.1 verifies nonexistence from the original graph, its uniform degree, and its order in all cases where k≥2 and either six does not divide k or k=6. The declarations are `MatchingOdd.excluded_mod_six` and `MatchingSixGraph.excluded`.

`MatchingOrder` constructs the pairing from degree and order. `MatchingTriangles` and `MatchingOdd` prove the degree restrictions. For degree six, `MatchingPairs` constructs the actual quotient on representatives and proves its regularity and two-common-neighbor law. `MatchingSigns` proves the signed four-cycle condition and rules out eighteen edges on nine distinct representatives. `SixLinks`, `SixFrame`, and `SixLabels` identify the six-cycle neighborhood and sixteen distinct labeled vertices. `MatchingSixGraph` forces the final four edges. The proof uses finite decidable checks for the named fixed diagrams. The final axiom audit reports only Lean's standard axioms.

For all even degrees, `MatchingCubic` verifies symmetry, trace and the cubic identity for an integer matrix on the original vertex labels. The real spectral trace lemma and the resulting final exclusion for multiples of six greater than six are awaiting a pinned Mathlib run. The complete claim on paper follows independently from Parsons's 1975 theorem. The asymptotic missing-order statement in Erdős 552(ii) remains open.
