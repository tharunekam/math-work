# A codegree fifth moment in the released tetrahedron certificate

Let U = 179920412317534044, D = 322560000000000000, and let p be the tetrahedron Turán density. Write c(H) for the seven-vertex column numerator, e(H) for the number of edges, and s(H) for the number of unordered pairs incident with all five possible triples. For the stationary extremal distribution the published certificate gives Dp ≤ E[c(H)]. The expected edge count is 35p.

Choose a uniformly random ordered pair in a finite hypergraph and let q be its normalized codegree. Sampling five more vertices independently makes the probability of the five prescribed triples E[q^5] ≥ E[q]^5. Along any convergent sequence the chance of a collision goes to zero and E[q] converges to p. Consequently E[s(H)] ≥ 21p^5 in the same extremal distribution.

The exact column calculation proves the pointwise inequality

    3 c(H) + 8400405404 s(H) + 11239539306 (e(H) − 17) ≤ 3 U.

For graphs with s(H)=0 and e(H)≤17 this follows immediately from the released upper bound on c(H). All classes with s(H)>0 were enumerated by fixing a marked central pair, independently colouring the ten remaining pairs by their two possible neighbours or neither, and quotienting by the automorphisms of the induced graph on the other five vertices. This gives 143,988 marked representatives and 32,838,758 completions of a fixed marked pair. All classes with e(H)≥18 were independently obtained by deleting a vertex leaving the largest six-vertex edge count. Of 964 possible six-vertex parents, 124 can contribute. The six edge strata have respectively 118255, 43227, 12766, 1906, 233 and 4 marked representatives. Their labelled counts are 321990095, 119222810, 29751225, 4380425, 285600 and 3570. Every overlapping coordinate profile agrees in both maximum column and labelled count.

Taking expectations and dividing by three yields

    322560131127958570 p + 58802837828 p^5 ≤ 179920476008256778.

The left side is strictly increasing for p≥0. The neighboring rational numerators 55778893753566019076777666934097 and 55778893753566019076777666934098 at denominator 10^32 give opposite signs. Thus p < 0.55778893753566019076777666934098, approximately 3.9143 × 10^−8 below the released rational. The general Erdős problem and the conjectured tetrahedron value 5/9 remain open.

Use score-multipartite.cjs for the four symmetry-reduced scans, score-dense.cjs for each edge stratum, then edge-box-margin.cjs 17. Every individual scorer takes the pinned release JSON as its first argument and the box index or edge count as its second. All coefficient arithmetic uses integers. The rational linear program uses a floating search only to select a basis, then checks primal feasibility, dual optimality at the indicated rational objective and the final two root inequalities with integers. The independent implementation in price.cjs checks sampled masks against all ordered root assignments. The five-star and edge variables are the only positive multipliers in the optimal reported basis.

The external ingredients are Proposition 2.6, the proof of Proposition 3.1, and the exhaustive integer coefficient bound of Jeong, Park, Im, Lee and Yang (arXiv:2609.27495v2). Their release is pinned at 28b83b6f215cb886d2abdc89b33fdae3f17a7e3f. The new physical forcing and numerical specialization have Lean source on this worker. The released majorant and its coefficient bounds still require a kernel-only bridge for upstream use.
