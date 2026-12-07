# Exclusion of one degree-one, five degree-four and six degree-five rows

The histogram [0,1,0,0,5,6] cannot occur in an admissible twelve-point E127/H3 template with three disjoint holes.

C-reduction.md gives the complete reduction to normalized rows and was independently developed and checked before the final argument below. The pair and blank-four prerequisites are in W67 commit 4bec87ce19ad3ab9a4a188b0db378e68911c4e8b, packet tree 8716f58e42b84f5b24dbe5f7b17433af47b0425e.

## The normalized residual

Vertices 0 and 1 are supported degree-four vertices with no incoming arc from a degree-four vertex. Vertices 2 and 3 are isolated degree-four vertices. Vertex 4 is the supported degree-four vertex receiving from every other degree-four vertex. Vertex 5 has degree one. Vertices 6 through 11 have degree five, and vertex 8 is isolated. The other nine vertices belong to the three disjoint holes.

The degree-four rows are
- 0 to 2,3,4,6
- 1 to 2,3,4,7
- 2 to 4,6,7,8
- 3 to 4,5,6,7
- 4 to 5,6,7,8

No degree-five vertex points to 6 or 7. Vertices 0 and 1 each receive exactly four arcs from degree-five vertices.

## Two forced four-point sets

The pair 6,7 is blank. It belongs to exactly three forks, centred at 2,3,4. The degree-one row cannot be a common predecessor. If 6 and 7 belonged to different holes, their pair would require at least four forks, by the signed pair-codegree bound six. Hence they share a hole.

The four-set {0,1,6,7} contains no fork. Its only possible arcs are the directed cycle edges 0 to 6, 6 to 1, 1 to 7 and 7 to 0. Each vertex can therefore point to at most one other vertex in the set. To avoid an ordinary tetrahedron it must contain a hole. Every triple of this four-set meets the hole containing 6 and 7, so disjointness forces that hole to have third vertex 0 or 1.

Now 0 and 1 are in different holes. Their pair is blank and must have at least four common predecessors. None of the five degree-four rows points to either 0 or 1, and the degree-one row cannot point to both. Vertex 6 cannot point to 0 and vertex 7 cannot point to 1, because their reverse arcs are present. The only possible common predecessors are 8,9,10,11. All four must point to both 0 and 1.

This exhausts the required four incoming degree-five arcs at each of 0 and 1. Thus 6 does not point to 1 and 7 does not point to 0. The degree-five rows of 6 and 7 are now both forced to be {5,8,9,10,11}.

Let w be the vertex in {0,1} other than the third vertex of the hole containing 6 and 7. The four-set {w,5,6,7} contains no fork. The two degree-five vertices only point to 5 within this set, w points to exactly one of them, and vertex 5 has at most one outgoing arc. Every triple in this four-set meets the existing hole at 6 or 7, while none equals that hole. The disjointness condition therefore makes all four triples hole-free. They are all ordinary, contradicting tetrahedron-freeness.

## Arithmetic replay

verify.js reconstructs the weighted incoming-degree possibilities and the normalized low-row incidence sums. It checks all four choices for the optional arcs in the first four-set, all 4096 possible pairs of incoming masks in the saturation argument, and both choices of third hole vertex with every possible singleton destination of vertex 5 in the last four-set. The complete result is in receipt.json.

The argument and the underlying case reduction were independently reviewed. The finite arithmetic verifier completed in JavaScript V8. Lean formalization remains pending.
