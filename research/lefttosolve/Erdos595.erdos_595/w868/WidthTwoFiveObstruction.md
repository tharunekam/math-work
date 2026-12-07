# A sharp ten-edge obstruction to joint K₄-free realization of mixed width-two triangle constraints

**Scope.** This is a finite counterexample to an intermediate compactness strategy for Erdős 595. It does not decide the infinite problem. It separates two properties of a prescription system: every Boolean assignment gives a K₄-free graph, yet the triangles that are compatible under *some* assignment have no single K₄-free realization, even allowing different labels to have the same image.

## The seven coordinates

Use the possible-edge graph K₅ on ℤ/5 and ordered coordinates L < c₀ < c₁ < c₂ < c₃ < c₄ < R. For each r, the two edges
`aᵣ = {r−1,r+1}` and `bᵣ = {r−2,r+2}` are disjoint. They exhaust the four vertices other than r. Every unordered edge occurs exactly once in these five pairs, since its midpoint is unique in ℤ/5.

Assign every edge exactly two coordinates in increasing order, with the same required bit word (0,1):

| Edge | First coordinate (requires 0) | Second coordinate (requires 1) |
| --- | --- | --- |
| aᵣ | cᵣ | R |
| bᵣ | L | cᵣ |

Two prescriptions conflict exactly when they are aᵣ and bᵣ for the same r. In a triangle, any two sides meet, so no conflicting pair occurs. All three can therefore be realized simultaneously, for example by setting their three 1-coordinates to 1 and all other coordinates to 0. In a quartet of vertices, the pair indexed by the unique missing vertex consists of two opposite sides; these two prescriptions disagree at cᵣ. Consequently **each of the ten triangles occurs for some assignment, but no assignment produces a K₄**. The accompanying Lean file checks the actual three-edge witnesses and the opposite-edge obstruction for arbitrary vertex order; it deduces the uniform four-vertex conclusion for an arbitrary Boolean assignment.

## Why even the six triangles through one vertex cannot be realized jointly

A realization labels each possible edge by an edge of a simple target graph. The images of the three edges in every prescribed triangle must be the three distinct sides of one target triangle. There is no global injectivity requirement.

Suppose the six triangles through vertex 0 all have such a realization. Denote the images of the four edges from 0 by S₁, S₂, S₃, S₄, regarded as two-element endpoint sets. Each pair of spokes belongs to a prescribed triangle. Their images are therefore distinct, and their entire endpoint union lies in a target triangle. The union U of all four sets is a clique: two different vertices of U either lie on the same spoke or come from two co-triangular spokes. Four different two-element subsets cannot fit on three vertices (only three such subsets exist), so U contains at least four vertices. The target contains K₄. Thus no K₄-free realization exists for these six constraints; the full ten cannot have one either.

## Sharpness in the number of possible-edge labels

The lower bound applies to prescribed triangle subfamilies on actual edges of a simple graph, including finite fragments of a larger graph. Suppose there are at most nine distinct edge labels. Keep just those edges and discard isolated vertices. This graph is four-vertex-colourable: otherwise take a vertex-minimal induced subgraph that is not four-colourable. Every vertex has degree at least four, since a four-colouring after deleting a vertex of degree at most three extends to it. Hence this subgraph has at least five vertices and at least 5·4/2 = 10 edges, a contradiction.

Encode its four vertex colours by the elements of the Klein group (ℤ/2)². Label each edge by the sum of the colours of its two endpoints, one of the three nonzero group elements. On a triangle these three labels are pairwise different: equality of two sums sharing a summand would identify the other endpoints' colours. Identifying the three nonzero elements with the three sides of K₃ gives a common realization for *all* triangles of the chosen edges, hence for any subfamily. This includes the empty or triangle-free fragment. The K₅ construction above has ten possible edges, so **ten is the smallest label count at which joint K₄-free realizability can fail** in this graph-derived setting. No assertion about arbitrary abstract ternary structures with fewer labels is required.

## Relation to the 29-edge nonfolding witness

The existing `NonfoldData.lean` / `NonfoldWitness.lean` at worker commit `87fefe3473e2a52f5368716b7822a5c7f067ad4c` give a different phenomenon. The file lists 22 prescribed triangles on 29 labels in a K₄-free host, and proves that they cannot all fold to K₃. The deletion-minimal 19-face subpattern is identified in `NineteenFaceWitness.lean` and `NineteenMinimal.lean`: its chosen full-table indices are 0 through 16, 18, and 20. The same mixed word (0,1), on ordered pairs of fresh coordinates disjoint from edge to edge, preserves all 22 simultaneously. Every resulting graph is a subgraph of that K₄-free host. Here the ten labels instead prevent realization in **any** K₄-free target. The example rules out the premise that every finite compatible-triangle fragment of a uniform mixed template has a K₄-free realization. It does not rule out this premise for a narrower, separately justified class of infinite Ramsey templates.
