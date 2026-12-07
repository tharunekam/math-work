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

## One three-coordinate template attains all three minima

There is a sharper version of the example in which the six triangles through 0 are *all* the compatible triangles. Use source K₅, designate 0 as the centre, and place the other four vertices around the square 1,2,3,4. On just three ordered coordinates a<b<c give every spoke the pair (a,c), the four square sides the pair (a,b), and the two square diagonals the pair (b,c). Every pair still carries the same word (0,1).

In an assignment, an active square side requires b=1; an active diagonal requires b=0. The graph induced on the leaves is thus a subgraph of either a four-cycle or a matching, both bipartite. No assignment supports a triangle wholly among the leaves, and adding the centre cannot create a K₄. Conversely the assignment (a,b,c)=(0,1,1) activates the four square sides together with all spokes; (0,0,1) activates both diagonals and all spokes. These two assignments already witness every possible triangle. Hence the full family of compatible unordered triangles is exactly the six through 0. It cannot be realized jointly by the four-spoke argument below.

No obstruction can use at most two ordered coordinates. Indeed, the ground assignment `p(i) = (i ≠ 0)` satisfies every possible edge: with at most two coordinates, the strictly increasing 0-role/1-role pair, if it exists, can only be (0,1). All edges are therefore active at the same point. If every pointwise graph is K₄-free, the entire possible graph is K₄-free and represents all its own triangles by their usual endpoint pairs. This covers the zero- and one-coordinate cases as well.

Thus one template attains all three lower bounds: **ten possible edges, six distinct compatible triangle constraints, and three coordinates**. These counts concern distinct unordered sides and triangles, irrespective of how many points realize them. The seven-coordinate construction above additionally shows that every triangle of K₅, not only the six spokes, can be individually compatible.

## Why even the six triangles through one vertex cannot be realized jointly

A realization labels each possible edge by an edge of a simple target graph. The images of the three edges in every prescribed triangle must be the three distinct sides of one target triangle. There is no global injectivity requirement.

Suppose the six triangles through vertex 0 all have such a realization. Denote the images of the four edges from 0 by S₁, S₂, S₃, S₄, regarded as two-element endpoint sets. Each pair of spokes belongs to a prescribed triangle. Their images are therefore distinct, and their entire endpoint union lies in a target triangle. The union U of all four sets is a clique: two different vertices of U either lie on the same spoke or come from two co-triangular spokes. Four different two-element subsets cannot fit on three vertices (only three such subsets exist), so U contains at least four vertices. The target contains K₄. Thus no K₄-free realization exists for these six constraints; the full ten cannot have one either.

## Sharpness in the number of possible-edge labels

The lower bound applies to prescribed triangle subfamilies on actual edges of a simple graph, including finite fragments of a larger graph. Suppose there are at most nine distinct edge labels. Keep just those edges and discard isolated vertices. This graph is four-vertex-colourable: otherwise take a vertex-minimal induced subgraph that is not four-colourable. Every vertex has degree at least four, since a four-colouring after deleting a vertex of degree at most three extends to it. Hence this subgraph has at least five vertices and at least 5·4/2 = 10 edges, a contradiction.

Encode its four vertex colours by the elements of the Klein group (ℤ/2)². Label each edge by the sum of the colours of its two endpoints, one of the three nonzero group elements. On a triangle these three labels are pairwise different: equality of two sums sharing a summand would identify the other endpoints' colours. Identifying the three nonzero elements with the three sides of K₃ gives a common realization for *all* triangles of the chosen edges, hence for any subfamily. This includes the empty or triangle-free fragment. The K₅ construction above has ten possible edges, so **ten is the smallest label count at which joint K₄-free realizability can fail** in this graph-derived setting. No assertion about arbitrary abstract ternary structures with fewer labels is required.

## Sharpness in the number of prescribed triangles

Six is also the fewest triangle constraints that can fail to have a common K₄-free realization. In fact, *every* family of at most five actual triangles in a simple graph folds to K₃. Components need not be connected, and the source graph itself need not be four-colourable.

Repeatedly remove a triangle with at least two **private** labels (labels occurring in that face only in the remaining family). Any rainbow three-colouring after its removal extends when the face is restored: at most one of its labels has already been coloured, so assign the unused colours to the other sides. Labels absent from all remaining faces place no further restriction. If nothing remains, restore the faces in reverse order. Otherwise write t for the number of remaining faces, m for the number of remaining labels, and u for those occurring just once. Each face contains at most one private label, so u ≤ t. Counting label–face incidences gives 3t ≥ u + 2(m−u), whence m ≤ 2t ≤ 10.

If m ≤ 9, the nine-edge four-colouring and Klein-group difference argument above applies to the source subgraph consisting of the remaining labels. If m = 10, then t = u = 5: each face has exactly one private label and each nonprivate label appears in exactly two faces. Make a simple graph on those nonprivate labels, joining the two lying in each face. Its maximum degree is at most two, because each label belongs to only two faces. It has a proper three-colouring: delete vertices inductively and, on restoration, avoid the at most two colours of already coloured neighbours. Each face now has two different colours on its nonprivate labels. Give its private label the third colour; these assignments are independent. Restoring all peeled faces gives the original fold.

The six faces through vertex 0 of the seven-coordinate example fail even K₄-free realizability. Thus **six prescribed triangles and ten edge labels are simultaneous sharp minima** for failure of common K₄-free realization in the graph-derived setting. This does not assert uniqueness of the extremal pattern.

A second proof is convenient for formalization. In the graph on labels that joins two appearing together in a prescribed face, a minimum non-three-colourable induced vertex set S would have minimum degree at least three. Call a face relevant if it has two or three labels in S. Write q and r for the respective counts. Every label of S must occur in at least two relevant faces, since one such face gives it at most two neighbours. Hence 2|S| ≤ 2q+3r. If r = 0, each face gives at most one neighbour, so 3|S| ≤ 2q ≤ 10 and |S| ≤ 3, impossible. If r ≥ 1, the union of all relevant faces contains at most |S|+q distinct labels: each two-label face contributes at most one label outside S. Since q+r ≤ 5, twice this bound is at most 4q+3r ≤ 19. At most nine underlying source edges therefore suffice, so their fold colours all relevant faces and in particular the entire shadow on S. This again contradicts the choice of S.

## Relation to the 29-edge nonfolding witness

The existing `NonfoldData.lean` / `NonfoldWitness.lean` at worker commit `87fefe3473e2a52f5368716b7822a5c7f067ad4c` give a different phenomenon. The file lists 22 prescribed triangles on 29 labels in a K₄-free host, and proves that they cannot all fold to K₃. The deletion-minimal 19-face subpattern is identified in `NineteenFaceWitness.lean` and `NineteenMinimal.lean`: its chosen full-table indices are 0 through 16, 18, and 20. The same mixed word (0,1), on ordered pairs of fresh coordinates disjoint from edge to edge, preserves all 22 simultaneously. Every resulting graph is a subgraph of that K₄-free host. Here the ten labels instead prevent realization in **any** K₄-free target. The example rules out the premise that every finite compatible-triangle fragment of a uniform mixed template has a K₄-free realization. It does not rule out this premise for a narrower, separately justified class of infinite Ramsey templates.
