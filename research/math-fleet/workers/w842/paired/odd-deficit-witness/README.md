# An odd induced color deficit has a witness of at most six vertices

In an edge-colored complete graph, take a finite vertex set S and let its deficit be the number of its edges minus the number of distinct edge colors on S. If some finite S has odd deficit, there is a 3-, 4-, or 6-vertex subset of S whose deficit is odd and at most 11. The constant 11 is sharp. The proof uses the finite eight-vertex enumeration in `verify-eight.mjs`. This is a computational combinatorial result. A Lean formalization and a literature assessment are pending.

## The eight-vertex calculation

Partition eight labeled vertices into the four pairs 01, 23, 45, 67. Suppose that precisely these four edges have a specified color. Suppose also that every other color class consists of vertex-disjoint cliques of orders two and three, together with unused vertices. Then some 4-set or 6-set has odd deficit.

The program enumerates every possible additional color class by choosing disjoint clique vertex sets in increasing numerical order. The class's edges must be disjoint from those of the specified color. On a test set on which the class contributes r edges, its deficit contribution is zero when r is zero, and r−1 otherwise. Thus each class gives a binary signature on all 70 four-sets and 28 six-sets. Classes of zero signature may be omitted. Any uncovered edge could be assigned its own color without changing a signature.

In the recursion, keep the edges already assigned and the current parity signature. To cancel a nonzero entry, any successful completion must contain a further edge-disjoint class whose signature has a one there. Branch over all such classes, choosing the entry with the fewest available choices. Every branch uses more edges, and choices of zero signature cannot improve feasibility. There are 1,368 distinct admissible nonzero classes. Exhausting 51,039 recursive nodes gives no completion. The calculation does not constrain the parity on the full eight-set.

## From eight vertices to any finite vertex set

Restrict attention to a finite S having odd deficit. A triangle with exactly two colors has deficit one. Otherwise, each monochromatic two-edge path closes to a triangle in the same color. Thus each nontrivial component of each color class is a clique. A monochromatic four-set has deficit five. We may now assume all monochromatic clique components have orders two or three.

On six vertices there are at least four colors. If there is a monochromatic triangle, any fourth vertex uses three new distinct colors on its three edges to that triangle. A repeated color on those edges would create a two-color triangle, and an edge in the triangle's own color would extend its clique. If there is no monochromatic triangle, colors on edges at each vertex are distinct, so there are at least five colors. Hence the largest possible six-vertex deficit at this stage is 11.

Assume no 4-set or 6-set has odd deficit. If a color has at least four nontrivial clique components, choose two vertices from each of four components. On these eight vertices the color class is a perfect matching. Relabel it as 01, 23, 45, 67. Other classes restrict to disjoint two- or three-cliques. The finite calculation contradicts the assumption. It follows that every color has at most three nontrivial components.

Use binary indicator variables x_i for vertex membership and multilinear polynomials over the field with two elements. For a clique component B of order two or three, the indicator of selecting at least one edge equals p_B = Σ x_i x_j over pairs in B. This follows by inspecting the four possible selected vertex counts. The parity of the selected edge count from this component has the same expression. If one color has components B, its presence indicator is 1 + ∏ (1+p_B). Adding the parity of its edge count, Σ p_B, cancels all singleton terms of this product. Its deficit parity polynomial consists only of products of two or three of the p_B. The components have disjoint vertices, so these are multilinear terms of degrees four and six.

Summing across colors preserves those degrees. Vanishing on every 4-set forces every degree-four coefficient to be zero, by evaluating at that set. Afterward, vanishing on every 6-set forces each degree-six coefficient to be zero as well. This contradicts the odd deficit of S.

## Sharpness

Take any six distinct points in the affine plane over the three-element field and color pairs by their direction. Every set of four or more points determines each of the four directions, since a direction has just three parallel lines. A triple has one or three colors. The six-point deficit is 15−4=11, and every proper subset has even deficit.

Taking seven such points adds the full deficit 17. Adding an eighth vertex and giving each of its incident edges a separate fresh color preserves all deficits of the selected old vertices. The code checks all 256 induced subsets of this example. Its odd deficits are 11 and 17.

Run `node verify-eight.mjs` and compare the emitted JSON with `result.json`. The saved result was obtained by executing those exact JavaScript source bytes in V8; a second implementation based on coefficients of the multilinear parity polynomial also excluded all completions. This bound applies to induced color deficits in this gadget model. It gives no upper bound on the color parameters in Erickson's problem.
