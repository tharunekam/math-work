# A parity obstruction eliminates the connected Petersen lifts

Session: sess-20261210-0059-a615. Conditional on the five-center
reduction; this is a mathematical argument, not a kernel receipt.
It requires only the local double-cover rule, the same-color mate
matching, and the absence of quadrangles in the collinearity graph.

## Coordinates

Choose any pentagon of the base Petersen graph as the outer cycle.
Write its vertices as p₀ through p₄ in order, and write qᵢ for the
remaining neighbor of pᵢ. The five qᵢ are distinct by girth; qᵢ cannot
meet qᵢ₊₁, so its two remaining neighbors are qᵢ₊₂ and qᵢ₋₂.
Write Aᵢ = pᵢpᵢ₊₁, Bᵢ = pᵢqᵢ, Cᵢ = qᵢqᵢ₊₂, with indices modulo five.

Label an edge of the Petersen graph by the unique center not in
either of its endpoint labels. The three edges of that color form
an induced matching: their endpoints are the six two-subsets of
the other four elements, paired by complementation. For Bᵢ the
other two edges of its color must therefore be Aᵢ₊₂ and Cᵢ₋₁.
Indeed, the off-limits endpoints are pᵢ, qᵢ and all their neighbors,
leaving just pᵢ₊₂, pᵢ₋₂, qᵢ₊₁ and qᵢ₋₁. This also proves the color
rule for any relabeling that makes another pentagon the outer one.

Choosing arbitrary names 0 and 1 for the two sheets at each vertex
gives each base edge a swap bit v(e). The parity of a cycle is the sum
of its edge bits modulo 2. Changing the sheet names at one vertex
toggles two incident bits along any cycle through it, preserving parity.

## Two local constraints

Write M(e,f) when some lift of e and some lift of f are paired by
a center line. Two lifted edges meeting at a lifted Petersen vertex
are collinear, as are the two mates on a center line. These are
collinearities between the thirty noncentral points.

* When the outer pentagon is odd, M(Bᵢ,Aᵢ₊₂) is impossible. Start
  from one lifted Bᵢ at its endpoint over pᵢ. Follow three outer
  edges in either direction. The two routes end on opposite lifts
  of Aᵢ₊₂: otherwise following one route and reversing the other
  (omitting the shared final edge from one route) closes the lifted
  pentagon, contrary to odd parity. Each route gives a three-edge
  path in the point collinearity graph from the chosen lift of Bᵢ
  to the corresponding lift of Aᵢ₊₂. A mate edge to that endpoint
  completes a quadrangle on four distinct points. The same rule
  holds with either orientation and for any chosen pentagon.
* If both possible other edges of the same color are blocked for e,
  then its two lifts must be mates of one another. Two incident base
  edges e,f cannot both have this property: at their shared base vertex
  their four lifts make two transversal adjacencies, one on each sheet.
  Together with their two mate edges these form a quadrangle.

## Four pentagons suffice

Suppose the outer pentagon O is odd. Then the pairs Bᵢ,Aᵢ₊₂ are
blocked for every i. Consider three other pentagons. In the following
table the indicated edges in the last column are incident. Each would
have both other edges of its color blocked by O and the stated pentagon.

| Pentagon | Ordered edges | Additional blocked pairs if odd | Forced twin mates |
|---|---|---|---|
| X | A₀ B₁ C₁ C₃ B₀ | B₀,C₄ and A₄,C₁ | B₀, A₄ |
| Y | B₀ C₃ B₃ A₃ A₄ | A₃,C₀ and A₄,C₁ | A₃, A₄ |
| Z | B₃ A₂ A₁ B₁ C₁ | A₁,C₃ and A₂,C₄ | A₁, A₂ |

For example in X the cycle edge B₀ is opposite the spoke C₄,
and C₁ is opposite the spoke A₄. In O, B₀ is opposite A₂ and A₄
is opposite B₂. Thus an odd X would leave neither B₀ nor A₄ any
mate choice except its own twin; these edges meet at p₀.

All three overlap pentagons must therefore be even. In their sum
modulo two the edges B₀, B₁, B₃, C₁, C₃ each occur twice and
every edge of O occurs once. This forces O even, a contradiction.

Since the original pentagon was arbitrary, all pentagons are even.
Normalize the sheets along the spanning tree consisting of A₀ through
A₃ and all five spokes Bᵢ. Parity of O forces A₄ unswapped. For each
i, parity of Aᵢ Aᵢ₊₁ Bᵢ₊₂ Cᵢ Bᵢ forces Cᵢ unswapped. This gives the
trivial double cover without enumeration of any signatures.

The partial Lean module ClassifierPetersenParity isolates the square
tests and the four-pentagon parity implication. It does not yet
instantiate those hypotheses from the five-center geometry. The
separate exact enumeration and its 18 model witnesses remain useful
as cross-checks and for the residual mate classification.
