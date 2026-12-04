# Finite avoidance across countably many rows

Let a triangle-free graph be given. Map each of countably many well-ordered
rows into its vertex set. The rows can have different countable limit
order types ω^ρ. They may even have overlapping images.

[W19BlockAvoidance.mixed](lean/W19BlockAvoidance.lean) supplies an increasing
subsequence of rows and a full suborder Wᵢ of each selected row. For every
ordered pair of selected rows i,j there is a cut zᵢⱼ in Wᵢ. Fix a target j
and take any finite collection of points from the selected rows, with
each point in Wᵢ above its own zᵢⱼ. The common non-neighbors of their images
have the full order type of row j inside the original target row. A single
cut per pair works simultaneously for every qualifying finite collection.

First choose an ultrafilter on each row whose sets have the entire row
type. Three directed iterated adjacency decisions in transitive order
would produce an actual graph triangle. Two applications of infinite
triangle-free thinning therefore select rows on which adjacency has
negative iterated decision for every ordered pair. Finite intersections
of these decisions still have full row type. Diagonal fusion yields the
full suborders and pair-dependent cuts. The proof uses finite intersections
in a target filter. An infinite assembly still needs to address how the
cuts depend on future rows and how successive choices preserve full
order type.

[W19UltrafilterDecisions.stabilize](lean/W19UltrafilterDecisions.lean)
simultaneously decides every member of a countable test family eventually
along a single full row. [W19EventuallyBoundedRows.select](lean/W19EventuallyBoundedRows.lean)
applies this twice, once for choosing the source vertex and once for choosing
its target. Outside a bounded prefix in row i, every selected source
vertex has a bounded neighborhood inside the selected target row j.
Both suborders retain their entire individual ordinal types. The
[limit specialization](lean/W19OmegaRowNormal.lean) combines this with
independence in each row and proves that their joint image has precisely
the full order type ω^(ω^ω).

[W19OrderedFilterThinning](lean/W19OrderedFilterThinning.lean) also
characterizes when the order on the index set survives thinning. For any
well-order I, stabilization of all pairs of indexed ultrafilters on all
triangle-free graphs on I is equivalent to the ordinary triangle partition
relation for the order type of I. In the reverse direction, use point
ultrafilters.

## Bounded independent blocks characterize the first limit

For S in the first limit carrier, W19CofinalRowBlocks.bounded_iff proves that
S has order type ω^(ω^ω) exactly when, for every n and every lower bound k
on the row, some row i≥k contains a point z of S such that the points of S
earlier than z in this row have order type exactly ω^(ω^n). For the forward
direction, a common upper bound on all fiber ranks gives an upper bound on
the entire lexicographic sum by indecomposability under addition. Raising
the tested rank forces the physical row index past k. Enumerating the
slice supplies the exact ordinal cut.

W19BoundedDiagonal.ramsey_iff reformulates the entire γ=ω case. It suffices
and is necessary that every triangle-free graph on the specified carrier
with independent individual rows admit the following family. The n-th
block is an increasing copy of ω^(ω^n) inside a single row, bounded above
by a point in that row. The row indices increase strictly and the union
of the physical blocks is independent. Each full independent set contains
such a family and the union of any such family always has full order type.
The outstanding step is constructing a countable mutually independent
family; the bounded cuts and single-row witnesses alone do not construct it.

W19ObstructionChain.obstruction identifies another exact formulation. Its
states are bounded independent subsets S equipped with a natural number n
certifying that their type is at least ω^(ω^n). An extension enlarges S by
inclusion and strictly increases n. For any graph on the limit carrier, the
extension relation is well-founded exactly when it has no independent set
of the full target type. The union of an infinite extension chain supplies
the full set. In the opposite direction a full independent set supplies a
chain of its bounded initial segments, cut at the prescribed ordinal ranks.

W19FiniteObstructions.arbitrarily_late shows that in the independent-row
normal form this obstruction has arbitrarily long finite chains above
every prescribed lower row index. At each finite stage i, the set has
exact type ω^(ω^i), and the successive inclusions are proper. These finite
witnesses can all lie in one sufficiently large row. Their existence gives
no choice of a common infinite branch.
