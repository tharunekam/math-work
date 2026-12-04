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
