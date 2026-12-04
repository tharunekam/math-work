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
