# Row-dependent neighborhood bounds on the cubic word host

Write κ = ω^(ω²). The host has order type α = κ^ω. The order type below is always the inherited order type.

## A sufficient condition

Let Aⱼ be internally independent pieces in distinct word-length rows. Suppose bⱼ and kⱼ are natural numbers such that the kⱼ are unbounded, Aⱼ has type at least κ^(bⱼ + kⱼ), and for every i ≠ j and x ∈ Aᵢ, the neighbors of x in Aⱼ have type strictly below κ^bⱼ. Then the union of the Aⱼ contains an independent set of type α. The bound can change with the destination j.

The ordinal product κ^bⱼ · κ^kⱼ equals κ^(bⱼ + kⱼ). Inside Aⱼ take an ordered copy of this product, viewed as κ^kⱼ successive cells, each of type κ^bⱼ. Enumerate all cells in all the pieces by the natural numbers and choose one vertex per cell. At each step only finitely many earlier choices can forbid points. Each of them forbids a smaller-order-type subset of the current cell. For a vertex in the same Aⱼ the forbidden subset is empty. Since κ^bⱼ is a power of ω, a finite partition of the cell has a class of full type. Consequently finitely many smaller-order-type sets cannot cover it. This also holds for bⱼ = 0, when the cell consists of one point.

The chosen set is independent. Its order type is at least κ^kⱼ for each j by the order of representatives inside Aⱼ. Thus it has type α.

The argument gives a necessary condition on any counterexample. If internally independent pieces Aⱼ have type at least κ^(2j), then for every cutoff J, some j ≥ J and i ≥ J with i ≠ j admit x ∈ Aᵢ whose neighbors in Aⱼ have order type at least κ^j. Otherwise the criterion on the tail with bⱼ = kⱼ = j would give a full independent set.

This is a mathematical derivation. A pinned Lean proof of the underlying finite-avoidance step occurs in the [W19 uniform-rank module](https://github.com/tharunekam/math-work/blob/7303d82acc75f331a6d3dc1cbd799ba312f70c2f/research/math-fleet/workers/w19/runs/20261204T0609Z-erdos592/lean/W19UniformRanks.lean). Lean 4.33.1 verified the row-dependent criterion and its orientation consequence at the cubic ordinal. [Native compiler receipt](./receipts/seven-roots-70190ee-native.json) · [Compiler output](./receipts/seven-roots-70190ee-streams.json)

## Either direction can occur in a graph with a full independent set

For every positive integer j choose a piece Aⱼ of type κ^(2j) in the physical length-4j row. Inside it there are κ^j successive cells of type κ^j, since κ^(2j) = κ^j · κ^j. Reserve countably many disjoint cells for leaf sets and distinct points outside those cells for centers. The pieces are internally independent.

For the forward direction, for each pair i < j of positive indices, give a fresh center in Aᵢ its own leaf cell in Aⱼ. Add precisely the edges of these disjoint stars. Every pair admits a center in the earlier piece with a neighbor set of type κ^j in the later piece. In the opposite direction each vertex has at most one neighbor in a given earlier piece, which is too small to reach κ^i.

For the backward direction, instead put the center for i < j in Aⱼ and give it a fresh leaf cell of type κ^i in Aᵢ. Each earlier piece has enough cells for its countably many later partners. Every pair is now heavy in the backward direction alone. In either construction the union of the leaf cells is independent and has order type κ^ω, since cells of unbounded rank occur. Every single center has its neighborhood in just one row.

Consequently a single prescribed sequence of uniformly oriented pairs cannot rule out a full independent set, even if all pairs have the same unique direction. What a counterexample would have to sustain is a large-neighborhood obstruction after every admissible thinning of the pieces.
