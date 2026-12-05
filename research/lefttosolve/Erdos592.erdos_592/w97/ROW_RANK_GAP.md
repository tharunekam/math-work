# Row-dependent neighborhood bounds on the cubic word host

Write κ = ω^(ω²). The host has order type α = κ^ω. The order type below is always the inherited order type.

## A sufficient condition

Let Aⱼ be internally independent pieces in distinct word-length rows. Suppose bⱼ and kⱼ are natural numbers such that the kⱼ are unbounded, Aⱼ has type at least κ^(bⱼ + kⱼ), and for every i ≠ j and x ∈ Aᵢ, the neighbors of x in Aⱼ have type strictly below κ^bⱼ. Then the union of the Aⱼ contains an independent set of type α. The bound can change with the destination j.

The ordinal product κ^bⱼ · κ^kⱼ equals κ^(bⱼ + kⱼ). Inside Aⱼ take an ordered copy of this product, viewed as κ^kⱼ successive cells, each of type κ^bⱼ. Enumerate all cells in all the pieces by the natural numbers and choose one vertex per cell. At each step only finitely many earlier choices can forbid points. Each of them forbids a smaller-order-type subset of the current cell. For a vertex in the same Aⱼ the forbidden subset is empty. Since κ^bⱼ is a power of ω, a finite partition of the cell has a class of full type. Consequently finitely many smaller-order-type sets cannot cover it. This also holds for bⱼ = 0, when the cell consists of one point.

The chosen set is independent. Its order type is at least κ^kⱼ for each j by the order of representatives inside Aⱼ. Thus it has type α.

The argument gives a necessary condition on any counterexample. If internally independent pieces Aⱼ have type at least κ^(2j), then for every cutoff J, some j ≥ J and i ≥ J with i ≠ j admit x ∈ Aᵢ whose neighbors in Aⱼ have order type at least κ^j. Otherwise the criterion on the tail with bⱼ = kⱼ = j would give a full independent set.

This is a mathematical derivation. A pinned Lean proof of the underlying finite-avoidance step occurs in the [W19 uniform-rank module](https://github.com/tharunekam/math-work/blob/7303d82acc75f331a6d3dc1cbd799ba312f70c2f/research/math-fleet/workers/w19/runs/20261204T0609Z-erdos592/lean/W19UniformRanks.lean). The full row-dependent criterion has not received a separate Lean check.
