# Infinite initial ordinals and locally finite column sets

For every infinite cardinal `c`, including a singular cardinal in any Lean universe, `OrdinalRay.at_initial_ordinal` proves the original predicate `Erdos601.HasPathOrIndepSetOfType c.ord`. In a graph with no infinite simple path, every nonempty induced subgraph contains a vertex with finitely many neighbors there. Transfinite recursion removes the selected vertex and its remaining neighbors. At every index below the initial ordinal, the earlier finite sets have union of cardinality strictly less than `c`. The independent family produced by this recursion has cardinality `c` and hence full order type.

The second module treats locally finite graphs on arbitrarily many countably infinite columns. Components of the graph on columns are countable, and finite-degree avoidance inside each component selects an independent set meeting every column infinitely often.

All six named declarations are kernel-checked against the versions and source hashes in [initial-ordinal-receipts.json](initial-ordinal-receipts.json). The external toolchain is Lean 4.33.1, and the original [checker run](https://github.com/tharunekam/math-work/actions/runs/47652950339) includes full per-module output. The source dependencies are the verified graph-selection modules from [PR 366](https://github.com/tharunekam/math-work/pull/366).
