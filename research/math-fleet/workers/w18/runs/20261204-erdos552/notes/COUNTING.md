# C4-free local counting obligations

This is a bounded supporting task for the complete Erdős 552(ii) problem. The
results below are classical counting facts. They do not establish the required
unbounded saving in the Ramsey number, and no new prize result is claimed.

## Exact graph convention

The source uses `SimpleGraph V` and excludes
`(SimpleGraph.cycleGraph 4).IsContained G`. Containment is an injective graph
homomorphism, so extra edges are allowed. It is not induced-cycle exclusion.

## Proof structure

1. If distinct vertices `a,b` have distinct common neighbors `x,y`, the map
   `![a,x,b,y] : Fin 4 -> V` gives a copy of the four-cycle. Adjacency implies
   the four cross-inequalities, so the map is injective. This elementary
   embedding also appears in the canonical R1.H1 proof; the source cites it.
2. Fix a vertex `v`. For every neighbor `u`, form `N(u) \ {v}`. These sets are
   pairwise disjoint: a shared element would give two common neighbors of two
   distinct neighbors of `v`.
3. Their union is contained in `V \ {v}`, and the set indexed by `u` has
   `degree(u)-1` elements. Therefore
   `sum_{u in N(v)} (degree(u)-1) <= |V|-1`.
4. Sum this inequality over `v` and interchange the finite sums. Vertex `u`
   occurs once for each of its `degree(u)` neighbors. This gives
   `sum_u degree(u)*(degree(u)-1) <= |V|*(|V|-1)`.
5. If the graph is nonempty and every degree is at least `d`, any local sum is
   at least `degree(v)*(d-1) >= d*(d-1)`. Hence
   `d*(d-1)+1 <= |V|`. Natural subtraction handles `d=0` and `d=1` too.

## Exports

All are in namespace `W18Counting` in `lean-work/W18Counting.lean`:

- `cycle_four_of_two_common`
- `common_neighbor_unique`
- `commonNeighbors_subsingleton`
- `card_commonNeighbors_le_one`
- `deleted_neighbor_sets_disjoint`
- `neighbor_degree_capacity`
- `neighbor_degree_excess_capacity`
- `sum_degree_pred_le`
- `min_degree_moore_bound`

The bridge and extension agents use these names. The graph-type and degree
parameters are generic, so the capacity bound can also be applied to an induced
graph on the new vertices of an extension.

## Verification

All nine declarations compiled successfully with Lean 4.33.1 on 2026-12-04 UTC.
The exact source SHA256 is
`6c5276fe3bf584e8e946e8f1040426219fe0fe7047cc68c92e540614ea4d257d`.
`compile-06.log` contains clean stdout and the nine axiom checks, each of which
contains only `propext`, `Classical.choice`, and `Quot.sound`.
`compile-06-receipt.json` records the exact command, version, source and output
hashes, cached package commits, exit code zero, and elapsed time 110.07 seconds.
There were no compiler warnings or errors in this final run. Earlier numbered
logs are retained as debugging history and do not describe the final source.

The source contains zero `sorry`, zero `admit`, and zero custom `axiom`
declarations. The local module `lean-work/W18Counting.olean` is available to the
bridge and extension agents. No toolchain, package, shared source, or shared
build artifact was modified.

This is verification of the supporting counting lemmas only. The root Erdős
552(ii) theorem remains unproved by these results.
