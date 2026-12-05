# Bipartite short-clause reachability and a variable-separator upper bound

2026-12-05. Written finite theorem, not convergence or a value for Erdős 77.

Use the exact short recurrent core P after an initial endpoint cover Z of L, as in ForestEndpointDP.md. Define the **binary clause graph** H on interface pairs p in P: put an undirected edge pq iff a binary (distinct-variable) prohibition of at least one color exists. This is not the bipartite endpoint graph G_P: H is a subgraph of its line graph, and may be nonbipartite even when G_P is a forest. Conversely H may be bipartite even when G_P has cycles and high degree.

## Exact reachability gate

Suppose H has a proper two-coloring a:P→{0,1}. Write the actual paint as a(p) when x(p)=1, and 1-a(p) when x(p)=0. This is a bijection on all assignments. For a prohibition of color c on p,q, the opposite-phase property implies c=a(p) or c=a(q), exclusively. In the first case the prohibition is exactly x(p)⇒x(q); in the second it is x(q)⇒x(p). A singleton forbidding c at p forces x(p)=1 if c≠a(p), and x(p)=0 otherwise. Let A be the resulting directed graph; Pos, Neg are the transformed unit sets (not necessarily disjoint).

The short system is satisfiable iff there is **no directed path from Pos to Neg**, including a length-zero path. Necessity follows by propagation. Sufficiency is explicit: set x(p)=1 exactly when some positive unit reaches p. This set is forward-closed and misses every negative unit, so satisfies every transformed clause. Unlike requiring an alternating proper paint, this allows arbitrary upward-closed assignments, and in particular handles singleton constraints with nonconstant phases.

No new units arise merely from endpoint deletion: a clause touching a deleted variable disappears entirely. The residual directed graph is therefore the induced subgraph on surviving interface variables, with the surviving Pos, Neg sets. These statements also hold without recurrent peeling; using the exact core merely reduces the instance.

## Separator bound (79)

Let C range over vertex sets of H that separate Pos from Neg in A, allowing deletion of terminals. For a set of interface pairs Q, write nu(Q) for the maximum matching in the bipartite endpoint graph with edge set Q. On a bipartite binary clause graph the exact conditional extra endpoint deletion cost is

    min_{C separates Pos from Neg} nu(C).                       (79)

Indeed a minimum endpoint cover of C kills all its variables, so kills every forbidden path; the surviving phase paint exists by the preceding gate. Conversely every feasible endpoint deletion Y kills a set C(Y) of variables containing all the paths' intersections with Y. This is a directed vertex separator and nu(C(Y))≤|Y| by the cover property. This proves both inequalities. For arbitrary initial Z the total bound is |Z| plus (79). Optimizing over covers of L is valid, but the conditional formula does not assert that the chosen Z is optimal.

The objective in (79) is matching number, not cardinality. Its exact minimization is not claimed polynomial. A polynomial relaxation chooses a minimum CARDINALITY separator C* by ordinary node-splitting max flow with unit capacities on the split arcs and infinite capacities on directed edges and the source/terminal and terminal/sink arcs. Terminals have split capacity one, and a simultaneous positive/negative unit is a length-zero path. Integral max-flow/min-cut gives |C*| equal to the maximum number of vertex-disjoint Pos-to-Neg paths (including disjoint terminals). Hence

    gamma_short(L) ≤ |Z| + nu(C*) ≤ |Z| + max_disjoint_paths.    (80)

This upper bound has no endpoint feedback-vertex cost. For example an arbitrarily large cyclic endpoint grid whose binary clause graph is bipartite with no conflicting unit paths has zero extra cost, regardless of its endpoint feedback number. If Pos or Neg is empty the gate is automatically satisfied. Merely counting all defective stars or requiring alternating colors is not necessary.

## Arbitrary binary clause graph

Choose any pair set J whose deletion makes H bipartite (an odd-cycle transversal at the VARIABLE level, not necessarily a feedback vertex set of G_P). Apply the preceding construction on H minus J and choose any directed separator C there. An endpoint cover of J∪C removes both sets simultaneously; any further induced restriction preserves the path-separation property. Therefore

    gamma_short(L) ≤ |Z| + nu(J∪C).                             (81)

This can save over separately charging J and C, and applies to all short formulas, with J=P as a trivial fallback. Optimizing over choices of J and phase is useful; (81) is sufficient, not claimed exact for nonbipartite H. A satisfiable nonbipartite formula can have positive odd-cycle transversal cost.

## Remaining graph-specific task

To exploit (81) at separated scales, one needs a small matching-number odd-cycle transversal of the actual binary clause graph and a small matching-number directed separator for the remaining unit conflicts, or a different genuine Ramsey-specific argument. This is a new target weaker than making the endpoint graph a forest. It does not follow from graph maximum order, the existing common-clique capacities, or the finite computations alone. Long-clause obstruction remains independent. Both parent obligations remain unresolved.

The accompanying Lean draft verifies reachability closure and its exact feasibility characterization, plus the Boolean phase-change identities. The graph-level application, separator and max-flow statements here are written mathematics pending separate formalization. A fresh pinned hosted check is required before promotion. The previous 30 helper records remain unchanged; foundational receipt digests were checked against STATE and the latest direct dependency receipt inspected. Independent subagents and local Lean were not available.

## Executed noncopy critical-graph checks

The companion script independently generates the actual Paley17 noncopy clauses, samples 1,500 residual endpoint sets using the previous deterministic seed, peels the short core, constructs a BFS phase and (if necessary) greedily removes one variable per same-phase binary edge, then finds an integral minimum-cardinality directed separator by node splitting. It checks its separator, computes a minimum endpoint cover of the union of removed variables and separator by exhaustive small endpoint enumeration, and verifies the resulting assignment exists by an independent SCC implementation on the original unpeeled clauses. It also independently finds the exact endpoint deletion optimum on each nonempty core. On bipartite clause graphs it checks the zero-cut equivalence. All assertions passed. Counts: {"empty":571,"bipartite":296,"nonbipartite":633,"bipartite_cyclic_endpoint":59,"bipartite_sat":11,"exact_gate":293,"strict_matching_discount":10,"nonbipartite_exact_gate":396}. This is small finite evidence only; the greedy odd-cycle transversal need not be optimal, and the max-flow minimizes separator cardinality, not endpoint matching cost.
