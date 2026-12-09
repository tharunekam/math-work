# Independence of record sites in two-return languages

Let E be the all-white A event in the genuine singleton 2-adic section chart. Let M contain the indices i for which physical site 2i is a dyadic record. Its B observations are independent fair bits before conditioning. The definitions, coordinate shifts and connection to the physical first-wrap set are in RECORD-RUN-DENSITY.md.

Fix a positive lag d. Start a bulk two-track profile with A=0. The return at time d imposes a local rule on B. Each d-letter B word determines the returning A bit immediately east of its dependence interval. Form the finite word graph with overlapping words of length d−1 as vertices and with an edge for every d-letter word giving a white returning bit. The edge emits the westernmost B bit. Beyond the left boundary, any B sequence in E∩(E+d) follows an infinite path in this graph.

If µ(E∩(E+d))>0, there is a **single recurrent strongly connected component C** and a finite cutoff after which every B in a positive-measure subevent stays inside C. Every infinite path eventually remains inside a single component, and there are countably many possible cutoffs and finitely many components. Let a finite mask indicate positions at which bits may be prescribed. Call it independent for C if every assignment on those positions occurs on a path of the specified length in C.

For every fixed window length W, all sufficiently far width-W pieces of the actual record mask M are independent for this same C. Otherwise there are infinitely many disjoint bad windows of length W. In each choose an assignment that occurs on no C-path. Its unconditional Haar probability is at least 2^(−W), and these chosen events are independent across disjoint windows. The positive-measure subevent avoids every one of them, an impossibility. The start of the sufficiently far region can depend on W.

Consequently d*(M) is at most the greatest density of independent positions in C. In particular the following bounds hold whenever the overlap at the stated lag is positive.

| d | Vertices/edges of branching component | Reachable mask states | Maximum density | Repeating mask attaining the abstract maximum |
|---:|---:|---:|---:|---|
| 4 | 4/5 | 4 | 1/3 | 100 |
| 7 | 8/9 | 116 | 2/15 | 110000000000000 |
| 8 | 19/24 | 1,053 | 3/16 | 1000100000010000 |

Each other recurrent component for these lags is a simple directed cycle. Its largest independent density is zero. If every recurrent component at a lag is a simple cycle, there are only countably many one-sided infinite B paths. When M is infinite each individual B configuration has Haar probability zero, even if M has zero density. The overlap at such a lag is therefore zero. The periodic masks in the table attain the combinatorial values within the corresponding bulk language. Realizing one by the physical record positions would require an additional argument.

## Exact finite calculation

Start with the full vertex set of a recurrent component. For a given mask prefix and one particular assignment on its marked positions, the set of reachable endpoints records all compatible path endings. Track these sets simultaneously over every assignment, retaining only inclusion-minimal sets. For an unmarked position replace each set by the union of its successors on symbols 0 and 1. For a marked position keep both individual successor sets. If an empty set occurs, the mask fails. Subsets suffice because all of these successor operations preserve inclusion. This creates a finite directed mask graph, with edges weighted by the mask bit. All its states are reachable from the initial full component.

The program constructs the graph directly from the two-track truth table. For each proposed rational maximum p/q, it builds an integer potential V and checks q·bit−p≤V(next)−V(current) on every reachable transition. This bounds the marked count in any length-W independent mask by (pW+span(V))/q. An explicit cycle with equality on every edge attains the rational value. Applying the finite bound to the far, independent W-windows of M and then letting W tend to infinity gives the density conclusion. The spans for the three branching components are respectively 3, 28 and 38. The sampler and proof use integer arithmetic.

More generally, if µ(E)>0, the same method can impose many temporal returns at once. For any predetermined positive finite block lengths k_j, select inductively a strictly increasing sequence of exponents n_j. Starting with a closed positive-measure set E_0=E, intersect E_(j−1) with all of its translates by h·2^(n_j), 1≤h≤k_j. Choose n_j high enough that the measure loss is at most µ(E)/2^(j+1). This is possible by continuity of translations in Haar measure at zero, with finitely many h at each stage. The decreasing intersection retains positive measure and imposes an all-white section at every finite sum Σ h_j 2^(n_j) with 0≤h_j≤k_j. In each fixed finite subfamily, the record-mask independence restriction applies to a single recurrent component of the graph for all those returns. This supplies a necessary structural condition on positive measure. The actual measure and the center-frequency problem remain open here.

The use of “independence set” follows the established symbolic-dynamics meaning of being able to prescribe arbitrary symbols on the chosen positions. [Two results on entropy, chaos and independence in symbolic dynamics](https://www.aimsciences.org/article/doi/10.3934/dcdsb.2015.20.3487)

Run `node independent-return-masks.js` to reproduce all ten component computations and the exact attaining cycles. The graph includes all bulk B words, and its upper bounds therefore apply to the boundary-constrained physical orbit.
