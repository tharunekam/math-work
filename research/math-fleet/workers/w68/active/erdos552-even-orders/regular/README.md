# Four-regular graph orders

For each order from 15 through 29, FourRows15.lean, FourRows20.lean and FourRows25.lean contain explicit four-element neighbor sets. The finite witnesses were found with degree-preserving edge switches. The independent checker recorded in four-witness-checks.json counts common neighbors of every distinct pair and checks all degrees. Certificate.lean translates those finite tests into the registered graph predicate. The Lean checks and the additive closure proof are in development.

The consecutive interval permits induction by adding a disjoint copy of the 15-vertex graph. For the reverse inequality, a nonempty order below 15 would have to be 13 or 14 by the two-step Moore bound. In both cases at most one other vertex lacks a common neighbor with a given vertex. Its four neighbors with a common neighbor come in pairs from triangles, so all four qualify. Every edge is then in one triangle, and the number of edges, twice the order, must be divisible by three. Neither 13 nor 14 satisfies this condition.

The classification concerns degree four. The registered missing-order statement quantifies over unbounded even degrees.
