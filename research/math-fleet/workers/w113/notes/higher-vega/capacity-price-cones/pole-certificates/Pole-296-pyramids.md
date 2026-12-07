# The unrestricted Vega16 pole region 296

For every normalized physical capacity vector in the full sixteen-coordinate source cone, there is a half of unordered physical edge energy at most 1/50. This is original zero-based price-forest representative 296, owner 27136 and eligible mask 0, from the 302-representative forest at 257a0922e492ab0989241063150ef18383086b15.

The normalized source polytope has dimension fifteen and 5,237 vertices. The full-dimensional cells are produced by successively joining an original vertex to each opposing facet of its current face. At the root the common vertex has primitive capacities (0,1,2,0,1,0,2,1,3,3,3,3,1,3,0,2). Every point of a convex polytope lies on a segment joining a chosen vertex to a boundary facet omitting it, or is that vertex. The same argument applied recursively gives the registered disjunction. The coverage verifier reconstructs all opposing facets independently from the original homogeneous rows, checks the vertex used in each subdivision, and reconciles every child and every remaining boundary of the proof.

For a certified cell, let its spanning physical capacities be w_i, with W_i their coordinate sums. Its positive integer table weights are c_k. Each table gives each w_i an integral doubled half z_i(k), checked coordinatewise between zero and 2 w_i, with sum W_i. With A the actual symmetric adjacency matrix, the verifier checks the inequality

    25 sum_k c_k z_i(k)^T A z_j(k) <= 4 W_i W_j sum_k c_k

for every spanning pair i,j. Any nonnegative combination of generators gives a feasible half by the same combination within a table. The polarized inequalities show that the weighted mean unordered energy of these physical halves is at most 1/50 times squared total mass. At least one table achieves that bound. All arithmetic in this final test is integral, with explicit exact accumulator bounds.

The stored replay processed 379 full-dimensional cells, 38 facet subdivisions and 74,409,787 polarized coefficient comparisons. Its current unresolved face list has 0 entries. Run `node verify-pole-296-cover.mjs` alongside the neighboring source inputs for an independent original-source and coverage replay. Both the cell table and the receipt are stored in this directory.
