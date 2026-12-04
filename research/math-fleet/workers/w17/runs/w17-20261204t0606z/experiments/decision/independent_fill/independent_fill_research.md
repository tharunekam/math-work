# Edge-neighborhood proportional construction is incomplete on this Vega graph

For an ordered edge (u,v), take the whole independent neighborhood N(u), take zero on N(v), and take a constant fraction p=(1/2-m(N(u)))/(1-m(N(u))-m(N(v))) of every remaining vertex. Triangle-freeness makes the neighborhoods disjoint. Each resulting bounded vector has total mass1/2. This is the continuous method in Razborov, More about sparse halves in triangle-free graphs, arXiv:2104.09406v2, Section4.2, specialized to the fixed Vega graph.

All82 oriented edge constructions fail at the exact normalized weights
[52,35,62,0,109,0,0,117,93,93,62,136,46,109,0,86]/1000.
The independence mass and maximum degree are both177/500, and the core mass is3/8. All required outer pair masses are positive and the specified shore balance holds. The minimum ordered cost in the family is61377159/1275125000 >1/25, attained at(u,v)=(12,11). This failure is not a graph counterexample: the ordinary half with saturated mask37511 and pivot10 has cost8571/250000 <1/25. The Python verifier computes all82 exact rational energies and all feasible canonical masks.

The original difficult /1240 weighting nevertheless lies in the literal C5 hull. The separately attached exact decomposition gives sixteen nonnegative cycle weights with denominator9920. This is a valid convex decomposition verified by integer identity, not evidence that one coherent half-choice portfolio works on the hull. Earlier holonomy certificates rule out a common portfolio globally.

An exploratory12CPU-second/1.4GB vertex-census trial for the48-constraint,15-dimensional normalized α≤.4/core/balance polytope did not finish. No vertex count or triangulation result is claimed.
