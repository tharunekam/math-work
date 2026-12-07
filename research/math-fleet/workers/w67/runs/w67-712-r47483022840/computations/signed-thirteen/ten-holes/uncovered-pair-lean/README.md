# Exact arithmetic refutations for the order-ten terminal

The parent graph is one of the three 51-edge ordinary nine-sets with an uncovered pair in the complete marked census. Its uncovered pair has mask 3. The possible new link has 35 remaining possible pairs, indexed by increasing upper endpoint and then increasing lower endpoint.

For each parent the Lean theorem `parent1`, `parent2` or `parent3` takes 35 natural indicators at most 1, with sum 22. Each of its 51 old ordinary triples yields a three-indicator sum at most 2, since creating its entire link triangle would complete a tetrahedron. Each theorem derives False.

The exact branch trees have 57, 29, and 43 nodes and maximum depth six. Their 66 leaf certificates use only nonnegative integer multipliers of stated inequalities. To generate the file, the verifier recomputes both coefficient coverage and a strictly contradictory integral cost bound on every branch before printing its Lean proof. The floating-point simplex guided discovery of the multipliers. No numerical optimizer runs in the proof checker. The generated Lean uses only Init.Omega, exact Nat addition/multiplication/order, and binary splitting of bounded natural indicators. It does not invoke compiled evaluation or a SAT solver.

`node generate.js` regenerates the Lean source on stdout from the marked parent masks and the exact certificate. The marked census and the relation between these parents and arbitrary ten-vertex templates are recorded in the separate unrestricted order-ten packet. The scope of this file is the three concrete nine-to-ten lifts.
