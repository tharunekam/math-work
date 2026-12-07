# The coefficient-eight square-cover inequality through five vertices per side

Assume the stationary reductions assembled in this directory, in particular SIX_MARKS_CLOSED.md, ONE_SIDE_EXCESS_FOUR.md, ACTIVE_COUNT_CAPACITY.md, SIGNED_SIGNATURE_CURVATURE.md, ONE_TYPE_BLOCK.md and the unrestricted 27/10 large-part bound. A strict violation whose two sides have at most five vertices each must have exactly five positive vertices in each part. Four vertices of each side are generically marked and the fifth is strictly excessive. FOUR_MARK_FIVE_SUPPORT.md enumerates 7,260 canonical-core completions with stabilizer repetitions and leaves 1,317 after the two excess and large-part tests. The direct local checker in this packet closes every such completion. The conclusion is about arbitrary real nonnegative weights and every directed-square face cover on supports of size at most five per side. It is a finite-support part of the broader block problem.

## Boxes and degree constraints

The larger side has mass above 27/10. Each side has mass at most 7/2 and (A−1)(B−1)>1/2, so even the smaller side exceeds 6/5. Split the retained completions by every possible side with mass above 27/10, setting the relaxed lower bounds 27/10 and 6/5. This yields 1,399 cases; a completion can occur in two cases. Each vertex weight lies in [0,1], every marked outgoing mass in [0,1], and both unmarked outgoing masses are at least one. The packing argument in FOUR_MARK_FIVE_SUPPORT.md gives an independent upper bound for the mass of every subset of each side using its predecessor labels. Subset capacities and the degree and total rows are propagated in each box. A fixed finite number of propagation sweeps suffices for correctness; early termination weakens the test.

The program stores lower and upper weight endpoints in units 1/120, starting at [0,120] in each of ten coordinates. Its comparisons bound whole closed boxes of real values, including their common faces. At each branch it takes both closed children split at the integer midpoint of one coordinate. A unit-width unresolved box would raise an exception. Integer weights are not assumed.

## Necessary stationary and face tests

Write r_i=(1−U_i)_+, Z_A=Σ_A p_i r_i and D_A=Σ_A p_i r_i². Analogous notation holds on B. Standard stationary equations give Z_A+Z_B<1/2, Z_A,Z_B<1/3, and

    8M_i=6 Σ_{j→i}p_j r_j−3r_i²,
    8M_AAB=4Z_B−2Z_A−3D_B,   8M_ABB=4Z_A−2Z_B−3D_A,
    8M_total<1−3(D_A+D_B).

Only marked predecessors can carry positive residual. Correlations from complementary sums use the side cap on Z and the lower bounds of excluded entries. Let x,y be the marked weights distinguishing endpoints i,j in the two respective directions and let g be their common marked predecessor weight. The limiting incoming Gram is positive semidefinite with entries 6G+8F, where F_ij is the mass of selected middles. Testing a difference and a two-by-two minor gives

    8F_ij ≤ min(3(x+y), 6(√((g+x)(g+y))−g)).

The second expression is increasing in each of g,x,y. For g this follows from 2g+x+y≥2√((g+x)(g+y)). Replacing them all by their upper endpoints preserves the bound. The code rounds the square root up in its integer scale and verifies the rounding with squares.

Enumerate the four possible path faces on every alternating square. A violating selected cover can be chosen inclusion-minimal, so all its faces belong to this enumeration. Every square must be covered. The proof for one-type covers requires at least one face of each type. For every enumerated integer vector z annihilating the marked predecessor matrix, SIGNED_SIGNATURE_CURVATURE.md requires an incident selected same-part pair with z_i z_j>0. The checker uses all nonzero relations with coefficients between −2 and 2 available in the loop, without assuming this list spans the kernel. Any strictly positive lower bound on M_i also forces at least one incident face. Each candidate face has nonnegative lower costs in its three vertex marginals, total budget, type budget and pair budget. A short exhaustive search branches on one unsatisfied requirement, subtracts these costs and rejects a child only when all its choices are impossible. If its internal work budget is exceeded the box is retained for subdivision, so this shortcut cannot close a case. The total upper cost of all incident allowable faces must also reach every marginal lower endpoint.

Every comparison is an integer comparison at scale 120. Packing-basis denominators divide six and the program checks this property. All evaluations lie safely below 2^53: with ten coordinates, at most 100 distinct bipartite path triples and the displayed cubic budgets, even the absolute sum of 100 maximum scaled costs is at most 8·100·120³; the square-root norm arguments are smaller. A visited binary subdivision has leaves from linear conflicts, stationary moment conflicts or impossible covers. Each completed case checks the binary tree node/leaf identity. No projected-price forest is needed for these exclusions.

## Reproduction

Place five_support_local_cover.mjs, verify_four_mark_five_support.mjs, verify_all_five_support_rows.mjs and verify_five_support_completion.mjs together. Run `node verify_five_support_completion.mjs`. The companion JSON records the four disjoint slices and their combined counts. To inspect per-completion results run `node verify_all_five_support_rows.mjs START END` with zero-based half-open endpoints. Sources and receipts are native exact arithmetic, alongside the mathematical reduction; a complete Lean proof of the registered density statement remains open.