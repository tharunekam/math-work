# Exact weighted cover charged to each same-side pair

Let a,b be two distinct vertices of one side A of any finite oriented complete bipartite graph. Each alternating square must contain a selected face. For a vertex v write g_v for the sum, over selected faces through v, of the product of the other two vertex weights. All weights are nonnegative. No equilibrium, minimum, clipping or positive support assumption is needed until the stationary substitution below.

Write I={i : a→i→b} and J={j : b→j→a}. Each (i,j)∈I×J supplies an alternating square. Let G=max(g_a,g_b). For p_i p_j>G, both faces with endpoints i,j are unaffordable, so at least one of {a,b,i} and {a,b,j} is selected. The opposite labels of the selected faces through both a,b therefore cover the bipartite graph on I,J with edges p_i p_j>G.

Give a cover vertex k cost p_k. For any threshold t≥0, select all i∈I with p_i>t and all j∈J with t p_j>G. This covers every edge. Conversely take any cover and suppose some left vertex was omitted. Take t equal to the largest omitted left weight. All left vertices above t were selected, and all right vertices with t p_j>G must be selected by the uncovered-left witness attaining t. Thus the canonical threshold cover is a subset of the proposed cover. If the entire left side was selected, take t=0; the only omitted left vertices in that threshold have zero weight and no incident edges. Consequently the exact minimum cost is

    κ_ab = min_{t∈{0}∪{p_i:i∈I}}
           ( ∑_{i∈I:p_i>t}p_i + ∑_{j∈J:t p_j>G}p_j ).

Let F_ab be the total weight of opposite labels contributing a selected face through both a,b. Then F_ab≥κ_ab. For each fixed a, summing gives g_a≥∑_{b≠a}p_b κ_ab: each charged face has a unique other A endpoint. Globally, writing M for total selected face product mass, one obtains

    M ≥ ∑_{a<b in A}p_a p_b κ_ab + ∑_{i<j in B}p_i p_j κ_ij.

Indeed AAB faces have exactly one unordered A pair, and ABB faces exactly one unordered B pair. At a stationary limiting model use g_v=(6I_v−3r_v²)/8, and the pair-Hessian budget 8F_ab≤3 times the marked opposite weight distinguishing a,b. Thus the minimum cover cost is simultaneously bounded by that pair budget. This substitution makes the displayed inequalities depend only on the orientation and real vertex weights.

## Heavy subset and dispersion

On any opposite subset H where all distinct pair products exceed G, write S_a={i∈H:a→i}. The complete rectangle on S_a minus S_b versus S_b minus S_a requires the selected middle set to contain one entire side. Therefore κ_ab is at least min(weight(S_a minus S_b),weight(S_b minus S_a)). This equals one half times the weighted symmetric-difference mass minus the absolute difference of the two outgoing heavy masses. If a common H works for all A pairs, put t_a=weight(S_a) and T_i=∑_{a:i∈S_a}p_a. The same pair summation gives

    2M_AAB ≥ ∑_{i∈H} p_i T_i (mass(A)−T_i)
              − ∑_{a<b} p_a p_b |t_a−t_b|.

Choose H to be all B atoms above one half in the normalized stationary model, or any set with all pair products above the largest A face marginal. The bound holds even when a,b are unmarked and send to several heavy targets.

## Refinement with all three endpoint budgets

A proposed face {a,i,j} is infeasible if p_i p_j>g_a or p_a p_i>g_j or p_a p_j>g_i. Put an edge (i,j) whenever both competing ABB faces are infeasible by these tests. Disallow a cover label k whenever {a,b,k} fails any of its three analogous tests. The selected AAB faces still form an admissible cover; consequently the minimum admissible weighted cover enjoys the same local and global inequalities and is at least the threshold cost. Extra valid pair-Hessian exclusions may be included at stationary points. For arbitrary nonnegative weights, the refined cover has a finite minimum whenever a feasible original selection exists. Weighted bipartite minimum vertex cover, with a forced-neighbour preprocessing for prohibited labels, can be computed by a source/sink min-cut.

## Independent diagnostic and Lean scope

Run `node verify_heavy_pair_cover.mjs` and compare the result with `heavy_pair_cover_receipt.json`. Exhaustive comparison with every possible vertex subset confirms the scalar threshold formula in 122825 small cases, with 78400 positive minima. Across all 656 directed diagrams of orders 2×2, 2×3, 3×2 and 3×3, all 5036 inclusion-minimal face covers were tested with five weight assignments, 25180 configurations. The stricter graph gave 19684 positive global bounds and improved the threshold bound in 17402 configurations, without violating any computed individual or global marginal. These tests independently illustrate the counting; the preceding argument proves it for arbitrary finite sizes. HeavyPairCover.lean proves the two threshold implications, the cost inequality for finite sets, and the complete rectangle cover disjunction. Its pinned Lean kernel run is pending.
