# Exact endpoint-deletion optimization on short forest cores

2026-12-04. Strengthens ForestShort.md: the forest case admits exact minimum endpoint-cover cost, not only a feasibility message or bad-star upper bound.

Fix an initial endpoint cover Z of L. Compute the short recurrent pair core P on surviving endpoints and all active short clauses (pure-literal peeling). Any further endpoint deletion deletes every variable incident with that endpoint and every clause mentioning such a variable. By the first-removal paint theorem and truncation/cover commutation, the full residual short formula is satisfiable iff its restriction to the remaining pairs of P is satisfiable. Assign each binary clause to its unique common endpoint; assign singleton clauses once to either endpoint. If G_P is a forest, root each tree.

For each nonroot vertex v use four conditional minimum costs. D_v: delete v. K_v(s): keep v with parent-edge state s in {absent, red, blue}; absent means the parent is deleted, or v is a root. For child u, D_u costs deleting u; K_u(c) keeps u with active color c. When v is deleted, all clauses at v disappear and each child receives an absent parent edge:

    D_v = 1 + sum_children min(D_u, K_u(absent)).

When v is kept, choose each child-edge state z_u in {absent, red, blue}. At z_u=absent the child is deleted, costing D_u; otherwise the child is kept, costing K_u(z_u). The local feasibility condition is that every clause at v whose variables are all active is satisfied by the chosen child-edge states and parent-edge state s. Minimize the sum of child costs over these choices; the result is K_v(s), with infinity if no choice is feasible. At a root, take min(D_v,K_v(absent)). Sum over components; isolated vertices cost zero.

Induction on the rooted tree proves exactness, since each child subtree shares just its parent edge with the local star, and removal of an endpoint removes exactly its incident variables and every clause mentioning one. Deleting v itself does not charge deleted children twice. Thus this computes the exact minimum EXTRA endpoint-cover cost after Z, when P is a forest, in O(sum_v degree(v)*3^degree(v)) elementary local-state enumeration (up to the local clause count). For bounded degree the method is linear in core size. For a cyclic P, remove any feedback vertex set F, and apply the same exact forest DP to the restricted formula; then

    gamma_short(L) <= |Z| + |F| + DP(G_P-F).                      (78)

The case F empty is exact conditional on the initial cover Z; if L empty and Z empty, it gives gamma_short(empty) itself whenever P is forest. Compare (77): this avoids charging compatible local forced values or all locally bad stars.

## Actual finite test

The attached executable JS certificate independently constructs the short clauses of the prior 11-by-11 noncopy Paley17 replacement, samples 5000 residual endpoint subsets of size 1..5 on each side (LCG seed 819), computes the exact recurrent core, and on every nonempty forest compares the four-state DP with exhaustive minimum endpoint deletion plus SCC satisfiability. It additionally compares DP cost zero with satisfiability of the unpeeled full short formula. Empty cores are independently checked satisfiable. Cyclic cores are excluded from the exact tree-DP claim.

Results: {"empty":1983,"cyclic":1712,"forest":1305,"sat_forest":26,"unsat_forest":1279,"flexible_forest":0,"strict_below_bad_star_cost":662}. Cost histogram on nonempty forest cores: {"0":26,"1":1212,"2":66,"3":1}. All checks passed. These are finite tests, not asymptotic claims. The strict improvements over charging all bad stars occur on actual residual subinstances, not just synthetic Boolean families. No proof that the original separated-scale core is a low-feedback forest is known; this remains the concrete obstruction for exploiting (78). Long clauses still require separate treatment. Neither parent obligation is resolved.
