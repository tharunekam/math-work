# Full rectangle phase renaming: Horn closure and seed obstruction

2026-12-05. This direction addresses **all** witness widths, not merely the short truncation. It does not solve the Ramsey limit.

Fix Z covering L, and work on residual interface variables P with the full candidate monochromatic rectangles (nonempty), after optional full recurrent peeling. Let a:P→{0,1} be any phase, and paint p by a(p) when x(p)=1, by 1-a(p) otherwise. For a rectangle K forbidden in color c, put A={p∈K:a(p)=c}, B=K minus A. The exact condition for avoiding this monochromatic rectangle is

    (all x(p)=1 for p in A) implies (some x(q)=1 for q in B).   (82)

If B is empty this is a negative clause; if B is a singleton it is a Horn rule. Thus every full rectangle is Horn after this phase if and only if

    a(p)=c or a(q)=c for every distinct p,q in every K.         (83)

The phase existence problem itself is 2-SAT, with one binary prohibition of color 1-c for every pair of distinct variables in every c-rectangle. This includes pairs from long rectangles and may include nonincident pairs, so the line-graph/forest assumptions for the previous short formulas do NOT apply. It is different from merely retaining the original binary rectangles. Opposite-phase binary adjacency from BipartiteShort.md is sufficient for renaming the short formula but not necessary.

## Exact full Horn criterion

Given such a phase, let S_0 be empty and define S_{i+1} by adjoining the consequent of every Horn rule whose antecedent is contained in S_i. The finite least closure S_* stabilizes after at most |P| strict expansions. Every satisfying assignment contains S_*, by induction. Conversely S_* satisfies the rules by closure and satisfies the negative clauses iff no negative antecedent is a subset of S_*. Therefore the full residual formula is feasible exactly when the least closure has no negative conflict. This is a direct full-clause test once (83) is satisfiable. All clauses touching a removed interface variable are discarded, not shortened; after endpoint deletion, the restricted phase remains valid and the Horn closure must be recomputed.

## Seed matching obstruction (84)

A stronger consequence is independent of the Horn closure depth. Because K is nonempty and |B|≤1, an empty-antecedent positive Horn rule can arise ONLY from a singleton rectangle K={p} with a(p)≠c. Call the set of such variables Pos(a). No negative clause has an empty antecedent. Delete a minimum endpoint cover of Pos(a). Every surviving rule has nonempty antecedent, so the empty assignment x=0 satisfies all surviving rules and negative clauses. Equivalently the complement phase paint avoids every surviving nonsingleton by (83) and avoids every remaining singleton by construction. Consequently

    gamma_full(L) ≤ |Z| + nu(Pos(a))                            (84)

for every valid full phase after Z. Actual maximum order forces gamma_full(L)=t, hence nu(Pos(a))≥t-|Z|. In particular a small singleton matching for some valid phase would contradict maximum order; the phase cannot exist with that property. This is a full-clause necessary condition, not a claim that such a phase always exists.

For any arbitrary phase a, let J be a variable set meeting every unordered pair of distinct opposite-phase variables within the same forbidden rectangle, i.e. a vertex cover of the graph whose edges are the violations of (83). A minimum endpoint cover of J∪Pos(a) eliminates those pairs and all positive singleton seeds. The same argument yields

    gamma_full(L) ≤ |Z| + nu(J∪Pos(a)).                          (85)

This charges the full long-clause obstructions simultaneously. It is only an upper bound for arbitrary a; J may be very large. The pair-expanded 2-SAT constraints including units (use the complement phase paint) are stronger than the original full formula. In actual maximum-order replacement their minimum endpoint deletion cost is exactly t: it is at least gamma_full=t and at most t by deleting all replacement endpoints. This equality does not hold for arbitrary formulas or for arbitrary truncated residual instances; it offers a new exact, stronger 2-SAT obstruction to study rather than declaring the short truncation sufficient.

## Bounded-depth full Horn certificates (86)

In the phase-Horn case let r≥2 bound the cardinality of every rectangle (r=floor(k²/4) suffices for k≥3). A negative conflict at closure depth d has a finite derivation forest rooted at its ≤r antecedent variables. Each nonleaf node uses one rule with at most r-1 premises, and its depth decreases strictly. Counting all variable occurrences gives at most r(1+(r-1)+...+(r-1)^(d-1)) ≤ r^(d+1) for d≥1; the empty depth-zero case cannot occur for nonempty rectangles. Thus the union of endpoint supports of the rules and negative clause uses at most B=2r^(d+1) endpoints. Deleting any endpoint in that support destroys the certificate, and retaining all preserves the contradiction. The support includes every variable of every rule used, including its consequent.

If actual maximum order gives deficit delta=t-|Z|>0, every further deletion of <delta endpoints leaves an unsatisfiable full formula. Greedily extract a depth≤d Horn contradiction and delete its entire support. Either a residual unsatisfiable instance is reached whose least negative-conflict depth exceeds d, or at least ceil(delta/B) pairwise endpoint-disjoint depth≤d certificates have been extracted before the total deletion reaches delta. This is a disjunction, not a universal shallow-depth claim. Along separated scales with d=o(k/log k), B=2^{o(k)}, so the shallow branch requires exponentially many disjoint certificates whenever delta is a fixed fraction of h. A graph-specific bound on such certificates or on deep derivations is missing.

## Verification boundary

The Lean draft proves least-closed predicate feasibility and empty-model criteria, the exact phase rectangle transformation, and the nonsingleton complement-paint gate. The matching and finite-depth packing arguments are written proofs; the pinned helper checker must pass before promotion. This is not the official parent checker. Neither explicit limit value nor unconditional convergence has been proved.

## Full-clause noncopy experiments

The attached independent script enumerates every mixed 4-set of the actual Paley17 replacement and deduplicates its full forbidden rectangles. It samples 1,500 residual endpoint instances, compares exact DPLL before and after full peeling, solves the phase 2-SAT via SCC, and compares the Horn closure against exact DPLL whenever a phase exists. It checks the seed-free complement paint and verifies that the pair-expanded phase system with singleton units never admits a false positive for full satisfiability. Counts: {"empty":746,"nonempty":754,"phase_sat":425,"phase_unsat":329,"horn_sat":7,"horn_unsat":418,"horn_with_long":118,"horn_nonbipartite_short":148,"phase_units_sat":5,"strong_phase_false_negative":23,"short_sat_full_unsat":42}. Full widths: {"1":63,"2":595,"3":748,"4":1517}. Full untrimmed phase satisfiable: false. Conflict depths: {"1":291,"2":112,"3":14,"4":1}. All assertions passed. A phase is not universal; the observed absence of a valid phase on the untrimmed replacement is a finite barrier to treating all full systems as Horn. A satisfiable full formula need not satisfy the stronger pair expansion with units. None of these finite observations establishes a separated-scale bound.
