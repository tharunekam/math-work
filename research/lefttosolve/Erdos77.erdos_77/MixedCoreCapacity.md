# Mixed-core overloads and exact binary-gap localization

2026-12-04. Written mathematics and executed finite certificates; not the parent convergence theorem.

## 1. Local residual Ramsey capacity for truncated paints

Use the existing maximum-order replacement model: retained U, disjoint deleted E and replacement W, with both prescribed avoiding graphs and a common retained coloring. Fix an endpoint cover Z of L and a residual paint satisfying every clause with at most r crossing pairs. Write E'=E minus Z, W'=W minus Z (side tags understood). Let S be a retained red (k-a)-clique, T a retained blue (k-b)-clique, where 1<=a,b<=k. Let F_{S,T} be the set of endpoints in E disjoint-union W that see all S red and all T blue. In the residual lifted graph on U union E' union W', any red a-clique inside F_{S,T} minus Z joins S to make a forbidden red k-clique. If its counts on the two sides are i,j, then i+j=a and its interface has i*j<=floor(a^2/4) pairs. If either count is zero the clique contradicts one prescribed avoiding graph; otherwise the clause would violate the residual paint. Exactly the same holds for blue b-cliques using T. Thus for r>=max(floor(a^2/4),floor(b^2/4)), exact finite Ramsey attainment implies

    |F_{S,T} minus Z| <= R(a,b)-1.                                (74)

In particular every feasible cover satisfies the multicover demand

    |Z intersect F_{S,T}| >= max(0, |F_{S,T}|-R(a,b)+1).         (75)

This is about the UNION of both sides, not the old per-side occupancy bound (51). The proof uses the verified exact common-clique union lemma and finite Ramsey threshold. For a=b=2 the overload sets are exactly dual singleton pairs, recovering the singleton matching identity. For (a,b)=(2,3),(3,2),(3,3), all crossing rectangles have at most two pairs, and the respective capacities are 2,2,5 (R(2,n)=n, R(3,3)=6). Each overloaded set supplies small contradiction supports: every subset of F with cardinality R(a,b) is itself a short obstruction, regardless of how the residual interface is colored. This gives an unconditional bounded-support portion of the contradiction hypergraph of (68), without assuming all minimal contradictions are small.

Let beta_r(L) be the minimum endpoint cost covering L and satisfying every constraint (75) for residual targets a,b with max floor(a^2/4),floor(b^2/4)<=r. Then beta_r(L)<=gamma_r(L). In particular beta_1=gamma_1 if k>=2, and beta_2 provides a computable intermediate lower bound. For any collection of such groups with nonnegative weights lambda_F and with sum_{F containing v}lambda_F<=1 at every endpoint, summing (75) gives the dual lower bound gamma_r(L)>=sum_F lambda_F max(0,|F|-R(a,b)+1). Overlapping groups need not have independent constraints. No upper bound on gamma_r follows from (75) alone.

## 2. Exact finite results on both previous noncopy examples

The attached executable JS certificate independently verifies Paley17 avoidance and both retained embeddings, enumerates every red and blue retained clique of size 1 or 2 and every positive overload for capacities 1,2,5, deduplicates by endpoint set and capacity, and enumerates endpoint covers by cardinality. It independently constructs the short clauses and checks their residual satisfiability by Kosaraju SCC, plus unit propagation with endpoint support. L is empty throughout.

* Example B of SingletonBinaryGap.md (h=t=9): 101 raw positive overload groups, 78 distinct (10 cap 1,42 cap 2,26 cap 5). No cover below size 9 meets the demands. The only size-nine feasible sets are all old or all new endpoints; both satisfy the short clauses. Thus beta_2(empty)=gamma_short(empty)=9. This certifies the full binary amplification over singleton cost 6 using local smaller Ramsey capacities, without needing an implication SAT test for any of the 43758 size-eight covers.
* Example A of ShortDeficiency.md (h=t=11): 63 raw positive overload groups, 55 distinct (6 cap 1,26 cap 2,23 cap 5). The minimum capacity-cover cost is 9, with exactly 32 covers. All 32 are short-unsatisfiable. Of these, 28 are refuted by two forced singleton literals and one binary clause (one total binary implication step); the other four require two binary steps in the unit-propagation search and admit four-endpoint contradiction supports. The previous explicit cover of all old endpoints except e=13 costs 10 and admits a short paint; the SCC test independently verifies that cover. Hence

    beta_2(empty)=9 < gamma_short(empty)=10 < gamma_full(empty)=11.  (76)

This is an exact strictness example: local mixed-core occupancy alone does not characterize the short constraint system even on actual maximum-order noncopy replacements. Conversely Example B shows it can recover the entire matching deficit. The bounded unit-propagation certificates pinpoint the extra nonlocal obstruction in Example A. A separate Python enumeration gave the same group counts, minimum covers and exact A short obstruction before running the committed JS.

## 3. Separated-scale implication and frontier

For a,b<=3 each endpoint group has at most twice its per-side capacity, hence at most ten endpoints. All (75) demands are bounded-support constraints. A maximal collection of disjoint overloaded subsets of size R(a,b)<=6 gives a vertex cover of the hypergraph generated by THESE bounded supports by taking their union. If its maximum matching number is p, that cover has size <=6p, and any endpoint cover requires >=p. Thus beta_2(L)<=nu(L)+6p (take a minimum vertex cover of L, plus the local hypergraph cover). A large beta_2 beyond nu(L) forces many disjoint local Ramsey-overload supports. But gamma_short can be larger than beta_2; (76) explicitly demonstrates the residual nonlocal issue. Need control of both bounded overload support packing and propagated forced-literal contradictions at separated scales. Neither local packing nor gamma_short controls all long clauses. No proof of the full limit or value.

The earlier ShortDeficiency draft passed pinned run 47435696347 with 20 declaration audits across five modules (3 new), zero Lean warnings/errors and only allowed axioms. Its exact source is promoted in the preceding commit. The new group-capacity Lean draft uses the checked Support declarations (the pinned run matches source hash 69eb6126db0a175f54b4f768bd8c413cd1119aaa4bff7de024d2cd0a5d53c1f6). Foundational receipts and source Git blobs for cloning, deletion, common neighborhood, Ramsey bounds, coupled moments, Support and MixedPins were fetched at d45b2f8ffa88cc05058187950561233685470ed0; recorded SHA-256 values agree with STATE. No independent subagent was exposed. The new draft is not certified until its own pinned check passes. No parent checker or submission.
