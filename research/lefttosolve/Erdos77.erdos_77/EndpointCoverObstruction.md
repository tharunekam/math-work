# Exact endpoint-cover optimization of the short/long obstruction

2026-12-04. New finite characterization continuing (65), not a proof of the parent.

Let Q be the recurrent interface core after excluding L. A set of interface pairs M is a short charge if the short clauses avoiding M admit a satisfying paint. Define

    gamma_short(L) = min_M nu(L union M),

over short charges M subset Q. An endpoint set Z subset E union W covers a pair if either of its endpoints belongs to Z. Let Q_Z be the restriction of Q to pairs not covered by Z.

**Exact endpoint-cover characterization (66).**
    gamma_short(L) = min{|Z| : Z covers L, short formula restricted to Q_Z is satisfiable}.

For one direction take a minimum vertex cover Z of the bipartite graph L union M, of size nu(L union M) by Konig's theorem. Any short clause supported in Q_Z avoids M, so it is satisfied by the short paint. Conversely take a feasible Z and charge every Q pair covered by Z. Its union with L is covered by Z, hence has matching number at most |Z|. The residual formula is exactly the short system on Q_Z. This proves equality without any graph randomness. The optimization is over 2h endpoints, not h^2 variables when |E|=|W|=h. The same argument with all clauses defines gamma_full(L).

**Actual maximum-order consequence (67).** gamma_full(L)=t for every L. Indeed any feasible paint for an all-clause charge extends via the checked core lifting lemma; each mixed witness has a pair in L union M, which by the checked Hall theorem must have matching number t. Conversely charge every core pair or cover all new vertices, and the cost is at most t. In particular, gamma_short(L)<=t. Whenever gamma_short(L)<t, for EVERY minimum short-feasible endpoint cover Z, the compatible killer groups of the surviving long clauses have no independent transversal. Otherwise the exact closure theorem of KillerTransversal gives an all-clause feasible paint on Q_Z, contradicting (67). This separates the two possible obstructions rather than charging all long clauses in advance.

**Contradiction hypergraph (68).** For each pair of directed paths from a literal to its complement and back in the original short implication graph, record the union of the old/new endpoints of the variables along the two paths. The short endpoint optimization (66) is the transversal number of the family consisting of these endpoint supports together with the two-endpoint sets of every L edge. Indeed deleting endpoints deletes exactly the variables they cover, and the implication graph on the surviving literals is the induced subgraph (unit/binary clauses only). The residual graph is contradictory iff an original pair of opposite paths survives. Thus the cover condition is precisely hitting all those supports. It suffices to use simple paths in original self-complementary SCCs. A direct exact branch-and-bound can branch on a residual opposite-path support or an uncovered L edge, and recompute SCCs after every endpoint deletion.

The rectangle geometry yields a size improvement over treating each literal variable as two unrelated endpoints: in a binary rectangle the two variables share an endpoint. The union of interface pairs along both paths is therefore a connected bipartite graph (the two paths share the opposite-literal base variable); if it has r distinct pairs, its endpoint support has size at most r+1. Unit steps add no new pair. If gamma_short(L)=t, fix a minimum cover Z_L of L of size nu(L). Every cover of the surviving contradiction hypergraph together with Z_L is a feasible cover for (66), so its transversal number is at least t-nu(L). If every surviving minimal contradiction support has at most q endpoints, a maximal disjoint family has size at least ceil((t-nu(L))/q): its union hits all supports and has size at most q times its cardinality. These are endpoint-disjoint contradiction certificates, valid independently of any final lifted paint. This is conditional on gamma_short=t and the support bound q; no estimate of q at separated scales is claimed.

## Executed tests and limitations

The companion exact JS function bodies were executed. The endpoint test enumerates all covers of L by increasing cardinality and checks residual short SCC satisfiability, then for every optimal cover solves the exact long killer transversal and checks (67). It covers the previous prefix cases plus three deterministic arbitrary L masks per deletion, and adds 20 size-five Paley17 deletions. The independent synthetic test uses xorshift rather than the previous test's weak low-bit LCG (the latter produced no random unsatisfiable cases), and explicitly verifies SCC localization, pin compatibility, closure overrides and killer transversals against exhaustive assignments.

```json
{
  "C5": {
    "cases": 195,
    "gap": 0,
    "improved": 0,
    "largestDrop": 0,
    "groupCount": 0,
    "checkedCovers": 4140,
    "optimalCovers": 1392,
    "example": null
  },
  "Paley17": {
    "cases": 1105,
    "gap": 0,
    "improved": 0,
    "largestDrop": 0,
    "groupCount": 0,
    "checkedCovers": 61647,
    "optimalCovers": 11136,
    "example": null
  },
  "synthetic": {
    "cases": 500,
    "unsat": 252,
    "strict": 133,
    "pinChecks": 3870,
    "compatible": 1952,
    "transversalChecks": 387,
    "successfulTransversals": 300
  }
}
```

These are finite validation counts, not an asymptotic theorem. The remaining task is to bound the contradiction-hypergraph transversal/packing or the compatible long-conflict load at separated Ramsey scales. The exact endpoint reformulation still requires a genuinely new graph-specific estimate. No explicit value or convergence proof, no upstream parent verdict or PR.
