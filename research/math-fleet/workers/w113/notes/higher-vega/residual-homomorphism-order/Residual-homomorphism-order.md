# The homomorphism order of the 108 remaining original Vega16 supports

There are 15 equivalence classes under mutual graph homomorphism. Explicit surjective homomorphisms carry 20 supports into the 12-vertex graph induced by mask 22526 and 25 others into the 12-vertex graph induced by mask 24542. This accounts for all fifteen inclusion-minimal remaining supports and thirty larger ones. A normalized sparse-half theorem on both targets would therefore prove the result for 65,473 of the 65,536 supports, leaving 63. The previous 65,428 domains have a different, already registered justification. This packet provides the actual maps used for that implication.

For a map f, consolidate source capacities w by taking W(a) = sum of w(v) over v with f(v)=a. Given a target half t with 0≤t≤W, put s(v)=w(v)t(f(v))/W(f(v)) on a positive-mass fibre and zero on a zero-mass fibre. Summing s on each fibre gives exactly t(a), proving the capacity and half-mass requirements, including vanishing weights. An original edge maps to distinct adjacent target vertices. Completeness between fibres gives an upper bound for the original unordered edge cost, by nonnegativity. Summing the resulting products t(a)t(b) over target edges gives the selected target's unordered cost. All 45 stored maps are onto their specified 12 sites, so a strictly positive source on its named support gives strictly positive consolidated weight on each target site.

The 108-by-108 table uses the canonical physical labels 0 through 15. Entry cells[i][j] is null when the induced source on supports[i] does not map to the induced target on supports[j]. Each other entry gives the target of every source site as a hexadecimal digit indexed by the physical vertex label. A dash denotes a site outside the source support. Its nodes entry records the original arc-consistency search size. All 4,633 explicit maps preserve every actual source edge. An independent forward-only exhaustive search on all 225 representative pairs (602,483 nodes), plus positive maps in both directions between every support and its representative, verifies all 7,031 negatives and the full equivalence order. The verifier reconstructs the 41 physical edges directly from the definition and checks the provenance of the prior residual census.

| Representative | Sites | Edges | Equivalent physical supports | Supports mapping here | Immediate lower representatives |
|---:|---:|---:|---:|---:|---|
| 22015 | 12 | 23 | 4 | 4 | None |
| 22526 | 12 | 24 | 16 | 20 | 22015 |
| 24542 | 12 | 24 | 20 | 25 | 56286 |
| 24543 | 13 | 28 | 24 | 79 | 22526, 24542, 30207, 56287 |
| 24575 | 14 | 33 | 4 | 84 | 24543, 56319 |
| 30207 | 13 | 27 | 4 | 8 | 22015 |
| 32731 | 13 | 28 | 10 | 35 | 24542 |
| 32735 | 14 | 32 | 4 | 93 | 24543, 32731 |
| 32767 | 15 | 37 | 2 | 100 | 24575, 32735 |
| 56286 | 12 | 22 | 5 | 5 | None |
| 56287 | 13 | 26 | 6 | 11 | 56286 |
| 56319 | 14 | 31 | 1 | 12 | 56287 |
| 65499 | 14 | 32 | 5 | 40 | 32731 |
| 65503 | 15 | 36 | 2 | 100 | 32735, 65499 |
| 65535 | 16 | 41 | 1 | 108 | 32767, 65503 |

The two 15-site representatives together receive all 107 proper supports. Only the full support remains outside their union. These are further conditional reductions. The 15 selected representatives themselves are cores. If a proper endomorphic image of a representative existed, its induced physical subgraph would be equivalent to the representative. It cannot belong to one of the earlier solved homomorphism domains, since composition would place the representative in the same earlier domain. The complete residual table would then contain an equivalent representative of smaller order, contrary to the displayed minima.

Reproduce with `node replay.mjs` in this directory, with `../bispo-domains/bispo-domains.json` present. The immutable source of that prerequisite is 831dc7399ede1c473187db5a8b3677fd910c0d06. The expected receipt is in replay.json.
