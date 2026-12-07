# Three positive fibre sizes through thirteen occupied sites on both sixteen-site templates

Let the template be Vega16 of index three or the disjointness graph of the sixteen maximal independent sets of the eleven-site Grötzsch graph. On any support of at most thirteen occupied sites, assign nonnegative real weights of total one, with at most three distinct positive weights. There is a genuine half of the weights whose unordered edge energy is at most 1/50. For a finite graph mapping to the template with these positive fibre sizes, there is a set of floor(n/2) vertices spanning at most n²/50 edges.

Each template has 65,399 labeled supports of size at most thirteen, including the empty support in this combinatorial count. The unrestricted-weight results already cover 65,342 of these on Vega16 and 65,219 on the signature graph. This leaves 57 and 180 labeled supports respectively. All 57 Vega supports were checked up to physical graph isomorphism in the [fourteen original calculations](Three-positive-sizes-through-thirteen-sites.md).

On the signature graph the 180 residual supports comprise 65 of size twelve and 115 of size thirteen. A same-cardinality injective homomorphism leaves each occupied fibre size unchanged. Pulling back a half along that bijection preserves its mass and can only decrease its edge energy. The [support census and explicit maps](../capacity-price-cones/pole-certificates/Marked-host-unrestricted-support-census.md) therefore reduce these 180 supports to original Vega cases and five genuinely additional signature graphs. All five have thirteen sites.

| Signature graph support | Unordered partitions into three positive classes | Physical automorphism orbits checked |
|---:|---:|---:|
| 24063 | 261,625 | 261,625 |
| 24559 | 261,625 | 261,625 |
| 31615 | 261,625 | 261,625 |
| 31727 | 261,625 | 131,145 |
| 32747 | 261,625 | 261,625 |

Together the nineteen direct calculations on the two templates checked 3,044,573 physical orbits. Each partitions the positive sites into three nonempty unlabelled classes. Equalities between class weights cover fewer positive values. Zero sites have already been removed before forming the partition. For each partition the verifier reconstructs its feasible real cone from the independent sets. On the cone with independence ratio at most 2/5 it checks the available boxed halves on every extreme ray and proves the quadratic bound throughout using the exact ternary criterion; on the complementary region the weighted independent-set theorem supplies the half. The verifier enumerates unordered partitions and checks the count independently by Burnside's lemma. The [finite transfer argument](Three-positive-sizes-through-thirteen-sites.md) yields the stated integer vertex set.

From this directory, the first command reproduces the five additional physical verifications. The second reconstructs both support classifications, checks the edge-preserving injections, reconstructs the physical graph isomorphisms, and identifies a verified terminal calculation or an unrestricted theorem for every labeled support.

```sh
node verify-supported-three-size.mjs marked24063 marked24559 marked31615 marked31727 marked32747
node verify-positive-support-transfer.mjs 13
```

The complete transfer output is in [both-through-thirteen.json](three-size-supports/both-through-thirteen.json). Per-support packets and independent native outputs are in the same directory. Each full host, with three values across all sixteen sites, has a separate direct calculation.
