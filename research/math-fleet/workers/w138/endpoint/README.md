# Endpoint re-insertion on the W138 seven-pin instance

Remove vertex 0 and label the remaining vertices 1 through 15. For removal of vertex 15, reverse the 16 labels and preserve the colors before applying the same formulas. Every old model must satisfy the seven pins, all packet inequalities, the two forbidden monochromatic sizes, and the absence of both kinds of joined pair. Endpoints may have overlapping interior arms.

Write U(i,j) for the sign of (0,i,j). For each old triple i<j<k, its true sign forces U(i,j) ≤ U(i,k) ≤ U(j,k). Its false sign forces the reverse chain. This is the packet condition on (0,i,j,k).

Each old true four-chain beginning at (i,j) forces U(i,j) false. Each old false five-chain beginning at (i,j) forces U(i,j) true. Only these chains can become a forbidden new monochromatic set. The chain criterion follows from packet monotonicity, and check-witnesses.mjs tests monochromaticity using every triple independently.

Any joined pair involving the missing minimum must start at 0. For a fixed other endpoint h, old signs g(x,y,h)=true and g(u,v,h)=false yield the implication U(x,y) → U(u,v), since otherwise the two four-chains join. When g(u,v,w)=g(v,w,h)=false, every x<h yields U(x,h) → U(u,v), since otherwise a true three-chain and false five-chain join. These implications, the packet implications, and the two kinds of unit constraints encode every new violation. If the positive false-five hypothesis persists in the old model, any extension of these constraints satisfies that positive hypothesis too.

Thus an endpoint sign assignment exists exactly when the forward closure of the forced true pairs misses the forced false pairs. A shortest path gives a concrete impossibility witness. The attached five 455-bit orientations are independently checked by `node check-witnesses.mjs`. They include a left-deletion example needing a packet followed by a joined-four implication, with no packet-only contradiction, and a right-deletion example needing a joined-four implication. No assumptions about distinct interiors enter the check.

## Numerical bounds and verification status

Enumeration projected old colorings to *only* the pair of forced-true and forced-false masks on 105 possible new signs. A Boolean indicator for each old monochromatic arm was linked in both directions to the conjunction of its adjacent signs. The disjunction of each family with the same starting pair was linked in both directions to the relevant mask bit. After each model the exact 210-bit projection was blocked. Every returned model was scanned independently for all old packets, old fully monochromatic sets, and joined pairs, and both 105-bit masks were recomputed.

At least 128 distinct such projections were found for each endpoint after 40.6472 and 43.3541 seconds respectively. These are lower bounds. The first 128 on each side all have a direct unit clash. The attached model series separately exhibits disjoint unit masks. Distinct syntactic constraints may imply the same unsatisfiable Boolean function. This enumeration is no count of equivalence classes of Boolean functions.

A bounded reachability SAT encoding introduced marker levels 0, 1 and 2 and a pair of auxiliary markers at each common upper endpoint h for the joined-four and joined-three/five edges. A valid coloring avoiding the first two levels of conflict would yield a model by labeling each level with its actual reachable pairs. Conversely a choice of marker sets satisfying the forward clauses contains that closure. Both endpoint instances with an old positive false five were UNSAT at depth 2 (7.6754 and 8.1495 seconds). At depth 1 both were SAT and the resulting orientations were independently checked to have shortest path 2. Forbidding every old false five in the other old constraints was itself UNSAT on both sides (0.165 and 0.309 seconds). The unconditional depth-two verification below also proves the existence of an old false five. Without a forced true unit its level-zero marker set could be empty and no conflict would occur. This implication covers the original problem even when its chosen positive witness includes the missing endpoint.

## Independently replayed unconditional upper bound

The compact encoding has 1,355 variables and 38,416 input clauses on each side. It omits the positive-old-five assumption. A true four-arm forces a terminal marker and a false five-arm forces an initial marker. Each packet edge and joined edge propagates reachability to the next layer, with the two types of joined implications factored via markers for each h. A terminal marker is incompatible with the corresponding layer-two marker. Actual reachable sets supply assignments whenever the shortest conflicting path is longer than two, so the one-way clauses suffice.

Both generated CNFs have a positive LRAT derivation of the empty clause. The independent Python verifier starts with the negation of each needed learned clause and follows its ordered references by unit propagation until an actual conflict. It checks literal assignments, presence and ordering of hints, and verifies the transitive dependency cone of the final empty clause. The left derivation uses 10,124 learned clauses and 314,977 hints. The right uses 11,984 and 384,854. Both compressed traces and uncompressed SHA-256 receipts accompany this document. The finite certificates have been replayed externally. The canonical 16-point theorem remains subject to the separate Lean workflow.

Reproduce in this directory with Node, Python and gzip.

```sh
for endpoint in 0 15
do
  node formula.mjs "$endpoint" 2 distance "compact-$endpoint.cnf"
  gzip -dc "compact-$endpoint.lrat.gz" > "compact-$endpoint.lrat"
  python3 check_positive_lrat.py "compact-$endpoint"
done
node check-witnesses.mjs
```

Two depth-one SAT witnesses, one at each endpoint, make the bound sharp. The five stored witnesses also exhibit both joined edge types. The compressed proof traces occupy 823,878 and 1,000,319 bytes. Each is larger than the current direct 16-point candidate.

The original direct canonical H1 and all proposed parent/child check statuses are tracked separately. This packet has no effect on upstream claims or submission status.

## Reproduced unit-mask census

The archived census now contains 256 pairwise distinct forced-sign-mask projections for each endpoint. For each side, masks-*.jsonl records 128 projections from the unrestricted instance, and disjoint-*.jsonl records 128 more after adding clauses forcing the two masks to be disjoint. Both tables were checked together for pairwise distinctness. Each entry contains all 455 old triple signs and 210 unary projection bits. The independent all-triples validator checks all seven pins, all old packets, every relevant monochromatic set and joined pair, recreates both masks and measures the shortest conflict path.

The first 128 on each side all have an immediate unit clash. In the second group every example has a shortest path of one edge. For 11 left examples and 69 right examples no packet-only path exists at any length, so a joined implication is needed. The other 117 left and 59 right examples admit a one-edge packet contradiction. The separate distance-two examples above show why the one-edge bound is insufficient globally. Enumeration was stopped at 128 per group; counts are lower bounds.

Run the independent verification with:

```sh
python3 check_unit_masks.py masks-0.jsonl disjoint-0.jsonl masks-15.jsonl disjoint-15.jsonl
```

To regenerate a group, use `python3 enumerate_units.py --omitted 0 --solver /path/to/cadical --out masks-0.jsonl`. Pass `--disjoint` for the restricted group and `--omitted 15` for the right endpoint. Each summary records elapsed time and the base clause counts.
