# Sharp nonfork-hole minima on the 273–275 fifteen-colour ordinary strata

An admissible orientation has no opposing arcs, and the destinations of every source form an independent set in its ordinary link. A nonfork hole is a missing ordinary triple whose three vertices contain no vertex directing towards the other two. Its status is unchanged on induced subsets. On fifteen vertices, h=455−E−Σᵢ binomial(dᵢ,2).

| E | Ordinary types | Minimum h | Types attaining the minimum | All labelled minimizing orientations | Arcs in each |
| --- | --- | --- | --- | --- | --- |
| 273 | 23,712 | 27 | 105 | 225 | 76 |
| 274 | 280 | 30 | 108 | 7,223 | 75 |
| 275 | 8 | 30 | 8 | 283 | 75 |

Two independent searches produce the same complete set of ordinary types at each threshold and confirm that the preceding threshold is empty. The first enumerates maximal cliques in the complement of each ordinary link. The second computes maximum independent destination rows by include/exclude recurrence. Both assign disallowed directions when currently maximal rows contain an opposite pair. The full orientation enumerator then partitions all solutions by excluded or required directed bits. Once a set of maximal rows passes the constraints, all other possibilities are partitioned by the first bit where they differ. The final verifier tests every emitted word against the underlying ordinary graph, independently recounts forks, checks the tetrahedron condition and detects duplicates.

Thus at most 26 nonfork holes imply at most 272 ordinary triples on fifteen colours, using the previously established maximum of 275. With 334 ordinary triples on sixteen colours, 89 arcs force at least 205 forks and at most 21 holes, while 88 arcs force at least 200 forks and at most 26 holes. Both cases therefore have no fifteen-subset above E272. Some fifteen-subset has at least ceil(13·334/16)=272 ordinary triples by deletion averaging. The sixteen ordinary degrees are at least 62 and their sum exceeds 16·62 by ten, so at least six deletions attain 272.

The 225 minimizing E273 orientations are exactly the 225 previously found maximal-arc assignments. For E274 the checker identifies 1,442 complete tripartite rows and 1,060 rows with blank graph K4 ⊔ K5 ⊔ (K6 minus one edge). The remaining 4,721 have other support. All 283 E275 orientations have blank graph K5 ⊔ K5 ⊔ K5.

## Reproduce

Supply ordinary273.txt, ordinary274.txt and ordinary275.txt from the fifteen-colour predecessor rosters. Run:

```sh
python verify.py INPUT_ROSTERS > replay.json
cmp replay.json sharp-receipt.json
```

Use `--outputs DIRECTORY` to retain all row files. Each ordinary input and each orientation output has a SHA-256 digest in the receipt. Each orientation file line begins with its zero-based index into the corresponding threshold parent file, followed by fifteen decimal direction masks.
