# Four disjoint external planes on a 122-block direction packing

Five orbits of thirteen directions each and one fixed direction carry a partial six-block design. All 52 projected secants of the two specified disjoint STS(13) projections are preserved. The mixed search seeded from the frozen ten-row base varies individual unconstrained additional blocks while preserving its nine complete cyclic orbits. Its 124-row snapshot has just four conflicting pairs of rows. The exact vertex-cover extraction deletes rows 118 and 119 (zero-based). The 122 retained rows give 1,830 distinct direction pairs of 2,145. Exhaustively enumerating all six-cliques on the nine-orbit complement gives 91 candidates; the maximum number that can be added while keeping all 117 cyclic rows is five. The bound follows by coloring in the compatibility-graph maximum-clique search.

The independent incidence checker validates 2,506 triples on 133 points with 7,518 distinct pairs. Its 122 root planes and four mutually disjoint external planes pass all 32,760 noncollinear triple hull checks and all 32,760 line/off-line-point parallelism checks. The 1,260 uncovered ambient pairs remain to be supplied.

Run in this directory with Python 3.

```sh
python3 -B extract.py first122-input.txt rows.txt > selection.txt
cmp selection.txt first122-selection.txt
cmp rows.txt model122/directions.txt
python3 -B maximum.py rows.txt maximum-rows.txt
python3 -B build.py rows.txt rooted-templates.json rebuilt --materialized
python3 -B verify.py rebuilt > rebuilt/receipt.json
diff -r rebuilt model122
```

The source snapshot and materialized incidence tables constitute the witness. The stochastic search is included as provenance.
