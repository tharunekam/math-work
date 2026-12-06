# Budget-sixteen hereditary screen through seven defects

For a putative 14-point five-cover with exactly eleven omitted PG triples and at most 69 total triples, the previous three joint cap exclusions imply at most 16 noncollinear old extras. Every subset D of the omitted PG triples must have its old five-row relaxation coverable by at most 16 extras: a residual old five-set is one for which all contained PG triples belong to D. Enlarging D only adds rows. All unknowns must be retained.

## Executed classification

The previous six-defect source, Git blob 2b5d47ae5b99c67b7e95f35053d0c931cb3b7f16 (SHA-256 c0a793e911aeebc7210b4122e921396a22e8ede7abffb5caed34f0c8b91814e8), was transcribed and verified byte-for-byte via its Git blob and SHA-256 before execution. The budget-16 run uses the same complete six-subset orbit marking and sound capped DFS as the budget-15 run.

Actual six-defect final stdout line:
```
budget=16 limit=10000 classes=4178 total=20358520 excluded=852 feasible=2046 unknown=1280 exlabels=4133376 flabels=9953034 ulabels=6272110 nodes=20469292
```

The new seven-budget16.cpp takes the complete retained six-roster stdout, independently expands its orbit classes, verifies each seed and orbit size and the total labelled count, and keeps both feasible and unknown. To classify seven-defect extensions, extend every retained six representative by every omitted index. A feasible seven-mask has every six deletion in the retained six roster; by projective symmetry some image is one of the tested extensions. If an extension passes this necessary condition, mark its entire orbit before the old-row screen. Every prior-tested mask is skipped only if that orbit was already processed. The hereditary filter is invariant under the projectivities. The old-row screen uses the unchanged projection dominance, top-gain, disjoint-row packing, and complete row branching from six-budget, except that an excessively wide row set is conservatively unknown (none occurred). The node cap returns unknown and never excludes. Thus the retained seven roster covers every seven-subset of any feasible eleven-mask.

Actual seven-defect final stdout line:
```
size=7 budget=16 limit=1000 predecessor_classes=3326 predecessor_labelled=16225144 classes=12275 labelled=63989016 attempts=152996 already=81121 rejected=59600 excluded=2 feasible=217 unknown=12056 exlabels=4680 flabels=969696 ulabels=63014640 nodes=12136242 max_rows=84 wide_unknown=0
```

Hence 12,273 seven-defect classes representing 63,984,336 labelled masks remain, including 12,056 unknown classes. This is a necessary-condition reduction, not an eleven-defect exclusion. The old-row cutoff is deliberately low to prevent a large computation from incorrectly being called complete; stronger dual certificates or a different search are needed.

## Reproduction and observed receipts

Compiler: g++ (Debian 14.2.0-19) 14.2.0.
Compile commands: g++ -O3 -march=native -std=c++17 six-budget.cpp -o six-budget; g++ -O3 -march=native -std=c++17 seven-budget16.cpp -o seven-budget16. Both compile exits 0.
Execution commands: timeout 100 ./six-budget 16 10000 > six16.stdout 2>six16.stderr; timeout 100 ./seven-budget16 16 1000 six16.stdout > seven16.stdout 2>seven16.stderr. Both execution exits 0. Both stderr files were empty.
Seven source Git blob 5b7edca46c6c2de57eb6600b403e56c9f7ab27f5, SHA-256 df457d3f4d00883ed329ec93ae21d14cfc408d177a8dc8172ea23eeab017ee97. The committed source was read back and matched the executed blob.
Six full stdout: 3327 lines, 174163 bytes, Git blob b739e4a111df9b217cbfd8f01c42419b4f97a35e, SHA-256 0c5a209dc4d1815034bb8a02c5f77a9877335eaa3ecb1a86c304854a55e1b896.
Seven full stdout: 12274 lines, 658433 bytes, Git blob 4f2bd459940b8edd95dd92f64c804c1cc2acb27b, SHA-256 5ba934f5cf48734445d8263fd1cb128ebbee680a17d4ad405ab6cb4a54e08f3b.
Empty stderr SHA-256 e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855.
Full stdout bytes were preserved as local run attachments; this repository note currently contains their actual final lines and full hashes, not the complete compressed archives. The two exact sources and commands reproduce the rosters; do not use this note as a claim of full remote raw-stream archival.
