# Disjoint left-word census

The eight manifest chunks partition the complete 8,281,508-word population-21 census. For each part, the search enumerates the facing 20-point words, tests the two physical directional constraints against the same left word, and supplies a two-against-two progression on each surviving pair.

The 20-point projection can overlap between chunks. The pairs are disjoint because their left word belongs to exactly one input chunk. The aggregate verifier checks the ordered row endpoints, input hash, source hashes, all 29 witness totals, and the known complete forward-match count. It also reproduces the independently computed 167,486 physical pairs on the first 65,536 borders.

```sh
python3 run.py ../../population21 checked 0 65536
python3 run.py ../../population21 checked 0 4194304
```

Both commands checkpoint each completed input part. The optional `--part` chooses one of the eight independent parts. The hosted workflow recombines only a complete set of eight clean receipts.

The earlier full local indexes exited with signal 9 before a complete result. Their partial diagnostics are retained with the prior join. Splitting by left input reduces the stored catalogue to at most 1,048,576 words per run. The ordinary Lean coverage proof remains a separate open obligation.
