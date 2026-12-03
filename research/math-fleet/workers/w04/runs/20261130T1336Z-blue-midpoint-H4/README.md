# Blue midpoint, first red 117 or 118, and a red right endpoint

At the pinned main commit `7f73d65f2b8183d5586bd69a1c5c0791d4520ab4`, the exact target is `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H4`. Its registered parent reduction is Git blob `ff267fc434efa0f859a94a8fad21a4bc5b07cc99`.

## Finite proof

For a hypothetical failure, extend the coloring of cells 0 through 216 with a red cell at 217. A blue progression of length 15 in this extended board must lie entirely on the original board. A red triple on the original board is already excluded. A red triple ending at 217 has starting positions 217−2d and 217−d, giving the required witness with 1 ≤ d ≤ 108. Thus a failure would give a 218-cell board containing neither progression. Conversely, such an extended board would restrict to a counterexample on 217 cells. In both cases the first red point p is red and every point from 108 through p−1 is blue.

The CNF has 11,772 clauses forbidding each red triple and 1,590 clauses requiring a red point on each length-15 progression. The additional unit clauses fix p and 217 red and the half-open interval [108,p) blue. Both searches exhausted their trees. A separately implemented replay uses red-pair completion and the blue progressions incident on each changed cell. It validates the same proof objects without using the producer's CNF, branch scores, or unit-clause reasons.

| p | Initial units | Splits | Contradiction leaves | Maximum depth | SHA-256 of the preorder certificate |
|---|---:|---:|---:|---:|---|
| 117 | 11 | 2,420,963 | 2,420,964 | 39 | `1c8887379a5d3c1cbcd860a16f089bff57b39c600b9516ca862e738fba7a434f` |
| 118 | 12 | 1,639,498 | 1,639,499 | 36 | `016c0fbe8258450335f328cd3030c24033d83fb5930a9ff780b5bccbf0636be4` |

Each byte represents a split variable numbered 1 through 218. Red comes first, then blue. The verifier requires a Boolean contradiction at every leaf, an unresolved point at every split, and exact end of input. The stream is deterministic. The accompanying receipts bind both complete streams by SHA-256. Reproduce using a C++17 compiler.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -pedantic refute.cpp -o refute
g++ -std=c++17 -O3 -Wall -Wextra -pedantic replay.cpp -o replay
for p in 117 118
do
  ./refute "$p" "p$p.bin"
  ./replay "$p" "p$p.bin"
  sha256sum "p$p.bin"
done
```

## Exact Lean candidate

`H4.candidate.lean` has SHA-256 `701af16c1e8b11d6714bcb875174f8c555810b0ee3a4ce376eda0c18e2096046` and 503,398 bytes. It exports the exact registered `OMA.solution` and uses 1,024 kernel-reflection leaves in a separate shortest-uncovered-row search. `build_candidate.py` reproduces it from `Endpoint.lean` and the canonical proof at PR 118, Git blob `3b7a6bdeaa09318a00f01aa0936ff375394701df`. The generic 218-cell bitmask soundness and arithmetic-progression recognition retain the credit in that file. The endpoint source also gives the reverse implication. Neither C++ executable is trusted by the Lean candidate.

Stock `tools/lint.py` (blob `914bb07844255fbc60d56444be5cb9542ddf0823`) returned exit 0 with the exact target and import in a local staging tree using the pinned official catalog and reduction chain. The official checker on the complete verification checkout, actual Lean elaboration, guard, transitive axiom audit, and PR disposition are pending. Its proof elaboration limit is 1,800 seconds. No new acceptance is recorded here.
