# Complete independent replay of the guarded batches

The exact published GraphMemoData.lean source was reconstructed into its two original byte streams. A separate V8 implementation of RowClasses, NeighborBundles, the three target-pruning depths, and the sequential guard checked the entire graph derivation.

All 169,648 graph nodes agree with the original explicit trace, whose SHA-256 is 40b6ee7cb3397112050cefe96fe0fa5a730b5d1e456dbb5f8a1d328ddd944b1b. The replay checked every one of the 10,674 postorder references against previously completed graphs, including all 4,233,059 adjacency entries. The retained mask names exactly the 9,944 required completed boards.

The root begins with two isolated marked labels. Every later ordinary pivot satisfied marksReady. The maximum visit depth was 20. The final packed cursor is 186528929344327119 and all original advice and reference bytes were consumed.

The original V8 run took 18.126 seconds and made 106,326,741 calls to the targeted path traversal. This is a numerical replay. The full Lean ground computation and the canonical registered checker remain required.

Run the independent reconstruction with Node.js and the exact archived data source.

```sh
node run_guarded.mjs GraphMemoData.lean guarded-replay.json
```

The reconstruction wrapper verifies the exact function-source and input-source SHA-256 values before execution and checks all three resulting original stream and trace hashes.
