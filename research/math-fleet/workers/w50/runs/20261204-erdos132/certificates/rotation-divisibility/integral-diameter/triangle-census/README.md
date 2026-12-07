# Reproducing the matching-diameter census

Run the following commands with Node from this directory. The scripts require only Node's standard library. Each command's JSON must match its checked-in receipt.

```sh
node check-phase-grid.mjs > phase-grid.replayed.json
diff -u phase-grid.json phase-grid.replayed.json
node check-cyclotomic-sites.mjs > unit-sites.replayed.json
diff -u unit-sites.json unit-sites.replayed.json
node check-candidate-cliques.mjs > cliques.replayed.json
diff -u cliques.json cliques.replayed.json
```

The three receipts bind 189,144 exact phase tests, 37 surviving extra sites, and all 1902 possible integral-reciprocal cliques in the common field Q(ζ₁₂₀). The independently authored worker census at 3cc9b4ce4be76863f33687d9a6707db49f8f2c5c agrees on the 37 sites, all 666 pair tests, 288 allowed edges, all clique counts, and every rare-distance minimum. See matching-diameter-theorem.md for the proof, hypotheses, and kernel-verification scope.
