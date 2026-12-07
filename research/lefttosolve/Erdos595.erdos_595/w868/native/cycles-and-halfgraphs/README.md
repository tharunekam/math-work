# Pinned native replay of the Erdős 595 cycle and half-graph results

This packet checks 13 ordinary Lean modules and 41 named declarations. The target results are the equivalence between the original existence problem and monochromatic finite triangle 2-cycles, induced half-graph extraction from a ladder, a shift-graph cover from countable local coordinates, the Hilbert-space obstruction, and the retained-link packing theorem. The topological theorem that supplies a ladder from a hypothetical witness has a written proof. A solution of the original existence problem remains open.

The source checkout is `2ace4b1e3e36dbf58197f18b5c6e5ba9ede0e8ba`, the canonical catalogue checkout is `5b4bee70a075a4f1dba88a9b869aadbfa67777b7`, and formal-conjectures is `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The manifest records each source digest, the exact dependency lock, the Lean 4.33.1 commit and the complete list of expected axiom reports. The checker compiles the real formal-conjectures statement before processing the worker modules.

With the three preloaded checkouts placed as described in [the native replay instructions](../online-reformulations/README.md), run this command from the directory containing this manifest.

```sh
python3 -u ../online-reformulations/replay.py /absolute/path/to/job --manifest manifest.json
```

The hosted workflow uses the same launcher with the canonical cache download enabled. Read the per-module output and the actual job exit before recording a native pass. Browser receipts on the worker branch identify the separate compiler versions used for supplemental verification.
