# Exact triangle-cover number of the five-coordinate graph

`W868.FiveWordRamsey.sharp_palette_gap` proves three assertions for the same explicit graph on finitely supported ternary sequences. The graph contains no four-clique. It admits a countable cover by triangle-free subgraphs. Every edge-colouring from a finite palette has a monochromatic triangle.

`SharpPaletteReplay.lean` is the self-contained strict-checker input, including the exact definition of `Erdos595.IsCountableUnionOfTriangleFree`. With the recorded Mathlib compiler active, run `lake env lean SharpPaletteReplay.lean`. The sibling receipt identifies the original module sources by SHA-256. The `native` directory records the 4.33.1 kernel runs for the finite tetrahedron certificate. The [proof on paper](../FiveWordFiniteRamsey.md) explains how a minimal idempotent in the ultrafilter semigroup furnishes the finite-colouring lower bound.
