# Exact finite sphere enumeration through the central quotient

For every tested modulus, `quotient_layers.cpp` counts word lengths in the quotient of `SL(2, Z/n)` by its two scalar signs. It reconstructs each original sphere from its quotient sphere and the two fibers of translations in the exact lift formula. The arrays `translation_counts` and `rotated_translation_counts` record those fiber counts at each projected distance. [Lift formula](../theory/STRUCTURE.md)

A state consists of a primitive column pair `(a,c)` up to simultaneous sign and a residue `t mod n`. Choose `u*a+v*c=1 mod n`. The matrix's second column is `(-v+t*a,u+t*c)`. Rotation exchanges columns and negates the old first column. Translations increment or decrement `t`. Every BFS layer uses three fixed-size bitmaps shared between the seen set and the two frontiers. For a quotient of size `Q` the three bitmaps use exactly `24 ceil(Q/64)` bytes. Primitive-column lookups and the layer counts use additional memory.

The preserved crosscheck compares every reconstructed sphere for moduli 3 through 200 with the two previously generated full-group tables. Modulus 2 has trivial sign kernel and lies outside this implementation. The extension covers 201 through 256 and the six individually specified large moduli. The computation halts on the first strict rise after an earlier strict fall.

## Reproduction

Use a fresh working directory with these two source files under `quotient/` and the saved `crosscheck-2-43.jsonl` and `exploration-44-200.jsonl` in its parent directory. The runner preserves each completed row immediately and records the source, binary, baseline, and output digests. Build and run from the fresh `quotient/` directory.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -Werror quotient_layers.cpp -o quotient_layers
python3 run_quotient.py
```

For a single modulus, `./quotient_layers 343` writes its complete record to standard output. The batch runner applies a 1 GiB address-space limit to each child. A counterexample appears in the `violation` field and causes the enumerator to exit 2. Any other nonzero exit is a failed calculation. The raw finite results and their bindings are in [crosscheck.jsonl](crosscheck.jsonl), [extension.jsonl](extension.jsonl), and [receipt.json](receipt.json).
