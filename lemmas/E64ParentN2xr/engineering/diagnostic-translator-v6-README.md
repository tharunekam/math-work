# Read-only V6 diagnostic translator

This tool is pinned to `ParentCandidateV6.lean`, SHA-256 `304ac7ccc804ce317f865a99616f6e2b60156774395422b4fb9ccd524122d6b6`. It reconstructs the exact candidate from immutable original sources, the 43 shared-helper plan, counted proof repairs, shortened names and the V6 packed manifest. It checks all 10,958 source lines before reporting any location. This is source provenance verification, not Lean compilation or parent acceptance.

The tool expands the 906 short identifiers, reports the corresponding original source line and nearest original declaration, and identifies generated aliases and decoder/assembly lines. Original columns are not claimed because names and whitespace changed. Counted V6 repairs preserve line counts; the original source locations remain exact.

From the repository root:

```sh
node lemmas/E64ParentN2xr/engineering/translate-diagnostic-v6.mjs --line 2463 --column 24
node lemmas/E64ParentN2xr/engineering/translate-diagnostic-v6.mjs --log compiler.log --guard-lines 127
node lemmas/E64ParentN2xr/engineering/translate-diagnostic-v6.mjs --diagnostics-json parsed-stock.json --errors-only
```

`--diagnostics-json` accepts a raw Lean diagnostic array, an object with a `diagnostics` array, or the stock parser's `records` array containing `message` and `source_pos`. If a parsed artifact supplies a candidate binding, it must match the V6 snapshot. Precomputed source positions take priority over the optional guard offset, and observed guard metadata is read from the parser output. Raw compiler logs need the observed guard offset supplied explicitly; do not assume a future stock guard is always 127 lines. `--inputs DIR` selects exact originals, and `--full-lines` disables the default long-line preview limit.

The tool only reads files. It does not edit the candidate or generator, invoke Lean, mutate Git refs, or launch workflows.
