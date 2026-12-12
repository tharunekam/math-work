# Fixed V5 diagnostic translator

`translate-diagnostic-v5.mjs` is read-only and binds exactly to candidate SHA-256 `8cc124a28e2ef4de67c9d5429cc495a1ce8103540b3d7a077b4e908a02580241`.

## Usage

```sh
node translate-diagnostic-v5.mjs --line 6542 --column 12
node translate-diagnostic-v5.mjs --log compiler.log --guard-lines 127 --guard-after 2
node translate-diagnostic-v5.mjs --diagnostics-json parsed-diagnostics.json --errors-only
```

With no line/log/JSON option, it reads compiler output from stdin. `--inputs DIR` selects the original source directory; the default is `../originals`, falling back to `inputs`. `--candidate FILE` accepts an identical unguarded V5 copy. `--full-lines` disables context preview truncation.

The stock checker inserts a guard after imports. For raw compiled-file positions, provide its actual line count with `--guard-lines`; positions within that guard receive a separate origin label. Parsed diagnostic objects can supply `guard_inserted_lines` and `guard_insertion_after_line`. An existing `candidate_pos` is used directly and is never offset again. Raw Lean diagnostic arrays with `pos`, or objects containing a `diagnostics` array, are accepted.

## Provenance

Before reporting, the translator reconstructs V5 from immutable original source hashes and the final manifest, then verifies all 10,958 candidate lines byte for byte. It accounts for the moved reducer namespace/open lines, all 43 shared aliases including the seven typed receiver wrappers, the cardinality proof change, name shortening, numeric encoding, and whitespace.

Each location includes expanded names, original file and line, the nearest original declaration, surrounding source, and shared-helper reuse information. Original columns are not inferred because shortening changes columns. The decoder, import/header, final assembly, and inserted stock guard have explicit origin labels.

The name maps use own-property checks, so diagnostic words such as `constructor` remain intact. The translator and fixture never invoke Lean, modify the candidate or manifests, or update Git refs.

Verification is recorded in `diagnostic-translator-v5-verification.json`; `v5-diagnostic-fixture.json` exercises moved lines, typed aliases, the changed proof, assembly positions, and inserted-guard positions.
