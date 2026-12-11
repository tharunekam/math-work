# Fixed V4 diagnostic translator

`translate-diagnostic-v4.mjs` reads the pinned V4 candidate, original sources and existing manifests. It reconstructs every candidate line before reporting provenance and does not invoke Lean or write to those files.

```sh
node translate-diagnostic-v4.mjs --line 9709 --column 12
node translate-diagnostic-v4.mjs --log compiler.log
```

For streamed diagnostics, omit both options and send the compiler output on stdin. `--inputs DIR` selects the original source directory; the default is `../originals`, falling back to `inputs`. `--candidate FILE` selects an identical V4 copy. `--full-lines` disables the 1,600-character context preview limit.

Output includes expanded short identifiers, the original source path and line, the nearest original declaration, nearby original text, and shared-helper reuse information. The original column is not inferred because shortening changes columns. Import, decoder, and final assembly lines receive explicit origin labels.

The translator requires candidate SHA-256 `f6dfd8ac109ea14782ba766d6bf120f7d70d8897e207351bd3509989550263a1`; other revisions are rejected rather than assigned misleading source positions.

Verification: all 10,958 output lines match exact reconstruction, all 906 renamed/special identifiers have inverse labels, and sampled ordinary, shared-alias, and assembly locations map correctly. See `diagnostic-translator-verification.json`.
