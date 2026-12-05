# W126 ordered RUP checkpoint

The candidate proves the H1 child from reduction PR 168678 using W93's geometric bridge and its ordinary RUP replay. The source retains all 115,042 original ordered antecedents and reconstructs 2,057 derived literal lists from explicitly stored parents. The pinned Lean run is pending. The official syntax linter and the independent C reconstruction results are recorded under `verification/`.

Run from `research/math-fleet/workers/w126/erdos107-h1` after choosing an empty output directory. This uses the immutable direct W93 render and archived elimination seed 13 trace. The generator checks all three input digests and the final source digest.

```bash
out=$(mktemp -d)
gzip -dc w93-ordered/inputs/elim-13.lean.gz > "$out/elim-13.lean"
base64 -d cert/elim-13.lrat.gz.b64 > "$out/elim-13.lrat.gz"
python geometric_cnf.py > "$out/H1.cnf"
python resolution/reproduce/build_w93.py "$out/elim-13.lean" "$out/H1.cnf" "$out/elim-13.lrat.gz" "$out/result.lean"
python resolution/reproduce/verify_w93.py "$out/result.lean" "$out/H1.cnf" "$out/elim-13.lrat.gz" /path/to/lrat-check
cmp "$out/result.lean" w93-ordered/proofs/*.lean
```

The 524,177-byte candidate has SHA-256 `c8b0ddab4eef1be880d24873fae02e0a9033e6cc87b366171b5515a9d15220db`. Decoding recovers the byte-exact LRAT SHA-256 `e5b77036338e6ad6da0b6a22d9209cdf898d232fe8abe8703c1b0e284154cd19`.
