# Reconstructing the H4 proof from unit reasons

The 199,904-byte packet contains the initial geometric clause subset and an arithmetic-coded resolution graph. A fresh decoder recovered 11,470 learned clauses, ending in the empty clause. The C LRAT checker accepted the resulting trace against the complete 35,751-clause H4 formula. Lean verification is pending.

For each learned clause, the stream identifies a conflict among the previously available clauses. Visit its literals in increasing order using depth-first search. On the first visit to a literal, the stream supplies either a terminal flag or the ID of a reason clause containing the complementary literal. Recurse into the other literals of each reason. The set of terminal literals is the learned clause. Postorder visits to the reasons followed by the starting conflict produce an ordered unit-propagation certificate. The decoder detects cyclic reason graphs and reuses completed vertices. The independent LRAT checker verifies every reconstructed inference.

The arithmetic model is separate for each signed literal. It tracks previously observed reason IDs in insertion order and weights them by their frequencies. An escape with weight equal to the number of distinct entries (at least one) selects a fresh reason uniformly from the prior clauses containing the complementary literal, or the terminal flag. The 32-bit arithmetic interval is renormalized one bit at a time. Clause IDs use the order of the retained geometric inputs, followed by the recovered learned clauses. Original variable order determines the traversal, so the decoder can work directly in the original DIMACS coordinates.

| Component | Bytes | SHA-256 |
| --- | ---: | --- |
| Input-subset bitmap | 4,469 | `ba11dd18c27e02e3c0e7e25ab628159d9936cfd0db1ec0184fdb4575ce177c09` |
| Encoded reason graph | 195,435 | `f990e8eb9419ba826fe2e63da3575217c97a9b206fdd670082058972989fa388` |

## Independent replay

From the worker directory, use Python 3 and an absolute path to `lrat-check` built from marijnheule/drat-trim at `2e3b2dc0ecf938addbd779d42877b6ed69d9a985`.

```sh
run=$(mktemp -d)
alt=alternatives/reason-graph
python3 cert/geometric_cnf.py > "$run/original.cnf"
python3 "$alt/decode.py" "$alt/reasons.bin" "$alt/inputs.bin" "$run/original.cnf" "$LRAT_CHECK" "$run/c-replay.json"
```

The decoded trace uses 322,172 reason parents and visits 436,101 distinct signed literals across the learned clauses. Its SHA-256 is `1f91f5a08e2d54b6f369a848c3ee730a0450623ce162cb4808561bdccb5474f3`.

## Regenerate the packet

```sh
base64 -d cert/H4.lrat.gz.b64 > "$run/seed.lrat.gz"
python3 alternatives/local-pools/resolution_chains.py "$run/seed.lrat.gz" "$run/chains.json.gz"
python3 "$alt/input_subset.py" "$run/chains.json.gz" "$run/original.cnf" "$run/inputs.bin"
python3 "$alt/encode.py" "$run/chains.json.gz" "$run/reasons.bin"
cmp "$alt/inputs.bin" "$run/inputs.bin"
cmp "$alt/reasons.bin" "$run/reasons.bin"
```

## Standalone Lean source

Candidate.lean targets the exact canonical H4 theorem. It packs the 9,540 input rules by their kind and combinatorial ranks, then reconstructs their geometric clauses using the original W40 rule language. It decodes the arithmetic stream in 32-bit intervals, traverses the reasons and sorts each stored clause once. Each emitted row and ordered hint sequence passes through the existing sound W93 unit-propagation checker in the proof. All geometric inputs also have to pass the W40 semantic checks. The independently decoded trace passed the C checker and the stock upstream linter accepted the exact theorem signature. Lean kernel verification is pending.

The source is 509,284 bytes, with SHA-256 `427ddb51ac7f856638f99b0b2bfdc8b1cba2ee3ab1c7ddd566339cd8b9bff227`. From the worker directory, regenerate and independently check the exact source using the archived variable-guide source as the semantic template.

```sh
python3 "$alt/build.py" alternatives/variable-guide/Candidate.lean "$alt/reasons.bin" "$alt/inputs.bin" "$run/Candidate.lean"
cmp "$alt/Candidate.lean" "$run/Candidate.lean"
python3 "$alt/audit_source.py" "$run/Candidate.lean" "$run/original.cnf" "$LRAT_CHECK" "$run/source-replay.json"
```
