# Complete bounded two-defect theorem

Both original kernels prove the exact proposition `OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1.H1`. The quantified type appears byte-for-byte in the canonical definition and both final sources; its SHA-256 is `e69766416ed35afac56afeba7641edf8495e636dee8a38920c7316b0544f6460`. The checked proposition covers all finite simple graphs on 3 through 21 vertices, requiring minimum degree 2 everywhere and minimum degree 3 outside a designated set of at most two vertices. Its conclusion is a copy of a cycle of length \(2^k\) for some \(k\geq 2\).

| Argument | Original final source | Checked object SHA-256 | Original final job |
| --- | --- | --- | --- |
| Unrestricted positive-edge enumeration, 121,348 states | `unrestricted/W402Unrestricted.lean` at `4d584f0d3629fd9571ad758e58fe700ba9538775` | `a0007fdb07fda4207e6090881b79ab625f7bf2ad030de01312d718f2afba73ea` | 146114189608 |
| Eight distances, 71,134 states and 1,228,587 extensions | `explicit-final/W402Final.lean` at `f9a0fd62ca5c629e3a09154cf145feeaefa37110` | `60f0cb1b6cc8549a0afc9762713675f23ba2b7ed85a8317ccf4a74ccebca41e3` | 146122107661 |

Both original final axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`. The eight-distance theorem produced the identical checked object on Linux and Windows. Original commands, stdout, artifact hashes and exit codes are under `checker/complete-joins-47603228437/` and `checker/complete-joins-47643556569/`. The proof packages share basic graph definitions and the pinned compiler and Mathlib.

## Reproduction

`two-complete-proofs.json` identifies both immutable source revisions, their generation and checking scripts, the canonical statement and all original input and result archives. `whole-theorems/custody.json` is produced after independently checking all 17 original ZIPs and reading the final source and axiom receipts. Its original graph certificate, artifact 15957262621, contains both `status.json` and `certificate.json.gz`. The unrestricted checker verifies its SHA-256, every reachable row, the exact source bytes, all eight worker lanes and the final join. The distance checker verifies the matching source and object hashes in the five original distance packets for distances 2 through 6; it builds the remaining three rows of the distance partition and the final theorem against the pinned canonical statement. Its original final command uses `--clustered`.

Use `publication/reproduce_complete_theorems.py` from this revision. Supply the worker directory inside the indicated frozen math-work checkout, an upstream checkout at `e98e2cebef237e8c15e25dcb7941d65ce0a4a9ac`, and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. Use a fresh output directory for each proof. The archive directory contains the 17 original ZIPs under their numeric IDs. The installed Lean binary directory must contain the pinned 4.33.1 build `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.

```sh
python3 publication/reproduce_complete_theorems.py unrestricted \
  "$UNRESTRICTED_WORKER" "$CANONICAL" "$MATHLIB" output-unrestricted "$ARCHIVES" "$LEAN_BIN"
python3 publication/reproduce_complete_theorems.py eight-distances \
  "$DISTANCE_WORKER" "$CANONICAL" "$MATHLIB" output-distances "$ARCHIVES" "$LEAN_BIN"
```

The unrestricted command regenerates every proof module and recompiles it using the original pinned code. The eight-distance command validates each imported original source, compiler receipt and object before recompiling the remaining modules and the final theorem. Append `--check-inputs` to run only the corresponding source and original-input verification. That mode emits `reconstructed-inputs.json`. A complete compile emits `complete-theorem-receipt.json` after matching the original final object and axiom report.

## Upstream submission

The shortest prepared submission uses eleven public declarations. Six have original official acceptance and signed service sequences 52016 through 52021. The unchanged signed sequence-to-path mapping and the five direct source hashes are recorded in `two-complete-proofs.json`. Distances 2 through 5 run individually on clean commits in 47689395432; distance 6 uses 47686562969. Each new official acceptance must be matched to the exact source and canonical imports before filing. Final worker-only certificate-module imports are outside the upstream public file format.
