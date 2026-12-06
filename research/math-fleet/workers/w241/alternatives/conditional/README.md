# Reconstruction of the four W241 certificates

The two Boolean split assumptions are discharged from the four accepted source certificates. The reconstructed numeric database has 9,771 common source clauses and 10,770 derived clauses. Independent RUP replay reaches the empty clause. A separate enumeration checks every retained source clause against the geometric rule families from the original Lean sources.

The combined alternative has pending Lean verification. The existing five-file submission retains its two complete stock-check receipts and its original signed publication group.

## Reproduction

Obtain the four immutable files from `tharunekam/open-math-agents` at commit `7da992b1c887818451efff461aba79dbe9b75dfe`.

| Case | Repository path |
| --- | --- |
| H1 | `proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H1.lean` |
| H2 | `proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.lean` |
| H3 | `proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H3.lean` |
| H4 | `proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H4.lean` |

Save the files locally as `H1.lean` through `H4.lean`, then run the archived script.

```sh
node --max-old-space-size=256 reconstruct.mjs H1.lean H2.lean H3.lean H4.lean > replay.json
```

The script checks all four exact SHA-256 values before reading their numeric tables. It parses the actual reader decision trees and local-pool decoder parameters, replays every original derived row, adds the necessary negated branch literals, removes the two split-unit premises, and shares repeated clauses. Every new row is replayed again. Backward reachability and verified subsumption reduce the resulting database.

`replay.json` contains the deterministic result. Its SHA-256 is `b37b0b3158591d4d1aea661b110608f0a32f53ffb2e30a49083500a7ca16f4b0`.

## Encoding measurement

The tested two-tier local-pool grid yields 653,531 packed bytes for the literals and hints. Base-85 presentation requires at least 815,718 characters within that particular grid, before reader code, source semantics, the physical variable map, row delimiters and theorem declarations. This measures the enumerated representation parameters.

The final numeric packet hash is `131a24d31ffe294fd43d86bce7124db2258408ece061167941c10113c62a2766`. The hash covers compact JSON with the keys `base`, `database`, `reasons` in that order and a final LF.

## Execution evidence

The V8 replay regenerated the complete result. A fresh Node v24.22.3 replay also completed with exit zero under a 256-MB heap setting. It used 266,980 KiB maximum resident memory. The first Node attempt ended with signal 9. The successful run's stage instrumentation and observed resource summary are described in `verification.json`. Its complete console log has partial retention, and a subsequent uninstrumented retry lost its executor connection before result collection.

The source arrays, independent numerical result and runnable reconstructor are preserved here. The combined alternative's Lean kernel verdict remains pending.
