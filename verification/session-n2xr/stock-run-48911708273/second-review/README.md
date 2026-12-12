# Independent E64 V7 completed-result review

Session: `sess-20261211-2304-n2xr`  
Reviewer: `submission_review`  
Review: **PASS_AUTHENTICATED_INITIAL_STOCK_ACCEPTANCE**

The unchanged stock checker accepted the exact bounded common-cage parent in [run48911708273](https://github.com/tharunekam/math-work/actions/runs/48911708273), job150428471756. Its final command exited0 after 1300.292672059 seconds. The raw diagnostic capture has zero errors, zero warnings and exactly three information messages: the statement guard, the unique nonce and the axiom report.

## Exact bindings

- Worker: `34361ea7342010976c623209388cde1d66fec7a1`.
- Canonical base: `aed6d05bc9a371117f7e354194ef9cb0a144dc64`.
- Tested **synthetic staging** commit: `9aaa27e2a9226b22e4da2ac1a21977c720ebac32`; tree: `8b5530c0ac58f263ddb860e361b9256e0be5fc90`.
- Source:523692bytes; SHA256`3900e4f360ea71dff97c25ae535409860cd44d3a3b1a73f0ca45cddefe3cd409`; Gitblob`39c726bdf4a8ca45ba101a460c9cd6bca2aa35d5`.
- Original artifact:16590341786; ZIP:178074bytes; SHA256`daffa59e78f53308c0f0a99fafb950a261916391324bd75a37baa8fb13f26cb0`; Gitblob`040f9fa8a9eb2fd479477e52179b73ef36728ce4`.
- All23regular ZIPmembers and22indexed checksums passed; independently reread every existing extracted byte against the ZIP.
- Lean4.33.1 /819816b2e0a3bf405af45ae5c7af2491d8f5bee6; FormalConjectures9097e2f90e66d2f6244209cb1c07f7120d17ec53; Mathlib0df444a360eaa60ab8c11dca51a86af692955474.

Exact command:

```sh
bash -x tools/check.sh proofs/Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R3.H1.R2.H1.lean /home/runner/work/math-work/math-work/results/verdict.json
```

The stock command's stdout is empty. The stderr contains the full retained Bash trace. No canonical-prebuild retry was used.

## Independent checks

The reviewer separately retrieved the immutable worker manifest, workflow and driver and canonical checker, guard and statement import. Every returned UTF8 file was rehashed as its Git blob. An independent canonical commit read ties the base to the root tree and complete tools/data subtrees; their entries bind all six trusted objects. Archive source/manifest/receipt and every command stream were checked against these pins. Before/after trusted inputs agree. The completed run/job/artifact metadata bind the expected IDs and worker, and the raw job-log receipt equals the archived receipt.

The read-only source-bound parser was reviewed and pinned by SHA256. It lexically unquotes one Bash `MSGS` assignment without executing archived text. Independently rebuilding the guard insertion from the submitted source and canonical guard gives10958source lines, insertion after line2,127inserted lines, and generated guard/nonce/axiom positions11087/11088/11089. The actual raw Lean records occur at exactly these positions. The nonce is unique, and the reported axiom set is precisely `Classical.choice`, `Quot.sound`, `propext`.

The canonical target is `OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2.H1`. The final `OMA.solution` is closed and has this exact type. The preserved original Reducer/H1/H2 sources independently match their immutable Git pins. The target quantifies over a nonempty finite cubic bipartite graph avoiding4/6/8cycles and of order at most70; it provides an embedding carrying the registered77-edge common cage pattern. The separate at-least72-vertex sibling and full Erdős64 conjecture remain separate.

## Files and reproduction

- `independent-review.json`: complete result, command, pin, raw-position and source-statement findings.
- `stock-parsed-independent.json`: independently regenerated full raw diagnostic records.
- `independent-provenance-v2.json` and `independent-base.json`: separate immutable Git reads.
- `independent-review.py`: read-only reviewer, run from the original shared workspace with the artifact at `math-work/verification/session-n2xr/stock-run-48911708273/` and parser at `e64-common-review/parse_stock_diagnostics.py`.

The original artifact and extraction belong to the artifact-monitor directory, so this review does not duplicate downloads or overwrite its evidence. The final index authenticates this review's own files.

**Publication limit:** this accepts the initial staging commit only. It does not claim an actual-fork replay, upstream PR, upstream acceptance or merge. Publishing ownership, a fresh filing audit, a real proof-only fork commit and its own accepted full replay remain required.
