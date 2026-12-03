# A401368 H1: narrow verifier allowlist extension

This proposal adds one exact A401368 dictionary entry to each reviewed A275656 adapter/auditor variant. Each file differs by exactly one added line. Removing that line restores the baseline bytes; removing the new dictionary entry restores the baseline AST. Parsing and static compilation succeeded without executing the files.

The exact mapping is `oeis-a401368.R1.H1` to `reductions/oeis-a401368.R1.lean`, Git blob `0d9621adf0f84ae72d91086216217e3cf0d8537c`, with guard `OMA.R_oeis_a401368_R1.H1` and import `OMAReductions.R_oeis_a401368_R1`. Exact current-main/frozen-checker source identity is in `../a401368_admission/`.

All existing target entries, owner/branch/path constraints, S-versus-W provenance, frozen verifier/checker and dependency pins, exact source/request checks, actual gates, allowed-axiom audit, first-attempt PR restriction and checkout-log binding are unchanged. Diagnostic wording is unchanged. The existing workflow is reused byte-for-byte at SHA256 `ec6fd6ca5d344d16e2aecb962430d95bea53d403419e659ffb0d753e02c7ed90`, including shared `math-fleet-verify` concurrency. No new workflow is created.

`EXACT_DELTA.patch` contains the complete change: three added mapping lines. `ADAPTER_BINDINGS.json` records baseline/new hashes and Git blobs, exact inserted lines, static checks and workflow identity. Root must independently review the proposal before publication.

The controller reports ownership at CONTROL revision 594, worker w08 generation 5 and target generation 1. This package performs no claim or transition. No request is created before an actual immutable proof source commit S. No runtime, fabricated test result, remote call/write, historical-file modification or additional frontier pass was performed.
