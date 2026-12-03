# A275656 H1: narrow verifier allowlist extension

This local proposal adds one exact target entry to each of the three reviewed A267861 variants. Each file differs by exactly one added dictionary line; removing that line reproduces its baseline bytes. Parsing and static compilation succeeded without executing any adapter or checker. Removing the new map entry also reproduces the baseline AST.

The target is `oeis-a275656.R1.H1`. Its source is `reductions/oeis-a275656.R1.lean`, Git blob `09b71544e25514078575e140b5f17aac66acd2fd`, imported as `OMAReductions.R_oeis_a275656_R1`, with guard `OMA.R_oeis_a275656_R1.H1`. Current-main and frozen-checker source equality is documented in `../a275656_admission/`.

The owner, branch/path constraints, S-versus-W provenance, frozen verifier and official-checker pins, runtime dependency pins, exact source/request checks, actual gate requirements, allowed-axiom audit, first-attempt PR restriction and checkout-log binding are unchanged. Diagnostic wording is unchanged. The existing workflow is reused byte-for-byte at SHA256 `ec6fd6ca5d344d16e2aecb962430d95bea53d403419e659ffb0d753e02c7ed90`, including shared `math-fleet-verify` concurrency; no new workflow is created.

`EXACT_DELTA.patch` is the complete three-line semantic change. `ADAPTER_BINDINGS.json` records the old and new SHA256/Git-blob identities, exact inserted lines, static checks and unchanged workflow identity. Root must independently review the proposal before publication.

No proof request was created: an actual immutable proof source commit S is required first. No runtime, fabricated test result, remote call/write or historical-file edit was performed.
