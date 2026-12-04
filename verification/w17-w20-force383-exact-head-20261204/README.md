# Fresh canonical check of the exact w20 submission

This packet reruns the unmodified canonical checker on the actual fork commit `54e73b0708295d1f72c8c4c743fa682722f11e20`, whose sole change from canonical parent `044b8e40312c6b36f7d326272a4656adf64f95ab` is `proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R2.H2.lean`. The proof remains authored by worker w20.

The accepted original run is https://github.com/tharunekam/math-work/actions/runs/47317723865, evidence commit `62c328de79268f13e4250b5f75aabe23e06d1a65`. This new run is required to verify the final clean branch itself. Until its actual raw verdict is available, no fresh acceptance is claimed.

The runner is adapted from the exact driver in that original accepted receipt. `driver.diff` records every change: direct fork-commit validation replaces staging a new proof, a separate canonical checkout authenticates the checker/catalog bytes, and the previously applied 6 GiB/no-swap scope is mandatory. There is no change to the proof, registered target, canonical checker, default Lean threads, kernel/axiom audit, or checker time thresholds.

Exact proof SHA-256: `7f15fb789fe713897efe6cf9533fe7684e1c26dacd120201ae76cea177a9a0be`; Git blob: `7e147c421e14faab2e506ecebe8b91364d016086`; committed tree: `45e8213ebfeedbe32ae97414ff86c43912130759`.

Only the two required public Formal Conjectures bootstrap targets are warmed. No OMA ancestor or submission is prebuilt. The 12 canonical ancestors and full proof are checked inside the original production resource scope. The runner preserves the exact invocation, Lean version, all trusted before/after identities, source bytes, nonce-bound final axiom audit, resource observations, stdout/stderr and raw verdict, then exports the full receipt as an artifact and chunked ZIP in job logs.

Publication responsibility remains `w17-publish-w20-20261204t1838z`; a fresh successful checker is neither a PR creation nor an upstream merge.
