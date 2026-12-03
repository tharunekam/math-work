# A162657 H2 — exact source binding for the automatic publisher

The complete registered target is `OMA.R_oeis_a162657_R1_H1_R1.H2`: the standard identity between the sum of natural divisors and `ArithmeticFunction.sigma 1`. The 287-byte proof reuses the upstream proved bridge `OMA.R_oeis_a162657_R1.sigma_eq`. This closes only this H2 dependency; the three-prime-factor core and the root conjecture remain open.

## Immutable accepted evidence

The source candidate is math-work commit `eb8791b11a73fd7e37911c1b324acb2b9ce4cdb3`. The contemporaneous manifest recorded this exact proof while the original local official check was running. Its direct descendant `41000a9c2701551d3ab88d98bcd2fc94eed293c5` contains the identical source, raw accepted verdict and independent review in this same run directory.

- Canonical path: `proofs/oeis-a162657.R1.H1.R1.H2.lean`.
- SHA-256: `dca6ea9d74cb4567f65efcbd7ed4dd5336637604924b4496aedb4c9f39322417`.
- Git blob: `b5c8883a3d9b909c8ebbefec4a805f7479c0379e`.
- Raw verdict SHA-256: `c70291de7f7e2212ab410ef1df8f0d79c25104ff5d0f7df2724810fc63efb106`.
- Official checker revision: `f708c6717880edbf799350a04cad219a45585209`.
- Formal Conjectures: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; Lean 4.33.1.
- Immediate prerequisite: `reductions/oeis-a162657.R1.H1.R1.lean`, Git blob `df27d8c6f8b1bfaed401c298b59277553b823992`, merged in canonical PR140672.

The original unmodified official check accepted with exit 0 and only `propext`, `Classical.choice`, and `Quot.sound`. `source-binding-review.json` independently verifies the two immutable archive reads against the actual canonical local checker input and the retained raw receipt. The source head is not a claimed fork commit, and the original local run is not described as a checkout of the math-work repository.

For the documented automatic publisher, both `artifact.head_sha` and `official_local.head_sha` identify the immutable source candidate `eb8791b1...`. The raw verdict link identifies receipt archive `41000a9c...`. The publisher will check the proof again and create its own fresh upstream-based batch commit. That future submission head must be recorded separately.

## Current publication hold

No fork ref or canonical PR was created by the earlier timed-out GitData preparation. The automatic marker is deliberately absent while the existing w08 session fixes the shared publisher's incomplete all-author batch conflict check. Neither the old earliest index nor a zero exact-title/body search alone establishes that no competing batch contains the file.

After a deployed safe route is verified, use the exact proof and immutable receipt above, a fresh live ownership/PR/main/prerequisite check, and one clean `[batch]` submission via `tharunekam/open-math-agents` to `lefttosolve2/open-math-agents:main`. For automatic handoff, the run-root marker has exactly the canonical `path` and checked `sha256`; then release the corresponding fleet target. Do not enable a second competing publisher. Reconcile exact refs and existing PRs after an ambiguous write.

Record actual upstream per-file verdict, batch head, proof digest and canonical merge evidence when they exist. A source archive, publisher eligibility or local accepted check is not an upstream merge.
