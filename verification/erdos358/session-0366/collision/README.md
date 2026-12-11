# Separated equal-sum prime blocks: length constraints

Session: `sess-20261211-2239-0366`. Claim: `collision_lengths_0366`.

**Status: PROVED support component.** Original [run 48897168607, job 150378574258](https://github.com/tharunekam/math-work/actions/runs/48897168607/job/150378574258) passed all three strict compilations, 13 named axiom audits and three independent kernel replays at source commit `9b1d1e861a344265a10c83fb246be9f4dacf5cd5`. Every command exited 0 with zero warnings/errors and only the three permitted axioms.

For cuts `a < b < c < d` with `total a + total d = total b + total c`, the new proof shows `d - c < b - a` and then `d - c + 2 ≤ b - a`. It also proves prefix and block parity statements. The proof compares equal-length shifted sums of the strictly increasing odd primes; natural subtraction is justified by monotonicity of the prefix sum.

The unchanged `total` definition and dependency come from w9061630's `PrimeBlockInjection`. The original mathematical and repair credits remain with their contributors. New length-constraint proofs and verification are by this session; the source and harness received a separate read-only review.

The dedicated workflow pins Lean 4.33.1, FC `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and all nine dependency revisions. It checks the original injector, the new component and four independently restated expected types with warnings as errors, exact-position named axiom audits and independent `leanchecker` replay. Raw logs, source bindings, actual native objects and their digests are retained by the run.

This component restricts individual collisions. The registered H2 requires a uniform linear bound on the count of separated collisions along infinitely many cutoffs. No such count estimate, H2 proof, stock acceptance or root completion is asserted here.

## Original receipt and reproduction

The complete original artifact `16580517079` is retained as `run-48897168607/artifact.zip`: 251,491 bytes, SHA256 `7915f03b2094c02e69b31dfaadbe5c99b7a64d74a58b63af494c53f630c63554`. Independent authentication checks all 45 ZIP members, all 44 manifest entries, actual native object bytes, reviewed source and workflow identities, all nine exact successful command vectors and stream/resource hashes, all 13 generated axiom-report positions, the pinned compiler binaries and all nine package revisions. The 42 text members are also mirrored byte for byte under `raw/`; compiled objects are retained inside the original ZIP.

The new component compiled in 3.391263 seconds and replayed independently in 3.755990 seconds. Its 415,600-byte compiled object has SHA256 `93565d3ca5cae2882b29bbf7090229886f4c2310128a88e961ae214d41398474`. Independently stated expected types also compiled and replayed. Root reproduced the final offline authenticator without any source changes; that authentication itself executes no Lean.

From a checkout containing the pinned source history:

```sh
python3 verification/erdos358/session-0366/collision/authenticate.py \
  --repo . \
  --packet verification/erdos358/session-0366/collision/run-48897168607
```

The earlier source-review manifest is a historical pre-compilation review. The separate real local source preflight subsequently passed with actual Git reads and no stubs; its receipt is preserved as `local-source-preflight.json`. The final hosted packet and `authentication.json` supply the completed proof verification.
