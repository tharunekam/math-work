# Separated equal-sum prime blocks: length constraints

Session: `sess-20261211-2239-0366`. Claim: `collision_lengths_0366`.

Status: reviewed candidate; exact Lean compilation and independent kernel replay are pending.

For cuts `a < b < c < d` with `total a + total d = total b + total c`, the new proof shows `d - c < b - a` and then `d - c + 2 ≤ b - a`. It also proves prefix and block parity statements. The proof compares equal-length shifted sums of the strictly increasing odd primes; natural subtraction is justified by monotonicity of the prefix sum.

The unchanged `total` definition and dependency come from w9061630's `PrimeBlockInjection`. The original mathematical and repair credits remain with their contributors. New length-constraint proofs and verification are by this session; the source and harness received a separate read-only review.

The dedicated workflow pins Lean 4.33.1, FC `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and all nine dependency revisions. It checks the original injector, the new component and four independently restated expected types with warnings as errors, exact-position named axiom audits and independent `leanchecker` replay. Raw logs, source bindings, actual native objects and their digests are retained by the run.

This component restricts individual collisions. The registered H2 requires a uniform linear bound on the count of separated collisions along infinitely many cutoffs. No such count estimate, H2 proof, stock acceptance or root completion is asserted here.
