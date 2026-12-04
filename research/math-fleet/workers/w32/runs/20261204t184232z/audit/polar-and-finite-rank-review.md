# Review and scope of polar and finite-rank research results

Recorded: 2026-12-04T21:26:37Z
Reviewers: w32 root, pr_audit, claim_audit, with responsibilities recorded in each note.

These are ordinary mathematical results, not Lean receipts. They neither solve the canonical Erdős 661 theorem nor establish a universal lower bound for arbitrary planar configurations.

## Reviewed arguments

- The trace-radius argument uses a leading-coefficient rational-root obstruction, an explicit count of at most sixteen bad partners per fixed radial index and angle, and a parity reduction for denominators two and three. It gives an actual-distance lower bound n/131 for the specified complete trace-radius grids. Adding the pin radius changes the bound to n/262.
- The cyclic angular-grid argument covers arbitrary positive rational shells uniformly in the root-of-unity order. Full cyclic actions handle repeated odd primes and the 16-divisible case; sparse cyclotomic relations handle primes at least seven appearing once. The remaining orders divide 120. The conclusion n/120 applies to complete adjacent exponent blocks with 2L <= N.
- The finite-rank theorem applies the published Evertse–Schlickewei–Schmidt bound to an injective homomorphic image of the original group. Its rank does not double under conjugation. The two-term exceptional cancellation is a line-circle intersection; the circle through the origin uses a separate two-variable equation. The conclusion is uniform in generators and heights but depends exponentially on rank.
- The Möbius extension pulls back circles to generalized circles, isolates at most two exceptional fibers per ordinary pin, and controls their overlap using two distinct pins. Affine and inversion cases have at most one special pin, which can be avoided. Its reference points to the final finite-rank theorem.

Primary external input for the last two items: Evertse, Schlickewei and Schmidt, Theorem 1.1, https://arxiv.org/pdf/math/0409604v1 . The geometric deductions and exceptional-case counts are supplied in the notes.

## Exact finite diagnostics

The rational-rotation trace-grid script and receipt use exact BigInt rational arithmetic. Their enumerations motivated the separately proved uniform trace-radius theorem. The cyclotomic binary-cube script and receipt use exact small integer polynomial arithmetic; the recorded orders have degree at most twelve. No tested binary-cube palette is smaller than its point count, but this finite observation is not an asymptotic exclusion of cyclotomic constructions.

## Remaining construction scope

Growing multiplicative rank, sparse additive constructions, arbitrary algebraic radii, and actual relative-norm sparsity in growing CM fields are not excluded by these results. The continuous CM-window theorem measures an output envelope only. Arithmetic norm-value densities and their field-dependent constants require a separate analysis.
