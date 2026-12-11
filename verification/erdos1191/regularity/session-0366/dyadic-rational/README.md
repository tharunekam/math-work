# Finite rational dyadic shell identities

Session `sess-20261211-2239-0366` owns the rational interfaces of the released natural-number recurrence. Preserve W96/W9061606, 3727, 6b31 and 7759 attribution. This packet claims finite support only: registered H2, analytic isolation, the root problem and any upstream submission remain outside its scope.

## Source and exact mathematical scope

`lemmas/DyadicRationalShell0366.lean` retains four public statements:

- `cumulative_rat_eq_sum`: for every natural sequence, `cumulative F k / 2^k` is the inclusive rational sum of `F j / 2^j`, with no monotonicity or positivity assumption.
- `shell_rat_eq_difference_sum`: the shell equals the initial `F 0` plus the rational sum of increments, assuming only the finite steps through `k`. Every cast of natural subtraction uses the required step inequality.
- `shell_rat_identity`: the normalized common-denominator identity `2 W_k = T_k + a_k`, with the same finite hypothesis.
- `shell_rat_band_difference`: for `i <= j`, `W_j-W_i = (1/2) * sum_{i <= r < j} a_r + a_j-a_i`. The endpoint correction is outside the half factor, and zero profiles and empty intervals remain included.

The unchanged dependency is `lemmas/DyadicShellIdentity7759.lean`, Git blob `29e85b3b5d037d3148192426fa0a17759300ebae` at baseline `b88a43d7221b16a418e3092a1d6753304579b126`. Candidate and contract hashes, exact public declarations and original print positions are in `source-bindings.json`; source-level independent review is in `source-review.json`.

## Verification gate

The dedicated workflow authenticates the Lean 4.33.1 release and three executable hashes; checks FC `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and all nine package revisions; and compiles the genuine dependency, candidate and independently restated contracts. Each uses `lean -j1 -DElab.async=false -DwarningAsError=true --json`, generated named standard-axiom reports, and separate `leanchecker -v` target-module replay. This is not a fresh replay of every imported Mathlib module or an official stock checker verdict.

The gate audits 36 public declarations and separately checks the dependency's 23 unchanged original informational reports. It preserves raw command arguments, stdout/stderr, resource reports, source bytes and real compiled objects, including failures. The four bootstrap commands and nine proof commands are distinct in `commands.json`.

Current status: source-level independent review and the actual pinned-baseline source preflight passed. Hosted Lean compilation, axiom audit and independent kernel replay are pending. No PROVED status is inferred from source completeness or the local source preflight.
