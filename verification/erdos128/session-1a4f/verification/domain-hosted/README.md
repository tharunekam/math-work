# Hosted D0 domain and interface gate

Session: `sess-20261214-0603-1a4f`.

This gate checks the conditional domain bridge against the exact original
`W9061604VegaDonors.SparseOn false (ImageRegion 0)` interface. The finite
`CheckTree` premise remains explicit. The resulting receipt has scope
**conditional domain semantics**; concrete-tree, full-D0, and registered-problem
verdicts remain unset.

## Frozen inputs

The request binds 25 existing source files to immutable commit
`b4c6858912d6acb5a76b10eb8bf22b7b0e65aa8c`, using their byte lengths, SHA-256
digests, and Git blob identities. It also binds this runner and the independent
literal guard. The workflow contains the request's exact SHA-256 digest.

The existing pinned `hosted/prepare.py`, `hosted/common.py`, and
`hosted/pins.json` are reused from that source commit. Preparation validates
Lean 4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`,
Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`,
Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, and all nine
package revisions.

The original-definition extraction audit runs before native compilation.
Its copied declarations retain their original bodies and namespaces. Integration
uses either this extracted closure or the full original closure consistently.

## Gates

1. Python syntax, frozen-file authentication, and exact original-declaration audit.
2. Pinned environment preparation.
3. The unchanged generic checker: six framework modules and its independent
   type guard, with strict compilation, separate fresh kernels, and named checks.
4. The unchanged numerical runner with `--jobs 1`: the three original-definition
   modules, Numeric.Common, Domain, NumericBridge, and the independent hosted
   guard. It authenticates and copies the generic objects before importing them.
5. Exact named checks permitting only `propext`, `Classical.choice`, and
   `Quot.sound`, followed by source reauthentication.

The numerical runner uses a deterministic topological order. Independent
Numeric.Common and original-definition modules may precede one another; every
module is checked sequentially and all required dependencies precede Domain and
NumericBridge. The guard checks both source and numerical CheckTree interfaces
and a fully expanded copy of the original quantifiers and conclusion.

## Inactive workflow and activation

The supplied workflow is disabled by the job expression `${{ false }}`.
The root session owns claiming and activating this gate. After that claim it
can enable the job in the workflow commit; proof and request contents stay
bound independently of the control commit.

The workflow checks out control files and proof sources separately, with
read-only repository permissions and no persisted credentials. It performs
no Git writes, submissions, or ownership changes.

## Evidence and failures

Actions logs include compact verdicts, failing commands, and readable failure
excerpts. The always-run diagnostics step also emits
`E128_DOMAIN_EVIDENCE` JSON records containing exact `path`, `bytes`,
`sha256`, and `text` for verdicts, command records, checksum indexes, and
nonempty stdout/stderr. Non-UTF-8 streams use an explicitly marked base64
payload. These records retain the original bytes without truncation.

The artifact includes all scoped source snapshots, compiled objects, original
stdout/stderr, command records, environment pins, and checksum indexes.
Preflight success is `validated_only`; only completed native gates can
produce `passed`. An exception, compiler failure, kernel failure, timeout,
or missing required check produces a failed verdict.

This control package was prepared through GitHub objects while the local
executor was offline. Its Python and Lean execution gates run on the hosted
runner; this README makes no execution claim.
