# Pinned LeanChecker semantics review

Session: `sess-20261214-0559-941d`. Reviewer: `/root/audit_prs`.
This is a source review, not a Lean acceptance receipt.

## Pinned source

[LeanChecker.lean](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/LeanChecker.lean),
Lean commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`,
Git blob `48cb20f85c581365e425e803b2cb9352d07eb29b`.

## Invocation and result

For `leanchecker --verbose Module.Name`, normal mode prints exactly
`replaying Module.Name`. This is a progress marker printed before the task
result is examined. It is not a success declaration. Accept only the expected
module marker together with process exit code 0. A replay failure writes
`leanchecker found a problem in Module.Name` and throws.

The program partitions all arguments beginning with `-` into flags. It
recognizes `-v`, `--verbose`, and `--fresh`; unknown flags are silently
ignored. The verifier should assert its exact intended argument list.

Normal mode selects hierarchical Lean-name prefixes and replays each selected
module's declarations against its normally imported environment. A flat module
name such as `GPRealRoot` does not select `GPRealRootL` or `GPRealRootR`.
Explicitly enumerate every custom donor and adapter module.

With `--fresh`, the marker is `replaying Module.Name with --fresh`.
That separate mode replays imported constants into an empty environment and
requires a single selected module. A normal per-custom-module replay must not
be described as a `--fresh` traversal.

## Object identity and scope

Normal replay loads the selected `.olean`, then `.olean.server` and
`.olean.private` when present; the private part is considered only when the
server part exists. It replays constants from the most-private loaded part.
Bind all relevant object sidecars and ensure the intended staged object
directory wins `findOLean` lookup. A module-name progress marker does not
itself identify the object bytes that were selected.

Reusing unchanged legacy objects is appropriate when the exact source,
compiler, dependency, and object identities are bound and every reachable
custom module is independently replayed. Preserve ordinary Mathlib import
trust in the description. This is Lean's bundled kernel replay utility, not
an external verifier.

Report the verification layers separately: legacy modules compiled under
their actual original `--trust=0` invocation; new endpoint, literal contract,
and adapter modules strictly compiled; all reachable custom modules replayed
with the pinned checker. Do not claim legacy source `--werror` acceptance
or a whole-Mathlib `--fresh` check that was not performed. Audit final
theorem axioms transitively, rejecting `sorryAx` and custom axioms.

`#print axioms` emits information output, not a warning. The reviewed three
new modules contain no such commands; the verifier can append its own
nonce-bound diagnostics.
