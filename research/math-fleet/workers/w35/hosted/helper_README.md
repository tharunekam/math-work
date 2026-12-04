# Six helper validation job

This job validates the six completed candidate helpers for exponents 7873,
8513, 8761, 9433, 9473, and 9833. It is separate from the official catalogue
target checker. Its receipt always records `official_checked: false`,
`target_complete: false`, and `upstream_merged: false`, including on success.

## Files to publish on the worker branch

| Local file | Repository path |
|---|---|
| `helper_check.yml` | `.github/workflows/math-fleet-w35-helper-check.yml` |
| `helper_verify.py` | `research/math-fleet/workers/w35/hosted/helper_verify.py` |
| `helper_pack.py` | `research/math-fleet/workers/w35/hosted/helper_pack.py` |
| `helper_packet.json` | `research/math-fleet/workers/w35/hosted/helper_packet.json` |
| `helper_README.md` | `research/math-fleet/workers/w35/hosted/helper_README.md` |
| Existing `verify.py` and `elan-init.sh` | Their existing names under `research/math-fleet/workers/w35/hosted/` |
| `w35-work/ChainNNNN.lean` for each of the six exponents | `research/math-fleet/workers/w35/helpers/ChainNNNN.lean` |

The workflow runs only on pushes to `research/math-fleet/w35` in
`tharunekam/math-work`. It checks out the exact triggering evidence commit;
all six source hashes and all explicitly declared theorem names must match
`helper_packet.json`. Regenerate that manifest after any source edit:

```sh
python3 hosted-draft/helper_pack.py --sources w35-work --output hosted-draft/helper_packet.json
```

## Verification boundary

The driver reuses identity, execution-log, and runtime-integrity functions
from the existing `verify.py`. It verifies the original checker files at
`63f27075cfded77d0dadcdac59b3e8782c48f667`, Formal Conjectures at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, the complete pinned dependency
manifest, and Lean 4.33.1 compiler commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.

The unchanged `proof_checkout.py` function restores required source files
from `HEAD`. The unchanged `oma_stage.lean` stages their actual import
closure. The library configuration function is extracted verbatim from the
pinned `check.sh` and executed without changes. Canonical ancestor libraries
therefore retain exactly the accepted legacy options `autoImplicit = true`
and `relaxedAutoImplicit = true`.

Each helper itself compiles strictly with both implicit-variable options
false. The driver appends an exact, root-qualified balance-theorem signature
guard, followed by `#print axioms` for every declared helper theorem. Every
report has its own unpredictable marker and is accepted only at its expected
filename, line, and column in Lean's actual JSON diagnostics. The allowed
transitive axioms are exactly `propext`, `Classical.choice`, and `Quot.sound`.
No placeholders or skip lists are used.

Every helper is attempted even if an earlier helper fails. Full error
diagnostics are included in the per-helper JSON result and printed to the
workflow console. Complete untruncated stdout and stderr remain in the
artifact, alongside exact command arrays, exit statuses, source files,
canonical ancestor copies, compiler identity, source hashes, and checksums.

`helper_selfcheck.py` exercises packet identity, the exact extracted library
configuration, rejection of forbidden axioms and forged report positions,
and the invariant completion flags. These are driver checks, not a substitute
for the hosted Lean run. The existing final-target `verify.py` remains
unchanged and must still be used after all target cases are completed.
