# W21 canonical Rule30 research check

This packet checks seven explicitly named modules as standalone research. It is not the
official OMA submission checker, and it never reports that the full prize problem
is proved. The source formalizes the transport and conditional nonperiodicity
criterion in the released W09 notes; unbounded actual-seed witnesses remain the
missing mathematical input.

## Exact scope

- Formal Conjectures: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- Canonical module: `FormalConjectures.Other.Rule30`; its exact source blob and
  SHA-256 are checked before and after compilation.
- Lean: 4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
- Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`; all nine dependency pins are
  checked against the unchanged canonical lockfile.
- Candidates: witness transport, two-boundary screening, two certificate age
  limitations, actual-seed support, a local-energy strategy obstruction, and a
  finite prefix-extension classification, with 39 named theorem declarations and
  independent explicit type guards in `request.json`.
- No imports from the sponsor's Lean 4.35 kit are allowed by this request.

The canonical Rule30 file contains open theorem placeholders. It is imported to
use its actual definitions and exact target type. Every candidate theorem is
separately audited, so a dependency on a canonical `sorry` would introduce
`sorryAx` and fail the check. The separate target-type guard uses `type_of%` and
reflexivity; it proves a type identity, not the open theorem.

## Compilation and acceptance

The driver acquires the pinned Mathlib cache, builds
`lake build FormalConjectures.Other.Rule30`, and invokes the exact pinned compiler
on each source with `--json -j1 -DautoImplicit=false
-DrelaxedAutoImplicit=false`. Its `LEAN_PATH` contains only the isolated research
output directory, the canonical build directory, and the nine pinned dependency
build directories.

The first run hit the explicit `-M6144` memory ceiling without a source diagnostic.
Run `47290073092` then showed that the pure canonical import itself reaches that
ceiling, whereas the witness module compiles at `-M12288`. That diagnostic is
preserved in its original receipt and is not repeated here. The driver records
`/proc/meminfo`, cgroup memory metadata when present, and cumulative child peak RSS.
The candidate ceiling is at most 12,288 MiB while leaving 1,536 MiB below detected
physical/cgroup capacity; it fails if the baseline 6,144 MiB cannot be supported.
The exact selected cap is in `candidate-memory-limit.json`.

Supported profiling options record declaration-elaboration costs. Only the named
`Elab.definition.header` and `Elab.definition.value` trace classes are explicitly
enabled. The general nested-trace threshold is 1,000 seconds, exceeding each
300-second candidate timeout, so recursive tactic traces remain suppressed.
Option and trace definitions were read at the exact pinned Lean compiler commit;
origin hashes are in `provenance/lean-profiler-options.json`.

After compilation, a fresh guard imports the compiled research module, checks
each independently supplied theorem type, and prints every theorem's axioms.
Each axiom command is preceded by an unpredictable nonce. Acceptance requires
Lean's JSON information messages to name the exact guard file and expected line
and column, with only `propext`, `Classical.choice`, or `Quot.sound` as axioms.
Complete raw stdout and stderr, exact commands, exit statuses, elapsed times,
the generated guard, input bytes, compiler identity, before/after dependency and
source identities, and all receipt checksums are preserved.

The result always includes:

```json
{
  "scope": "standalone_research_helpers",
  "full_target_proved": false,
  "official_oma_verdict": null,
  "upstream_merged": false
}
```

Only `research_kernel_checked` can become true here. A future exact full-root
submission needs the separate unmodified official OMA checker.

## Workflow and limits

Only a push to `research/math-fleet/w21` changing this packet or its own workflow
triggers the job. Permissions are `contents: read`; checkout credentials are not
persisted. The runner is Ubuntu 24.04, with a 90-minute job limit. Bootstrap has
300/600-second limits; the driver has a 4,200-second total budget, 1,200 seconds
each for cache and canonical build, and 300 seconds per candidate or audit.

The canonical compiler binary and archived installer hashes come from the
successful MO341854 runtime run `47281526909`; that prior official verdict is not
used as evidence for these research lemmas.

Root commits and triggers the workflow. Completed receipts belong beside
`verification-inputs`, in a run-ID directory, so recording them does not retrigger
this check. Local Python/YAML validation is not a Lean acceptance receipt.
