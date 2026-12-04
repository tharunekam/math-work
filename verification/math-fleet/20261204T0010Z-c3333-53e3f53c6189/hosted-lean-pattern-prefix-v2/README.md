# Pattern prefix diagnostics V2

This diagnostic request checks **5 modules / 78 reports**. It advances the exact
prefix boundaries after the successful first diagnostic job. The report counts
are diagnostic bookkeeping. They do not provide additional theorem credit or
accept the full 24-report Pattern module, the full bridge request, or the target.

| Module | Reports | Last retained fact |
|---|---:|---|
| Geometry35 | 23 | Exact previously compiled dependency |
| PhysicalSymmetry35Review | 37 | Exact previously compiled dependency |
| PatternPrefixCReview | 4 | transposeRaw_bounded |
| PatternPrefixDReview | 5 | transposeIndex_involutive |
| PatternPrefixEReview | 9 | normalizeIndex_mem |

C, D and E each import only PhysicalSymmetry35Review and have independent
Packing35.PatternPrefixCReview, Packing35.PatternPrefixDReview and
Packing35.PatternPrefixEReview namespaces. They are not dependencies of one
another. Geometry35 remains the only original worker source authenticated through
the original-source staging path.

## Exact source construction

All three files retain byte prefixes of the same frozen full Pattern V3 source,
SHA-256 43edc5cc8dc98d69f7679093d7dd313c4c139394ba50c4eaec7626700a397162.
Their cut endpoints are bytes 20,073, 20,333 and 25,001 respectively, through the
original corresponding #check commands. Construction adds only an ordinary
diagnostic comment, one namespace-opening rename, the exact axiom prints, and a
matching namespace close. All retained definitions, tables, source options and
proof bodies are unchanged. The full source remains frozen.

The source packet c3333-pattern-prefix-diagnostic-v2 records all operations in
prefix-construction.json. The hosted preparation checker reconstructs each file
from the exact full-source bytes and verifies the distinct report inventories.
These three new prefix files remain uncompiled until an actual hosted result.

## Genuine preceding results

Prefix V1 run 47269846582 at head
58877c124ac7f988ddb6cdc8f1cef08e582b87f7 passed all four modules and all 65 reports.
Its exact 22,908-byte receipt has SHA-256
c39f87a19ca1893f76789a2fc5d1d8597dacb1377cd4b8ae4204a0e6590738c7.
Prefix A, containing two size facts, took about 4.605 seconds. Prefix B, also
containing catalogIndex_bounded, took about 20.219 seconds. All recorded memory
event counters remained zero. Geometry and PhysicalSymmetry contributed the 60
dependency reports retained here. The earlier A/B reports are not requested again.

The exact receipt and artifact-integrity report are retained. The latter binds
the 2,637,464-byte ZIP SHA-256
8bc263b123f7f1d989b51d1ad2c8e28d74de000c917fd4fa5c420cf01f9205e6.
The binary remains in the existing archive and is not copied into this packet.

The full Pattern V3 source previously exited -9 in bridge V5 run 47266297729,
after about 53.251 seconds, with recorded cgroup OOM events and no compiler
messages. Its genuine false receipt and artifact-integrity reference remain
historical evidence. Successful truncated sources do not change that outcome.
This job compares three later cumulative boundaries. A resource failure by itself
does not identify an internal compiler operation or refute a mathematical fact.

## Runtime, identity and acceptance

| Field | Value |
|---|---|
| Branch | `verification/math-fleet/20261204-c3333-53e3f53c6189` |
| Prefix | `verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189/hosted-lean-pattern-prefix-v2` |
| Workflow | `.github/workflows/c3333-pattern-prefix.yml` |
| Workflow name / job | `C3333 Pattern prefix diagnostics` / `helpers` |
| Concurrency group | `c3333-pattern-prefix-53e3f53c6189` |
| Kind / revision | `hosted_pattern_prefix_diagnostics` / `2` |
| Audit module | `A214294IndependentHelperAudit` |

The workflow retains its diagnostic identity and group, with eleven exact trigger
paths for this V2 request. All earlier packets and other workflows remain unchanged.

The runtime is derived from sealed prefix V1 with updated inventories, revision,
scope descriptions and per-module entries only. Compiler commands, source policy,
pins, dependency scheduling, strict acceptance, cgroup observations, shell,
finalizer, permissions and artifact handling are unchanged.

Each prefix retains a **180-second cap**. The shared source budget stays **1,320
seconds**, with **180 seconds reserved for audit** inside the **1,500-second
absolute budget**. Geometry and PhysicalSymmetry retain their 480/300-second caps.
There is no resource increase and no new evaluation mode.

Acceptance requires all five exact sources, all-module audit scope and inventory,
all 78 distinct allowed reports, and verified pins. Allowed axioms remain propext,
Classical.choice and Quot.sound. Any incomplete pass remains nonzero. Independent
prefixes can still compile after another prefix fails; partial reports remain
diagnostic. Even complete success applies only to this exact diagnostic request.

## Preparation

```sh
python3 -B hosted-lean-pattern-prefix-v2/review/static_check.py --packet hosted-lean-pattern-prefix-v2 --check-manifest
```

Focused checks cover exact prefix derivation, namespace/report uniqueness,
genuine preceding outcomes, unchanged dependency sources, the whole allowed
runtime/workflow delta, and frozen manifests. Historical controls are not rerun.
No Lean, solver, network, Git write, target-state/lease change or launch occurs
during preparation. Root owns publication after independent closing review.
