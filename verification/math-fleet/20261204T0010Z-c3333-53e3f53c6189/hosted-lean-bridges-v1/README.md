# Hosted Lean bridge review — isolated packet v1

**Prepared for one later bounded hosted run; no new job has been launched.**
The packet contains 12 exact Lean modules and requests 189 theorem reports.
Six dependencies, contributing 53 reports, were compiled in the exact previous
V4 hosted run. Six new modules contribute 136 reports and remain uncompiled.
Every module and report must pass again in this job.

## Exact publication identity

| Item | Value |
| --- | --- |
| Repository | `tharunekam/math-work` |
| Existing verification branch | `verification/math-fleet/20261204-c3333-53e3f53c6189` |
| New packet prefix | `verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189/hosted-lean-bridges-v1` |
| New workflow | `.github/workflows/c3333-independent-bridges.yml` |
| Concurrency group | `c3333-independent-bridges-53e3f53c6189` |

The workflow uses the same branch as the completed V4 run and a distinct packet
prefix and workflow path. Its push filter lists exactly 18 paths: the workflow,
three runtime/request files, twelve source files, and two pinned references.
The previous V4 workflow and its trigger paths remain unchanged.

## Dependency closure and status

| Order | Module | Reports | Evidence before this new run |
| ---: | --- | ---: | --- |
| 1 | Geometry35 | 23 | Exact V4 hosted receipt |
| 2 | Sinz35 | 7 | Exact V4 hosted receipt |
| 3 | Encoding35 | 7 | Exact V4 hosted receipt |
| 4 | Component35Review | 3 | Exact V4 hosted receipt |
| 5 | Projection35Review | 8 | Exact V4 hosted receipt |
| 6 | RegionEncoding35Review | 5 | Exact V4 hosted receipt |
| 7 | ConcreteCatalog35Review | 11 | Prepared, uncompiled |
| 8 | CounterGates35Review | 6 | Prepared, uncompiled |
| 9 | PhysicalSymmetry35Review | 37 | Prepared, uncompiled |
| 10 | BudgetNormalization35Review | 42 | Prepared, uncompiled |
| 11 | PhysicalBudgetNormalization35Review | 16 | Prepared, uncompiled |
| 12 | PatternNormalization35Review | 24 | Prepared, uncompiled |
| | **Total** | **189** | **53 previous dependency reports + 136 new reports** |

The six new sources are byte-identical to their frozen isolated source packets.
The minimal closure omits the unrelated RUP/certificate modules from this job.
The external counter-network audit has no Lean module and contributes zero
theorem reports. Its small reference records remain explicitly computational.

## Actual previous runtime evidence

Run `47249685853`, job `144761923408`, completed successfully at evidence commit
`a965ee1ac49aedfb53bac1c8cfe30328cd0778f1`. The raw previous helper receipt is
included unchanged: 23,547 bytes, SHA-256
`01ba7a25c60f2d254f82a4d0d329ffd3f8dbe1931fca8aaf71bf0f1265416a40`.
Its exact request hash, all ten source hashes, pins, complete 69-report axiom
inventory, module ledger, and audit success were checked locally. Its official
check, full-target acceptance, and publication flags remain false.

The new runtime shell and the workflow's receipt-finalizer block are
byte-identical to V4. The driver changes only request/inventory metadata,
explicit original-source authentication, truthful scope text, module time caps,
and an audit reserve inside the unchanged global compile limit. The original
source checkout authenticates the explicit list `Geometry35`, `Sinz35`, and
`Encoding35`; positional first-five authentication would be wrong for this
minimal dependency order.

## Runtime limits and acceptance conditions

All source, statement, Formal Conjectures, mathlib, Lean 4.33.1 and archive pins
remain unchanged. Compilation uses a job-private runtime and exclusive lock,
a network-disabled read-only container, no retained checkout credentials,
6 GiB memory, two CPUs, 256 processes, and a 512 MiB free-space reserve.

The shell's absolute execution limit remains 3,300 seconds. The total compile
limit remains 1,500 seconds, with 1,320 seconds available to source modules and
180 seconds reserved for the final audit. New-module wall-clock caps are 300,
120, 300, 900, 180, and 900 seconds in the order above; the global deadline
always takes precedence. These are first-run caps, not measured new-source
costs. Budget and pattern sources explicitly request larger local Lean
heartbeat/recursion limits, so the wall-clock, memory, process and disk bounds
remain material protections.

Success requires every exact source to compile freshly, the generated audit to
import all twelve modules, and exactly one allowed-axiom report for each of the
189 requested declarations. Only `propext`, `Classical.choice`, and `Quot.sound`
are allowed. Missing or duplicate reports, malformed messages, source drift,
timeouts, incomplete modules, or compiler errors fail the check.

The finalizer always attempts to emit the actual receipt as one
`HELPER_RECEIPT_BASE64=` line with matching SHA-256 and byte length, bounded to
512 KiB, before preserving failure status. Artifacts upload under `always()`.
Two new offline controls verify missing checkout and the actual changed
driver with empty results; the latter emits 189 missing reports and preserves
explicit exit 37. The previous six finalizer controls remain applicable to the
byte-identical block. No Lean command was run during preparation.

## Review files and remaining scope

`SOURCE_REVIEW.md` records exact proof scope and remaining obligations.
`source-provenance.json` binds sources, prior evidence and reference snapshots.
`review/runtime-changes.diff` shows the driver changes against V4.
`review/A214294IndependentHelperAudit.lean` is the exact audit the driver will
generate. `STATIC_REVIEW.json` and `MANIFEST.json` record offline integrity.

After the manifest is frozen, its read-only verification command is:

```sh
python3 -B hosted-lean-bridges-v1/review/static_check.py --packet hosted-lean-bridges-v1 --check-manifest
```

This packet does not derive all physical budget lower bounds, catalog
completeness, all saved counter/selector/strengthening semantics, a full CNF
auxiliary extension, the full-case contradiction, or the official A214294
target. It does not modify the official checker or run its target check.
`official_checked`, `full_root_accepted`, and `publication_ready` stay false.
