# Pattern prefix diagnostics — isolated hosted request

This request checks **4 modules / 65 reports** solely to compare two exact
truncations of the failed Pattern source. It is a diagnostic job. Success does
not accept the full 24-report Pattern module, the 189-report bridge request, or
the target theorem.

| Module | Reports | Scope |
|---|---:|---|
| Geometry35 | 23 | Exact dependency already compiled in bridge V5 |
| PhysicalSymmetry35Review | 37 | Exact dependency already compiled in bridge V5 |
| PatternPrefixAReview | 2 | Original catalogRows_size and transposeRows_size |
| PatternPrefixBReview | 3 | The same two facts, followed by catalogIndex_bounded |

The prefix namespaces are Packing35.PatternPrefixAReview and
Packing35.PatternPrefixBReview. Their five fully qualified report names are
distinct. Both modules import only PhysicalSymmetry35Review and are independent
of each other. Geometry35 is the only original worker source authenticated by
the original-source staging path. PhysicalSymmetry remains its exact frozen,
already-compiled source.

## Exact construction and interpretation

The source packet c3333-pattern-prefix-diagnostic-v1 constructs each module from
the exact failed full source SHA-256
43edc5cc8dc98d69f7679093d7dd313c4c139394ba50c4eaec7626700a397162.
Prefix A cuts through the original second #check at byte 19,823; B cuts through
the third at byte 19,948. Each adds a diagnostic comment, renames one namespace,
then appends its exact axiom prints and matching namespace close. All retained
definitions, tables, source options and proof bodies remain byte-identical.
The preparation checker reconstructs both files from these exact operations.

The two size facts and the third bounded-index fact retain `decide +kernel`.
No proof is replaced, no table is reduced, and no acceptance condition is relaxed.
These sources are uncompiled. Their eventual outcomes compare the behavior of
the two truncated modules; a resource failure alone does not establish a false
mathematical statement or identify an internal compiler operation.

The original full source remains frozen. Its remaining declarations and physical
normalization endpoints are absent from this diagnostic job. The five prefix
reports must never be counted as completion of its 24 reports.

## Genuine preceding failure

Bridge V5 run 47266297729 at head
330124f883bbf0a30a9616edc2c3f0b7f5d65b26 produced the exact 55,497-byte receipt
SHA-256 dfcd690e208999dbfab1e7a9196c4234c84fc09235362f90d444e978c27fe984.
Eleven sources compiled and their partial audit produced 165 allowed reports.
Full Pattern exited -9 after 53.25077604499995 seconds, with no compiler errors,
empty stdout/stderr, and stopped_for null. Its raw cgroup counters changed from
zero to max=58, oom=1 and oom_kill=1. No theorem location was observed. The whole
request correctly remained false.

The packet retains the genuine raw receipt, run/job/readback identity and
artifact-integrity reference. That report binds the 2,533,232-byte artifact ZIP
SHA-256 4c62b20d88fc9169b19d52ce8b1d72724da9091ea9db61a4204080c1ebab228d.
Root archives the binary separately. Geometry and PhysicalSymmetry supply the
60 previously checked reports selected here; all 65 reports must pass in this job.

## Dedicated identity and unchanged controls

| Field | Value |
|---|---|
| Branch | `verification/math-fleet/20261204-c3333-53e3f53c6189` |
| Prefix | `verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189/hosted-lean-pattern-prefix-v1` |
| Workflow | `.github/workflows/c3333-pattern-prefix.yml` |
| Workflow name / job | `C3333 Pattern prefix diagnostics` / `helpers` |
| Concurrency group | `c3333-pattern-prefix-53e3f53c6189` |
| Kind / revision | `hosted_pattern_prefix_diagnostics` / `1` |
| Audit module | `A214294IndependentHelperAudit` |

The workflow has ten exact paths: itself, driver, shell, request, four sources,
and two pinned references. The other hosted workflows and packets are untouched.

The runtime is derived from bridge V5 with inventory, identity, original-source
selection, resource-entry and descriptive scope changes only. Compiler commands,
source policy, pins, dependency scheduling, partial audit rejection, cgroup reads,
success predicates, receipt finalization and artifact handling are unchanged.
The shell and finalizer are exact. Historical runtime controls are not rerun.

Each prefix has a **180-second cap**. Geometry retains 480 seconds and
PhysicalSymmetry retains 300 seconds. The unchanged global budget is **1,500
seconds**, comprising a **1,320-second source window** and **180-second audit
reserve**. Per-module caps share that window; there is no resource increase.

Acceptance requires all four exact source successes, all-module audit scope and
inventory, all 65 distinct reports, verified pins, and only propext,
Classical.choice and Quot.sound. An incomplete diagnostic pass remains nonzero.
A successful diagnostic receipt still makes no full Pattern or target claim.

## Preparation

```sh
python3 -B hosted-lean-pattern-prefix-v1/review/static_check.py --packet hosted-lean-pattern-prefix-v1 --check-manifest
```

Focused checks cover exact prefix construction, distinct inventories, the genuine
failure/dependency evidence, the whole permitted runtime/workflow delta, and
frozen manifests. No Lean, solver, network, Git write, target-state/lease change
or launch occurs here. Root owns launch after independent closing review.
