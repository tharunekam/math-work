# Hosted Lean bridges — isolated packet V4

This request compiles the same **12 modules and audits all 189 reports**, with two
remaining source repairs after the actual failed bridge V3 run. Ten exact source
modules already compiled in that run and yielded 149 allowed-axiom reports. Their
bytes, including all four earlier successful repairs, are preserved. The two new
source versions still require compilation and account for the remaining 40 reports.

The historical accounting remains 53 retained dependency reports plus 136 reports
introduced after the original V4 helper run. Of that second group, 96 have now been
checked in the actual bridge V3 partial audit. The whole 189-report request must
pass again; the earlier partial result is not a complete helper acceptance.

## Launch identity

| Field | Exact value |
|---|---|
| Branch | `verification/math-fleet/20261204-c3333-53e3f53c6189` |
| Prefix | `verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189/hosted-lean-bridges-v4` |
| Active workflow | `.github/workflows/c3333-independent-bridges.yml` |
| Workflow name / job | `C3333 independent Lean bridges` / `helpers` |
| Audit module | `A214294IndependentHelperAudit` |
| Revision | `4` |

There are 18 exact trigger paths: the workflow, driver, shell, request, twelve
sources, and two pinned reference files. Root owns publication and launch. Earlier
hosted packets, frozen source packets, and the original final handoff remain unchanged.

## Inventory and actual status

| Module | Reports | Status of the exact source in this request |
|---|---:|---|
| Geometry35 | 23 | Compiled and audited in bridge V3; unchanged |
| Sinz35 | 7 | Compiled and audited in bridge V3; unchanged |
| Encoding35 | 7 | Compiled and audited in bridge V3; unchanged |
| Component35Review | 3 | Compiled and audited in bridge V3; unchanged |
| Projection35Review | 8 | Compiled and audited in bridge V3; unchanged |
| RegionEncoding35Review | 5 | Compiled and audited in bridge V3; unchanged |
| ConcreteCatalog35Review | 11 | Earlier repair passed bridge V3; unchanged |
| CounterGates35Review | 6 | Earlier repair passed bridge V3; unchanged |
| PhysicalSymmetry35Review | 37 | Earlier repair passed bridge V3; unchanged |
| BudgetNormalization35Review | 42 | Earlier repair passed bridge V3; unchanged |
| PhysicalBudgetNormalization35Review | 16 | New source packet V2; uncompiled |
| PatternNormalization35Review | 24 | New source packet V2; uncompiled |
| **Total** | **189** | **149 previously checked; 40 pending corrected sources** |

All 189 public theorem statements and report inventories are preserved.
PhysicalBudget replaces three ambiguous composition applications with explicit
function arguments and literal transform goals. Pattern's source packet records
its limited proof-cost changes while preserving the catalog, definitions, and
24 statements. Ordinary `#check` markers after selected Pattern theorems are
best-effort progress diagnostics; they add no axioms or reports to the audit.

## Genuine V3 failure

Run `47259166210`, job `144794049276`, commit
`a0eadd18db344d0110803487e46ef3136025d29e` failed. The raw receipt is exactly
52,274 bytes with SHA-256
`5236ce8a615969b250b2f9b3d5ceae00e07fcb3c67e632855076267fa8ca01d2`.

All twelve sources were attempted. The first ten compiled. PhysicalBudget emitted
three function-inference errors. Pattern exited with signal 9 (`exit_code = -9`)
after 862.556041713 seconds, with `stopped_for = null`, no compiler errors, and
empty stdout/stderr. **The cause of that termination is unconfirmed.** It is not
reported as a driver timeout, a confirmed memory exhaustion, or a mathematical
failure. The subsequent partial audit succeeded with 149 allowed reports, while
the overall receipt and job correctly remained false/failed.

The exact raw receipt, readback, expected identity, run/job records, and root's
artifact-integrity report are retained. The report binds the actual 2,476,533-byte
artifact ZIP with SHA-256
`608add117d40539d0dc5a9112aafc8716e10fb48e0b1d7cf5f039c446bed0868` and verifies
its sources, objects, and logs against the receipt. The binary stays outside the
hosted packet. Earlier failed and successful receipts remain historical evidence
under their own exact source/request bindings.

## Bounded runtime and diagnostics

The Pattern per-module cap stays **900 seconds**. The source modules share the
same **1,320-second** window, with a **180-second audit reserve** inside the
**1,500-second absolute deadline**. No timeout was increased. Pins, compiler
arguments, polling, dependency scheduling, resource limits, audit selection, and
acceptance predicates retain their existing behavior.

A small optional diagnostic reader captures the raw cgroup `memory.events` text
immediately before and after each actual compiler command. It opens only
`/sys/fs/cgroup/memory.events` with nonblocking and close-on-exec flags, reads at
most 4,097 bytes, and retains at most 4,096 ASCII bytes. Missing, unreadable,
empty, invalid, or oversized readings become JSON null. A no-command path inside
compile_one retains null/null; scheduler skip rows retain their original shape
without these fields. These observations can expose changed memory-event counters;
they do not establish a failure cause on their own and never affect acceptance.

The new reader is independently reviewed and has isolated read-failure controls
that invoke no compiler and perform no actual cgroup reads. The compile function
is compared with the previous exact code after removing only those observations.
All process commands, timeout logic, and the success predicate must match. The
shell, workflow finalizer, artifact upload, strict axiom policy, and all scheduling,
audit, and receipt acceptance functions remain unchanged.

Independent modules continue after failures; failed local dependencies cause
explicit false skip rows. Partial audits remain diagnostic. Acceptance requires
all twelve exact sources compiled, all-module audit scope and exact inventory,
all 189 distinct reports, verified pins, and only `propext`, `Classical.choice`,
and `Quot.sound`. Any incomplete pass remains nonzero. The finalizer emits the
actual bounded receipt as Base64 plus its matching SHA-256 and byte length, and
preserves failure while uploading available artifacts.

## Offline validation

```sh
python3 -B hosted-lean-bridges-v4/review/static_check.py --packet hosted-lean-bridges-v4 --check-manifest
```

The static checks bind all source packets, preserve all ten successful source
bytes, verify the exact two-source changes, validate the genuine V3 failure, and
constrain the runtime delta to source hashes, revision metadata, and the optional
raw diagnostics. Previous scheduler/finalizer controls retain their original
bindings and are not rerun. Only the newly introduced read helper receives its
focused controls. A final independent review is recorded outside the frozen
packet after its manifest is sealed.

No Lean execution, solver search, network requests, Git writes, STATE/lease
changes, or hosted launch occurs during preparation. The actual next bounded run
remains the compilation gate. All results remain conditional research helpers:
geometric admissibility, retained catalog premises, complete saved CNF and
counter-network correspondence, auxiliary assignments, finite refutations, and
the official root theorem retain their existing obligations. Official acceptance,
full-target acceptance, and publication-ready claims remain false.
