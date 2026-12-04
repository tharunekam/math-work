# Weighted prefix diagnostics — independent bounded request

This **diagnostic-only request** requires **eight modules and 70 unique reports**.
It retains the five exact sources and 54 reports accepted in genuine Signed V2,
then checks three exact prefixes of the failed Weighted V2 source under distinct,
closed namespaces. It does not accept the full eleven-report Weighted module or
its six-module / 65-report request.

| Module | Reports | Boundary / purpose |
|---|---:|---|
| Geometry35 | 23 | Exact accepted dependency |
| Sinz35 | 7 | Exact accepted dependency |
| Encoding35 | 7 | Exact accepted dependency |
| CounterGates35Review | 6 | Exact accepted dependency |
| SignedGateAssembly35Review | 11 | Exact accepted dependency |
| WeightedNetwork35ReviewPrefixA | 1 | Through `cross_level_0_conservation` |
| WeightedNetwork35ReviewPrefixB | 7 | Through `cross_gates_conservation` |
| WeightedNetwork35ReviewPrefixC | 8 | Through `cross_formula_eq` |
| **Total** | **70** | **54 dependency reports + 16 diagnostic names** |

A, B and C use `Packing35.WeightedPrefixAReview`,
`Packing35.WeightedPrefixBReview` and `Packing35.WeightedPrefixCReview`.
Their names do not collide when the audit imports all three modules. Each prefix
imports only SignedGateAssembly35Review, so the scheduler can continue another
prefix after a prefix failure. No prefix depends on another prefix.

## Actual failure evidence

Weighted V2 run 47278861761 at head
`59aef16cf812f8cc2c9683643b30ae83f4a2c7fe` failed. Its raw receipt is 23,772 bytes,
SHA-256 `d2fa6a3c7d1eac358769735961eafaa38e14350ce306a7ec28f9d460d09f32aa`.
Five dependency modules and their 54 allowed-axiom reports passed. The full
weighted process exited `-9` after 214.572 seconds with no compiler errors and
empty stdout/stderr. Memory events changed from zero to `max=7572`, `oom=34`,
`oom_kill=1`. The recorded stopping reason is null. The receipt remains false.

The full source's internal failing boundary is unknown. These prefixes provide
bounded observations at the first conservation lemma, all six levels plus global
conservation, and then the concrete clause-list equality. Timing alone is not
used to identify a failing theorem or reduction. The included artifact-integrity
record binds the observed outputs; no artifact ZIP is copied.

## Exact source scope

The source basis is the frozen 84,239-byte Weighted V2 source, SHA-256
`cf4a0b0131c9ea901aa1dcdf904474d6ace0f697153ce33a966435bf0c1e7730`.
Each prefix preserves its exact leading data, definitions and proof bodies,
apart from the one opening namespace substitution, then appends its requested
axiom-report lines and matching namespace close. The construction reference
records exact cuts and any diagnostic-only comment.

The sixteen names under the new namespaces are diagnostic bookkeeping and
provide no additional full Weighted theorem credit. The full eleven-report
source and all 65 reports in its original request remain separately required
and unaccepted. No concrete extension fold, complete CNF, physical interpretation,
kernel refutation or official target result is asserted.

## Dedicated workflow and unchanged bounds

| Field | Value |
|---|---|
| Branch | `verification/math-fleet/20261204-c3333-53e3f53c6189` |
| Prefix | `verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189/hosted-lean-weighted-prefix-v1` |
| Workflow | `.github/workflows/c3333-weighted-prefix.yml` |
| Name / job | `C3333 weighted prefix diagnostics` / `helpers` |
| Concurrency group | `c3333-weighted-prefix-53e3f53c6189` |
| Kind / revision | `hosted_weighted_prefix_diagnostics` / `1` |
| Audit module | `A214294IndependentHelperAudit` |

The dedicated workflow has fourteen exact trigger paths: itself, driver, shell,
request, eight sources and two pinned references. Its independent concurrency
group does not cancel the separate cross-extension or Pattern workflows.

Each prefix has a **180-second cap**. The existing **1,320-second source window**
and **180-second audit reserve** remain inside the **1,500-second absolute budget**,
with **6g memory** and two CPUs. Original worker-source authentication still
covers Geometry35, Sinz35 and Encoding35. No source option override is added.

The runtime derives from successful Signed V2. Inventory, identity/counts,
per-prefix cap entries, matching validation labels and descriptive scope are the
only driver changes. Compiler commands, pins, source policy, scheduler, cgroup
observations, strict acceptance predicates, shell and finalizer are unchanged.
Complete diagnostic acceptance requires all eight exact sources and all 70
distinct requested reports with only `propext`, `Classical.choice` and `Quot.sound`.
An incomplete or partial audit remains a failed request.

## Preparation status

The prefix sources are uncompiled. The genuine Signed V2 receipt, exact failed
Weighted V2 receipt, source construction and independent source review are bound
as references. Focused checks verify exact reconstruction, names/import closure,
whole permitted runtime/workflow delta and manifests. Historical controls and
source-author checks are not rerun.

```sh
python3 -B hosted-lean-weighted-prefix-v1/review/static_check.py --packet hosted-lean-weighted-prefix-v1 --check-manifest
```

No Lean, solver, network, Git write, hosted launch, archive copy or target-state
change occurs during preparation. Existing frozen and active packets remain
unchanged. Root owns publication and observed-result recovery after independent
closing review; official/full-target/publication-ready flags remain false.
