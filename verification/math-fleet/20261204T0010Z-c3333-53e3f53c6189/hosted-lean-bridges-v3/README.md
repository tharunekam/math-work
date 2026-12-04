# Hosted Lean bridge review — isolated packet V3

This new request compiles the same **12 modules and audits all 189 theorem
reports**, incorporating four source repairs prompted by the actual failed V2
run. The repaired sources and their two dependent modules remain uncompiled.
The six retained dependencies contribute 53 previously checked reports; the six
new modules contribute 136 reports that must all pass in this new run.

## Publication identity

| Field | Exact value |
|---|---|
| Branch | `verification/math-fleet/20261204-c3333-53e3f53c6189` |
| Packet prefix | `verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189/hosted-lean-bridges-v3` |
| Active workflow | `.github/workflows/c3333-independent-bridges.yml` |
| Workflow name | `C3333 independent Lean bridges` |
| Job | `helpers` |
| Audit module | `A214294IndependentHelperAudit` |
| Request revision | `3` |

The workflow has 18 exact trigger paths: itself, the driver, shell, request,
twelve module sources, and two pinned reference files. Root owns publication and
the actual run. Earlier hosted packets, source packages, and the original final
handoff remain immutable. The existing bridge workflow will point to this new
prefix when root publishes it; the separate V4 workflow is unchanged.

## Exact module inventory

| Order | Module | Reports | Current source status |
|---:|---|---:|---|
| 1 | Geometry35 | 23 | Previously checked; checked again in V2 |
| 2 | Sinz35 | 7 | Previously checked; checked again in V2 |
| 3 | Encoding35 | 7 | Previously checked; checked again in V2 |
| 4 | Component35Review | 3 | Previously checked; checked again in V2 |
| 5 | Projection35Review | 8 | Previously checked; checked again in V2 |
| 6 | RegionEncoding35Review | 5 | Previously checked; checked again in V2 |
| 7 | ConcreteCatalog35Review | 11 | Repaired in source packet V3; uncompiled |
| 8 | CounterGates35Review | 6 | Repaired in source packet V2; uncompiled |
| 9 | PhysicalSymmetry35Review | 37 | Repaired in source packet V2; uncompiled |
| 10 | BudgetNormalization35Review | 42 | Repaired in source packet V2; uncompiled |
| 11 | PhysicalBudgetNormalization35Review | 16 | Unchanged source; skipped in V2 |
| 12 | PatternNormalization35Review | 24 | Unchanged source; skipped in V2 |
| | **Total** | **189** | **53 retained + 136 new reports** |

All theorem statements, explicit data, imports, and report inventories remain
unchanged. The Budget repair replaces the failing derived `Fintype D4`
implementation with an explicit computable instance over the unchanged list of
eight symmetries. The other three repairs change proof bodies only. Each source
is copied exactly from its newly frozen packet and pinned in both the request
and the driver.

## Actual failed V2 evidence

Run `47255646826`, job `144782132065`, at commit
`52c8169a6a2179a7942c6aac32ac6b0111738bde` failed. Its raw receipt is exactly
101,923 bytes with SHA-256
`140b2bf45054b89b6cb3cf695785d29fe5bd50a6f9818c32145935b58135214e`.

The real scheduler continued after independent failures. Six retained modules
compiled; ConcreteCatalog, CounterGates, PhysicalSymmetry, and BudgetNormalization
failed; PhysicalBudgetNormalization and PatternNormalization were explicitly
skipped because required local imports failed. The diagnostic audit compiled
successfully and reported the 53 retained declarations. The full receipt remained
false and the job failed, as required.

The packet retains the exact raw receipt, corrected expected audit identity,
readback, run/job records, and root's artifact-integrity report. That report binds
the actual 1,055,982-byte artifact ZIP with SHA-256
`eb1f5e5b7928d6a9e35b0bcf67d784312ba6054c1c650f792bce1ec81ddae26a` and checks its
sources, objects, and logs against the receipt. The binary ZIP stays outside this
hosted packet. The initial local assessment using the wrong audit-module name is
historical and is not used as an acceptance observation.

The earlier successful V4 receipt is also preserved: run `47249685853`, 23,547
bytes, SHA-256
`01ba7a25c60f2d254f82a4d0d329ffd3f8dbe1931fca8aaf71bf0f1265416a40`.
Its ten modules and 69 reports apply only to those exact previous sources. The
new request requires all twelve modules and all 189 reports again.

## Four repairs

| Module | Actual issue addressed | Limited repair |
|---|---|---|
| ConcreteCatalog35Review | Two injectivity proofs lost useful equality structure during broad simplification. | First prove equal quadrant tags, preserve the numeric equality, derive successive coordinate equalities, and reconstruct the product with `Prod.ext` and `Fin.ext`. |
| CounterGates35Review | `decide` could not reduce opaque array evaluation; broad arithmetic simplification exceeded recursion depth. | Rewrite `Array.all` to `List.all` through the pinned theorem, then retain the finite Boolean checks; explicitly substitute the sum/carry equalities for arithmetic. |
| PhysicalSymmetry35Review | The pair involution and Boolean-negation tuple goals were left unsolved. | Apply the instantiated involution via `congrArg`, then close the Boolean residue by definitional equality. |
| BudgetNormalization35Review | Derived `Fintype` completeness failed. | Supply an explicit instance using the existing eight-element symmetry list and constructor cases. |

Each repair has a separate frozen source packet with its exact diff and genuine
failure evidence. Static reviews found no concrete remaining blocker. Elaboration
and kernel checking remain necessary.

## Runtime and acceptance

The V2 driver is preserved except for four source hash constants, the revision
number, and the corresponding request-validation error label. Scheduling,
compiler invocation, dependency checks, partial audits, receipt evaluation, and
all acceptance predicates are byte-identical. The shell and workflow finalizer
are also byte-identical to V2/V4.

The runtime keeps the same 1,500-second absolute compile deadline: a shared
1,320-second source window plus a 180-second audit reserve. Per-module caps remain
upper bounds within that shared window. The fixed archive, toolchain, formal
checkout, Mathlib, statement, and source pins are unchanged. The workflow retains
read-only contents permission, the bounded container, and artifact upload even
after failure.

Independent modules continue after a failure. Failed local imports cause explicit
false skip rows with exit 125 and no compiler command. Partial audits use only
successful modules and remain diagnostic. Any incomplete source pass returns
nonzero even if its partial audit succeeds. Acceptance requires all twelve exact
sources compiled, the full audit scope and inventory, all 189 distinct reports,
verified pins, and only `propext`, `Classical.choice`, and `Quot.sound` as axioms.
The finalizer emits the exact bounded receipt bytes with Base64, SHA-256, and byte
length while preserving a nonzero outcome.

## Offline validation

```sh
python3 -B hosted-lean-bridges-v3/review/static_check.py --packet hosted-lean-bridges-v3 --check-manifest
```

The static checker validates the exact source copies, 189 unchanged theorem
headers, imports, source policy, pins, manifests, workflow paths, actual failed
V2 evidence, and the narrowly permitted driver delta. Earlier receipt-console
and scheduler controls are retained with their original V2 hashes as historical
evidence; they are not relabeled or rerun for V3. The actual V2 failure confirms
continuation, dependency skipping, partial-audit behavior, and a false overall
receipt under the same runtime functions.

No Lean execution, solver search, network requests, Git writes, or launch occurs
during this preparation. The external counter-network audit remains separate
computational evidence and contributes no Lean module or theorem report.

## Remaining scope

These are conditional research helper results. Physical symmetry does not supply
geometric admissibility inequalities; finite normalization retains those
hypotheses. The NW pattern result retains actual catalog membership. Primitive
adder gates and region-core semantics do not establish the complete saved
counter network, selectors, numeric relabeling, auxiliary assignment, all finite
case refutations, or the official target theorem. Official acceptance,
full-target acceptance, and publication-ready claims remain false.
