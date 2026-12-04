# Cross extension — independent hosted request

This request requires **six exact modules and all 63 reports**. It retains the
five sources and 54 reports accepted in genuine Signed V2 run 47267141299, and
adds nine uncompiled generic lemmas from repaired CrossExtension35Review.
The new module imports only SignedGateAssembly35Review.

| Module | Required reports |
|---|---:|
| Geometry35 | 23 |
| Sinz35 | 7 |
| Encoding35 | 7 |
| CounterGates35Review | 6 |
| SignedGateAssembly35Review | 11 |
| CrossExtension35Review | 9 |
| **Total** | **63** |

## Exact proposed scope

`writeFresh` assigns two fresh natural-number IDs, `bound + 1` and `bound + 2`.
The lemmas establish their assigned values and preserve every earlier ID at most
`bound`, signed-literal truth at those IDs, and any CNF formula whose variables
are all bounded that way. The half- and full-adder extension lemmas assign the
sum/carry values so the new instantiated gate holds while earlier IDs retain
their values. Inputs may repeat and have either polarity; their only freshness
hypotheses are bounds on the input IDs. A final lemma characterizes the seven
Boolean bits whose weighted value is three.

These generic helpers do not implement the concrete 66-step fold, its allocation
and clause-support invariant, or extension to the exact 903-clause block. They
do not import WeightedNetwork35Review or assume that a pending weighted run
has succeeded. Physical boundary meanings, other networks, the complete CNF,
kernel refutation and official target remain separate obligations.

The source is 6,588 bytes, SHA-256
`8ce92f728f0490b3270d5b4fa446db7686e66ec9173254ef90dbadac727a33dc`.
Its frozen source manifest is SHA-256
`62701b5064947a12dfdd1e80630733fd7f8f377a455e69e40fdf27987a9513b9`.
All nine new lemmas and their resource behavior remain **uncompiled/unmeasured**.

## Repair and corrected review history

The first source used the reserved Lean keyword `variable` as a binder. The
original static review missed that syntax blocker. After a genuine compiler
rejected the same spelling in the separate Weighted module, source V2 renamed
42 code occurrences to the previously unused identifier `idx`. Comments and
all other source bytes are unchanged. The extension module itself has not yet
had a compiler run; the Weighted error is not represented as its own diagnostic.

The original review is preserved together with the explicit superseding
correction, SHA-256
`edc2b9ae3105dc6493271b71a7c35ef63e9b3ab79a8651d0a7643b37134b2fc4`.
The subsequent independent V2 source review is also included, SHA-256
`d508aa57e66bfbe2e31d566a9907f1336d523b3ce1008508c1021868746329cf`.
It found no further concrete source/API blocker, while retaining the need for
actual Lean compilation. The source packet's earlier “not independently reviewed”
status is preserved as a historical record; this later review accompanies it.

The allocation-check reference is finite data evidence only. It is not counted
as a Lean theorem or as a proof of the absent concrete fold.

## Genuine dependency evidence

Signed V2 run 47267141299 at head
`a78be2d1a88df4fb667b658f2b2dcf30b2e5360e` accepted the exact five retained
sources and all 54 allowed-axiom reports. Its raw receipt is 21,307 bytes,
SHA-256 `dcaa3b3f00c8f857024f5ffb629d0f655a531e8069c390057a11f294cc3e89f8`.
The raw receipt, readback and artifact-integrity references are included.
No artifact ZIP is copied. Prior dependency acceptance does not accept this new
request; all six sources and all 63 reports must pass again.

## Dedicated identity and unchanged runtime

| Field | Value |
|---|---|
| Branch | `verification/math-fleet/20261204-c3333-53e3f53c6189` |
| Prefix | `verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189/hosted-lean-cross-extension-v1` |
| Workflow | `.github/workflows/c3333-cross-extension.yml` |
| Workflow name / job | `C3333 cross extension` / `helpers` |
| Concurrency | `c3333-cross-extension-53e3f53c6189` |
| Kind / revision | `hosted_cross_extension` / `1` |
| Audit module | `A214294IndependentHelperAudit` |

The twelve exact triggers bind the dedicated workflow, driver, shell, request,
six sources and two pinned references. Runtime changes from successful Signed V2
are limited to inventory, identity/counts, a new cap entry, matching validation
labels and descriptive receipt limitations. Process commands, source policy,
scheduler, cgroup observations, pins and acceptance predicates remain unchanged.
The shell and finalizer are exact. Original worker authentication still covers
Geometry35, Sinz35 and Encoding35.

The new module has a **180-second cap**. The shared limits remain **1,320 seconds
for sources plus a 180-second audit reserve**, inside the **1,500-second absolute
budget**, with **6g memory** and **two CPUs**. The source has no local option
override. All six exact sources, the full audit scope and all 63 distinct reports
with only `propext`, `Classical.choice` and `Quot.sound` are required. Partial
diagnostics remain failures for this request.

```sh
python3 -B hosted-lean-cross-extension-v1/review/static_check.py --packet hosted-lean-cross-extension-v1 --check-manifest
```

Preparation checks bind the accepted dependency bytes, nine-name inventory,
minimal repair and corrected review history, whole runtime/workflow delta and
frozen manifests. They do not run Lean, the allocation checker, historical
controls, a solver, network, Git writes or a hosted job. Root owns publication
and actual-result recovery after independent closing review. Existing active
packets remain unchanged, and official/full-target/publication-ready flags stay
false.
