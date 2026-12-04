# Pattern parity — bounded proof comparison

This is a **diagnostic-only comparison of two four-report prefixes**. Both stop
after the same `transposeRows_parity` statement. Prefix I preserves the original
full V4 proof; prefix J uses the new full V5 candidate proof. Together with the
two exact accepted dependencies, the request requires **four modules and all 68
unique reports**.

| Module | Reports | Basis |
|---|---:|---|
| Geometry35 | 23 | Exact accepted dependency |
| PhysicalSymmetry35Review | 37 | Exact accepted dependency |
| PatternPrefixIReview | 4 | Full V4 through `transposeRows_parity` |
| PatternPrefixJReview | 4 | Candidate V5 through the same statement |
| **Total** | **68** | **60 dependency reports + 8 diagnostic names** |

The prefixes use the distinct, closed namespaces `Packing35.PatternPrefixIReview`
and `Packing35.PatternPrefixJReview`. Both import only PhysicalSymmetry35Review
and neither depends on the other. Their first four public statements match under
the namespace substitution. The candidate changes the parity proof to use a
local Boolean certificate and symbolic extraction; the source author owns that
new proof. The underlying literal data, definitions, public statements, options
and imports are preserved.

## Actual evidence

Prefix V3 run 47279022803 at head
`8132bd7ed766ce841a54641734cee3fedd6c4d4d` failed. Its 26,039-byte receipt,
SHA-256 `58e1ef6e840229680a3170dff9d51d8061a9ed06d789fbdc278c01ad685bd179`,
records the two accepted dependencies and 60 allowed-axiom reports. F, G and H
each reached their 180-second module cap, exited `-15`, and recorded
`stopped_for: module_timeout`. Their logs contained no compiler errors or other
output, and all recorded memory-event counters remained zero. These were bounded
timeouts, not observed OOM kills.

Earlier full V6 run 47274716696 remains a separate failed observation. Its raw
receipt SHA-256 is
`bb42e2bf84768b3b2f1f5b239fc73783e58f4ef8f6e8da3b4b397b5a2cb58871`.
The full V4 Pattern process exited `-9` after 890.105 seconds with one recorded
OOM kill. That run retained 165 reports from eleven successful modules.

Both raw receipts and artifact-integrity references are included. Their failures
remain explicit. No internal failing theorem is inferred from timing or buffered
logs. The paired prefixes test the earliest new parity certificate boundary under
the same limits; no performance improvement is claimed before actual execution.
No artifact ZIP is copied.

## Exact construction and limits of the comparison

The construction reference binds each prefix to its own exact full-source basis,
cut boundary, namespace substitution, requested reports and closing command.
Prefix I's basis is the frozen V4 source; prefix J's basis is the separately
reviewed V5 candidate. Retained proof bytes are copied from those sources without
further edits. The full candidate's change record and independent source review
are included as provenance.

The eight names under the diagnostic namespaces provide **zero additional full
Pattern theorem credit**. The **26 full Pattern reports and complete 191-report
bridge request remain separately required and unaccepted**. A successful prefix
does not prove the later normalization/physical statements absent from it.

If one prefix fails, the unchanged scheduler can still compile the independent
other prefix and audit successful modules. Those partial observations remain a
failed complete request: all four modules and all 68 reports are required for
whole diagnostic acceptance.

## Workflow and unchanged runtime

The request uses the owned `.github/workflows/c3333-pattern-prefix.yml`, retaining
the name `C3333 Pattern prefix diagnostics` and concurrency group
`c3333-pattern-prefix-53e3f53c6189`. It targets the new packet prefix
`verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189/hosted-lean-pattern-parity-v1`
on the same verification branch. The explicit packet kind is
`hosted_pattern_parity_comparison`, revision 1. Ten exact workflow paths bind the
workflow, driver, shell, request, four sources and two pinned references.

Each prefix remains capped at **180 seconds**. The **1,320-second source budget**,
**180-second audit reserve**, **6g memory** and two CPUs are unchanged. Original
worker-source authentication remains **Geometry35 only**. No option or resource
limit is raised.

The runtime derives from the frozen Pattern prefix V3 driver. Changes are limited
to inventory, explicit comparison identity/counts, matching labels and descriptive
scope. The shell, finalizer, compiler commands, source policy, scheduler, cgroup
observations and strict acceptance predicates remain unchanged. Only `propext`,
`Classical.choice` and `Quot.sound` are allowed in every required report.

```sh
python3 -B hosted-lean-pattern-parity-v1/review/static_check.py --packet hosted-lean-pattern-parity-v1 --check-manifest
```

Preparation checks bind exact source reconstruction, matching statements and
distinct report inventories, actual evidence, the whole allowed runtime/workflow
delta and frozen manifests. No Lean, solver, source-author checker, historical
controls, network, Git write, launch or target-state change is performed. Root
owns publication and actual-result recovery after independent closing review.
The candidate and prefixes remain uncompiled, and official/full-target flags
remain false.
