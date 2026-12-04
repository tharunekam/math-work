# Weighted network V3 — exact formula proof repair

This request compiles the complete `WeightedNetwork35Review` module with its
five exact, previously accepted Signed V2 dependencies. Acceptance still requires
**all six modules and all 65 unique allowed-axiom reports**: 54 dependency reports
and the same 11 weighted-network reports. The repaired source remains uncompiled
until this exact request is executed and its genuine result is recovered.

## What changed

Only the proof body of `cross_formula_eq` changes. It exposes clause lists for
append and gate assembly, then reduces the exact saved gate list with the existing
signed substitution definitions. It replaces the previous whole assembled-array
finite decision. These two local proof facts add no public theorem declarations.
The theorem statement, all other proof bodies, imports, definitions, literal gate
and clause data, options, and eleven axiom-print commands are preserved.

The source-author packet and independent source review are pinned in `reference`.
The hosted packet copies that frozen source without further source edits. No
performance improvement or compiler acceptance is assumed from static review.

## Actual evidence behind this repair

Weighted prefix diagnostic run **47282660429** at
`197ebe635f698d036ed585f5a290cb0df6af26c0` returned a false complete result. Its
28,775-byte raw receipt has SHA-256
`8919536693dea356ef3fa91813c0ff5f707b0515dbc7ba4f5bf88e67f1ebc858`.
The exact A prefix passed in 19.216 seconds; B, through
`cross_gates_conservation`, passed in 23.819 seconds. C, which also includes
`cross_formula_eq`, reached its 180-second module limit after 180.819 seconds,
exited `-15`, and recorded `stopped_for: module_timeout`. C's memory-event counter
`max` rose to 5,214 while `oom` and `oom_kill` remained zero. Its logs were empty.

That diagnostic produced 62 allowed reports: the 54 dependencies and eight
renamed A/B reports. Those diagnostic names provide no additional full-module
credit. The failed C module supplies no accepted report or direct internal
progress trace. The comparison motivates the formula-proof repair; it does not
identify an observed compiler event inside that proof.

The earlier full Weighted V2 run **47278861761** remains separately failed. Its
23,772-byte raw receipt, SHA-256
`d2fa6a3c7d1eac358769735961eafaa38e14350ce306a7ec28f9d460d09f32aa`,
records Weighted's `-9` exit after 214.572 seconds and one OOM-kill increment.
Only its five dependencies and 54 reports passed. Both actual false receipts and
their artifact-integrity reports are retained as bounded text references; no ZIP
is copied.

Genuine Signed V2 run **47267141299** remains the full successful dependency
baseline: all five exact sources and all 54 reports passed. Its receipt and
artifact-integrity evidence are retained independently of the two later failed
requests.

## Exact scope

The requested weighted module concerns the saved `cross_exact_three` block:
66 gates, 69 positive boundary literals, and 903 clauses at base rows
60,494–61,396. Its statements connect the signed gate arithmetic, six level
conservation equations, the exact saved formula, and the seven output units.
The concluding claim derives a boundary-bit sum of three from satisfaction of
that exact block.

This request does not add CrossExtension, CrossFold, any Pattern module, or any
diagnostic prefix to its imports. Constructive extension through the complete
network, physical meanings of the boundary bits, the other twenty networks,
complete strengthened-CNF semantics, kernel refutation, other budget cases, and
the official target remain separate obligations. Official/full-target flags stay
false even if all six requested modules pass.

## Unchanged runtime and workflow

The driver derives from frozen hosted Weighted V2. Its only changes are the
weighted source hash, packet revision, and matching validation label. The shell,
finalizer, source policy, compiler commands, dependency-aware scheduler, optional
cgroup observations, allowed axioms, and all acceptance predicates remain exact.
The audit source and required 65-name inventory are unchanged. A successful
partial audit cannot turn any failed module into a successful complete request.

Weighted retains its **300-second cap**. All source compilation shares the same
**1,320-second budget**, with a separate **180-second audit reserve**. The
container remains limited to **6g memory and two CPUs**. No source option override,
heartbeat increase, native evaluation, or new timeout is introduced.

The owned workflow remains `.github/workflows/c3333-weighted-network.yml`, with
name `C3333 weighted counter network` and concurrency group
`c3333-weighted-network-53e3f53c6189`. Its only change is the packet prefix to
`hosted-lean-weighted-network-v3`; twelve exact trigger paths remain on the same
verification branch. Original worker-source authentication remains exactly
Geometry35, Sinz35, and Encoding35.

```sh
python3 -B hosted-lean-weighted-network-v3/review/static_check.py --packet hosted-lean-weighted-network-v3 --check-manifest
```

The focused preparation check covers exact source/body identity, all 65 names,
genuine observations, the complete permitted runtime/workflow delta, and frozen
manifests. It performs no Lean execution, source-author checker, historical
controls, network, Git write, launch, or target-state change. Root owns publication
and result recovery after independent closing review.
