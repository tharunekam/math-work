# Weighted V4 — minimal repair for the observed formula equality error

This request retains the complete **six-module / 65-report** inventory: the five
exact accepted Signed dependencies and the same eleven weighted-network
statements. The repaired full module remains uncompiled until this exact request
produces a genuine successful result.

## Actual V3 failure and exact repair

Run **47286988679**, job **144885948306**, at
`14c3bb0c2165e2e320a59a52ae65af3c6d85ffa4` returned a false complete result.
Weighted exited 1 after 36.634 seconds. Its single compiler error at **line 1416,
column 43** reported that `rfl` could not close the formula-list equality: the
remaining right side contained a fold over concatenated gate levels with mapped
clause arrays. Every recorded memory-event counter stayed zero. No OOM kill or
module timeout was recorded.

The 38,265-byte raw receipt has SHA-256
`991cd79a99f119dad2b695eb5d03c6aa58ce6407621841e5daf94b500eb18400`.
Its artifact-integrity report passed. Both are included as bounded text; no ZIP
is copied. The five dependencies and their 54 allowed-axiom reports passed, while
all eleven full Weighted reports remained unaccepted.

Only the final simplification block inside `cross_formula_eq` changes, from
212 bytes to 316 bytes, including the terminating newline. The new block first
exposes concatenated gate lists, then expands the list fold, then simplifies
concrete gate formulas and mapped clause arrays before the existing `rfl` check.
Every byte outside that block remains unchanged.

The source-author manifest, exact diff, and independent review are pinned in
`reference`. All eleven statements, other ten proof bodies, existing local proof
facts, imports, options, 66 saved gates, 903 saved clauses and axiom-print commands
are preserved. No helper theorem, native mode, source-option override or increased
reduction limit is introduced. Static review makes no compiler-acceptance or
measured-performance claim.

## Same scope and acceptance requirements

The module concerns the saved `cross_exact_three` block at base rows
60,494–61,396, with 66 gates and 69 positive boundary literals. Its statements
derive level conservation and a boundary-bit sum of three from satisfaction of
that block. Constructive extension through the full network, physical meanings
of the bits, the other twenty networks, complete strengthened-CNF semantics,
kernel refutation, other budget cases and the official target remain separate.

The exact five dependencies have genuine full acceptance from Signed V2 run
47267141299; its receipt and integrity evidence remain included. Neither that
success nor prior partial diagnostics accept this request. **All six modules and
all 65 original names must pass again.** A partial audit cannot turn a failed
source pass into complete acceptance. Official/full-target flags remain false
even if this conditional helper request later passes.

## Exact runtime preservation

The frozen hosted V3 driver changes only the Weighted source hash, packet revision
and matching validation label. The shell, console receipt finalizer, compiler
commands, strict source policy, scheduler, cgroup observations, allowed axioms,
acceptance predicates and 65-name audit remain unchanged.

Weighted keeps its **300-second cap**, within the same **1,320-second source
budget plus 180-second audit reserve**, **6g memory** and **two CPUs**. Original
worker-source authentication remains Geometry35, Sinz35 and Encoding35. The owned
`.github/workflows/c3333-weighted-network.yml` changes only its packet prefix to
`hosted-lean-weighted-network-v4`, preserving the group and twelve exact paths.

The archived CrossFold V1 scaffold remains an unchanged blocked snapshot. This
packet neither revises its failed gate nor launches Fold. The separate full V7
packet and workflow remain untouched.

```sh
python3 -B hosted-lean-weighted-network-v4/review/static_check.py --packet hosted-lean-weighted-network-v4 --check-manifest
```

Focused preparation checks exact block replacement, source and statement
inventories, genuine failure and dependency evidence, the complete permitted
runtime/workflow delta, and frozen manifests. No Lean execution, source-author
checker, historical controls, network, Git write, launch, or ZIP copy is performed.
Root owns publication and observed-result gates after independent closing review.
