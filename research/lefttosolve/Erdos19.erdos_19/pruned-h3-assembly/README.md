# Pruned census and the H3 matching extension

The ninth census layer has 156,962 representatives. Checking all their original-coordinate physical line assignments gives 9,029,667 assignments to twelve colors. The arithmetic cut certifies every continuation of 129,404 representatives. The remaining 27,558 need only 1,650,513 physical assignments. Their ordered original indices and decimal words have SHA-256 `7e1dd9c7f1272948183960c66e78f106302325fee213dad253b30ae78571fdc3`. Sorting the masks of each survivor, then sorting their comma-separated decimal rows, gives the same set digest as the independent 156,964-row census formerly used for rank nine, `9551b55911fb045b2381f9bfd55296d3b331de0bfe7b5b2e80974f476de5f67e`.

The arithmetic certificate applies to any legal continuation of an arbitrary physical family represented by that model. The alternative gives a twelve-color completion below one matching of new large lines. One additional color covers every member of that matching. At rank ten one can remove a largest line. At rank eleven every large line is a triple and there is always a disjoint pair. The resulting nine-line parent is one of the two cases above. The literal local declaration is `E19PrunedFreshH3.registered : E19RegisteredPalette.H3`. Its native status depends on the original six-line induction, the three subsequent geometric transitions, the lower palette banks, the checked ninth-row physical bank, and the final matching-extension modules.

## Original-coordinate check of both terminal layers

A second search extends the 27,558 surviving ninth rows directly. It checks all 1,636,362 first successors and all 39,763,658 ordered second successors from the representative extension generator. Missing-site and five-color cases have the same counts as the adjacent terminal-successor-certificates packet. For each exceptional case the new generator colors the actual rows and all uncovered physical pairs in their original site coordinates.

| Affine color priority `i ↦ ai+b (mod 12)` | Ten rows | Eleven rows |
| --- | ---: | ---: |
| (1,0) | 10,348 | 323,962 |
| (7,0) | 110 | 4,137 |
| (5,0) | 5 | 298 |
| (11,0) | 1 | 38 |
| (1,1) | 0 | 3 |
| (5,2) | 0 | 1 |
| Total | 10,464 | 328,439 |

The 18,981,025 assignments in these 338,903 exceptional cases all passed color-range and intersection checks, including twelve different colors at the twelve spokes incident with site 12. The complete ordered terminal digest is `dea057be8b5d5d0e8119bf053ea2014518ff3ed2b27a48b8ec0617cdfda42a03`. Each word uses one hexadecimal digit per physical line with the first line in its low digit. The four cases requiring a nonzero color offset are included explicitly in the summary.

## Replay

Use the adjacent terminal-successor-certificates README to build `erdos19-replay/original.mjs` and `erdos19-replay/rank-9.json`. Node 22 or newer can then reproduce the two computations.

```sh
packet=research/lefttosolve/Erdos19.erdos_19/pruned-h3-assembly
node "$packet/nine-spare.mjs" erdos19-replay/rank-9.json erdos19-replay/nine-decisions.json --all
for chunk in $(seq 0 27); do
  node "$packet/physical-successors.mjs" erdos19-replay/original.mjs erdos19-replay/rank-9.json erdos19-replay/physical "$chunk"
done
```

The optional `--emit` argument to `physical-successors.mjs` preserves each parent's complete terminal proof packet in a compressed file. The ninth-row generator writes one arithmetic-cut or twelve-color word for every input representative. All data generators check the ordered digest of the input geometry.

## Kernel objects and source size

The full modular proof uses authenticated objects from independent native Lean 4.33.1 jobs. The workflow checks for the specific prerequisite artifact from each contributor, resolves the actual source-import graph of the literal registered declaration, authenticates matching source and recorded object receipts, and elaborates the final semantic joins again under the pinned Mathlib revision. The complete computational replay already passed. A successful join requires its own exit-zero compiler receipt and axiom audit.

The expanded modular witnesses exceed the upstream single-file limit. These generated modules provide a separately auditable reference for a compact source or a fully discharged hierarchy of registered steps. This research packet does not constitute an upstream solution submission.
