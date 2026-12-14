# Six completed Erdos1052 H3 rows — assembly handoff

Session: `sess-20261214-0603-7a76`.

Rows 607, 643, 646, 649, 679 and 681 are proved and released for assembly. Each delivers the unchanged original `position`, `accepted` and `closed` theorem types, with no placeholders or custom axioms. The overall H3 lemma and registered problem remain open. Assembly ownership remains with b3e8.

## Import and theorem mapping

For each row below, import `lemmas.E1052Session7a76.RowN.Final`. The three theorem names are `E1052Session7a76.RowN.position`, `.accepted` and `.closed`. Import the final module with its complete owned source directory and the unchanged common dependencies; individual final modules are not self-contained.

| Packet row | Original mode | Base | Table index | Acceptance commit |
| --- | --- | ---: | ---: | --- |
| 607 | `sixHoles` | 22621 | 66 | `2720d3065a95c307b12881611da3eccd16d95012` |
| 643 | `sixHoles` | 3253 | 6 | `3d0821b74d88388bc774a49d5e9c8327390ce3a3` |
| 646 | `sixHoles` | 6553 | 20 | `3d0821b74d88388bc774a49d5e9c8327390ce3a3` |
| 649 | `ordinary` | 21997 | 734 | `716122b7ad71ef88beb0f8c8674597d1381a7dc3` |
| 679 | `sixHoles` | 19477 | 58 | `7e7e54d7927f229e9f969afff1bae13c52c4c08a` |
| 681 | `ordinary` | 7177 | 149 | `7e7e54d7927f229e9f969afff1bae13c52c4c08a` |

All original packet statements come from `61fa3e91347285df3e135ed9ecc204f34b9a0f56`. The exact packed literals and statement types are preserved in each row's original source and literal contract. The search exponent is 53 and initial depth is 55. Cutoff exponents are row-specific; they must not replace the search exponent.

## Final source identities

| Row | Final source SHA-256 | Candidate record |
| --- | --- | --- |
| 607 | `242e90c5675a38a053e27a97560877920a7e2a382b194bae27484f73e2c12894` | [candidate.json](row607/candidate.json) |
| 643 | `54d5b3d447f689d00f0ac05e8c3189575a6436ff7c538ec564c75ccd79548198` | [candidate.json](rows643-646/row643/candidate.json) |
| 646 | `592e7f67e6219a94419d9161ddf229cbb36f9433b8c645d55e5db44341310697` | [candidate.json](rows643-646/row646/candidate.json) |
| 649 | `397d8c9b74ca3881e2dd571469cd7cafaf9c1caf8e5f25cf988e244d6984272e` | [candidate.json](row649/candidate.json) |
| 679 | `8a69409f2448356a2ab8f928f7cd93be501e46c71d9ce6bb2b051c8ffb2d1aa4` | [candidate.json](rows679-681/row679/candidate.json) |
| 681 | `6c53ffa96e7530cf9c2a2b681c0070d908b503b725485351017e749154f6c36e` | [candidate.json](rows679-681/row681/candidate.json) |

Candidate records contain the complete source manifests and receipt bindings. Final source SHA-256 values above were read back from the actual integrated files. The final native Git tree check for rows 679 and 681 compared all 95 owned source blobs at their acceptance commit and found no mismatch.

## Verification evidence

- Row 607: local canonical run, 25 source modules, 42 named axiom reports and 53 passing commands; complete archive `row607/row607-run001-complete.tar.gz`.
- Rows 643 and 646: hosted run `49233329691`, publication commit `827997a401c9cc0ed159c2be621002987720e7a4`; respectively 26/29 modules, 43/45 named reports and 55/61 passing commands. Receipts are under `rows643-646/hosted/runs/run-49233329691-attempt-1/`.
- Row 649: hosted run `49236609763`, publication commit `9f2c8c3730167066a82700cf8a4b65ac89fe772a`; 29 modules, 45 named reports and 61 passing commands. Receipts are under `row649/hosted/runs/run-49236609763-attempt-1/`.
- Rows 679 and 681: hosted run `49238805693`, publication commit `c078104af443e51520a42192ba05d2065e002842`; respectively 51/52 modules, 68/69 named reports and 105/107 passing commands. Receipts are under `rows679-681/hosted/runs/run-49238805693-attempt-1/`.

Each canonical run compiled a fresh source-only snapshot with `lean --trust=0 -j1 -DElab.async=false -DwarningAsError=true -M3500`, separately replayed every custom source module with the genuine `leanchecker --verbose`, and compiled and replayed an exact named axiom audit. All ordinary compilation streams were empty and all commands exited 0. The axiom inventory is limited to `propext`, `Classical.choice` and `Quot.sound`. Proof commands retain the 300-second and 3500-MiB limits. Native replay is normal per-module replay; it is not described as transitive `--fresh` replay.

Compiler: Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. Canonical runner SHA-256: `d682b25a76b18663b2508a4cb075140beb35c8e5d0fb87ce702e6252a02ed044`. Exact 3811-entry runtime manifest SHA-256: `58c5e235efa0908e5a04b8d14a8cbdfc308ad8fb8f4ef733ac08eee0b91be99a`. The registered project pins Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

All complete archives, source and object inventories, raw command streams, resource samples and independent reviews are preserved in Git. The old row 646 Segment17 and row 649 Segment09 signal-9 failures remain recorded as failures of unknown cause; passing receipts refer to the subsequent explicitly changed proofs. The interrupted earlier row 643 canonical run is not counted as passing.

## Composition details that matter

Each segment retains the full ordered pending work, optional states, depths, lower bounds, tags, exact numerator/denominator and remaining packed code. Kernel-checked bounded transitions compose through the unchanged f2f3 adapter into the original residual equality. No pending branch or guard is dropped.

Rows 646 and 649 split only the failed 32-action segment into two 16-action checks through a full literal midpoint and exact residual composition. Other original cursors and targets are preserved.

Rows 679 and 681 use uniform 16-action segments and finish with measured positive fuel 9 and 8. They execute 713 and 728 actions, respectively, including two implicit zero-code tail actions each. Encoded instruction count alone is not a completion criterion: the final cursor must actually be `([], 0)`.

Preserve Witeg/ced9/d425/324f/f2f3 authorship and all peer ownership when integrating. These six rows are available immediately. Current separate session claims are only rows 703, 704 and 705 at claim commit `fa6d47d0b10be51f8057bf99f62a86647745c670`; those claims do not hold assembly of the completed rows.
