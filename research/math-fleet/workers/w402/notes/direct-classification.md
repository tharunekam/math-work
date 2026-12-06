# Finite graph proof for the Erdős 64 auxiliary step

The target quantifies over every finite simple graph on 3 through 21 vertices and every marked set of at most two vertices. Every vertex has degree at least two, and every unmarked vertex has degree at least three. The conclusion asks for a subgraph copy of a cycle of length $2^k$ for some $k\ge 2$.

## Structural reduction

The main reduction inducts on the number of vertices. It passes to smaller graphs for disconnected cases, adjacent degree-two vertices and degree-two vertices with a neighbor of degree at least four. After handling zero or one degree-two vertex, the remaining graph is connected and has two distinct, nonadjacent degree-two vertices. Their neighbors are cubic. Fix a shortest path between the two vertices and denote its length by $d$.

In a square-free graph, exterior neighbors at even positions of this path are pairwise distinct. Counting the path and those neighbors gives $d+1+\lfloor d/2\rfloor+1\le21$, hence $d\le13$. The long-distance theorem covers $d\ge10$. For each shorter distance, the starting subgraph includes the labeled edges of the fixed shortest path.

## Positive graph certificates

A row prescribes an injectively labeled positive subgraph, chooses a pivot and excludes fewer names than the lower bound on its degree. Some actual neighbor therefore supplies an extension. The extension either uses a previously labeled vertex or introduces one new vertex. Every permitted extension supplies one of five witnesses.

- A degree-two vertex would have three distinct neighbors.
- A cubic neighbor of an exceptional vertex would have four distinct neighbors.
- A listed walk joins the exceptional vertices in fewer than $d$ edges.
- A list of distinct vertices forms a cycle of length 4, 8 or 16.
- An injection preserving both exceptional vertices embeds an earlier row in the extension.

Induction on the row index discharges the fifth case. The Lean checker tests injectivity, each required edge and each cycle or contradiction. A bounded path search reconstructs certain cycles of lengths 8 and 16 from the stored positive edges. It propagates exact-length walk reachability to avoid continuations that cannot reach the intended endpoint. The result goes through the cycle validator.

| Distance | Rows | Extension witnesses |
| ---: | ---: | ---: |
| 2 | 14,091 | 240,464 |
| 3 | 14,735 | 253,166 |
| 4 | 18,937 | 328,409 |
| 5 | 15,900 | 276,462 |
| 6 | 5,142 | 89,584 |
| 7 | 1,425 | 24,740 |
| 8 | 653 | 11,457 |
| 9 | 251 | 4,305 |
| Total | 71,134 | 1,228,587 |

The independent replay decodes the actual emitted Lean numbers, reconstructs every graph, and checks every permitted extension. Its complete results are recorded in `checker/seven-natural-replay.json` and `checker/subset-source-audit.json`.

## Upstream-format candidates

The seven-file packet consists of two exact reductions and five complete proof candidates. The leaves handle distances 2, 3, 4, 5, and at least 6. Each candidate uses ordinary Lean mathematical data and fits the 512 KiB file limit. All seven statements compose to the original registered auxiliary target through `lean/SevenComposition.lean`.

The first numerical packet uses finite natural-number blocks. Its source manifest is `checker/seven-packet.json`. The complete stock run is [47567614393](https://github.com/tharunekam/math-work/actions/runs/47567614393). The authoritative verdict remains pending.

The direct-access packet encodes the changed edge positions by their rank among subsets of a fixed cardinality. Bit lengths provide direct access to each of sixteen rows. Its source manifest is `checker/subset-packet.json`. The independently decoded rows and all branch witnesses agree with the first packet. The complete distance-eight theorem has a focused kernel replay [47571342654](https://github.com/tharunekam/math-work/actions/runs/47571342654). The reproduction and original source-lint run is [47571825804](https://github.com/tharunekam/math-work/actions/runs/47571825804).

The edge-mask packet uses the same rows and witnesses with direct adjacency tests. Identity embeddings use one bitwise subset test. Arbitrary embeddings visit the selected edge bits, while ordinary Lean lemmas derive the original row validator from these tests. The independent audit checked 73,614 identity embeddings and all 1,445,948 mapped edges in 72,209 arbitrary embeddings. The report is `checker/sparse-copy-audit.json`. The seven exact byte sizes and source digests appear in `checker/masked-packet.json`.

The focused edge-mask kernel run [47573274678](https://github.com/tharunekam/math-work/actions/runs/47573274678) uses the two independently hashed modules in `mask-seven/`. It checks the generic semantic bridge and the complete 1,425-row distance-seven theorem. `search/masked_packet.py` and `search/masked_seven.py` regenerate the same modules and check every full-file digest against the manifest. Both regenerated and fixed-source inputs are retained in the worker branch.

A further independent experiment reverses the cycle search toward the fixed pivot so every candidate neighbor shares the same reachability layers. Across the same 1,228,587 positive witnesses, the layer-construction vertex visits decrease from 83,706,414 to 19,209,356. These are exact algorithmic operation counts. Lean timing remains pending. This experiment is recorded in `checker/shared-layer-audit.json`.

## Actual kernel verification

Run [47545210764](https://github.com/tharunekam/math-work/actions/runs/47545210764) proved the exact graph statement through order 14. Its original receipt is `checker/bound-fourteen-47545210764.json`.

Run [47556510177](https://github.com/tharunekam/math-work/actions/runs/47556510177) accepted `full_neighbor_impossible`, `local_search_conclude`, `long_mark_distance`, `ears_of_geodesic`, `connected_path_ears`, `ear_search_conclude`, and `EarCases2.split`. Their axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`. The same run diagnosed other helper modules, whose repairs are queued for replay. The original diagnostics and accepted command outputs are preserved in `checker/semantic-47556510177.json` and its adjacent log.

The full 3–21 statement remains an `IN_PROGRESS` worker target. Its complete numerical audit is independent computational evidence, and each official Lean verdict must be collected before signed publication.

Run [47558118815](https://github.com/tharunekam/math-work/actions/runs/47558118815) subsequently accepted the structural theorems `suffice_two_nonadjacent` and `suffice_eight_distances`, both metric exclusions, `Ring5Arc2.complete`, the unoriented seed, and `OrientedEars2.suffice`, alongside the previously accepted geometric lemmas. All fifteen axiom outputs use only the standard Lean axioms. The original job output and artifact identity are in `checker/semantic-47558118815.json` and its adjacent log. The independent bridge and reversed-ear modules received additional diagnostics. The repairs address documentation placement, subtype projection, and symmetry of inequalities.

`lean/PairedRows.lean` gives a drafted generic bridge from sequential witness validation to the existing row checker. The full seven-file numerical candidate still fits 512 KiB per file and independently validates the same 71,134 rows. Its construction and exact source hashes are in `checker/paired-packet.json`. The dedicated Windows-native replay of the complete 251-row distance-nine case is [47577850506](https://github.com/tharunekam/math-work/actions/runs/47577850506). Its compiler and source-byte checks precede the Lean commands, and its raw artifact also captures the W141 publication observations.

## Native Windows diagnostics and complete independent search

The Windows replay reached the pinned compiler on December 5 at 22:43 UTC. Independent regeneration reproduced every candidate and both fixed-source pilot modules. The generic module reported four elaboration errors involving a folded row definition, Boolean parsing, and disjunction construction. The repaired sources expose the row hypothesis and use propositional goals after simplification. The original diagnostics, exact command, source revision, and artifact digest are recorded in `checker/paired-nine-47577850506.json`. The complete distance-nine kernel verdict is pending.

The unrestricted graph-certificate constructor completed at 22:45 UTC with 121,348 rows and 2,101,357 positive extension witnesses. This independent construction begins directly with the bounded-degree graph problem. Its original output and immutable archive identity are in `checker/full-generation-47544209305.json`. Ordinary Lean verification of this larger certificate is pending.

The second Windows replay, run [47580189215](https://github.com/tharunekam/math-work/actions/runs/47580189215), reported one remaining conditional-expression mismatch in the fresh-neighbor proof. The next repair explicitly simplifies the true conditional. Its original diagnostics are in `checker/paired-nine-47580189215.json`. The two earlier receipt ZIPs have now been recovered without byte conversion, independently digest-checked, and archived as `checker/paired-nine-47577850506.zip` and `checker/semantic-47558118815.zip`.

The verified native Windows toolchain is also configured for the supported Windows Server 2022 image after the corrected Windows 2025 job spent over forty minutes queued. Both replays use the exact hashed `paired-nine/` inputs. The recovery workflow records current public signed-receipt observations and can retire five specific superseded W402 helper runs after verifying their branch, source revision, replacement, and queue state. The cleanup observations are included in the original result archive.

The original macOS replay [47573927066](https://github.com/tharunekam/math-work/actions/runs/47573927066) reached the pinned native ARM64 compiler at 23:54 UTC. Source regeneration and archive checks succeeded. The earlier source revision reported the folded `maskedRow` hypothesis error, whose repair is in commit `9719bfce`. The full original diagnostics and source hashes are recorded in `checker/masked-seven-macos-47573927066.json` and its adjacent log.
