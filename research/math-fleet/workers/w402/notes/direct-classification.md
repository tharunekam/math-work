# Finite graph proof for the Erdős 64 auxiliary step

The target quantifies over every finite simple graph on 3 through 21 vertices and every marked set of at most two vertices. Every vertex has degree at least two, and every unmarked vertex has degree at least three. The conclusion asks for a subgraph copy of a cycle of length $2^k$ for some $k\ge 2$.

The main reduction inducts on the number of vertices. It passes to smaller graphs for disconnected cases, adjacent degree-two vertices and degree-two vertices with a neighbor of degree at least four. After handling zero or one degree-two vertex, the remaining graph is connected and has two distinct, nonadjacent degree-two vertices. Their neighbors are cubic. Fix a shortest path between the two vertices and denote its length by $d$.

In a square-free graph, exterior neighbors at even positions of this path are pairwise distinct. Counting the path and those neighbors gives $d+1+\lfloor d/2\rfloor+1\le 21$, hence $d\le13$. The long-distance file covers $d\ge10$. For each shorter distance, the starting subgraph includes the labeled edges of the fixed shortest path.

A row prescribes an injectively labeled positive subgraph, chooses a pivot and excludes fewer names than the lower bound on its degree. Some actual neighbor therefore supplies an extension. The extension either uses a previously labeled vertex or introduces one new vertex. Every permitted extension supplies one of five witnesses.

- A degree-two vertex would have three distinct neighbors.
- A cubic neighbor of one of the two exceptional vertices would have four distinct neighbors.
- A listed walk joins the exceptional vertices in fewer than $d$ edges.
- A list of distinct vertices forms a cycle of length 4, 8 or 16.
- An injection preserving both exceptional vertices embeds an earlier row in the extension.

Induction on the row index discharges the fifth case. The Lean checker tests injectivity, each required edge and each cycle or contradiction. In the compact version, a bounded depth-first search reconstructs certain cycles of lengths 8 and 16 from the stored positive edges. It propagates exact-length walk bounds to avoid searching continuations that cannot reach the intended endpoint. Its result is passed to the same cycle validator.

| Distance | Rows | Extension witnesses | Standalone bytes |
| ---: | ---: | ---: | ---: |
| 2 | 14,091 | 240,464 | 418,417 |
| 3 | 14,735 | 253,166 | 428,102 |
| 4 | 18,937 | 328,409 | 502,760 |
| 5 | 15,900 | 276,462 | 428,442 |
| 6 | 5,142 | 89,584 | 314,748 |
| 7 | 1,425 | 24,740 | 137,271 |
| 8 | 653 | 11,457 | 100,415 |
| 9 | 251 | 4,305 | 52,676 |

An independent replay of the emitted source checked 71,134 rows and 1,228,587 extension witnesses across these eight distances. The direct packet contains 13 files, all below the 512 KiB source limit. The stock run is [47564437079](https://github.com/tharunekam/math-work/actions/runs/47564437079). Its verdicts check the files separately. The original-signature join provides a second way to check their composition.

The exact source paths and hashes are in `checker/direct-packet.json`. `checker/stage_direct.py` validates those hashes and runs the upstream static checks. `search/extract_direct_modules.py` extracts the finite modules from those exact source files, and `lean/CompleteDirect.lean` joins the eight short-distance theorems to the long-distance and structural reductions. `search/audit_saturated_source.mjs` checks the literals independently.
