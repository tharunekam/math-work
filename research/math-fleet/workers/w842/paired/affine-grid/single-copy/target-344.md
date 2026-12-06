# Exact colorings avoiding 344

For every integer c>344, there is an exact c-coloring of the countably infinite complete graph such that every infinite induced clique has a color count different from 344.

The proof uses the existing one-copy affine construction, a sharper 28-anchor bound and a complete finite witness replay. Native Lean verification remains pending.

This adds 344 to the earlier 2,129 distinct research targets. The resulting list contains 2,130 targets. Together with the credited triangular families it covers every m from 3 through 346. The next uncovered target is 347.

The paired-edge and homogeneous constructions retain the attribution to @ordinarybob. The canonical infinite-coloring transfer is due to @Air-crypto, and the earlier eventual avoidance results are due to Stacey, Weidl and Randjelovic. [Previous completed construction](https://github.com/tharunekam/math-work/tree/29ffa2962c85a9ac30a154dc9610eee551f9107d/research/math-fleet/workers/w842/paired/affine-grid/direction-cycle)

## The 28-anchor estimate

Use the same affine planes over F5 and F7 and the same single-layer rational components as in README.md. Each unordered direction pair appears at most once in its component. Layers have private endpoint sets.

Let t count fully selected A pairs, let H count selected layer endpoints, and let E count full cells among 28 selected anchors. Then

\[
2t+H\le28,\qquad e_i\le t,\qquad e_i\le b_i c_i,
\qquad h_i=b_i+c_i.
\]

The geometric facts from the existing construction imply three restrictions.

- Four selected labels permit at most one full four-cell rectangle layer.
- Five selected labels permit at most two positive layers with e=h. These are four-cell rectangles and five-cell two-by-three grids. Each contains a distinct parallelogram four-subset with its own direction pair.
- Six selected labels permit at most one full six-cell two-by-three grid.

For t≤3, the endpoint inequalities 2e≤h, 3e≤2h and 4e≤3h give E≤16.

For t=4, the rectangle correction gives 5E≤4H+4≤84, hence E≤16.

For t=5, every layer has e≤h. If E≥17 with H≤18, the total deficit H−E is at most one. The at most two zero-deficit layers contribute at most ten cells. The at most one positive-deficit layer contributes at most five. This contradiction gives E≤16.

For t=6, the only positive excess e−h is one in a full six-cell grid on five endpoints. Its uniqueness gives E≤H+1≤17.

For t=7, 5E≤6H≤84 gives E≤16. For t=8, 3E≤4H≤48 gives E≤16. For t=9, 2E≤3H≤30 gives E≤15. For t≥10, H≤8 and 4e_i≤h_i²≤8h_i give E≤2H≤16.

Consequently E≤17 in every case. The same reasoning uses the global t,H budget across disjoint components. Retaining a subset of cells preserves the restrictions.

The independent endpoint-budget program gives the bounds

\[
(0,13,16,16,16,16,17,16,16,13,10,9,4,1,0)
\]

for t=0,...,14. A separately written arithmetic and geometry audit reproduces this table. The complete proof of both 28-anchor estimates is preserved in the adjacent direction-cycle/PROOF28.md.

## The forbidden internal palette

Every selected s-anchor subset has exactly T(s)−2E colors under the paired-edge construction.

For s≤26 it has at most T(26)=325 colors. For s=27 its palette is odd because T(27)=351. For s=28 the estimate gives at least 378−34=344 colors. A larger subset contains a 28-subset and retains its colors. Therefore every finite anchor subset avoids exactly 342 colors.

The cell-support and private-color definitions are the same as in the original one-copy construction.

## Every larger full total

The existing capacity program gives 191 cells at order 128 and twice the capacity at least 3n for every n from 129 through 257. The minimum excess on that interval is three.

For n≥129, write n=129q+r with 0≤r<129 and use q−1 parts of size 129 and one of size 129+r. Capacities add across these explicit components.

For any internal total k>8001=T(127), choose the least same-parity triangular order n with T(n)≥k. Then n≥128 and the even deficit T(n)−k is less than 3n−6. The boundary capacity and additive construction permit exactly half that deficit in retained cells.

Give all tail edges one additional color and all anchor-to-tail edges a second additional color. An infinite clique meeting the anchors has its internal palette plus two. A clique entirely in the tail has one color. The internal exclusion of 342 therefore gives the required exclusion of 344.

## Finite completion

For internal totals k≤8001 with k>342, the capacity scan leaves exactly 1,837 cases. The deterministic homogeneous search supplies

| Witness type | Required pairs covered |
| --- | ---: |
| Two classes | 1,746 |
| Singleton marker | 87 |
| Two markers | 4 |

The literal checker independently assigns all edge colors and tests all representative class-prefix palettes. It checks 7,498,605 finite edges and 1,992,800 palettes, with at most 264 anchors. Every required pair is covered exactly once.

The sorted row SHA256 is 6ee96476888afbe9355c69dd30fc6c24eac6b6fdcc93ffee15ea9543bc18b6a4.

Run node verify344.mjs from this directory to regenerate the witnesses, repeat the finite-field geometry and endpoint-budget checks, and replay the literal colorings. The full exported entrypoint was executed from the exact saved source in the available JavaScript runtime. Its normal command-line entrypoint also passed under Node v24.22.3 with identical witness hashes and counts. Lean verification remains pending.

The target-344-report.json file binds the exact source and dependency hashes. The all-c-targets-2130.json file contains the deduplicated cumulative target list.
