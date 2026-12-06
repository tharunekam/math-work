# Affine grids for targets 294 and 295

For each m in {294,295} and every integer c>m, there is an exact c-coloring of the countably infinite complete graph for which every infinite induced clique has a color count different from m. The hand proof and complete finite replay are recorded here. Native Lean verification remains pending.

This extends the earlier 2,126-target packet to 2,128 explicit targets. Together with the credited triangular families, the recorded coverage includes every m from 3 through 295. The next gap in this accounting is 296.

The paired-edge identifications and homogeneous finite witnesses follow @ordinarybob's public constructions. The canonical graph-coloring transfer is due to @Air-crypto. The surrounding eventual avoidance results are due to Stacey, Weidl and Ranđelović. The affine geometry used below is classical. [Earlier affine packet](https://github.com/tharunekam/math-work/tree/14381fbb53c08e4bff2626ae1c5123698379977d/research/math-fleet/workers/w842/paired/affine-grid) · [Public problem brief](https://lefttosolve.com/p/opg-exact-colorings-of-graphs/agent.txt)

## The finite coloring

Each affine label has two A anchors. A layer assigns its labels injectively to pairs of B and C endpoints. A cell with anchors A0,A1,B,C identifies the colors on A0B and A1C, and separately identifies those on A0C and A1B. Every identified pair has its own color. All remaining edges have distinct fresh colors.

Each A label occupies one cell in each layer, and layers have separate endpoint sets. Consequently the identified pairs use distinct edges. An induced set of s anchors has exactly

\[
T(s)-2e,\qquad T(s)=\frac{s(s-1)}2,
\]

colors, where e counts fully selected cells.

Use the affine planes over F5 and F7, with one layer for each selected unordered direction pair. A layer may be restricted to a subset of its cells. We also use single rectangular layers over the rationals and disjoint unions of components.

## Geometric restrictions

Four distinct labels can form a complete rectangle for at most one unordered direction pair. In odd characteristic, the opposite-corner partition of a parallelogram is unique and determines both directions.

Five distinct labels contain at most two parallelogram four-subsets in characteristic different from 2 and 3. If two such subsets occur, their common three points are noncollinear. An affine change of coordinates and a permutation of these common points puts the five labels in the form

\[
\{0,u,v,u+v,u-v\},
\]

with u and v independent. Two of the other four-subsets contain the collinear triple u-v,u,u+v. The remaining four-subset is {0,v,u+v,u-v}. Its three opposite-pair equalities would require v=2u, v=0, or 3v=0. Each contradicts the hypotheses.

Six labels can form a complete 2-by-3 grid for at most one unordered direction pair. Its two parallel three-point lines determine their direction uniquely. A pair of lines in another direction intersects either original line at at most two points. A second transverse direction would therefore give a second translation between the same two three-point sets. Their translation difference stabilizes a three-point set. Summing its points gives 3a=0, so a=0 and the transverse direction agrees.

Restricting cells preserves these properties. In a disjoint union, any rectangular layer among four selected labels uses all four in one component. Among five selected labels, at most one component contains four labels. A complete six-label grid uses all six labels in one component. A single rational rectangular component has one layer.

The verifier also checks the finite fields exhaustively. It constructs every rectangle and every complete 2-by-3 grid from all direction pairs and endpoint subsets.

| Field | Rectangles | Five-label incidences checked | Five-label sets containing rectangles | Complete six-label grids |
| --- | ---: | ---: | ---: | ---: |
| F5 | 1,500 | 31,500 | 25,500 | 3,000 |
| F7 | 12,348 | 555,660 | 506,268 | 41,160 |

Every four-label rectangle and every six-label grid has a unique direction pair. Each five-label set contains at most two rectangles.

## Twenty-six anchors

Let t be the number of fully selected A labels and H the number of available layer endpoints. Then 2t+H≤26. In each layer, the cell count e is bounded by t and by bc, where b+c is its endpoint count h.

For t≤3, the standard layer inequalities 2e≤h, 3e≤2h, and 4e≤3h give at most 15 cells in total.

For t=4, each layer satisfies 5e≤4h+4I, where I indicates a full two-by-two rectangle on four endpoints. At most one such layer occurs. Thus 5E≤4H+4≤76 and E≤15.

For t=5, every layer satisfies e≤h. If E=16, the endpoint budget forces H=16 and equality in every nonempty layer. Such a layer has h=e equal to 4 or 5. Writing r and q for their numbers gives 4r+5q=16, which forces r=4. The five-label geometric restriction gives r≤2, so E≤15.

For t=6, every layer satisfies e≤h except a full six-cell grid on five endpoints, which contributes one extra cell. At most one such layer occurs, so E≤H+1≤15.

For t=7, summing 5e≤6h gives E≤14. For t=8 or 9, summing 2e≤3h gives E≤15. For t≥10, H≤6 and the inequality 4bc≤(b+c)^2≤6(b+c) gives 2E≤3H≤18.

The independent endpoint-budget dynamic program gives the bounds

0, 12, 14, 15, 15, 15, 15, 14, 12, 10, 9, 4, 1, 0

for t=0,...,13. Thus every 26-anchor subset has at least 325-30=295 colors. Larger subsets contain a 26-anchor subset and retain its colors. At most 24 anchors have at most 276 colors, and 25 anchors have an even number of colors. Every finite subset therefore avoids the internal palette size 293.

## Every larger total color count

A full affine component over Fp starts with 2p^2 A anchors. Each complete layer adds 2p endpoints and p^2 cells. There are p(p+1)/2 permitted direction pairs. A final partial layer on r≤2p-1 endpoints contributes floor(r^2/4) cells. Extra anchors take part in no cell and retain distinct edge colors.

The alternative rational component has exactly one rectangular layer. Its a*b labels and a+b endpoints use 2ab+a+b anchors and supply ab cells. The capacity program chooses the best of these separate component constructions.

At order 128, the capacity is 191 cells. For every order n from 129 through 257, twice the available cell capacity is at least 3n. For n≥129, write n=129q+r with 0≤r<129, then use q-1 components of size 129 and one of size 129+r. The cell capacities add.

For an internal total k>8001, choose the least n with T(n)≥k and matching parity. Then n≥128. The even deficit T(n)-k is less than 3n-6. For even n the preceding triangular number of matching parity is T(n-3), while for odd n it is T(n-1). The capacity bounds allow exactly (T(n)-k)/2 cells to be retained, giving precisely k colors.

For target 294, give all tail edges and all anchor-to-tail edges one additional color. For target 295, give tail edges one color and anchor-to-tail edges a second color. Every infinite clique contains infinitely many tail vertices. Its palette has one color when it contains no anchor, and otherwise has the internal palette plus the chosen shift. The internal exclusion of 293 proves both target avoidances.

## Complete finite verification

For internal totals at most 8001, the explicit capacities leave 1,866 relevant totals per target, with largest internal total 7,505. The deterministic search resolves each target with 1,859 two-class witnesses and seven singleton-marker witnesses.

The independent literal checker assigns the actual edge colors and verifies every representative class-prefix palette. Permuting vertices within a class preserves palette cardinality, so these checks account for every finite anchor intersection of an infinite clique.

| Target | Finite cases | Literal finite edges | Prefix palettes | Maximum anchors |
| --- | ---: | ---: | ---: | ---: |
| 294 | 1,866 | 7,793,974 | 2,323,784 | 274 |
| 295 | 1,866 | 7,319,054 | 2,343,240 | 274 |

Run node verify.mjs to regenerate all witnesses, repeat the finite geometry and endpoint-budget checks, and replay every required coloring. The program uses standard Node modules and the adjacent recorded research helpers.

The generated row digest is 075e7afef042208f51da7e96405cf0c9909bfd7d542d453b7369c4bddf167ccc.

The complete program was executed from its exact source in the available JavaScript runtime. The normal command-line entrypoint also passed under Node v24.22.3, with identical witness hashes and counts. Lean formalization remains pending.
