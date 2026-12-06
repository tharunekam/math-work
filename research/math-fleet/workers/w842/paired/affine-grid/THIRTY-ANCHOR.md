# Thirty-anchor constructions for targets 396 and 399

For each m in {396,399} and every integer c>m, these constructions give an exact c-coloring of the countably infinite complete graph whose infinite induced cliques all have color counts different from m.

Both hand arguments have received independent review. The complete finite verifiers have passed in JavaScript V8. Native Node execution of these two new entrypoints and Lean formalization are pending.

The construction uses the paired-edge identifications and homogeneous templates credited to @ordinarybob. The canonical finite-to-infinite transfer is credited to @Air-crypto. The earlier records retain the surrounding results of Stacey, Weidl and Ranđelović. [Earlier construction and attribution](https://github.com/tharunekam/math-work/blob/dddceac7bb8170c05f754a9296960d5850fcf647/research/math-fleet/workers/w842/paired/affine-grid/single-copy/README.md)

## Cell construction and exact palette identity

Each distinct affine label has two A anchors. Each layer has its own B and C endpoint sets, indexed by coordinates in two independent directions. At most one layer uses any unordered direction pair. A retained cell contains its label's two A anchors and the B and C anchors for its two coordinates.

For a cell (a0,a1,b,c), assign one private color to a0-b and a1-c, and a second private color to a0-c and a1-b. Give every other edge its own fresh color. Distinct cells use disjoint edge supports.

Each repeated color occurs on two disjoint edges, so both occurrences are selected exactly when all four anchors of its cell are selected. Consequently every selected finite set S satisfies

\[
\lvert\operatorname{palette}(S)\rvert=T(\lvert S\rvert)-2E(S),
\qquad T(n)=n(n-1)/2,
\]

where E(S) counts fully selected retained cells.

The first family permits every unordered pair of directions over F5 and F7. The second family uses a matching of direction pairs over F5, F7 and F11. Both families also permit single rectangular components over the rationals, arbitrary retained-cell subsets, disjoint components and isolated padding anchors.

## Geometry for the first family

A nondegenerate parallelogram determines a unique unordered side-direction pair in characteristic different from two.

Five points contain at most two parallelogram four-subsets in characteristic different from two and three. If two occur, their common triple is noncollinear. Renaming that triple and applying an affine transformation puts their union in the form

\[
\{0,u,v,u+v,u-v\},
\]

with u,v independent. Two of the remaining four-subsets contain the collinear triple u-v,u,u+v. For the last subset, the three possible opposite-pair sum equalities force v=2u, v=0 or 3v=0. Each contradicts the hypotheses.

A complete six-point 2-by-3 grid determines a unique direction pair. Its direction with two three-point rows is unique, since any line of a different direction meets those two rows in at most two points. Two different transverse translations taking one three-point row to the other would differ by a translation preserving a three-point set. Summing the set gives three times that difference equal to zero, so the translations agree.

Let t count fully selected A pairs. These geometric facts give the following restrictions.

- At t=4 there is at most one four-cell layer on four endpoints.
- At t=5 there are at most two nonempty layers whose cell count equals their endpoint count. The possible types are (4,4) and (5,5). A five-cell 2-by-3 pattern contains a rectangle, and distinct layers require distinct direction pairs.
- At t=6 there is at most one six-cell layer on five endpoints.

The restrictions continue to hold across disjoint components. Any four-point rectangle uses four labels in one component, so at most one component can supply such a rectangle among five selected labels. A full six-point grid uses all six labels in one component.

The existing exhaustive geometry program reconstructs every rectangle and full six-point grid over F5 and F7. It checks 1,500 and 12,348 rectangles, respectively, together with 3,000 and 41,160 full six-point grids. Both fields satisfy the restrictions.

## Thirty-anchor bounds

For a selected set of thirty anchors, let H be the total number of selected layer endpoints. Partly selected A pairs use additional anchors without creating full cells. Thus

\[
2t+H\le30.
\]

For each nonempty layer write e for its full cells and h=b+c for its selected endpoints. The basic bounds are

\[
e\le t,\qquad e\le bc\le\left\lfloor h^2/4\right\rfloor.
\]

For e at most 1,2,3, the respective inequalities are 2e<=h, 3e<=2h and 4e<=3h. For e<=4, one has 5e<=4h+4R, where R indicates a full four-cell rectangle on four endpoints. For e<=5, one has e<=h. For e<=6, the only excess over h is a full (6,5) grid. The remaining ratios used below are 5e<=6h for e<=7, 3e<=4h for e<=8, and 2e<=3h for e<=10. Each follows by checking h below the threshold where the inequality becomes immediate from the bound on e.

The geometric restrictions and these inequalities give the following bounds for the first family.

| Fully selected labels t | Maximum H | Upper bound for E |
| --- | ---: | ---: |
| 0 | 30 | 0 |
| 1 | 28 | 14 |
| 2 | 26 | 17 |
| 3 | 24 | 18 |
| 4 | 22 | 18 |
| 5 | 20 | 18 |
| 6 | 18 | 19 |
| 7 | 16 | 19 |
| 8 | 14 | 18 |
| 9 | 12 | 18 |
| 10 | 10 | 15 |
| 11 through 15 | At most 8 | At most 16 |

For t=4, sum 5e<=4h+4R and use at most one rectangle, obtaining 5E<=92. For t=5, if E>=19 then the total deficit H-E is at most one. At most two zero-deficit layers supply at most ten cells, and at most one positive-deficit layer supplies at most five. This contradicts E>=19. For t=6, the unique exceptional grid gives E<=H+1<=19.

For t>=11, each h<=H<=8. Summing 4e<=h^2<=8h gives E<=2H<=16. The other rows follow the stated ratios. Hence every thirty-anchor set in the first family has E<=19.

### The matching bound

In a matching of direction pairs, each unordered pair of distinct labels can share a coordinate endpoint in at most one layer. If r full cells use an endpoint, it accounts for choose(r,2) label-pair collisions. Since choose(r,2)>=r-1,

\[
2E\le H+\binom t2.
\]

This argument permits unused endpoints and deleted cells. Pairs of labels from different components contribute zero, so the inequality also holds for their disjoint union.

Combining this inequality with H<=30-2t gives bounds 14,13,13,14,15,16,18 for t=1,...,7. For t=8,9,10 and t>=11, the previous elementary ratios give bounds 18,18,15 and16. Therefore every thirty-anchor set in the matching family has E<=18.

The independent endpoint-budget programs obtain the following finer bounds.

| Family | Bounds for t=0,...,15 |
| --- | --- |
| One-copy direction pairs | 0,14,17,18,18,18,19,19,17,18,13,11,9,4,1,0 |
| Matching direction pairs | 0,14,13,13,14,15,16,18,17,18,13,11,9,4,1,0 |

## Hereditary internal palette gaps

At most twenty-eight anchors have at most T(28)=378 colors. At twenty-nine anchors the palette T(29)-2E is even.

At thirty anchors, the first family has at least T(30)-38=397 colors. The matching family has at least T(30)-36=399 colors. A larger set contains a thirty-anchor subset and retains all its colors.

It follows that the first family excludes internal palette395, and the matching family excludes internal palette397.

For target396, give all tail edges and all edges from anchors to the tail one new baseline color. Every infinite subset then has one color plus its selected finite palette.

For target399, give tail edges one new color and anchor-to-tail edges a second new color. An infinite subset containing anchors has two colors plus its selected finite palette. An infinite subset containing no anchor has one color.

These two lifts give the required target exclusions.

## Realizing every sufficiently large total

For the first family, a complete component over Fp has p^2 labels and one cell per label in each complete layer. With lambda complete layers and a final partial layer on r<=2p-1 endpoints, its cell count is

\[
\lambda p^2+\lfloor r^2/4\rfloor.
\]

The corresponding anchor count is 2p^2+2p*lambda+r. There are p(p+1)/2 available direction pairs. A separate rational rectangle with a*b labels uses 2ab+a+b anchors and supplies ab cells.

For the matching family, choose m<=p^2 labels. A component with lambda complete layers and one partial layer has

\[
2m+2p\lambda+r
\]

anchors and

\[
\lambda m+\min(m,\lfloor r^2/4\rfloor)
\]

cells. Choose the labels inside the partial rectangle when its area is at least m. Otherwise include that rectangle and extend the labels to m. Each complete layer contains every selected label. A matching supplies (p+1)/2 available layers. The capacity model maximizes the certified components and sums at most two disjoint components.

The explicit capacity programs verify the following intervals.

| Target | Boundary order and cells | Uniform order interval | Minimum value of 2*capacity(n)-3n | Internal cutoff |
| --- | --- | --- | ---: | ---: |
| 396 | n=128,191 cells | 129 through257 | 3 | T(127)=8001 |
| 399 | n=253,378 cells | 254 through507 | 3 | T(252)=31626 |

For an order n at least the first order N in its uniform interval, write n=Nq+r with 0<=r<N. Use q-1 components of order N and one of order N+r. Their cell capacities add, giving doubled capacity at least3n.

For an internal total k above the cutoff, take the least n with T(n)>=k and matching parity. The deficit T(n)-k is even. Its preceding same-parity order is n-1 for odd n and n-3 for even n. Therefore the deficit is less than3n-6. The boundary capacities also satisfy doubled capacity at least3n-6.

Retain exactly (T(n)-k)/2 cells. The palette identity gives exactly k internal colors. The relevant tail lift then gives the desired full total.

The matching verifier reconstructs all313 distinct primitive geometries used by its capacity table. It checks89,143 cells,356,572 distinct cell-support edges and the complete anchor and coordinate budgets.

## Complete finite certificates

The programs enumerate all totals attained by the capacity constructions up to their cutoffs. They generate a homogeneous witness for every remaining total and pass each witness to the shared literal graph-coloring checker.

A homogeneous witness has at most three finite classes. Each within-class, cross-class and anchor-to-tail role uses the baseline color, one private shared color, or a private color for every edge or anchor attachment. All role palettes are disjoint except for the baseline. Class occupancies determine the palette cardinality, so the checker covers every finite anchor intersection of an infinite clique by checking all class-prefix occupancies.

| Target | Remaining totals | Two-class witnesses | Singleton third class | Doubleton third class | Finite edges checked | Prefix palettes checked | Maximum anchors |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 396 | 1,805 | 1,798 | 7 | 0 | 6,912,762 | 2,303,690 | 258 |
| 399 | 4,475 | 4,410 | 63 | 2 | 71,874,854 | 23,906,310 | 344 |

The sorted witness-row SHA256 values are recorded below.

| Target | SHA256 |
| --- | --- |
| 396 | 2a386ba87a7301ef7bda18ab64bdc553e5add864368130d2052113005041c81a |
| 399 | 3bd8afdd9fd4ccb4c27bc9f845b0310a8d8487863b3bee8fc157ba2fe6ca45b7 |

Run the complete programs from the affine-grid directory.

~~~bash
node single-copy/verify396.mjs
node direction-cycle/verify399.mjs
~~~

Every c>396 and every c>399 is covered by the corresponding capacity construction or its regenerated finite certificate.
