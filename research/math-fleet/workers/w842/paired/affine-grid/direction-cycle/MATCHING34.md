# Thirty-four matching anchors and eight further targets

For every integer c>m and each m in {512,513,514,515,518,519,520,521}, this packet constructs an exact c-coloring of the countably infinite complete graph such that no infinite induced complete subgraph has exactly m colors.

The hereditary bound is at most 20 cells on 34 selected anchors. Its collision-degree proof is independent of the field characteristic. A second non-axis line proof and finite-field checks cover the particular fields used in the capacity construction. The complete literal replay covers all 35,344 finite cases remaining after the quantitative capacity argument.

The exact exported JavaScript verifier completed in the available V8 runtime. Native Node execution and native Lean formalization are pending.

## Provenance and construction

The paired-edge identifications and homogeneous finite templates follow @ordinarybob's public constructions. The canonical graph-coloring transfer is credited to @Air-crypto. The surrounding eventual avoidance results are due to Stacey, Weidl, and Randjelovic. Affine coordinates and the finite-set translation argument below are classical.

- [Public problem brief and credited contributions](https://lefttosolve.com/p/opg-exact-colorings-of-graphs/agent.txt).
- [Pinned matching capacity and target 347 packet](https://github.com/tharunekam/math-work/tree/705e54a027b01d2a9e617b73b9948a7416cc0572/research/math-fleet/workers/w842/paired/affine-grid/direction-cycle).
- [Pinned 32-anchor proof and complete literal checks](https://github.com/tharunekam/math-work/tree/52c50ce9bed9f04f3e00e3cc8b64bab7adc1f7c5/research/math-fleet/workers/w842/paired/affine-grid/direction-cycle).

A label in an affine plane has two A anchors. A layer has its own B and C endpoints and uses coordinates in two independent directions. Each label occupies at most one cell in each layer, and different labels occupy different cells. The unordered direction pairs form a matching, so each direction is used at most once.

For a retained cell (A0,A1,B,C), identify the colors of A0-B with A1-C and separately those of A0-C with A1-B. Give each such pair its own color and give every other edge a fresh color. These edge pairs are disjoint. Consequently every finite anchor subset S has exactly

\[
|\operatorname{palette}(S)|=T(|S|)-2E(S),
\qquad T(s)=s(s-1)/2,
\]

colors, where E(S) counts fully selected cells.

The construction permits restricting labels, deleting cells, padding with anchors in no cell, and disjoint unions of components. All otherwise unpaired edges, including edges between components, have fresh colors. A single rational rectangular layer is also a permitted component. The actual capacity construction uses F5, F7, F11, and the rationals, all of characteristic different from three.

## Label pairs and endpoint degrees

Let t count labels whose two A anchors are selected, and let H be the number of selected layer endpoints. For a 34-anchor selection,

\[
2t+H\le34.
\]

Write e,b,c for a layer's cell and endpoint counts and h=b+c. Then e<=t and e<=bc.

A pair of labels collides when the corresponding selected cells share an endpoint. Distinct labels cannot share both endpoints in a layer. A collision direction is the line joining the two affine labels, so the direction-matching condition permits a given pair to collide in at most one layer. Pairs in different components never collide. Thus the total collision count P satisfies

\[
P\le {t\choose2}.
\]

If d ranges over the degrees of the H selected endpoints, then P=sum binom(d,2) and sum d=2E. For every nonnegative integer d,

\[
{d\choose2}\ge d-1,\qquad
{d\choose2}\ge2d-3.
\]

The second inequality is an equality exactly for d=2 or d=3. Therefore

\[
P\ge2E-H,\qquad P\ge4E-3H.
\]

The degree inequalities include d=0, so they cover unused selected endpoints after cell deletion.

## A full three-by-three grid has few non-axis triple lines

Let the nine grid points be A times B with |A|=|B|=3. Every line in a direction different from the two coordinate directions meets this grid in at most three points.

For a fixed nonzero slope a, suppose two distinct parallel lines y=ax+b and y=ax+c each contain three grid points. Their three-point transversals then give

\[
aA+b=B=aA+c.
\]

Translation by b-c preserves the three-point set B. Summing its elements before and after translation gives 3(b-c)=0. In characteristic different from three this implies b=c, a contradiction.

Thus every non-axis parallel class has at most one line containing three grid points. Any three lines of such a class contain at most 3+2+2=7 grid points. Two parallel lines cannot both contain three grid points.

The projection bounds give two consequences for subsets of the grid.

- Eight grid labels cannot have only three projection classes in a non-axis direction.
- Six grid labels cannot form two full parallel three-point rows in a non-axis direction.

## At most 20 full cells on 34 anchors

### Up to eight selected labels

For t=0, E=0. For t=1,...,6, the first collision inequality and H<=34-2t give the respective bounds

\[
16,\ 15,\ 15,\ 16,\ 17,\ 18.
\]

For t=7, the second inequality gives 4E<=3*20+21=81, hence E<=20. For t=8 it gives 4E<=3*18+28=82, again E<=20.

### Nine selected labels

Here H<=16 and P<=36, so 4E<=3H+P<=84 and E<=21. Suppose E=21. Equality forces H=16, P=36, and degree 2 or 3 at every selected endpoint.

Every nonempty layer has at least four endpoints. One or two layers contribute at most 18 cells. Four layers on 16 endpoints would all be full four-cell rectangles, giving 16 cells. Thus exactly three layers are necessary.

The nondecreasing endpoint partitions are

\[
(4,4,8),\ (4,5,7),\ (4,6,6),\ (5,5,6).
\]

A four-endpoint layer has four cells. A five-endpoint layer is a full 2-by-3 grid with six cells. The first two partitions supply at most 17 and 19 cells. Therefore the only 21-cell footprints, written (cells,endpoints), are

\[
(4,4),(8,6),(9,6)
\quad\hbox{and}\quad
(6,5),(6,5),(9,6).
\]

The nine-cell layer is a full 3-by-3 grid on all nine selected labels. Its direction pair is disjoint from every other layer's direction pair.

In the first footprint, the eight-cell layer has a 3-by-3 support with one cell missing. A 2-by-4 support would have endpoint degree 4, exceeding the allowed maximum of 3. Its collision count of 16 also exceeds the allowed 14. The eight labels would be covered by three non-axis parallel lines of the full nine-point grid, contrary to the line lemma.

In the second footprint, either full 2-by-3 layer supplies two non-axis parallel lines, each containing three labels from the full grid. This also contradicts the line lemma.

Hence E<=20.

### An independent degree proof of the nine-label case

The same two footprints are excluded over every field by collision-degree saturation. Equality P=36 means that every pair of the nine labels collides, so each label has eight collision partners.

For the footprint (4,4),(8,6),(9,6), choose the label omitted from the eight-cell layer. Its collision degree is at most four in the full three-by-three layer and at most two in the rectangle. It has at most six partners, contradicting eight.

For the footprint (6,5),(6,5),(9,6), choose any label omitted from one six-cell layer. The full three-by-three layer contributes four partners and the other two-by-three layer contributes at most three. Again the total is below eight.

Thus the E<=20 bound itself requires only the matching pair-collision property, with no field-characteristic condition. The non-axis line lemma and its finite-field checks give a separate verification for the fields used in the capacity construction. The executable checks the fields used by the capacity model. The degree argument proves the bound for every field.

### Ten selected labels

Now H<=14. For every layer with e<=10, the inequality 2e<=3h holds. It follows from e<=floor(h^2/4) when h<=6 and from e<=10 when h>=7.

If E=21, equality would hold throughout and H=14. A positive layer satisfying 2e=3h and e<=10 can only have (e,h)=(9,6). The smaller candidates (3,2) and (6,4) violate e<=bc, and larger ones exceed ten cells. Therefore H would be a multiple of six, contradicting H=14. Again E<=20.

### Eleven or more selected labels

For t=11, H<=12. Every layer with e<=11 satisfies 3e<=5h. Use the product bound when h<=6 and e<=11 when h>=7. Thus E<=20.

For t=12, H<=10. Every layer with e<=12 satisfies e<=2h, by the product bound for h<=5 and e<=12 for h>=6. Thus E<=20.

For t>=13, H<=8 and

\[
4E\le\sum h_i^2\le H^2\le64,
\]

so E<=16. These cases complete the proof.

## Independent mathematical audit

For e cells and r endpoint positions, convexity gives the minimum collision count

\[
\phi(e,r)=r{q\choose2}+u q,
\qquad e=rq+u,\quad0\le u<r.
\]

For a layer with h endpoints, minimize phi(e,b)+phi(e,h-b) over 1<=b<h and e<=b(h-b). The dynamic program uses the endpoint budget 34-2t and pair budget binom(t,2) to bound the number of cells.

For t=0,...,17, its upper-bound vector is

\[
(0,16,15,15,16,17,18,20,20,21,20,18,14,13,9,4,1,0).
\]

It identifies exactly the two 21-cell footprints above. Literal binary-matrix enumeration verifies their collision costs and forces the eight-cell minimum to have 3-by-3 support.

The separate ratio audit checks 7,206 endpoint cases and 35 endpoint-degree values. The finite-field audit normalizes a full grid to {0,1,a} times {0,1,b} and examines every non-axis slope.

| Field | Normalized coordinate pairs | Directions checked | Maximum three-point lines per parallel class | Maximum points on three such lines |
| --- | ---: | ---: | ---: | ---: |
| F5 | 9 | 36 | 1 | 7 |
| F7 | 25 | 150 | 1 | 7 |
| F11 | 81 | 810 | 1 | 7 |

All 996 checks agree with the line argument over fields of characteristic different from three.

The generic functions matchingBound(order,labels) and criticalPatterns(order,labels,cells) are exported so future orders can reuse the collision-budget audit.

## Hereditary palette exclusions

At most 32 anchors have at most T(32)=496 colors. For 33 anchors, T(33)=528 is even and the cell correction is even, so the palette is even. For 34 anchors,

\[
|\operatorname{palette}(S)|\ge T(34)-40=561-40=521.
\]

A larger subset contains a 34-anchor subset and retains its colors. Thus every finite subset avoids all odd internal totals

\[
497,499,501,503,505,507,509,511,513,515,517,519.
\]

The table lists the eight targets added to the 2,141-target roster after accounting for the credited triangular families.

| Target | Forbidden internal total | Tail shift |
| --- | ---: | ---: |
| 512 | 511 | 1 |
| 513 | 511 | 2 |
| 514 | 513 | 1 |
| 515 | 513 | 2 |
| 518 | 517 | 1 |
| 519 | 517 | 2 |
| 520 | 519 | 1 |
| 521 | 519 | 2 |

For shift one, give tail edges and anchor-to-tail edges one new color. For shift two, give tail edges one new color and anchor-to-tail edges a second. Every infinite vertex set meets the tail infinitely often. A set contained in the tail uses one color. A set containing an anchor uses its internal palette plus the chosen shift.

## Capacity and the reduction to finitely many totals

The unchanged capacity model in matching347.mjs uses selected label sets of size m<=p^2 for p in {5,7,11}. Lambda complete matching layers and a possible next partial layer on r endpoints use 2m+2p*lambda+r anchors and supply

\[
\lambda m+\min(m,\lfloor r^2/4\rfloor)
\]

cells. Here lambda<=(p+1)/2 and 0<=r<=2p-1. The partial layer requires an unused matching pair. A balanced endpoint rectangle realizes the partial count by choosing the label set within it or extending it, as appropriate. Complete layers contain all selected labels.

The model also permits single rational rectangles, padding, and the best two-component disjoint union. All are members of the family just proved to satisfy E<=20.

Capacity is 378 at order 253. For every order 254 through 507, twice the capacity is at least 3n, with minimum excess three. Partitioning larger orders into 254-sized pieces and a final piece of size 254 through 507 preserves this bound.

For k>T(252)=31,626, choose the least n with T(n)>=k and matching parity. Then n>=253 and 0<=T(n)-k<3n-6, using the preceding same-parity triangular number T(n-3) for even n or T(n-1) for odd n. The order 253 capacity or the component partition allows exactly (T(n)-k)/2 cells to be retained. This realizes precisely k internal colors.

The remaining finite totals are obtained by the exact capacity scan through order 256, filtering the model's missing internal totals strictly above the forbidden total for each target.

## Complete finite witnesses and literal replay

The selected-label capacity model leaves 4,501 missing internal totals at least 347, with maximum 29,894. Filtering above each target's forbidden internal total leaves 35,344 required (m,c) pairs. Every pair is represented by a generated row [m,c,a,b,d,code] describing a finite homogeneous template with class sizes a,b,d. For a given target, rows are sorted by the full color count c.

The search first uses the existing two-class helper, then marker classes of sizes 1, 2, 3, 4, 5, and 7. The search at size 6 yielded no additional witness. Three-class modes specify independently whether each internal, cross-class, and anchor-to-tail role uses the baseline color, one private role color, or a fresh color per edge or attachment. The infinite tail itself is monochromatic.

The batched marker helper shares the palette equations across targets. Each target retains its original mode order, first-class size order, forbidden prefix frontier, and candidate total order. Differential checks against the unchanged single-target helper matched every one of the 1,563 singleton rows and 212 doubleton rows, including their order and remaining sets. The final full run regenerates every later witness and verifies it independently.

The literal verifier assigns actual colors to every finite edge and anchor-to-tail attachment. For each template it verifies the full palette, every representative class-prefix palette, and the least prefix on which each shared color occurs. Permuting vertices within a class preserves palette cardinality, so the checked prefixes represent all anchor subsets. Every required total is consumed once and none remains.

| Target | Required graphs | Counts by marker size 0 / 1 / 2 / 3 / 4 / 5 / 7 | Finite edges | Prefix palettes | Max anchors |
| --- | ---: | --- | ---: | ---: | ---: |
| 512 | 4,420 | 4,231 / 154 / 31 / 3 / 1 / 0 / 0 | 70,160,464 | 21,488,367 | 350 |
| 513 | 4,420 | 4,288 / 117 / 13 / 1 / 1 / 0 / 0 | 75,017,568 | 24,352,496 | 351 |
| 514 | 4,419 | 4,245 / 132 / 39 / 2 / 1 / 0 / 0 | 76,823,150 | 23,997,315 | 352 |
| 515 | 4,419 | 4,175 / 214 / 28 / 2 / 0 / 0 / 0 | 75,460,464 | 22,596,450 | 354 |
| 518 | 4,417 | 3,998 / 367 / 49 / 3 / 0 / 0 / 0 | 70,330,686 | 22,106,942 | 353 |
| 519 | 4,417 | 4,212 / 189 / 15 / 1 / 0 / 0 / 0 | 71,516,813 | 23,154,249 | 353 |
| 520 | 4,416 | 4,198 / 191 / 25 / 0 / 0 / 1 / 1 | 68,567,135 | 22,653,606 | 334 |
| 521 | 4,416 | 4,204 / 199 / 12 / 1 / 0 / 0 / 0 | 70,207,484 | 22,915,465 | 343 |
| Total | 35,344 | 33,551 / 1,563 / 212 / 13 / 3 / 1 / 1 | 578,083,764 | 183,264,890 | 354 |

The last exceptional pair has the explicit witness

[520,17143,11,178,7,18842].

Its literal checker visits 19,110 finite edges and 17,184 representative palettes on 196 anchors. It has exactly 17,143 colors and no represented infinite-clique palette has 520 colors.

The combined sorted rows have SHA-256 digest

31a219bbf964c1c2507f2a76fdc74fbe55d0826856640f4f6022808a78462afc

The matching capacity vector for orders 0 through 507 has SHA-256 digest

43f7b2635abef90bfcb8c00075bbf0c476d2c2fe5738034e4de082f7266fca53

## Reproducing the result

Run the verifier from this directory.

~~~sh
node matching34.mjs
~~~

The executable uses standard Node modules and the recorded local dependencies. It prints phase progress to standard error and the complete numerical result to standard output.

- runMatching34Audit() repeats the degree, endpoint, collision-budget, matrix, line, and parity checks.
- matchingBound(order,labels) and criticalPatterns(order,labels,cells) expose the generic collision-budget arithmetic.
- generateMatching34() regenerates all required totals and sorted witness rows.
- verifyMatching34() performs complete generation and literal replay.
- homogeneous-markers-many.mjs exports homogeneousMarkersMany(jobs,markerSize,bound), the independently compared batched marker helper.

The exact exported verifyMatching34 function was run in the available V8 runtime with the unchanged dependency sources and compatible Node assert and SHA256 interfaces. The run completed in 513.742 seconds. It reproduced every target's expected witness digest and all 35,344 required cases. Native Lean verification is pending.

Stacey and Weidl developed the locally sparse four-set method. Ranđelović's Lemma 8 and proof of Theorem 3 describe the random four-set construction, the paired opposite-edge colors and the parity exclusion. The finite certificates here use the specified incidence systems and the homogeneous constructions credited in this repository. [Stacey and Weidl, 1999](https://www.sciencedirect.com/science/article/pii/S009589569891855X) · [Ranđelović, Section 3](https://arxiv.org/html/2512.04233v1#S3).
