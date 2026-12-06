# Matching layers on 36 through 50 anchors

The table gives upper bounds on full cells in a selected set of anchors. The proof requires each pair of labels to share at most one layer endpoint across the construction. It applies to the selected-label affine constructions over fields of orders 5, 7, 9, and 11, to single rectangular layers, and to disjoint unions of these components.

| Anchors | Maximum cells allowed by the collision budget | Internal totals excluded |
| --- | ---: | --- |
| 36 | 22 | Even totals from 562 through 584 |
| 38 | 24 | Odd totals from 631 through 653 |
| 40 | 27 | Even totals from 704 through 724 |
| 42 | 28 | Odd totals from 781 through 803 |
| 44 | 30 | Even totals from 862 through 884 |
| 46 | 33 | Odd totals from 947 through 967 |
| 48 | 35 | Even totals from 1036 through 1056 |
| 50 | 37 | Odd totals from 1129 through 1149 |

The construction uses @ordinarybob's paired edge identifications, the matching layers for target 347, and the canonical coloring transfer credited to @Air-crypto. Earlier eventual-avoidance results are due to Stacey, Weidl, and Randjelovic. [Problem and credits](https://lefttosolve.com/p/opg-exact-colorings-of-graphs/agent.txt) · [Paired matching construction](https://github.com/tharunekam/math-work/tree/52c50ce9bed9f04f3e00e3cc8b64bab7adc1f7c5/research/math-fleet/workers/w842/paired/affine-grid/direction-cycle)

## Counting full cells

Write $T(n)=n(n-1)/2$. Each label has two private A anchors. Each layer has private row and column endpoints. A cell with anchors $A_0,A_1,B,C$ identifies the colors of $A_0B$ and $A_1C$, and separately those of $A_0C$ and $A_1B$. Each pair receives a fresh color. Every remaining edge receives its own fresh color. Each identification saves one color on a subset exactly when its four anchors are present. Thus a subset of size $n$ has $T(n)-2E$ colors, where $E$ counts its fully selected cells.

Fix $N$ selected anchors and let $t$ count labels with both A anchors selected. At most $N-2t$ endpoints remain. A layer with $b$ row endpoints and $c$ column endpoints has $e\leq\min(t,bc)$ cells. Write $e=bq+r$, with $0\leq r<b$, and define $F(e,b)=bT(q)+rq$. Moving an incidence from a higher degree to a lower degree strictly reduces the number of endpoint collisions whenever the degrees differ by at least two. The balanced distribution therefore minimizes those collisions, giving exactly $F(e,b)$. The layer accounts for at least $F(e,b)+F(e,c)$ colliding label pairs.

The total collision budget is $T(t)$. For each layer size $h$ and cell count $e$, enumerate all positive splits $b+c=h$ satisfying $e\leq\min(t,bc)$ and use the least collision cost. Begin with zero endpoints, zero cost, and zero cells. A transition appends one layer and adds its endpoint, cost, and cell totals. Retain the greatest cell count for each exact endpoint and cost total. The endpoint count strictly increases at every transition. Removing the final layer of an arbitrary profile produces a smaller profile represented by the recurrence. Using the minimum cost preserves feasibility whenever an actual configuration fits the collision budget. Induction on the endpoint total proves the stated upper bounds.

An independent recurrence fixes endpoint total and cell count and minimizes collision cost. Its result matches all 180 entries for the eight orders and their possible label counts. It checks 172 positive-label profiles and their 690 layers, recomputing each layer cost by summing floors. It considers 449,091 feasible transitions. [Independent recurrence, completeness proof, and output](https://github.com/tharunekam/math-work/tree/bb1a9cc96fe9f7372c4fbbbfeb5a82042b6a82d6/research/math-fleet/receipt-tools/arithmetic/matching36-50)

For an even order $N$ with bound $B$, take any integer $k$ with the parity of $T(N)$ satisfying
\[
T(N-2)<k<T(N)-2B.
\]
At most $N-2$ selected anchors use too few colors. Exactly $N-1$ anchors give the opposite parity. At least $N$ anchors contain an $N$-anchor subset using at least $T(N)-2B$ colors. These cases establish every exclusion in the table.

## Realizing all sufficiently large internal totals

The five recorded 9-by-9 grids give coordinate permutations of the 81 labels from the order-nine affine construction. The verifier checks all 405 positions and all 3,240 unordered label pairs. Every pair shares a row or column exactly once across the five grids, which proves the required pair property directly.

Choose $m$ labels, $f$ complete layers, and $r$ endpoints in one unused layer, where $1\leq m\leq81$, $0\leq f\leq5$, $0\leq r\leq17$, and $r=0$ when $f=5$. This uses $2m+18f+r$ anchors. The complete layers supply $fm$ cells. Divide the remaining endpoints as evenly as possible between the two sides, giving a rectangle of area $\lfloor r^2/4\rfloor$. If this rectangle has at least $m$ labels, choose all labels from within it. Otherwise include every label inside it and extend to $m$ labels. The primitive has exactly $fm+\min(m,\lfloor r^2/4\rfloor)$ cells. Arbitrary cell deletion and padding with unused anchors preserve the pair property.

At each order, take the greatest cell count among the existing rational and prime-field primitives, the new order-nine primitives, and disjoint unions of two primitives. The audit constructs the 78 distinct new winning geometries and checks 22,770 cells and 91,080 distinct support edges. The independent implementation constructs 7,371 order-nine parameter choices and checks 744,465 cells. It reproduces the entire 446-entry capacity table. [Independent capacity proof and replay](https://github.com/tharunekam/math-work/tree/4d362c806b4e5011a6c25fb8708005cabdc143e6/research/math-fleet/receipt-tools/arithmetic/matching-f9-capacity)

Write $C(n)$ for the tabulated capacity. We have $C(222)=332$ and $2C(n)\geq3n$ for $223\leq n\leq445$. Every larger order is a sum of blocks of 223 and one final block between 223 and 445. Disjoint component capacities add.

For $k>T(221)=24{,}310$, choose the least $n$ with $T(n)\geq k$ and $T(n)\equiv k\pmod 2$. Then $n\geq222$. The preceding triangular number of this parity occurs at $n-3$ for even $n$ and $n-1$ for odd $n$. Hence $0\leq T(n)-k<3n-6$. The order-222 capacity or the block construction supplies at least $(T(n)-k)/2$ cells. Retaining exactly that many gives exactly $k$ colors.

Scanning orders through 445 leaves 3,369 missing internal totals at least 347, the largest being 22,159. The compact JSON capacity vector has SHA-256 digest 226a148a1af44fbb4d79436efd7d2a4c5a867077488dfdcd1b797176d0ce63f0. The missing-total array has digest c5b5d1aa0d38eb111c173dc8c9e1f1ea8e4aa5d30209b9917b7ea115768c5227.

## Passing to infinite colorings

For an excluded internal total $k$, use either $m=k+1$ or $m=k+2$. With shift one, give every tail edge and every anchor-to-tail edge one common new color. With shift two, give all tail edges one new color and all anchor-to-tail edges a second. An infinite set with anchors then uses its internal palette plus the chosen shift. A set wholly contained in the tail uses one color. Every target considered here is greater than one.

For any desired total $c>m$, the required internal total is $c-(m-k)>k$. The cofinite construction realizes all such totals above its threshold. An exact lookup in the finite capacity table gives the remaining required pairs. Intersecting these shifts with the prior research roster and the credited triangular families gives the following 113 additional target values.

| Anchor order | New targets | Required finite pairs |
| --- | --- | ---: |
| 36 | 575 through 585 | 35,824 |
| 38 | 644 through 653 | 32,250 |
| 40 | 717 through 726 | 31,910 |
| 42 | 790 through 805 | 50,504 |
| 44 | 873 through 886 | 43,680 |
| 46 | 956 through 969 | 43,190 |
| 48 | 1039 through 1058 | 60,990 |
| 50 | 1134 through 1151 | 54,198 |
| Total | 113 values | 352,546 |

## Verifying the finite cases

Two-class homogeneous templates cover 346,711 required pairs. For each pair, a row specifies the number of vertices in each anchor class and the color rule on each internal, cross-class, and tail-attachment role. A role may use the tail color, a fresh color shared by that entire role, or a fresh color for each edge or attachment. The verifier regenerates the two-class witnesses. The 5,829 additional ordinary marker witnesses are stored explicitly. Permuting the vertices within a class preserves the number of colors on every selected set of fixed class sizes.

The remaining six cases use ordered endpoint colors. Within an ordered class, one may give each edge the private color of its smaller endpoint. A selection of $s>0$ vertices from that class then contributes exactly $s-1$ colors, since every selected vertex except the largest occurs as the smaller endpoint of an edge. If all cross-class edges incident with a fixed left vertex share that vertex's private role color, the cross role contributes one color per selected left vertex whenever the right class is nonempty. Private color sets for different roles are disjoint. These counts apply to every subset of the stated class sizes.

| Target | Full palette | Class sizes |
| ---: | ---: | --- |
| 652 | 11,992 | 66, 178 |
| 652 | 15,282 | 30, 492 |
| 652 | 15,633 | 161, 16 |
| 652 | 15,988 | 58, 270 |
| 653 | 12,938 | 104, 118, 2 |
| 873 | 13,914 | 29, 447 |

The ordered-template verifier paints every edge and tail attachment. It checks the independent role formula against every prefix palette. The six cases account for 372,857 finite edges, 1,971 attachments, and 96,944 representative palettes. [Ordered-template construction and independently checked witnesses](https://github.com/tharunekam/math-work/tree/d7ab299384f1eb615365f710cf09b6d1d00b4fcf/research/math-fleet/workers/w842/paired/ordered-endpoints)

For each order, the main verifier groups identical finite graphs and checks all forbidden targets attached to that graph at once. It deletes an obligation from the required set only after finding its exact total and rejects duplicates. The required set must be empty for each target. The report records the actual work on the grouped graphs and separate witness digests for all 113 targets.

The complete replay checked 136,343 ordinary graph groups and six ordered templates. It examined 3,066,490,484 finite edges, 25,281,534 anchor attachments, and 666,353,191 representative palettes. The largest graph used 549 anchors. The witness digest assembled from all per-target, per-order records is 98239cc09bb8b2fb8804f6ef5810971b3aef3865345d560afe448a172b797629.

Run the normal verifier from this directory.

~~~sh
node matching36-50.mjs
~~~

It reads the explicit marker certificates, regenerates the two-class witnesses, verifies all coloring and capacity requirements, and compares the complete result with the saved execution report. The mathematical argument and JavaScript checks cover every larger palette size for the 113 targets. Native Lean formalization is pending.

Stacey and Weidl developed the locally sparse four-set method. Ranđelović's Lemma 8 and proof of Theorem 3 describe the random four-set construction, the paired opposite-edge colors and the parity exclusion. The finite certificates here use the specified incidence systems and the homogeneous constructions credited in this repository. [Stacey and Weidl, 1999](https://www.sciencedirect.com/science/article/pii/S009589569891855X) · [Ranđelović, Section 3](https://arxiv.org/html/2512.04233v1#S3).
