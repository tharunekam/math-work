# A private-tail coloring avoiding 463

For every integer $c>463$, there is an exact $c$-edge-coloring of the countably infinite complete graph in which no infinite complete subgraph has exactly 463 colors. This research certificate combines a hand proof with finite JavaScript checks of field configurations and explicit colorings. A native Lean proof of this statement remains open.

The construction uses the paired affine cells and the finite homogeneous colorings in this research branch. The latter extend the templates credited to @ordinarybob, whose public December 3, 2026 calculation covers all pairs through $c=512$. The private color for each anchor is the attachment used in the research proof for 404. The specific field restrictions and 31-anchor computation below concern 463.

## The coloring

Let $T(s)=s(s-1)/2$. Begin with finitely many anchors whose edges all have different colors. Each retained cell has four distinct vertices, comprising two anchors for the same label and one endpoint on each side of a layer. In its two-by-two array of four label-to-endpoint edges, identify the two diagonal edges in each of the two possible diagonals. Each diagonal receives its own color. Each of the two identifications reduces the palette by one exactly when all four of the cell's vertices are selected. Distinct cells use disjoint edges. Give each anchor a separate fresh color on all its edges to the infinite tail. Every tail-tail edge uses one further fresh color.

An infinite set containing $s$ anchors and $E$ full retained cells has exactly
$$
  1+s+T(s)-2E=1+T(s+1)-2E
$$
colors. At most 29 anchors give at most 436 colors. With 30 anchors the count is even. With 31 anchors the bound $E\le16$ below gives at least 465 colors. Every larger anchor set contains a 31-anchor subset, and its palette contains the latter's palette.

## Field components and collision counts

For $p=7,11$, label points by the plane over the prime field. Number directions by slopes $0,\ldots,p-1$, followed by the vertical direction $p$. The layers use the direction pairs $(0,1),(2,3),\ldots,(p-1,p)$. In each layer the two directions give a basis, each affine point specifies one row and one column, and each row or column supplies an endpoint anchor. A chosen field label supplies two more anchors shared across layers. A retained cell joins its two label anchors to its two coordinate endpoints. Cartesian rectangular components with a single layer and isolated anchors are also allowed. Different components have disjoint vertices and layers. Deleting cells keeps all bounds hereditary.

If 17 cells were full on 31 anchors, select exactly 17 of them and discard the others for this counting argument. Let $t$ be the number of selected label pairs and $H\le31-2t$ the number of available endpoints. In a layer take the $e$ selected cells, with $b$ row and $d$ column endpoints, $h=b+d$. Then $e\le t$ and $e\le bd$. A pair of labels can share an endpoint in at most one layer. In a field component its difference determines a unique direction and each direction occurs once. In a single rectangular component two different cells can share at most one endpoint. Labels in separate components share none.

Let $P$ count these label pairs across layers. A side with $w$ endpoints contributes at least $wT(\lfloor e/w\rfloor)+(e\bmod w)\lfloor e/w\rfloor$, by balancing its occupancies. The ordinary finite matching recurrence in `matching34.mjs` enumerates all possible triples of cells, endpoints and minimum collisions, subject to total endpoint cost at most $31-2t$ and total pair cost at most $T(t)$. Its generic upper bounds for $t=0,\ldots,15$ are
$$
0,14,14,14,14,15,17,18,18,18,15,12,12,6,2,0.
$$
Only $t=6,7,8,9$ require further proof. Their numbers of 17-cell footprints are 14, 29, 8 and 3.

For $t=6$, each occupied endpoint of degree $j$ contributes $T(j)\ge j-1$ to $P$. Consequently $15=T(6)\ge P\ge34-H\ge15$. Equality forces degrees one or two and every pair of labels to collide. A cell can give a label at most two different collision partners, so each label needs at least three cells to reach its five partners. The six labels require at least 18 cells, a contradiction.

For $t=7,8,9$ the minimum pair costs in the recorded footprints are 18, 23 and 29 respectively, strictly greater than $T(t-1)$. If the selected labels occupied two or more components, all colliding pairs together would number at most $T(t-1)$. All $t$ labels therefore belong to one component. A one-layer rectangular component has at most $t$ cells. It suffices to check the two finite fields.

## Exhausting the finite fields

A layer type $(e,h)$ specifies its selected cells and endpoints. Translate the two projection coordinates to place one used row and column at zero. Multiply both by the same nonzero scalar to make a chosen row gap one. These operations preserve the direction and incidence of every layer. For the normalized seed shapes the verifier tries all other coordinates, both rectangular orientations when needed, and every choice of occupied or missing cells.

* **Seven labels.** A $(6,5)$ layer is a full two-by-three grid. Extend it by any seventh point. A $(7,6)$ layer uses either seven points of a two-by-four grid or seven points of a three-by-three grid. Test every normalized set against all layers by finding the least endpoints for each selected cardinality, then combining distinct layers with a finite recurrence.
* **Eight labels.** An $(8,6)$ layer is a full two-by-four grid or a three-by-three grid with one point removed. The same recurrence tests each full set of eight labels.
* **Remaining seven- and eight-label footprints.** The list below gives the six unordered collections. Start in a normalized first layer, then enumerate every possible second support. If their cell counts are $e_1,e_2$, at least $e_1+e_2-t$ labels occur in both. For each such subset, enumerate every containing rectangle of the second endpoint cost, all its eligible selected cells and all extensions of the resulting union to $t$ labels. Check the remaining layers on all selected subsets and distinct unused layer indices. The program verifies that the list agrees with the collision recurrence.

| Labels | First support | Second support | Remaining supports |
| --- | --- | --- | --- |
| 7 | (4,4) | (6,6) | (7,7) |
| 7 | (5,5) | (4,4) | (4,4), (4,4) |
| 7 | (5,5) | (5,5) | (7,7) |
| 7 | (5,5) | (6,6) | (6,6) |
| 8 | (6,5) | (7,6) | (4,4) |
| 8 | (6,5) | (6,5) | (5,5) |

* **Nine labels.** The three footprints are $(8,6)+(9,6)$, $(8,6)+(9,7)$, and $(9,6)+(8,7)$. In a full two-by-four grid any projection along a different direction has at least four values. Any normalized full three-by-three grid in either field has at least five values in each nonaxis projection of another layer, checked directly. Deleting one point leaves at least four. Thus eight points on six endpoints need at least eight endpoints in any other layer. For the final footprint, the full nine-point three-by-three grid similarly requires any other layer containing eight of its points to use at least eight endpoints.

The field restriction is essential to this proof. In the consecutive matching over the five-element field, the seven labels $0,1,2,5,6,15,17$, indexed by $x+5y$, admit 17 cells on 31 anchors. The first layer uses left $0,1,2,4$, right $0,1,3$, giving seven cells. The second uses left $2,3$, right $3,4$, giving four. The last uses left $0,1,2$, right $0,1,2$, giving six.

## Every prescribed total

For a fixed number $n$ of anchors, a graph with $D(n)$ available cells realizes every $1+T(n+1)-2e$ for $0\le e\le D(n)$ by retaining exactly $e$ cells. A finite-field component with $u$ labels and $f$ complete layers needs $2u+2pf$ anchors and gives $uf$ cells. One further layer with $r<2p$ endpoints contributes $\min(u,\lfloor r^2/4\rfloor)$ cells. Split the endpoints as evenly as possible and choose the labels to include that many points of their rectangle. Fill out the label set arbitrarily. Also try one rational rectangle or two disjoint components and unused isolated anchors. The implementation reconstructs actual cells of all 327 distinct maximizing primitive geometries and checks edge disjointness.

The computed values give $D(253)=378$ and $2D(n)-3n\ge3$ for every $254\le n\le507$. Every $n\ge254$ is the sum of orders in this interval, by using copies of 254 and one part between 254 and 507. Thus $2D(n)\ge3n$ for these larger orders by disjoint union. For $c>31879=1+T(253)$, choose the least $r$ with $T(r)\ge c-1$ and $T(r)\equiv c-1\pmod2$. Put $n=r-1\ge253$. The previous triangular number of the same parity lies at most three indices earlier, as follows from the four-periodic parity of $T$. By minimality it is smaller than $c-1$, so
$$
0\le T(r)-(c-1)<T(r)-T(r-3)=3r-6=3n-3.
$$
The difference is even and at most $2D(n)$, including the boundary order 253. Retaining half that difference in cells realizes $c$.

Through 31,879, 4,865 remaining totals need explicit colorings. The packed certificate consists of 4,790 two-class rows, 72 rows with one additional marker, and three with two markers. The literal checker creates edge colors and examines 21,486,344 representative induced palettes across 75,691,569 finite edges. The maximum anchor count is 354. Anchors in each homogeneous class are interchangeable for palette cardinalities, so checking all prefix occupancies covers every subset. The original nine-role palette count is used to recover the prescribed total from each row.

## Reproduction

Run `node verify463.mjs --rediscover` from this directory. It reconstructs the finite witnesses, compares them with `463-rows.packed`, checks their literal palettes, reconstructs capacities and exhausts the fixed-field footprints. The geometry and finite checks use the previously committed collision and homogeneous-coloring helpers. The recorded result includes both digests and every normalized branch count.

## Additional checks of the reduction to one component

For $t\le5$, the 34 incidences on at most $31-2t$ endpoints give $P\ge3+2t>\binom{t}{2}$. For $t\ge10$ there are at least $2t-17$ labels appearing only once because 17 cells use all $t$ labels. Remove $t-7$ of these single appearances. The remaining seven labels account for $24-t$ cells, with $48-2t$ incidences on at most $31-2t$ endpoints. Applying $\binom d2\ge2d-3$ at each endpoint gives at least $2(48-2t)-3(31-2t)=3+2t>21$ pair collisions, while seven labels give at most 21. Thus only $t=6,7,8,9$ require the closer bounds above.

For nine labels the nonaxis projection bound also follows from Cauchy–Davenport. A nonaxis projection of a full grid is $\alpha A+\beta B$ with both scalars nonzero, of cardinality at least $\min(p,|A|+|B|-1)$. This gives at least five values on a full three-by-three or two-by-four grid in either prime field used here. Removing one point decreases a projection's cardinality by at most one. The stored program independently checks the three-by-three projection bound.

The integrated verifier was replayed with full witness regeneration. The finite comparison and literal palette pass took 40.667 seconds and the field-geometry pass took 138.314 seconds in the independent V8 run. Both returned the full recorded objects, including every footprint count and digest.
