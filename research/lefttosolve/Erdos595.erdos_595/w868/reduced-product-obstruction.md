# Reduced products of finite Folkman graphs and Erdős 595

Let $D$ be a proper filter on $I$, and let $G_i$ be nonempty simple graphs.
In the reduced product, tuples are identified when their equality set
belongs to $D$. Two classes are adjacent when their representatives are
adjacent on a set in $D$. Finite intersection and upward closure make both
relations independent of the representatives. If each factor is $K_4$-free,
so is the product. A $K_4$ would give six adjacency sets whose intersection
belongs to $D$, and any coordinate in that intersection would contain a
$K_4$.

## Finite factors and countable completeness

Let $U$ be an ultrafilter and suppose the sizes of its finite nonempty factors are bounded on a member of $U$. There are finitely many possible isomorphism types within that bound. The ultrafilter chooses one type $H$ on a large set. Choose isomorphisms to $H$ there. Every tuple then takes, on a $U$-large set, one fixed value of the finite vertex set of $H$. Sending its class to that value gives an isomorphism from the ultraproduct to $H$, since equality and adjacency are checked on intersections of finitely many large sets.

If $U$ is countably complete, the sets on which the factor has each prescribed finite size form a countable partition. One belongs to $U$, since otherwise all their complements would belong to $U$ and have empty intersection. The ultraproduct is therefore finite. Any ultraproduct of finite factors that witnesses Erdős 595 must have unbounded factor sizes modulo $U$. The sets on which the factor size exceeds $n$, for $n\in\mathbb N$, then exhibit the countable incompleteness of $U$.

## An external countable colouring

Suppose some countable set $J$ of coordinates meets every member of $D$.
Suppose each $G_j$ for $j$ in $J$ has a countable edge colouring with no
monochromatic triangle. Then the reduced product has such a colouring,
regardless of the cardinalities of the factors or the product.

Enumerate $J$, choose a representative $r(x)$ of each product vertex $x$,
and fix one avoiding colouring $c_j$ per selected factor. For an edge $xy$,
choose the first index $k$ at which the representatives are adjacent in
coordinate $j_k$. This index exists because $J$ meets the adjacency set.
Colour $xy$ with the pair consisting of $k$ and the $c_{j_k}$-colour of
that coordinate edge. A monochromatic triangle would select the same
coordinate for all three edges. Looplessness makes the three coordinate
vertices distinct. They form a monochromatic triangle in that factor,
a contradiction. Pairs of natural numbers give a countable palette.

For example, index the factors by columns in an infinite cardinal $λ$ and
rows in the natural numbers. Let $D$ consist of the sets containing all
coordinates of every sufficiently late row. One fixed column meets every
member of $D$. Use throughout row $n$ a finite $K_4$-free graph $A_n$ with
a component equal to a fixed $k$-colour Folkman graph $F_k$ for each
$1≤k≤n$. Every $F_k$ embeds in the product by using its copy in every row
from $k$ onward. Thus no finite palette suffices, while the displayed
colouring uses countably many colours. The host can be arbitrarily large.
Choose two distinct vertices in each positive row factor. A binary function
on $λ$ determines a tuple by using its value at each column in every
positive row. Two different functions disagree somewhere in every positive
row and give distinct classes. The product has at least $2^λ$ vertices.

## A universal family with the same finite factors

Choose the preceding $A_n$ so that it also has an induced copy of every
finite $K_4$-free graph on at most $n$ vertices. There are finitely many
isomorphism types at each stage, so disjoint union suffices. Take $A_0$ to
be a singleton. This fixes one sequence of finite graphs for all cardinals.

For each infinite cardinal $λ$, index the factors by finite subsets $s$
of $λ$. For a finite subset $a$, write $C_a$ for the cone of finite sets
containing $a$. The intersection of two cones is the cone on their union.
Let $D$ be any proper filter containing these cones. One may use the cone
filter itself or any fine ultrafilter extending it. Form the reduced product
$P_{λ,D}$ with factor $A_{|s|}$ at $s$.

Every $K_4$-free graph $H$ on $λ$ embeds in $P_{λ,D}$ as an induced
subgraph. For each $s$, choose an induced embedding of $H[s]$ into
$A_{|s|}$. Send $v$ to the class of the tuple using its image in this
embedding whenever $v$ belongs to $s$, and an arbitrary fixed default
vertex otherwise. For different $v,w$, the two tuples differ on the
cone on their pair, so they represent distinct classes. On the same cone
their adjacency agrees with $H$. A member of $D$ cannot be disjoint from
this cone, proving both preservation and reflection of adjacency.

Consequently the existence of a witness to Erdős 595 is equivalent to the
existence of one among these products, even when $D$ is always the
explicitly defined cone filter. A triangle-free cover of a host restricts
to each induced copy, and the hosts themselves are infinite and
$K_4$-free. For uncountable $λ$ the preceding colouring does not
automatically apply. Given countably many finite coordinates, choose a
vertex outside their union. Its singleton cone misses every chosen
coordinate.

The finite witnesses rule out every finite palette in both families. The
row products admit an explicit external countable colouring. For the
finite-subset products, the question about all external countable
colourings is equivalent to the original infinite problem.

## Finite Folkman factors whose ultraproduct needs exactly two edge colours

There is a computable sequence of finite $K_4$-free graphs $B_n$, for
$n≥1$, with a sharper separation. Every $n$-edge-colouring of $B_n$ has
a monochromatic triangle. Yet for every proper filter $D$ on any index
set and any positive integers $n_i$ tending to infinity along $D$, the
reduced product of the $B_{n_i}$ has vertex chromatic number exactly three
and triangle-free edge covering number exactly two. This applies to fine
ultrafilters on the finite subsets of arbitrarily large cardinals.

For the finite input use Christian Reiher and Vojtěch Rödl, *The girth
Ramsey theorem*, Definition 1.5 and Theorem 1.6. Their theorem, applied
to the graph $K_3$, gives an $n$-edge-Ramsey graph in which every induced
subgraph on at most $\max(4,n)$ vertices is a partial forest of copies of
$K_3$. In such a forest the next triangle meets the previous union in the
empty set, one vertex, or a common edge. A proper three-colouring extends
across the new triangle in each case: when two old vertices occur they
are adjacent and already have distinct colours. Restriction shows that
every partial forest of triangles is three-colourable. The local bound
of at least four excludes $K_4$.
[Reiher–Rödl, Theorem 1.6 and Definition 1.5](https://www.math.uni-hamburg.de/en/personen/reiher/artikel/girth-final.pdf)

One can specify $B_n$ without making choices among constructions. Enumerate
finite labelled simple graphs by increasing order and then by adjacency
bit string. Choose the first graph which arrows a triangle in $n$ edge
colours and whose induced subgraphs on at most $\max(4,n)$ vertices are
three-colourable and chordal. Both tests are finite. Forests of triangles
are chordal because each new triangle is attached along a clique. Their
induced subgraphs are chordal, so the preceding theorem proves termination.

Let $S$ be a finite set of $m$ reduced-product vertices. Choose one
representative for each. For each edge of the graph induced on $S$, the
set of coordinates witnessing adjacency belongs to $D$. Intersect these
finitely many sets with the $D$-large set where $n_i≥m$. At any coordinate
in the resulting nonempty intersection, taking representatives' values
gives a graph homomorphism of the induced graph into the subgraph on at
most $m$ coordinate values. Its target admits a proper three-colouring,
which pulls back to $S$.

Finite-palette compactness now gives a proper three-colouring of the
whole reduced product: for each edge require that the two vertex colours
differ in the compact product of copies of the discrete three-point
space. Every finite collection of these closed conditions is satisfied
by the preceding argument. Colour a product edge red if an endpoint has
vertex colour zero, and blue otherwise. Every triangle uses the three
vertex colours and has both edge colours. Finally take one triangle in
each factor and form the three corresponding tuples. They give a
triangle in the reduced product, which proves both asserted minima.

For an ultrafilter $U$ this two-edge-colouring must be external. Indeed,
given any fixed finite positive palette of size $r$ and coordinate
edge-colourings in that palette, on the $U$-large set where $n_i≥r$ choose
a monochromatic coordinate triangle. One of the finitely many colours
occurs on a $U$-large set of these chosen triangles. Their three tuple
vertices form a monochromatic product triangle for the induced internal
colouring. The unrestricted external colourings quantified over in
Erdős 595 can therefore behave differently even from *every* internally
induced colouring in the same fixed palette.

There is also a structural conclusion for ultrafilters. For a finite list
of distinct product vertices, intersect the large coordinate sets for the
equalities, inequalities, adjacencies and nonadjacencies in its finite
diagram, together with the large size bound. At such a coordinate, the
entire induced graph on the list occurs as an induced subgraph of the
factor. The strengthened finite selection test makes it chordal and
three-colourable. Its clique number is at most three, and a clique-tree
decomposition therefore gives treewidth at most two. Hence the
ultraproduct has no induced cycle of length at least four and no $K_4$
minor. Any $K_4$ minor could be witnessed using finitely many joining edges
and finitely many paths in its four branch sets.

## The published internal-colouring transfer

Bartošová, Džamonja, Patel and Scow's transfer theorem concerns internal finite colourings of copies of finite structures in ultraproducts, under CH or the stated generalized hypotheses. Section 3.2 defines these colourings using a family of colourings on the finite factors. Extending the theorem to an arbitrary colouring of the quotient edge set by natural numbers would require a theorem converting the external colouring to that internal form while preserving the relevant triangles. The two-colouring constructed above shows this conversion already fails for some finite Folkman families and a fixed finite palette. [Bartošová–Džamonja–Patel–Scow, *Big Ramsey degrees in ultraproducts of finite structures*, §§3.2 and 4, APAL 175 (2024), 103439](https://doi.org/10.1016/j.apal.2024.103439)
