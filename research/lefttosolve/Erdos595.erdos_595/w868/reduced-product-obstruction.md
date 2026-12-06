# Reduced products of finite Folkman graphs and Erdős 595

Let $D$ be a proper filter on $I$, and let $G_i$ be nonempty simple graphs.
In the reduced product, tuples are identified when their equality set
belongs to $D$. Two classes are adjacent when their representatives are
adjacent on a set in $D$. Finite intersection and upward closure make both
relations independent of the representatives. If each factor is $K_4$-free,
so is the product. A $K_4$ would give six adjacency sets whose intersection
belongs to $D$, and any coordinate in that intersection would contain a
$K_4$.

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
