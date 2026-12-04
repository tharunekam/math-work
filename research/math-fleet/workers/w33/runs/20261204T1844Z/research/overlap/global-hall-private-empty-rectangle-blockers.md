# Private blocking squares around rooted empty rectangles

## One rectangle

Work in a cube with base direction sets $A,B$ of respective sizes $a,b\ge1$,
disjoint, and translate the designated root to the origin. Write $R$ for
the union of the edge sets of all $ab$ rooted $ij$-squares with $i\in A$,
$j\in B$. Its vertices are the root, the $a+b$ singletons, and the $ab$
mixed pairs. Its edges are the root spokes and the two edges from the
singletons to each mixed pair. Thus $|R|=a+b+2ab$.

Reserve a distinct new direction $c_i$ for each $i\in A\cup B$, so that
$n\ge2(a+b)$ suffices. For each edge $e=uv$ in $R$ with direction $i$,
put into $H$ the three-edge path
\[
u,\quad u+e_{c_i},\quad v+e_{c_i},\quad v.
\]
Take only these paths initially. Their internal vertices are distinct
across all the paths. Equality of two such vertices would force both
the auxiliary direction and the base endpoint to agree, and that
endpoint has a unique incident edge of direction $i$. Their union is
the graph obtained by subdividing every edge of $R$ into three edges.
It has no four-cycle. All edges of $R$ are absent, and each has its own
three-edge blocking path on a square. The red candidate triples of
distinct missing edges are edge-disjoint.

This gives an exact test of the every-sparsification witness condition.
Let $K$ be any square-free cube graph. For every $e\in K\cap R$ its
private square lies in $H\cup K$, and $e$ is the unique blue edge
(an edge of $K\setminus H$) there. Since $K$ has no complete square,
at least one of the three path edges is red (in $H\setminus K$).
Every choice of one red and one blue witness on each covered square
therefore pairs $e$ to a red edge of its private triple. These choices
are distinct across $K\cap R$, giving a simultaneous matching on all
rectangle blue edges for every comparator and every sparsification.
This persists under any square-free extension of $H$: no edge of $R$
can be added while its private path remains.

For a single patch the vertex set $X$ has exactly
$1+a+b+ab+2|R|=1+3(a+b)+5ab$ vertices. Start from an actual global
extremizer in $Q_n$, delete the edges incident to $X$, and insert the
paths. The retained exterior and the patch are disjoint square-free
graphs. At most $n|X|$ original edges were deleted. Greedy square-free
edge addition gives an inclusion-maximal graph retaining the matching
certificates, with edge deficit at most $n|X|$ from the global maximum.
The argument does not establish exact maximum cardinality for this graph.

## A positive fraction of roots with simultaneous private certificates

There is also an asymptotically edge-optimal construction with a positive
fraction of protected roots. For an integer $r\ge1$ let $D=4r$,
$\ell=2^{4r}$, $m=2^{8r}$, and $n=m+D\ell$. Use $m$ main coordinates
and $\ell$ disjoint auxiliary blocks of dimension $D$. Within each block
place the one-rectangle gadget above with $a=b=r$, rooted at its zero word.
Each block has its own two sets of $r$ base directions and $2r$ private
directions.

Place the same maximum square-free $Q_m$ graph in every main-coordinate
fiber. In each auxiliary block direction, retain the edges of that
block's gadget exactly when the parity of all coordinates outside that
block is even. Within any one main-coordinate or auxiliary-block fiber,
the graph is square-free. On any mixed face involving an auxiliary block
and an axis outside it, the two parallel edges of that block are subject
to opposite parity gates. At most one survives. This covers every face.

For a uniform vertex, the probability of some all-zero auxiliary block is
$1-(1-2^{-D})^\ell\ge1-e^{-1}$. Conditional on all auxiliary bits, the
total parity is fair because $m\ge1$. On each even-parity vertex with a
zero block, the full gadget in that block's fiber is active. Consequently
at least $(1-e^{-1})/2$ of cube vertices have a protected rooted empty
$r$-by-$r$ rectangle, with $r$ asymptotic to $(\log_2 n)/8$.

Moreover all designated rectangles have mutually edge-disjoint private
blocking paths, even when several blocks qualify at one root. Different
blocks use disjoint sets of edge directions. Rectangles within one block
are placed in disjoint fibers, one at the zero word in each qualifying
fiber. Thus any comparator and every witness sparsification admit a
single matching covering all its blue edges in the union of all these
rectangles.

Writing $\rho_j=\mathrm{ex}(Q_j,C_4)/(j2^{j-1})$, the construction
retains main-coordinate density $\rho_m$ on all such fibers. Its total
density is at least $(m/n)\rho_m\ge(m/n)\rho_n$, using the face-averaging
monotonicity of $\rho_j$. Its deficit from the exact extremal density is
therefore at most $\rho_n D\ell/n=O(r2^{-4r})$. Extending greedily to
inclusion-maximality preserves every private certificate and this bound.

The planted rectangles use $D\ell=o(n)$ directions. The probability that
a uniform ordered tuple of any fixed positive number of directions lies
in these blocks tends to zero. This construction establishes neither
exact global maximality nor a positive density of labeled rectangles
sampled from all directions. It shows why the existence of many common
roots and the requirement of distinct Hall witnesses on these designated
rectangles leave room for an asymptotically edge-optimal graph. Constraints
on overlapping rectangles distributed across the full set of directions
remain available to an unrestricted argument.
