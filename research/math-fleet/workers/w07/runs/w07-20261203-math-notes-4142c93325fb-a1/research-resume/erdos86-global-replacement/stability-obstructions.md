# Obstructions to stability and weighted forms of odd-square replacement

The unit-weight global replacement question remains open. Write $m_n=n2^{n-1}$ for the number of cube edges, $x_n=\operatorname{ex}(Q_n,C_4)$, and $g(n)$ for the largest number of positive edges in a signing with every square negative. Such a signing will be called fully frustrated. Existence of an unweighted replacement for every square-free graph is exactly $x_n=g(n)$.

## Negative cycles and the distinction between containment and cardinality

All fully frustrated signings have the same sign product on every cycle. Indeed the quotient of two such signings has positive product on each square; swapping consecutive distinct axis steps and canceling consecutive equal steps reduces every closed cube walk to the empty word. A subgraph is contained in the positives of some fully frustrated signing if and only if it contains no negative cycle of one fixed signing. For the reverse direction, fix one vertex sign per connected component and propagate signs along the edges of a spanning tree. The absence of negative cycles makes every remaining edge positive as well. Thus $m_n-g(n)$ is the minimum size of a transversal of *all* negative cycles, and $m_n-x_n$ is the minimum size of a transversal of square faces alone. [Wang’s signed-transversal formulation](https://arxiv.org/html/2611.14906v1#S1)

In a three-cube the six middle edges join vertices at levels 1 and 2 in a cycle. Its mod-2 boundary representation is the sum of the three squares incident to the level-0 vertex: each edge at level 0 occurs twice. Thus this cycle is negative in every fully frustrated signing. It is itself a square-free graph. Giving weight 7 to each of its edges and weight 1 to the other six edges of $Q_3$ makes the weighted unrestricted maximum at least 42, whereas any fully frustrated positive graph has weight at most $5\cdot7+6=41$. This refutes the unrestricted *weighted* replacement statement already for strictly positive edge weights. It does not compare the two unweighted optima.

The natural fractional hitting-set relaxations for the two cycle families always have the same value $m_n/4$, for $n\ge2$. The constant assignment $1/4$ to every edge meets every cycle inequality, as all cycles have length at least four. Summing the square inequalities counts each edge $n-1$ times, giving the matching lower bound. Equality of these LP values cannot certify the desired equality of the two integer transversals.

## Near-extremizers that require edits in many directions

Take a true extremizer in $Q_n$ and choose two disjoint coordinate 3-cubes with disjoint triples of free directions. This is possible for $n\ge7$: choose six coordinates for the triples and separate the cubes by the seventh bit. In each 3-cube delete every old edge incident to any of its six middle-cycle vertices, then insert the six cycle edges. The inserted cycles are isolated, so the resulting graph is square-free and has at least $x_n-12n+12$ edges.

For *every* possible axis of a facet split, at least one of the cycles uses none of that axis and lies completely in a single facet. That facet cannot be contained in the positives of any fully frustrated signing. Further, relative to *every* reference fully frustrated signing on $Q_n$, each cycle includes an edge absent from the reference positives. The two triples are disjoint, so these additions cannot be confined to any one parallel class. Even this tiny additive deficit from an unknown true extremum suffices to violate exact structural membership in both classes of the [Hall results](hall-replacement.md).

More generally, $j$ such triples can be placed in mutually disjoint cubes whenever $3j+\lceil\log_2 j\rceil\le n$, by using the remaining bits as distinct labels. The analogous construction has at least $x_n-6jn+6j$ edges and requires additions in at least $j$ different directions relative to every odd-square reference graph.

## A positive-density distance obstruction

Define $K_n$ by retaining an edge exactly when its lower-weight endpoint has even Hamming weight. Each square has precisely two adjacent retained edges. Each axis is retained on half its edges for $n\ge2$, so $|K_n|=m_n/2$.

In every coordinate 3-face whose fixed outside bits have odd parity, the retained edges are precisely the negative middle hexagon described above. For $n\ge4$ there are $\binom n3 2^{n-4}$ such faces. At least one retained edge must be removed from each to achieve containment in the positives of *any* fully frustrated signing. Each cube edge is in $\binom{n-1}2$ coordinate 3-faces. Thus the number of checkerboard edges outside any such signing is at least
$$
\frac{\binom n3 2^{n-4}}{\binom{n-1}2}=\frac{n2^{n-4}}3=\frac{m_n}{24}.
$$

The conclusion persists if one can choose a splitting axis *and completely independent* fully frustrated reference signings in its two facets. Count just odd-parity 3-faces whose free coordinates avoid the split axis. The split bit remains a free choice in the fixed outside coordinates across the two facets together, guaranteeing the half count. There are $\binom{n-1}3 2^{n-4}$ such faces and every horizontal edge belongs to $\binom{n-2}2$ horizontal 3-faces. Hence the horizontal deletions still number at least $(n-1)2^{n-4}/3$, asymptotically $m_n/24$, for every axis and every pair of signings.

**Consequence for a proposed stability proof.** Along $n=4^t+1$, let $b(G)$ be the minimum number of horizontal edges of $G$ outside the chosen positive facet graphs, minimizing over the axis and all pairs of spectral maximizers. Deleting just those edges puts $G$ under the Hall gluing theorem, so
$$
 |E(G)|\le g(n)+b(G),\qquad g(n)/m_n\longrightarrow 1/2.
$$
It is impossible that *every* sequence with $x_n-|E(G)|=o(m_n)$ has $b(G)=o(m_n)$. If this held, applying it to actual extremizers would give $x_n/m_n\to1/2$ along this subsequence. Then $K_n$ would itself satisfy $x_n-|K_n|=o(m_n)$ there, yet its distance is at least $(1-1/n)m_n/24$. This contradiction makes no assumption about the true answer to Erdős 86.

It remains logically possible that **some** exact extremizer in each of these dimensions has $b(G)=o(m_n)$, or that a suitable condition restricted to density bounded above half by a fixed positive constant forces closeness. The first assertion would suffice for the original asymptotic conjecture. Indeed extremal edge densities are nonincreasing by averaging coordinate facets, and the checkerboard supplies the lower bound $1/2$. None of the examples above bounds $b(G)$ for the *best-chosen exact extremizer*.
