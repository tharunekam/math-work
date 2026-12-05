# A 21-color witness for two disjoint Fano planes

This construction satisfies every hypothesis of the registered step
`Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1`. It proves the coloring conclusion for one instance. The step quantifies over arbitrary support families and remains open.

Identify the 21 points with $\mathbb Z/3\times\mathbb Z/7$, using $7i+x$ for the representatives $0\le i<3$ and $0\le x<7$. For each $i=0,1$ take the seven triples $T_{i,t}=\{(i,t),(i,t+1),(i,t+3)\}$. Include every pair of distinct points that lies in no triple. Call the resulting family $L$. The differences between distinct elements of $\{0,1,3\}$ are exactly the six nonzero residues modulo seven. Thus every point pair belongs to exactly one support. In particular, distinct supports meet in at most one point. There are 14 triples, $\binom{21}{2}-3\cdot14=168$ pairs, and 182 supports.

## Coloring

Use the same 21 ordered pairs as color labels. Assign the following colors, reducing the first coordinate modulo three and the second modulo seven.

| Support | Assigned color |
| --- | --- |
| Pair $\{(i,x),(j,y)\}$ with $i\ne j$ | $(i+j,x+y)$ |
| Fano triple $T_{i,t}$ with $i=0,1$ | $(2i,t)$ |
| Pair $\{(2,x),(2,y)\}$ | $(1,x+y)$ |

At a point $(i,x)$ the cross-pairs going to a fixed group $j$ have distinct second coordinates as $y$ varies. Different destination groups have different first coordinates. Every internal support has first coordinate $2i$, distinct from $i+j$ whenever $i\ne j$. In the first two groups all seven triples have distinct colors within their group. In the last group two internal pairs sharing $x$ have different sums unless their other endpoints coincide. Thus every two distinct intersecting supports have distinct colors.

## Verification against the registered hypotheses

* The value $n=21$ satisfies $13\le n$, excludes the exceptional $n=13$ clause, and gives $2|b|<n$ for every support $b$. All supports have size two or three.
* Take $S=L$ for the critical-subfamily hypothesis. Each Fano point has 14 incident pairs and three incident triples. Each point of the third group has 20 incident pairs. A pair between the two Fano groups meets 32 other supports, a pair between a Fano group and the third group meets 35, and an internal third-group pair meets 38. A triple meets six other triples and 42 cross-pairs. Hence every support meets at least 21 others and $|S|=182\ge22$.
* For any support $b$, choose a third-group point $z\notin b$. All $20-|b|$ pairs from $z$ to other points outside $b$ occur in $L$. They belong to the required filtered family outside $b$. Each meets all the others at $z$. Since $20-|b|\ge17>|b|$, this gives both outside-family bounds, including the required witness $a$ after its deletion.
* The heavy support count satisfies $2\le14\le21$. A third-group vertex has pair degree 20. An internal pair in that group has combined endpoint incidence $20+20=40\ge n+2$, with zero heavy incidence at either endpoint.
* The excluded numerical criterion requires $2\cdot14+2K\le21-3+1=19$ at each triple for some $K\ge1$. Its left side is at least 30.

No heavy support meets an internal pair of the third group. Every color on an injectively precolored heavy family is available at every such internal pair, whose supports form a complete graph on seven points. Consequently the pair-count, two-heavy-transversal, and reserved-matching criteria alone do not give this coloring.
