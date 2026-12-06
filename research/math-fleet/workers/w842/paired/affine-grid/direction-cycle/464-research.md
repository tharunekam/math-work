# Colorings avoiding 464 from a cubic graph

For every integer $c>464$, there is a coloring of the edges of the countably infinite complete graph using exactly $c$ colors in which no infinite complete subgraph has exactly 464 colors. The construction below and a finite JavaScript certificate establish the research result. Its native Lean formalization remains open.

## Anchors and colors

Use disjoint copies of the Harries cubic graph. Each **graph edge** supplies one anchor. For each selected graph vertex, give the three edges between its three incident anchors a single fresh color. Begin with separate fresh colors on all anchor pairs. Two distinct cubic stars share at most one anchor, so their monochrome triangles use disjoint anchor pairs. A triangle reduces the number of induced colors by two exactly when its three anchors are selected. Any subset of the available stars may be made monochrome.

Add four separate anchors as a correction. Either retain all six of their original colors or give all six anchor pairs one fresh color. Finally, use one fresh color on every anchor-to-tail edge and another on every edge of an infinite tail. An infinite subset meeting at least one anchor and exactly $s$ anchors in total sees

$$
2+T(s)-2E-D,\qquad T(s)=s(s-1)/2.
$$

Here $E$ counts the fully selected monochrome stars. If the correction is switched off, $D=0$. If it is switched on and the subset meets $j$ of its four anchors, then $D=0$ for $j\le2$, $D=2$ for $j=3$, and $D=5$ for $j=4$. A subset wholly in the tail sees just one color.

## A small-subgraph bound

The Harries graph is the 70-vertex, 105-edge, bipartite cubic graph with girth ten specified by the following LCF chord differences, repeated five times.

```text
-35, -27, 27, -23, 15, -15, -9, -35, 23, -27, 27, 9, 15, -15
```

The verifier reconstructs its Hamiltonian cycle and chords, then checks simplicity, all degrees, bipartiteness and girth. The graph and its LCF presentation are established constructions. [Harries graph, MathWorld](https://mathworld.wolfram.com/HarriesGraph.html). [Pisanski et al., *The 10-cages and derived configurations*](https://doi.org/10.1016/S0012-365X(03)00110-9).

**Any set of at most 17 vertices in a disjoint union of the hosts spans at most its size plus one edges.** Suppose $v\le17$ selected vertices spanned at least $v+2$ edges. Retain exactly $v+2\le19$ edges. The binary cycle space has dimension at least three by the formula $e-v+$ number of components. Choose a three-dimensional subspace. Each edge occurs in zero or four of its seven nonzero words, by linearity of the coordinate functional. Their total weight is therefore at most 76. Each nonzero word is an even subgraph and is a union of edge-disjoint simple cycles. Bipartiteness and girth ten make its weight even and at least ten. If at most three words had weight ten, the other four would each have weight at least twelve, giving total weight at least 78. At least four words therefore consist of single ten-cycles. Four distinct nonzero vectors in a three-dimensional binary space contain three independent ones.

Two cycles in distinct copies of the host already use 20 edges. Inside one host the verifier enumerates all 264 simple ten-cycles, fixing the smallest vertex and one orientation. It considers every pair whose union has at most 19 edges and checks every possible third cycle, dropping the single dependent possibility given by the symmetric difference of the first two. All 1,558,813 tested independent triples use more than 19 edges. This proves the bound.

## Why 464 cannot occur

For $r$ fully selected cubic stars, let $U$ be their graph vertices. The distinct graph edges incident to $U$ number $3r-e(U)$, where $e(U)$ counts the graph edges within $U$. All these incident edges must appear as selected anchors. If more stars are full, one may choose any $r$ of them.

* For $s\le30$, the palette is at most $2+T(30)=437$.
* For $s=31$, attaining 464 would require $2E+D=3$. The possible correction values $0,2,5$ rule this out.
* For $s=32$, at most 16 stars can be full. Otherwise 17 stars would require at least $51-18=33$ anchor edges. With three correction anchors present there are only 29 cubic anchors, precluding 16 full stars because they require at least $48-17=31$. With all four correction anchors present there are only 28 cubic anchors, precluding 15 full stars because they require at least $45-16=29$. Consequently the palette on 32 anchors is at least 466 when $D=0$ or $2$, and at least 465 when $D=5$.
* Every larger subset contains 32 anchors. Palette containment gives the same lower bound.

## Realizing every edge-color total

For each $t=0,\ldots,70$, the verifier preserves an explicit set of $t$ cubic vertices and counts the distinct incident edges directly. It grows a set by maximizing the number of already chosen neighbors, starting from every cyclic vertex order in both orientations. Let $D(a)$ be the maximum number of available stars found from these sets on at most $a$ non-correction anchors, using disjoint copies. The program reconstructs each maximizing union. It also checks that each selected star has three edges and that all its anchor pairs are disjoint from the other stars' pairs.

With $n$ total anchors, four are reserved for the optional correction. The attained full color totals are

$$
2+T(n)-2e-\delta,\qquad 0\le e\le D(n-4),\quad \delta\in\{0,5\}.
$$

On $72\le n\le143$ the finite computation gives $2D(n-4)\ge n+4$. Every larger $n$ is a sum of integers between 72 and 143. The capacities for the parts are simultaneously available on disjoint cubic components. Even after reserving the four correction anchors, there are at least as many remaining anchors as the sum of the individual parts minus four apiece. Adding the bounds gives $2D(n-4)\ge n+4$ for every $n\ge72$.

For a prescribed $c>2482$, put $k=c-2$ and take the least $n$ with $T(n)\ge k+5$. Then $n\ge72$ because $2482=2+T(71)-5$. Choose $\delta=0$ or $5$ according to the parity of $T(n)-k$. The difference $T(n)-k-\delta$ is nonnegative and even. Minimality yields $T(n-1)<k+5$, hence $T(n)-k\le n+3$. Half the difference is an available number of retained stars. This realizes $c$.

Of the prescribed totals from 465 through 2,482, explicit anchor constructions leave 38 for the homogeneous finite search. The largest is 1,829. The verifier deterministically recovers 37 two-class colorings and a singleton-marker coloring at $c=1484$. The literal palette check inspects 120,446 finite edges and 16,433 induced prefix palettes. Class symmetry covers every finite anchor subset. The small homogeneous templates credit @ordinarybob; their publicly documented computation already covers all pairs through $c=512$.

## Reproduction

Run `node verify464.mjs` in this directory. The standalone driver reconstructs the graph and star capacities, enumerates the short cycles, regenerates every required finite witness and passes each one through the literal color checker. The accompanying JSON records all 38 rows, the 71 star requirements and both SHA-256 digests. The ordered witness digest is `8cce9bf76b2b58d1fca0521afce5df7c1f2d26b102a6b3d8db19055d8225a18b`.
