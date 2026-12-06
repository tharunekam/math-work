# Six-anchor corrections for four exact-color targets

For every prescribed total $c>m$, the constructions here avoid $m$ on all infinite induced complete subgraphs for $m=522,523,524,525$. They give two excluded finite-anchor palette sizes, 521 and 523. A shared tail color and either one or two total background colors give the four displayed targets. These are mathematical research certificates with executable finite checks. Native Lean verification remains pending.

## The six anchors

Write the six vertices as three pairs, with one member marked zero and the other one. Give all three within-pair edges the same fresh color. Between two distinct pairs, give the two edges joining unequal marks one common color unique to those two pairs. All edges joining two zeros share one further color, and all edges joining two ones share another.

The full gadget has 15 edges and six colors, giving deficit nine. Its induced deficits on exactly $j$ vertices are as follows. The program constructs the coloring and inspects all 64 subsets.

| $j$ | Possible deficits |
| --- | --- |
| 0, 1, 2 | 0 |
| 3, 4 | 0, 2 |
| 5 | 4 |
| 6 | 9 |

Other anchors come from cubic stars. Graph edges of a simple cubic host are the anchors and every retained vertex's three incident edges form a monochrome triangle. All unrelated anchor pairs retain different fresh colors. Each fully selected star reduces the palette by two, and the six-anchor gadget can be switched off. The internal palette on $s$ selected anchors is $T(s)-2r-D$, where $T(s)=s(s-1)/2$, $r$ counts full retained stars and $D$ is one of the above losses or zero.

## Excluding 521 and 523

Take disjoint copies of the Tutte 12-cage, with 126 vertices and 189 edges. Its 18 LCF chord differences repeat seven times. The driver directly checks its simplicity, every degree, bipartiteness and girth twelve. [Tutte 12-cage and LCF, MathWorld](https://mathworld.wolfram.com/Tutte12-Cage.html).

A vertex set of size $u\le18$ spans at most $u+1$ edges. A contrary subgraph with precisely $u+2$ edges would support three independent binary cycles. The seven nonzero words of their span have total weight at least $7\cdot12=84$. Each edge occurs in at most four words, giving total weight at most $4(18+2)=80$. Likewise, nineteen vertices span at most 21 edges, since four independent cycles on 22 edges would have nonzero words of total weight at least $15\cdot12=180>8\cdot22$. These arguments apply to a disjoint union and to subsets with edges deleted.

For $s\le32$, the internal palette has at most 496 colors. At $s=33$, achieving either claimed gap would require a total deficit of five or seven. The proper gadget deficits are even and the full deficit is nine.

At $s=34$, $j$ selected gadget vertices leave at most $34-j$ graph-edge anchors. A set of $u$ full stars needs at least $3u-e(U)$ distinct incident edges, where $e(U)$ is the number of edges between their center vertices. Nineteen full stars thus require at least 36 graph-edge anchors. For at most 18 full stars the bound is at least $2u-1$. The resulting upper bounds on $r$ for $j=0,\dots,6$ are $17,17,16,16,15,15,14$. Taking the worst corresponding gadget loss yields lower bounds $527,527,529,527,529,527,524$. Every larger selection contains 34 anchors and has at least their palette.

## Exact totals and finite certificates

Let $h=1$ when the anchor-to-tail edges have the single tail color, and $h=2$ when they have a further shared color. On a nonempty anchor selection the external palette has $h$ colors in addition to its internal palette. The two gaps thus give the pairs $(m,h)=(522,1),(523,2),(524,1),(525,2)$.

The capacity construction from the 464 certificate enumerates actual star sets and their incident edges. On $n$ anchors reserve six for the optional correction and let $C(n-6)$ be the constructed number of available stars. For $116\le n\le231$ the check gives $2C(n-6)\ge n+8$. Decomposition into parts in this interval extends the lower bound to every $n\ge116$. For an arbitrary prescribed large total put $v=c-h$ and take the least $n$ with $T(n)\ge v+9$. Choosing $\delta=0$ or $9$ to match parity makes $T(n)-v-\delta$ nonnegative and even. Since $T(n-1)<v+9$, this quantity is at most $n+7$ and can be realized as twice a number of retained stars. This covers every $c>h+T(115)-9$.

| $m$ | Remaining totals | Two-class graphs | Singleton-marker graphs | Finite edges | Induced prefix palettes |
| --- | ---: | ---: | ---: | ---: | ---: |
| 522 | 168 | 168 | 0 | 606,793 | 192,897 |
| 523 | 168 | 168 | 0 | 547,182 | 164,794 |
| 524 | 167 | 166 | 1 | 678,564 | 199,358 |
| 525 | 167 | 167 | 0 | 549,675 | 176,936 |

The finite family credits @ordinarybob's small homogeneous coloring templates. For $m=524,c=3912$, the singleton certificate has class sizes $62,64,1$ and role code 2480. The driver regenerates every witness and reads every representative induced palette from literal edge assignments. The receipt includes the full numerical rows and their SHA-256 digests.

Run `node verify522.mjs` in this directory to reproduce the complete finite certificate.
