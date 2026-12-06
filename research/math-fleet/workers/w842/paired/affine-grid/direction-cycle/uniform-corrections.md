# Six uniform families of forbidden palettes

Let $T(k)=k(k-1)/2$. For every integer $k\ge33$, every
$$
m\in\{T(k)-8,\ T(k)-7,\ T(k)-6,\ T(k)-5,\ T(k)-4,\ T(k)-3\},
$$
and every integer $c>m$, there is an exact $c$-edge-coloring of the countably infinite complete graph with no infinite induced complete subgraph using exactly $m$ colors. The proof constructs the coloring for each prescribed $c$. At $k=33$ the six values are 520 through 525.

Write $m=h+T(k)-\delta$ with $h\in\{1,2\}$ and $\delta\in\{5,7,9\}$. Use finitely many anchors and an infinite tail. When $h=1$, all anchor-to-tail and tail-tail edges share one fresh color. When $h=2$, the two kinds of edges have separate fresh colors. Every infinite set meeting the anchors thus has $h$ external colors. A set entirely in the tail has one.

## Corrections and cubic stars

For $\delta=5,7$, six anchors form three pairs with a zero and a one in each pair. The three within-pair edges share a color. For every two pairs, both edges joining different bits share a color specific to those pairs. All three edges joining zeros share one further color. For $\delta=7$, merge the three edges joining ones as well. For $\delta=5$, keep those three edges individually colored. All color names are disjoint except for these specified identifications.

For $\delta=9$, choose two parallel rows of three points in the affine plane over the field with three elements. Color each edge by its direction. Every line direction partitions the plane into three parallel lines, so four or more points always determine all four possible directions. Three collinear points determine one direction and a noncollinear triple determines three.

| Selected gadget anchors $j$ | Deficits for $\delta=5$ | Deficits for $\delta=7$ | Deficits for $\delta=9$ |
| --- | --- | --- | --- |
| 0, 1, 2 | 0 | 0 | 0 |
| 3 | 0, 2 | 0, 2 | 0, 2 |
| 4 | 0, 2 | 0, 2 | 2 |
| 5 | 2, 4 | 4 | 6 |
| 6 | 7 | 9 | 11 |

These values follow by inspecting the 64 subsets. In particular, every proper subset has even deficit, with $D\le j$ for the first two gadgets and $D\le j+1$ for the third. The full deficit is $\delta+2$.

The remaining color identifications come from a graph of centers having maximum degree three. Complete each center to degree three by adding distinct pendant edges. The edges incident to centers become anchors. At every center, make the triangle on its three edge-anchors monochrome in its own color. Two different centers share at most one anchor, so no anchor edge is assigned twice. All other anchor edges have private colors. A selection of $s$ anchors, including $j$ gadget vertices and $r$ complete stars, has internal palette $T(s)-2r-D$. Without a gadget take $j=D=0$.

For a nonempty set $U$ of $r$ complete centers spanning $e(U)$ edges in the center graph, its incident anchors number $3r-e(U)$. A path on $E>0$ centers uses $2E+1$ anchors, and every selection of $r>0$ of them requires at least $2r+1$ anchors. An empty path uses none.

A chain of $b$ vertex-disjoint simple cycles, connected by $b-1$ bridges, has $E+b-1$ center edges on $E$ centers. Place all centers on the cycles. Use different attachment vertices for the two bridges at an interior cycle, so that all center degrees stay at most three. This needs $E\ge3b$ and exactly $2E-b+1$ edge-anchors. For $r>0$ selected centers, if $q$ full cycles lie in their induced subgraph, then $e(U)\le r+q-1$. This follows from the component count. The bridges join different cycles and cannot belong to a cycle. Here $q$ is the dimension of the induced graph's binary cycle space. If $q=b$, all centers are selected and all the chain's edge-anchors are required.

For $b=9$, one can use the prism on two cycles of length eight, with corresponding vertices joined by spokes. It has 16 vertices, 24 edges and cycle-space dimension nine. Subdividing any rim edge preserves this dimension and permits any $E\ge16$. Every vertex belongs to a cycle, including the added subdivision vertices. The cycle space of any induced subgraph injects into that of the prism with subdivisions. Omitting a vertex omits a cycle through it, so dimension nine forces selection of every center. The bounds $e(U)\le r+q-1$ and $2E-b+1$ for the full anchor count remain valid. The prism itself and both rim cycles are reconstructed by the executable verifier.

## Choosing the exact total

For the prescribed $c$, let $n$ be the least order with $h+T(n)\ge c$, and let $d=h+T(n)-c$. Then $n\ge k$ and $0\le d\le n-2$. The first inequality follows from $T(k-1)<T(k)-\delta$. Leave any unused anchors isolated from the color identifications.

1. **Even $d$.** Use $n$ anchors and a path of $d/2$ stars. Its defect is $d$ and it uses at most $d+1\le n$ anchors.
2. **Odd $d<\delta$.** On $n$ anchors, use $d$ disjoint four-anchor sets. In each identify one pair of disjoint edges by color. This realizes total defect $d$ using $4d\le28\le n$ anchors. Every induced deficit is at most $d$.
3. **Odd $d>\delta$.** Use the six-anchor gadget and a path of $E=(d-\delta-2)/2$ stars. Their full deficit is $d$. An empty path needs only the six gadget anchors. Otherwise the construction uses $6+2E+1=d+5-\delta\le n$.
4. **$d=\delta$, odd $n$.** Here $n>k$ since $c>m$. Increase the order to $n+1$. Use $E=(n+\delta)/2$ centers and cycle rank $b=\delta$. For $b=5,7$ take a chain of cycles. Each cycle can have length at least three. For $\delta=7$ the smallest admissible odd $n$ is 35, and $\delta=5$ requires only $n\ge25$. For $b=9$ take the prism with subdivisions just described, since $E\ge16$. The center graph uses exactly $2E-\delta+1=n+1$ anchors and the deficit $2E=n+\delta$ gives the prescribed total.
5. **$d=\delta$, even $n$.** Use $n+1$ anchors comprising the six-anchor gadget and a chain of four cycles with $E=(n-2)/2$ centers. There are at least twelve centers. The chain uses $2E-3=n-5$ anchors, and its deficit together with the gadget is $n-2+\delta+2=n+\delta$.

## Why every construction avoids the target

At most $k-1$ anchors give internal palette at most $T(k-1)<T(k)-\delta$. In the small-deficit construction, at least $k$ anchors give strictly more than $T(k)-\delta$ because the entire deficit is smaller than $\delta$.

For every other construction exactly $k$ anchors cannot give deficit $\delta$. The star losses are even, a proper gadget subset has even loss, and the full gadget already loses more than $\delta$. We show next that any $s=k+1$ anchors have more than $T(k)-\delta$ internal colors. Monotonicity of the induced palette then proves the same for larger sets.

* **Paths.** If $r>0$, then $2r+1\le s-j$. For proper gadget subsets $D-j\le1$, while on all six $D-j=\delta-4$. Thus $2r+D\le k+\max(0,\delta-4)<k+\delta$. If $r=0$, $D\le11<k+\delta$. Since $T(k+1)-T(k)=k$, the desired strict bound follows.
* **Uncorrected cycle chain.** If $2r\ge k+\delta$, then $r>0$. To fit its incident edges into $k+1$ anchors we must have $e(U)\ge3r-(k+1)\ge r+\delta-1$. Therefore $q\ge\delta$. The center graph has cycle rank $\delta$, so every center and all $n+1$ edge-anchors must be present. This contradicts $k+1<n+1$.
* **Corrected four-cycle chain.** If $2r+D\ge k+\delta$, then $r>0$. The available $k+1-j$ edge-anchors force $e(U)\ge r+\delta+j-D-1$, hence $q\ge\delta+j-D$. For a proper subset of either paired gadget this is at least $\delta>4$. For a proper subset of the direction gadget it is at least $9-1=8>4$. For the full gadget it is four. In that case all four cycles, all centers, all their edge-anchors and all six gadget anchors are required, totaling $n+1>k+1$.

## Executable construction and provenance

The accompanying JavaScript module exports the arithmetic selection and a finite coloring, including all nontrivial color classes and the tail convention. Its regression driver verifies the literal gadget table, constructs the actual star incidence lists, checks that no anchor pair occurs in two color classes, and evaluates the full palette and the critical induced-set bounds. The quantified conclusion follows from the proof above. The finite test samples are recorded separately from that conclusion.

The construction builds on the cubic-star and cycle-chain method for the neighboring triangular-minus-one family. The six-anchor corrections and the two repaired orders supply the three additional internal offsets here. The older finite witnesses documented on this branch credit @ordinarybob's homogeneous-coloring work. Research provenance and native Lean checking remain distinct from the mathematical proof.
