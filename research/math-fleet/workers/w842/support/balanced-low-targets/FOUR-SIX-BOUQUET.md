# Four more offsets below triangular numbers

Write $T(k)=k(k-1)/2$. For every integer $k\ge0$ and $\delta\in\{9,10,11,12\}$ with $m=T(k)-\delta\ge3$, and every integer $c>m$, there is an edge coloring of the countably infinite complete graph using exactly $c$ colors in which no infinite induced clique uses exactly $m$ colors.

We use the four- and six-point XOR palettes from the [W842 four/six construction](https://github.com/tharunekam/math-work/blob/d07739e1d9834108600adc95cfec7a800e766dc6/research/math-fleet/workers/w842/four-six/FourSixGraph.lean). Their losses are three and eight. The earlier construction gives disjoint blocks private palettes and joins them by rainbow edges. Here the four-point supports overlap at vertices prescribed by a graph. Long cycles sharing a hub supply the additional total loss needed near triangular numbers while keeping the loss on any $k+1$ vertices small. See the [previous triangular-offset results](https://github.com/tharunekam/math-work/blob/9774c87a05b1dda36b491f89a84f861afc1aa2d3/research/math-fleet/workers/w842/paired/affine-grid/direction-cycle/uniform-corrections.md) for the neighboring offsets and their attributions.

For $k<74$ the target lies between 3 and 2,750 whenever it is in the theorem's range. The [verified consecutive range](https://github.com/tharunekam/math-work/blob/6018b299b2a5430d30125c41720b7768ea749d44/research/math-fleet/workers/w842/support/balanced-low-targets/BANDS.md) applies. For $k\ge74$ the [ratio-25 theorem](https://github.com/tharunekam/math-work/blob/9774c87a05b1dda36b491f89a84f861afc1aa2d3/research/math-fleet/workers/w842/paired/large-target-sieve/affine-strip/TWENTY-FIVE.md) handles $c\le25m$. Assume henceforth $k\ge74$ and $c>25m$.

## The finite palettes

For a graph $G$, replace each edge $uv$ by a four-point support containing $u,v$ and two private vertices. In the complete graph on these four vertices, label them $0,1,2,3$ and color each edge $ij$ by the bitwise exclusive-or $i\mathbin{\mathrm{xor}}j$. The full support uses three colors, while every proper subset is rainbow. Each support has its own palette. We use simple graphs, so distinct supports intersect in at most one vertex.

We may also add $b$ vertex-disjoint six-point supports, disjoint from the four-point ones. Use the XOR coloring of $0,\ldots,5$ with a private palette in each. The full support loses eight colors relative to the rainbow palette. A proper subset loses either zero or three, and loss three requires at least four selected vertices. In every positive-loss subset, at least one of
$$
\{0,1,2,3\},\quad \{0,1,4,5\},\quad \{2,3,4,5\}
$$
is present. Indeed, equal XORs on two distinct edges require a disjoint pair of edges whose four endpoints have XOR zero. These are precisely the three such quadruples. A four-point subset containing one uses three colors. Every five-point subset and the entire six-point set use all seven colors, as can also be checked on the 64 masks. See the original [cube spectrum](https://github.com/tharunekam/math-work/blob/d07739e1d9834108600adc95cfec7a800e766dc6/research/math-fleet/workers/w842/blocks/CubeBlocks.lean).

Give every other finite edge a distinct fresh color. The internal palette on $j$ selected vertices is then $T(j)-3p-8t$ for some $p,t\ge0$. Here $t$ counts complete six-point supports, and $p$ counts complete four-point supports and the six-point supports of loss three. In particular loss 13 is impossible. If $3p+8t=13$ then $t\le1$ and neither $13$ nor $5$ is divisible by three.

## Choosing supports for an arbitrary total

Set $h=13-\delta$, so $1\le h\le4$ and $x=m-h=T(k)-13$. Let $n$ be least with $T(n)\ge c-h$ and put $d=T(n)+h-c$. Then $0\le d\le n-2$ and $n\ge4k$. For the latter, $25(T(k)-12)-4-T(4k-1)=(9k^2-13k-610)/2>0$ at every $k\ge74$.

A nonnegative deficit $D$ has a representation $D=3a+8b$ exactly when $8b\le D$ for the unique $b\in\{0,1,2\}$ congruent to $2D$ modulo three. Indeed any larger admissible $b$ differs from this one by a nonnegative multiple of three. The excluded deficits are
$$
1,\ 2,\ 4,\ 5,\ 7,\ 10,\ 13.
$$

If $d=3a+8b$ is representable, use $N=n$ anchors. Take $G$ to be a star with $a$ edges and one hub, permitting $a=0$. All supports together use $1+3a+6b=1+d-2b\le n$ vertices. Add padding anchors up to $N$. The full finite palette is $T(N)-d=c-h$.

For an excluded $d$, take $N=n+1$ and $D=n+d$. This is representable since $n\ge4k$. Choose the canonical $a,b$ above and put $w=\max(1,d-2b)\le13$. Partition $a$ into $w$ lengths differing by at most one. Make $G$ a union of $w$ simple cycles of those lengths sharing one hub, otherwise vertex-disjoint. Each length is at least
$$
\ell=\left\lfloor\frac{4k-16}{39}\right\rfloor\ge3
$$
because $a=(n+d-8b)/3\ge (4k-16)/3$. The graph has $a$ edges and $1+a-w$ vertices. After adjoining the two private vertices for each edge and the $b$ six-point supports, its vertex cost is
$$
1+3a-w+6b=1+n+d-2b-w\le N .
$$
Add padding up to $N$. The full finite palette is $T(n+1)-(n+d)=T(n)-d=c-h$.

## Bounding the loss on small selections

For a selection of $j$ anchors let $H$ contain precisely the graph edges whose four-point supports are completely selected, with their endpoints. Those supports use $2|E(H)|+|V(H)|$ distinct vertices and lose $3|E(H)|$ colors. The excess of their loss over this vertex cost is $|E(H)|-|V(H)|$.

For the star this excess is at most zero. For the cycles it is at most the number of complete cycles in $H$. To see this, remove one edge from each complete cycle. The remaining graph is a forest since all the original cycles meet only at the common hub. A forest has at most as many edges as vertices, including the empty case.

Each complete cycle uses at least $3\ell-1$ vertices outside the hub in its selected four-point supports. These vertices are disjoint between cycles. Five cycles cannot be complete on a set of $k+1$ vertices because
$$
5(3\ell-1)>(60k-1020)/39>k+1\qquad(k\ge74).
$$
Thus at most four cycles contribute excess. A six-point support's loss exceeds its selected vertex count by at most two, and $b\le2$. In either construction, on $j=k+1$ vertices the total loss is at most $j+8$. The internal count is therefore at least $T(k+1)-(k+9)=T(k)-9>x$. This lower bound persists on larger sets by palette inclusion. On $k$ vertices, reaching $x$ would require loss 13. With at most $k-1$ vertices the count is at most $T(k-1)<x$.

## Extending to the infinite graph

If $h=1$, use one fresh background color on every edge incident to the infinite tail. Otherwise, assign three labels to the finite anchors. Give the vertices of $G$ label 0 and the two private vertices of each of its edges labels 1 and 2. In each six-point support, use the respective labels $(0,1,0,2,1,2)$. Every deficient four- or six-point selection contains all three labels. Map the labels onto $h-1$ fresh colors, use the image of each anchor's label on all its edges to the tail, and give the tail one more fresh color. If there are no finite supports, assign the labels surjectively to the available vertices. Otherwise the full finite graph already realizes all three labels. Any padding may use arbitrary labels in this case.

The full coloring has $c$ colors. An infinite subset contains infinitely many tail vertices. If its shift is $h$, the forbidden count would require exactly $x$ internal colors, excluded above. For $h>1$, if an attachment color is absent, every selected internal edge has a distinct color because no positive-loss block can occur. The shift on a nonempty anchor set then satisfies $2\le i<h$ and
$$
T(k-1)<m-i=T(k)-\delta-i<T(k).
$$
Hence its internal triangular palette cannot reach $m-i$. A subset wholly in the tail has only one color.

Run `python3 -I four-six-bouquet.py` from this directory to check all 80 local XOR masks, 96,285 vertex budgets and 44 explicitly painted full graphs with 572 sampled induced palettes. The argument above covers every order and every induced subset. [Integer and graph verifier](four-six-bouquet.py)
