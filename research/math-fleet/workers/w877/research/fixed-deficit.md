# Vertices outside a pentagon packing with fixed independence deficit

Let a finite triangle-free graph with no four-cycle contain $b\ge1$ pairwise anticomplete, vertex-disjoint pentagons. Let $a$ be its independence number, $D=a-2b$, and $N$ the number of vertices outside the $5b$ packed vertices. For each fixed integer $D\ge2$, the greatest possible $N$ has order $b^{1/3}$ as $b$ tends to infinity. Both bounds hold if the packing is required to be maximum. The lower bound holds for connected graphs and every sufficiently large prescribed $b$. For $D=0$ the exact maximum is zero, and for $D=1$ it is two.

In a graph with no four-cycle that may contain triangles, the same upper bounds for $D\ge2$ hold for the set $X$ of outside vertices that see at most one vertex of each packed pentagon. At most $5b$ outside vertices are excluded from $X$. In the triangle-free case every outside vertex is in $X$. Two neighbors on one pentagon would share either a triangle with the outside vertex or a four-cycle through that vertex. Write $N=|X|$ below.

## Upper bound

For $D>0$, the packed-position load estimate bounds $d_z=|N_G(z)\cap X|$ at every packed vertex $z$ by

$$L=4\max\{D,(20b)^{1/3}D^{2/3}\}.$$

The proof independently samples neighbors of a vertex and extends the sample by independent pairs on surviving pentagons. [Packed-position load estimate](near-saturated-packing.md)

It suffices to forbid triples of outside vertices adjacent to three **consecutive** positions on one pentagon, one vertex per position. A set hitting at most two positions leaves an independent pair. If it hits exactly three positions, the two remaining vertices fail to be an independent pair precisely when they are adjacent, in which case the three hit positions are consecutive. Any set hitting four or five positions hits three consecutive ones. Thus an independent subset of $X$ avoiding the forbidden triples extends by two vertices per cycle and has size at most $D$.

Let $T$ count distinct forbidden triples. On one pentagon, the product of the loads at three consecutive positions bounds the number of triples they witness. By arithmetic–geometric mean the product is at most one third of the sum of the three cubed loads. Each position occurs in three consecutive triples. Hence $T\le\sum_z d_z^3$. Each ordered pair of distinct members of $X$ has at most one common packed neighbor, giving

$$\sum_z d_z(d_z-1)\le N(N-1).$$

Loads equal to one contribute at most $5b$ to the sum of cubes; for $d_z\ge2$ one has $d_z^3\le2L d_z(d_z-1)$. Consequently $T\le5b+2LN^2$.

For $N>0$, take a vertex sample with retention probability $p=\min\{1/(4\sqrt N),\sqrt{N/(4T)}\}$, omitting the second term when $T=0$. The graph on $X$ has at most $N^{3/2}$ edges by the two-edge-path count. Removing a vertex from each surviving edge or forbidden triple gives an independent set of expected size at least $pN-p^2N^{3/2}-p^3T\ge pN/2$. This gives $N\le64D^2$ or $N^3\le16D^2T$. In the latter case $N^3\le80bD^2+32D^2LN^2$. At least one term on the right is at least $N^3/2$, proving

$$N\le\max\{64D^2,(160bD^2)^{1/3},64D^2L\}.$$

In particular $N=O_D(b^{1/3})$. This estimates the number of *outside* vertices after fixing the deficit, even when the term $5b$ dominates the graph order.

For $D=0$, any single outside vertex extends by an independent pair on each pentagon, so there are no outside vertices. For $D=1$, two nonadjacent vertices of $X$ together meet at most two positions on each pentagon, so they too could be extended by independent pairs. This would give surplus two. Thus $X$ is a clique, of size at most two in a triangle-free graph. To attain two, join one new vertex $x$ to one vertex of each of $b$ disjoint pentagons and attach a leaf to $x$. The new edges are bridges. A maximum independent set uses one of $x$ and the leaf together with two vertices on each pentagon. The disjoint union of $b$ pentagons attains the zero-deficit case.

## Matching connected examples for every fixed deficit at least two

Use the one-group construction with $t\ge3$ outside vertices, one center $v$ on a distinguished pentagon, and a pentagon for every triple of group members. It has $b_0=1+\binom{t}{3}$ as its maximum packing size, independence number $2b_0+2$, and a maximum independent set omitting $v$. Its outside set has $t$ vertices. [Construction and cycle classification](local-sharpness.md)

Given $b\ge2$, choose the largest $t$ with $1+\binom t3\le b$. Add $D-2$ leaves at $v$. A maximum independent set omitting $v$ includes every new leaf, so the independence number increases by exactly $D-2$. Add $b-b_0$ fresh disjoint pentagons, each joined by a single edge to one fixed member of the original outside group. Each joining edge is a bridge. Each new pentagon can supply an independent pair even when its attachment vertex must be avoided. The new independence number is $2b+D$, the marked pentagons remain pairwise anticomplete, and their number $b$ is maximum because every cycle is either old or one of the new pentagons. The graph is connected and has no triangle or four-cycle. There are exactly $t+D-2$ outside vertices, and $t=\Theta(b^{1/3})$ for fixed $D$ as $b\to\infty$.

This leaves open the growing-deficit range of the original Ramsey problem, including $D$ and $b$ both proportional to the independence number.
