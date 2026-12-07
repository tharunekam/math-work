# Many disjoint almost-unit triangles in every minimum-diameter configuration

Let $A$ be an $n$-point one-separated planar set of diameter $D\ge160$ with $n\ge\pi D^2/(2\sqrt3)$. It contains strictly more than $n/19$ vertex-disjoint triples whose three pairwise distances all lie in $[1,1+8/D]$.

Every diameter minimizer of cardinality $n\ge2$ satisfies the stated population inequality. For each $R<D/2$, every translate of the unit triangular lattice has fewer than $n$ sites in a closed radius-$R$ disk. Otherwise $n$ such sites, rescaled by the reciprocal of their minimum separation if needed, would improve the minimum diameter. Averaging over a lattice fundamental cell gives $2\pi R^2/\sqrt3\le n-1$. Let $R\uparrow D/2$. For these minimizers $D\to\infty$ with $n$, since disjoint open radius-$1/2$ disks around their sites lie in a disk of radius $D+1/2$. The tolerance therefore vanishes with cardinality. All counts below concern finite sets, and $D\ge160$ and the stated population bound guarantee $n\ge3$.

## Disk intersections and the edge count

Take $r=1/\sqrt3$. Let $L(s)$ denote the overlap area of two disks of radius $r$ with center separation $s$. For $0\le s\le2r$,
$$
 L(s)=2r^2\arccos\frac{s}{2r}-\frac{s}{2}\sqrt{4r^2-s^2}
     =\int_s^{2r}\sqrt{4r^2-u^2}\,du .
$$
For the integral formula, take the common normal through the centers and reflect one of the two caps in the perpendicular bisector. The combined area integrates $4\sqrt{r^2-x^2}$ for $s/2\le x\le r$, then substitute $u=2x$. Each cap is also the circular sector with the triangle from the center removed, giving the displayed closed form. At $s=2r$ the lens has area zero; above $2r$ it stays zero. In particular
$$
 L(1)=\frac\pi9-\frac{\sqrt3}{6},\qquad
 \pi r^2-3L(1)=\frac{\sqrt3}{2}.
$$
[Weisstein, Circle-Circle Intersection, equations (16)–(17)](https://mathworld.wolfram.com/Circle-CircleIntersection.html)

Draw all segments between sites of distance strictly less than $2r$. This simple graph is planar. No third site lies in the relative interior of such a segment because its length is less than two. If segments cross properly, the four distinct endpoints form a convex quadrilateral with these segments as diagonals. Some corner has angle at least $90^\circ$. Both incident sides have length at least one, so the opposite diagonal has length at least $\sqrt2>2r$. This is impossible. The graph consequently has at most $3n$ edges, including degenerate collinear cases.

Write $E_\delta$ for the number of unordered edges of length at most $1+\delta$ and $\Delta(\delta)=L(1)-L(1+\delta)$, with $0\le\delta\le1/20$. Then $1+\delta<2r$. Bonferroni's inequality for the union of the radius-$r$ disks subtracts at most $L(1)$ for each of the $E_\delta$ edges and $L(1+\delta)$ for each other positive-area intersection. This follows pointwise by counting a location belonging to $j$ disks with weight $j-\binom{j}{2}\le\mathbf 1_{j>0}$, including $j=0$. The resulting bound is
$$
 \left|\bigcup_{a\in A}B(a,r)\right|
 \ge n\frac{\sqrt3}{2}+(3n-E_\delta)\Delta(\delta).
$$
The union has diameter at most $D+2r$, so the planar isodiametric inequality bounds its area by $\pi(D+2r)^2/4$. Subtract the bulk term and apply the population inequality. This gives
$$
 (3n-E_\delta)\Delta(\delta) D^2\le n(2D+2/\sqrt3).
 \tag{1}
$$
The chord integral gives
$$
 \Delta(\delta)\ge\delta\sqrt{4/3-(1+\delta)^2}
 \ge\tfrac{12}{25}\delta ,
$$
since $4/3-(21/20)^2>(12/25)^2$. Take $\delta=8/D$. If $E_\delta\le47n/19$, the left side of (1) is at least $(10/19)(96/25)nD$. But $2D+2/\sqrt3<(10/19)(96/25)D$ for $D\ge160$. Therefore $E_\delta>47n/19$.

## Disjoint triangles

The graph counting $E_\delta$ has maximum degree at most six. If there were seven neighbors of a site, two consecutive neighbor rays would have angular separation at most $2\pi/7$. The difference of radial lengths is at most $1/20$. Using a circular arc on the larger circle and a radial segment, their distance would be at most $(21/20)(2\pi/7)+1/20<1$, by $\pi<22/7$. Such neighbors violate separation.

Choose any inclusion-maximal collection of vertex-disjoint triangles, of size $t$. Removing its $3t$ vertices leaves a triangle-free planar graph, with at most $2(n-3t)$ edges. This deliberately weak bound holds even when the remaining graph has zero, one or two vertices, and separately on each component. Each chosen triangle accounts for at most $3\cdot6-3=15$ deleted edges, since its three internal edges are each counted twice in the degree sum. Consequently $E_\delta\le2(n-3t)+15t=2n+9t$. The strict edge bound gives $t>n/19$.

## The best triple at vanishing tolerance

For each admissible set let $a(A)$ denote the least, over its unordered triples, of their largest side length minus one. For any fixed $C>2\sqrt3$, set $\delta=C/D$. For all sufficiently large $D$ one has $\delta\le1/20$, and the chord bound gives
$$
 D\Delta(\delta)\ge C\sqrt{4/3-(1+C/D)^2}\longrightarrow C/\sqrt3>2.
$$
If $E_\delta\le2n$, (1) would imply $D\Delta(\delta)\le2+2/(\sqrt3 D)$. Thus $E_\delta>2n$ and the short-edge graph must contain a triangle. In particular, for every sequence of planar diameter optimizers of cardinalities tending to infinity,
$$
 \limsup D\,a(A)\le2\sqrt3 .
$$
This bound permits $a(A)>0$ at every cardinality. The positive result for the original problem would require $a(A)=0$ eventually for every optimizer.

Mingyu Jeong's December 2026 preprint on Erdős 103 studies the same diameter minimizers. Its Theorem 8 counts sites with six near neighbors using fixed radial tolerances $1/10$ and $1/7$. The calculation above uses a global count of disk intersections to obtain vertex-disjoint triangles at tolerance proportional to $1/D$. No historical priority is asserted. [Jeong, Theorem 8](https://hexagonmath.org/pdf/2612.00324v1#page=21)
