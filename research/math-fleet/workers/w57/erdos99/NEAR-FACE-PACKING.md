# Fourteen sites per disjoint almost-unit triangle

Let $A$ be a finite planar set with mutual distances at least one, diameter $D\ge160$, and $n=|A|\ge \pi D^2/(2\sqrt3)$. There is a pairwise vertex-disjoint family of more than $n/14$ triples with all three distances in $[1,1+8/D]$. In particular this applies to every global minimum-diameter configuration of $n\ge23801$ sites with minimum distance one. Both the population inequality and the implication from cardinality to diameter come from the triangular-lattice estimates used in the earlier $n/19$ theorem.

Take $r=1/\sqrt3$, $\delta=8/D$, and let $e$ count unordered pairs at distance at most $1+\delta$. The disk-overlap argument proves
$$
 (3n-e)\Delta(\delta)D^2\le n(2D+2r),\qquad
 \Delta(\delta)=\int_1^{1+\delta}\sqrt{4/3-s^2}\,ds.
$$
For $0\le\delta\le1/20$ the integrand is at least $53/100$ on the first half of the interval and $12/25$ on the second. These endpoint checks follow by squaring, with $s\le41/40$ and $s\le21/20$ respectively. Thus $\Delta(\delta)\ge101\delta/200$. If $e\le5n/2$, the left side of the budget is at least $(101/50)nD$, whereas $2D+2r<(101/50)D$ for $D\ge160$. Hence $e>5n/2$.

Draw this short-edge graph in the plane. Its maximum degree is six. Discard the unbounded face, or any one fixed face. Euler's inequality gives at least $e+1-n$ remaining faces. The boundary of each remaining face contains a cycle, so has at least three distinct edges. The sum of the numbers of distinct boundary edges is at most $2e$, since each edge borders at most two faces. If $f_3$ counts remaining faces with exactly three boundary edges, then $4(e+1-n)\le 2e+f_3$. Each of those $f_3$ faces has an actual three-cycle as its boundary edge set. This proof tolerates bridges, isolated vertices, and multiple graph components.

Fix the three vertices $S$ of one of these indexed triangles. Each vertex has two neighbors inside $S$, so at most twelve edges leave $S$. Every indexed triangle meeting $S$ in one or two vertices uses exactly two of those outgoing edges. An outgoing edge supports at most two indexed faces. Thus at most twelve indexed triangles meet $S$ in one or two vertices. At most two further indexed triangles have exactly the vertex set $S$, by applying the same incidence bound to one fixed side. A greedy choice of disjoint triangles therefore produces a family of size $t$ with $14t\ge f_3$. In particular
$$
 14t+4n\ge 2e+4>5n+4.
$$
The plus four comes from retaining Euler's constant. No step requires distinct vertex triples for distinct faces.

For any sequence with $D\to\infty$, apply the same face bound with $e=e_\delta$ and $0<\delta\le1/20$. At fixed $C>2\sqrt3$ with $\delta=C/D$, the inequality $D\Delta(\delta)\to C/\sqrt3$ gives
$$
 \liminf t/n\;\ge\;(1-2\sqrt3/C)/7.
$$
If $\delta\to0$ and $D\delta\to\infty$, the lower limiting fraction is at least $1/7$. Families and tolerances may vary with $D$. Existence of an exactly equilateral unit triangle in every sufficiently large optimizer remains open.
