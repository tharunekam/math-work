# Unit attachments to a fixed triangle-free skeleton

Let $S$ be a connected planar straight-line unit-distance graph on $s\ge3$ one-separated sites, with no equilateral unit triangle. Include every unit edge of these sites. In a larger connected, one-separated, triangle-free unit graph $Q$, suppose all the original displacement vectors along edges of $S$ are preserved. Then $S$ undergoes a single translation, so identify it with its original drawing. Let $F$ be the other $f$ labeled vertices, $m$ the edge count of $S$, $k_0$ the boundary-walk length of its unbounded face, and $b$ the number of unit edges of $Q$ between $S$ and $F$.

## The finite bound

Suppose $2s\le m+d+2$, where $d$ is the number of diameter pairs of $S$. Then
$$
 3b \le 14d+15-k_0 \le 13d+15.
$$
The last inequality uses $d\le|\operatorname{ext} S|\le k_0$. The diameter-pair inequality is the pinned theorem Erdos99.diamPairs_card_le_hullVertices in Reduction.Core01. Each hull vertex belongs to the boundary walk of the unbounded face.

Distinct edges of the unit drawing can intersect only at a common vertex. A different site cannot lie strictly inside a unit edge. Every edge from $S$ to $F$ therefore leaves its old vertex through one corner of exactly one old face, and its other endpoint belongs to that face. Boundary lengths count edge occurrences, so a bridge is counted on both sides and a cut vertex may contribute multiple corners. All facial lengths are at least four: every bounded face contains a cycle and the graph is simple and triangle-free. This also holds for the unbounded face when there is a cycle, and for a tree $k_0=2s-2\ge4$.

A bounded face containing any point $q\in F$ has boundary-walk length $k\ge7$. For consecutive boundary vertices $u,v$, set $r=|u-q|$, $t=|v-q|$, both at least one. The smaller angle at $q$ subtended by the unit side $uv$ has cosine $(r^2+t^2-1)/(2rt)>1/2$. Indeed $(r-t)^2+rt\ge1$, and equality requires $r=t=1$, making $u,v,q$ a forbidden triangle. Each oriented boundary edge consequently changes the argument about $q$ by an amount of absolute value strictly below $\pi/3$. The boundary walk of a bounded face winds once around a point in that face. Opposite traversals of a bridge cancel. Thus $2\pi<k\pi/3$.

At each corner of a bounded face let $\theta$ be the angle inside the face and $j$ its new incident edges to $F$. These rays partition the corner into $j+1$ positive angles, each strictly greater than $\pi/3$. For two distinct unit neighbors at that vertex this follows from one-separation and the exclusion of a unit triangle. A degree-one turnaround has a single old ray counted twice around a full $2\pi$ sector; the same bound applies, including when $j=0$. The sum of corner angles around the bounded face of length $k$ is $(k-2)\pi$, and around the unbounded face it is $(k_0+2)\pi$. These identities follow by one full turn of the oriented face boundary. Equivalently, trace the boundary slightly inside its face, rounding each occurrence of a vertex and each bridge turnaround, and sum the signed turns $\pi-\theta$. This gives the same formulas when the original walk repeats vertices.

The number $b_H$ of new edges assigned to a bounded face is therefore zero when $k\le6$, and otherwise
$$
 b_H+ k<3(k-2),\qquad b_H\le 2k-7\le\tfrac73(k-4).
$$
The unbounded face contributes at most $2k_0+5$ by the same angle count. Euler's formula and double counting give
$$
 \sum_H(k_H-4)=4s-2m-8\le2d-4.
$$
Adding the bounded-face estimates and the unbounded-face estimate yields $3b\le 14d+15-k_0$.

## Independent unit pairs among previously mobile labels

Every component of the graph induced by $F$ needs at least one edge to $S$ because $Q$ is connected. Its spanning forest therefore contains at least $f-b$ edges. Each vertex has degree at most five, since the directions to distinct unit neighbors have pairwise smaller angles strictly greater than $\pi/3$. A forest of maximum degree five is edge colorable with five colors: root each tree and assign its child edges distinct colors other than the color of its parent edge. At least one color gives a matching on the mobile labels of size
$$
 |M|\ \ge\ \tfrac15(f-b)\ \ge\ \tfrac15\bigl(f-\tfrac{13}{3}d-5\bigr).
$$

For a triangle-free packing that globally minimizes diameter, first choose a contact-minimal representative. The pinned skeleton theorems supply connectivity, the row count $2s\le m+d+2$, and the same diameter $D$ for the skeleton and the entire configuration. The number of its extreme vertices is at most its hull perimeter, since consecutive extreme sites are at least one apart. Cauchy's perimeter formula bounds the perimeter by $\pi D$. Thus $d\le\pi D$. For any connected completion at this same cardinality and diameter preserving all old unit-edge vectors, the matching above lies entirely on labels originally isolated in the contact-minimal optimizer.

The existing FP19 reduction and the lattice comparison give $f>19D+1$ for every sufficiently large triangle-free counterexample cardinality. Consequently
$$
 |M|>\frac{19-13\pi/3}{5}D-\frac45>D
$$
for sufficiently large $D$, since $13\pi/3<14$. In particular, an upper bound of $D$ on such matchings for all connected completions would exclude these counterexamples. The angular and topological counts in this note are written mathematics. The application assumes existence of a connected triangle-free completion retaining the prescribed vectors.

## Why connectivity alone leaves this obstruction possible

A square with integer side $L$ and unit-spaced boundary sites has a single bounded face of length $4L$. Its interior can contain quadratically many additional sites. For example, begin with a spacing-two grid of sites at least two units from the boundary. The same number of labels can subsequently occupy a connected patch of interior unit-square-grid vertices touching the boundary, and the resulting graph is triangle-free. Only $O(L)$ labels in any one-separated placement can be directly linked to the boundary, while a connected grid patch has many mutually disjoint interior unit edges. This example tests the local attachment argument. Its square boundary does not meet the contact-minimal row count or establish global optimality.

## A bound on the original occupants of each bounded face

There is a separate obstruction that does not require a connected completion. Let $H$ be a bounded face of the original skeleton with boundary-walk length $k$, and let $f_H\ge1$ be the number of original mobile sites it contains. Then
$$
 f_H \le \frac{k^2}{2\pi\sqrt3}-\frac{k}{2}+1 .
$$

Put $r=\sqrt3/2$. For any mobile site $q$ in $H$ and any unit boundary edge $[u,v]$, every point $z=(1-t)u+tv$ of the edge satisfies
$$
 |q-z|^2=(1-t)|q-u|^2+t|q-v|^2-t(1-t)|u-v|^2\ge 1-t(1-t)\ge 3/4 .
$$
The open disk of radius $r$ around $q$ therefore misses the boundary walk and is contained in $H$ by connectedness. Its closed disk lies in the closure. If $J$ is the convex hull of the $f_H$ mobile sites, the Minkowski sum of $J$ and the closed radius-$r$ disk is contained in the convex hull of the boundary walk. The perimeter of that hull is at most $k$, the length of the closed walk. Cauchy's perimeter formula gives $P(J)+2\pi r\le k$, also when $J$ is a point or segment, using the width-integral convention for perimeter. The isoperimetric bound gives $\operatorname{area}(J)\le P(J)^2/(4\pi)$. Oler's inequality for the one-separated sites in $J$ now yields
$$
 f_H\le \frac{P(J)^2}{2\pi\sqrt3}+\frac{P(J)}2+1
 \le \frac{(k-\pi\sqrt3)^2}{2\pi\sqrt3}+\frac{k-\pi\sqrt3}{2}+1.
$$
Expansion gives the stated bound. [Folkman and Graham, Oler's packing inequality](https://doi.org/10.4153/CMB-1969-096-7)

For integers $7\le k\le34$ this implies $f_H\le3(k-4)$. Indeed $\frac{k^2}{2\pi\sqrt3}-\frac72 k+12$ is convex in $k$ and strictly negative at both 7 and 34, as follows already from $2\pi\sqrt3>10.85$. Thus the real upper bound on $f_H$ is less than $3(k-4)+1$. For $k\le6$ the unit-edge winding argument gives $f_H=0$.

Consequently, if all bounded face walks of a sufficiently large triangle-free contact-minimal optimizer have length at most 34, the number of mobile labels in all bounded faces is at most
$$
3\sum_{H\text{ bounded}} (k_H-4)
\le 3(2d-k_0) \le 3d \le 3\pi D.
$$
Its unbounded face must then contain more than $(19-3\pi)D+1$ mobile labels. Here the unbounded face includes indentations of the outer walk within $\operatorname{conv}(S)$. In particular, a counterexample whose unbounded face contains at most that many mobile labels must have a bounded face with at least 35 boundary-edge occurrences.

A second threshold trades a larger exceptional face for a smaller exterior population. On $7\le k\le66$, the same convexity calculation, using $2\pi\sqrt3>10.85$, gives $\frac{k^2}{2\pi\sqrt3}-\frac{13}{2}k+24<0$. Integrality therefore gives $f_H\le6(k-4)$. If every bounded face has length at most 66, the unbounded face contains more than $(19-6\pi)D+1$ original mobile sites. In particular, if every mobile site is enclosed in a bounded face, at least one face walk has 67 or more edge occurrences.
