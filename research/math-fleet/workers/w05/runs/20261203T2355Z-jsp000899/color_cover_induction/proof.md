# Color covers, spanning trees and the two largest distances

Suppose a counterexample of minimum cardinality to the unrestricted real-plane distinct-distance statement exists. Write its point set as $S$, its size as $n$ and its number of positive distances as $s$. Then $n=2s+2$. Otherwise taking any $2s+2$ of its points gives a smaller counterexample. The [16- and 17-point result](../ten_core_audit/sixteen_seventeen.md) and the preceding known small cases give $n\ge18$. Every proper subset $T$ consequently uses at least $\lfloor |T|/2\rfloor$ distances.

## A spanning tree with prescribed multiplicities

Color every edge of the complete graph on $S$ by its length. For a nonempty set $J$ of $q$ colors write $G_J$ for the union of their edges. Its minimum vertex-cover number satisfies
\[
\tau(G_J)\ge 2q+1.
\]
Otherwise deleting a cover of at most $2q$ sites leaves at least $2(s-q)+2$ sites and at most $s-q$ distances, contrary to minimality. The cover must be nonempty since the colors occur.

The graphic rank of $G_J$ is at least its cover number. Indeed taking all but one vertex of each connected component always covers its edges. Contract an arbitrary prescribed edge $e$ in the graphic matroid of the complete graph. Every color union then has rank at least $2q$, since contraction of one element decreases rank by at most one. Take a family consisting of two copies of each color class with $e$ removed. For every subfamily using $q$ different colors the rank of its union in the contraction is at least $2q$, which bounds the subfamily's size. (The contracted edge would have rank zero even if left in its own class.) Rado's independent-transversal theorem gives $2s$ further edges independent in the contraction, exactly two per length. Together with $e$ they are a forest of size $2s+1=n-1$, hence a spanning tree. In particular every edge can be prescribed, and its own length then occurs three times in the tree. [Rado, 1942](https://doi.org/10.1093/qmath/os-13.1.83)

## Geometric cuts

For a bipartition $A,B$ with all cross distances in a set of $q$ lengths, suppose $|A|,|B|\ge2$. Fix distinct $a,b\in A$. The number $|x-a|^2-|x-b|^2$ for $x\in B$ belongs to a set of at most $q(q-1)+1$ differences of squared lengths. Each difference fixes a line perpendicular to $b-a$ and at most two sites lie on a line. Thus each part has at most $2(q(q-1)+1)$ sites, by applying the same argument with the parts exchanged. In particular, when $n>4(q(q-1)+1)$, deleting any $q$ color classes leaves the graph connected or separates just one site from a connected remainder. Any other decomposition into components could be grouped into two parts of size at least two. For $q=2$, the threshold is twelve.

**Proposition.** In a minimum counterexample the graph obtained by deleting the two largest distance classes is connected.

Write $D$ for the diameter and $r$ for the next largest distance. By the cut bound, disconnection would require a site $x$ seeing only $r$ and $D$. Translate it to the origin. At least $k\ge s+1$ of the other $2s+1$ sites lie on the same circle of radius $R\in\{r,D\}$. Choose a largest shell and call its set of sites $A$.

The sites of $A$ lie in an open semicircle. Otherwise their convex hull contains the origin and at most three of them have the origin in their convex hull. For every $u\in A$, at least one of these three sites has nonpositive dot product with $u$, and its distance to $u$ is at least $\sqrt{2}R>R$. There is at most one permitted length bigger than $R$. Each of the three sites sees this length in at most two points of the radius-$R$ circle. Hence $k\le6$, a contradiction.

Order the angles on that semicircle as $a_0<\cdots<a_{k-1}$ with $a_{k-1}-a_0<\pi$. The $k-1$ positive differences from $a_0$ give distinct chord lengths. Thus $k=s+1$, and all positive angular differences in $A$ have just $k-1$ different values. Those already equal $a_i-a_0$ for $i=1,\ldots,k-1$. The $k-2$ positive differences $a_i-a_1$ for $i\ge2$ are strictly smaller than $a_{k-1}-a_0$, so must be, in order, $a_{i-1}-a_0$. It follows that after rotating the plane the angles are $0,\delta,\dots,s\delta$ with $0<s\delta<\pi$. The entire palette of $S$ consists of the strictly increasing values
\[
d_j=2R\sin(j\delta/2),\qquad j=1,\ldots,s.
\]

There remain exactly $s$ points outside $A\cup\{x\}$. Each lies on the other radius $R'\in\{r,D\}\setminus\{R\}$. Since it sees the $s+1$ members of $A$ using at most $s$ lengths, each is on a perpendicular bisector of a pair of $A$. These bisectors are lines through $x$ with directions $m\delta/2$ modulo $\pi$, $1\le m\le2s-1$. They are distinct since $s\delta<\pi$. The lines with even $m$ already contain both $x$ and one site of $A$. Each remaining line accommodates at most one further site by the same no-three-collinear condition. There are exactly $s$ odd $m$, so each is occupied. A point on the opposite ray to the midpoint of two adjacent sampled angles is at an obtuse angle at $x$ to either of those adjacent sites. Its distance to that neighboring site would exceed $\max(R,R')=D$ by the cosine rule. Thus the $s$ sites are precisely on the positive half-step rays $\delta/2,3\delta/2,\dots,(2s-1)\delta/2$.

Two consecutive such sites have distance $(R'/R)d_1$. If $R'<R$, that distance is smaller than $d_1$. If $R'>R$, then $R'/R=D/r=d_s/d_{s-1}$ since $r,D$ really are the two largest global lengths. Put $t=\delta/2$. Since $s\ge3$ and $0<st<\pi/2$,
\[
1<\frac{d_s}{d_{s-1}}=2\cos t-\frac{\sin((s-2)t)}{\sin((s-1)t)}<2\cos t=\frac{d_2}{d_1}.
\]
The new distance is strictly between $d_1$ and $d_2$. Both alternatives contradict the complete list of lengths. This proves the proposition.

Consequently the subgraph of the $s-2$ shorter lengths contains a spanning tree using each of those lengths at least twice. Indeed first choose two edges of each shorter length forming a forest by the same rank test, then extend inside this connected subgraph. This statement is weaker on multiplicities than the first spanning-tree result, but it avoids both largest colors. The proof of connectedness itself only needs $n=2s+2\ge14$, no three collinear, and at most $s$ distances, if the budget equals the actual number of distances.

## A test of sufficiency

These hereditary color constraints, together with the elementary bisector test and connectedness after removing the two largest colors, do not prohibit abstract eighteen-vertex colorings. The [earlier ternary-recursion obstruction](../theory/ternary-recursion-barrier.md) supplies this example; the [local triangle lift](../theory/ternary-local-triangle-barrier.md) gives additional arithmetic checks. On the cyclic group of order 18, use the unoriented chord-step labels $1,\dots,9$ and merge steps 1 and 2. The [finite check](cyclic_screen.cpp) verifies every one of the $2^{18}-2$ nonempty proper subsets and every possible pair of base vertices. Each proper subset meets its color lower bound and no base has three equidistant apices. Removing step labels 8 and 9 leaves the Hamiltonian step-one cycle present. The [output](cyclic_screen.txt) records, for every opposite-parity merge, the two merged labels, the total number of colors, maximum number of equidistant apices of a base, and number of violating proper subsets.

There is no injective real-plane realization with precisely these eight distances. If all sites were collinear, an end site alone would see seventeen distances. Otherwise translation of the cyclic indices preserves all distances, so its action on the sites extends uniquely to a Euclidean isometry. That isometry has order 18 and is a rotation, so the sites comprise its full orbit on one circle, a regular 18-gon with nine different chords. Thus even the first open cardinality illustrates the additional metric information needed to turn a color-cover argument into a global result.
