# Approximate reflections force a circle when core reconstruction stops

Let $S$ be a set of $n$ planar sites with no three collinear and $d$ distinct positive distances. Let $B$ be an $m$-site subset, with $3\le m<n$, whose internal palette contains $e$ squared lengths. Write $F$ for the field generated over the rationals by that palette. Use a noncollinear triangle of $B$ as an affine coordinate basis, so that the sites of $B$ and the Euclidean Gram form of that basis have entries in $F$. Suppose no outside site has both affine coordinates in $F$. Put
\[
g=2(d-e)-m+4.
\]
If $m>12g$, there is a circle containing at least
\[
\left\lceil
 \frac{m-g-1}{m-1}
 \left\lceil\frac{n-m}{2}\right\rceil
\right\rceil
\]
sites of $B$, provided there are at least two distinct axes in the construction below. The latter holds whenever $n-m\ge3$.

## Euclidean argument

Every outside site $y$ sees at most two anchors at squared lengths in $F$, or else it is recovered by trilateration. Also, no one length can occur to three anchors, or $y$ is their circumcenter. Among the at least $m-2$ anchor hits using one of at most $d-e$ missing colors, at least $m-2-(d-e)$ colors must occur twice. The perpendicular bisectors of their repeated pairs are lines over $F$ through $y$. If two were nonparallel their intersection would recover $y$ over $F$. They therefore give one common axis. Reflection in it maps at least $2(m-2-(d-e))=m-g$ members of $B$ back into $B$. Under the hypotheses this is positive, and the construction itself implies $g\ge0$.

For a plane isometry $U$ let $\Delta(U)=m-|B\cap U(B)|$. This defect is unchanged by inversion and satisfies $\Delta(UV)\le\Delta(U)+\Delta(V)$, by the triangle inequality for symmetric difference of equal-sized sets. For any nonzero translation its directed edges $b\mapsto b+v$ with both endpoints in $B$ form a matching. Two consecutive edges would give three collinear sites, and a nonzero translation has no finite cycle. Hence a nonzero translation has defect at least $\lceil m/2\rceil$.

Each distinct axis from the outside sites has reflection defect at most $g$. Distinct parallel axes would produce a nonzero translation of defect at most $2g<m/2$ and are impossible. Take any two axes, intersecting at $O$. Their product is a nonidentity rotation $\rho$ about $O$ of defect at most $2g$. For another axis $L$, choose Euclidean complex coordinates in which $L$ is the real line. Write $\rho(z)=az+(1-a)O$, where $|a|=1$ and $a\ne1$. The square of $\rho$ followed in composition order by the reflection input $z\mapsto\overline z$ is
\[
(\rho\circ\mathrm{ref}_L)^2(z)=z+(1-a)(O-\overline O).
\]
Its defect is at most $6g<m/2$, so it is the identity translation. Thus $O\in L$. All axes concur at $O$.

Each axis contains at most two outside sites, hence the number $q$ of axes is at least $\lceil(n-m)/2\rceil$. The total number of pairs $(b,L)$ with $b\in B$ whose reflection through $L$ belongs to $B$ is at least $q(m-g)$. For any fixed $b\ne O$ its images under the $q$ distinct reflections are distinct points on its circle about $O$: an image different from $b$ determines the perpendicular bisector of the pair, and an image equal to $b$ determines the unique line $Ob$. Let $s$ be the largest positive-radius circle occupancy of $B$ about $O$. If $O\in B$, the success count is at most $q+(m-1)s$, giving the claim. If $O\notin B$ it is at most $ms$, yielding the stronger $s\ge q(m-g)/m$. This also implies the displayed bound since $g\ge0$.

## Odd half-sized cores

For a smallest distance counterexample, $n=2d+2$ and every proper core has $e\ge\lfloor m/2\rfloor$. Let $m=d+1$ be odd with $m\ge37$. If any outside site is in the field of the core, [one-site augmentation](global_bridge_recovery.md) recovers the entire configuration over that field. Otherwise the preceding argument applies with $g\le3$. Put $m=2k+1$. There are at least $k+1$ axes, not just the real lower bound $m/2$. The largest occupied circle thus has at least
\[
\left\lceil\frac{(k+1)(2k-3)}{2k}\right\rceil
=\left\lceil k-\tfrac12-\tfrac{3}{2k}\right\rceil=k
\]
core sites. This is a genuine circle containing at least $(m-1)/2$ sites of $B$ in any remaining degree-two case.

## A uniform bound for smaller fixed cores

Continue with a smallest counterexample. Start from any core of size $m\le d+1$ with $25m>24d+60$. Repeatedly adjoin outside sites whose affine coordinates already belong to its squared-palette field. The field is unchanged at each step since squared distances of new pairs are computed by the original Gram form. If this reaches $d+2$ sites, the entire configuration is recovered.

Otherwise it stops at a proper core of size $u$, with $m\le u\le d+1$. Its defect bound satisfies $g\le2d-2u+5$ by minimality and integrality. Consequently $u>12g$. There are $n-u\ge d+1$ outside sites and the circle argument applies. Its occupancy $s$ satisfies
\[
s\ \ge \left(1-\frac{g}{u-1}\right)\frac{d+1}{2}
  >\frac{5(d+1)}{12}.
\]
Here $u\ge3$ and $g<u/12$ suffice for the strict final inequality.

For completeness this can be combined with the [previous rich-circle theorem](../multiplicative_rank/rich_circle_inverse.md) to obtain an explicit constant. Use its notation $L(t)=2\lceil\exp(24^{12}(2t+1))\rceil+20$ and $K(H)=L(8H)(4H+1)(4H)$. The revealed circle gives $H=\lceil(d+1)/s\rceil\le3$. If $s<K(H)$ then $s<K(3)$. Otherwise, when the whole set has a point off both the circle and its center, the proved distance-surplus bound and $2d=n-2$ imply
\[
s\le 4H-1+L(16H)\,4H(4H+1)\le 11+156L(48).
\]
The remaining configuration of a single circle with possibly its center cannot be a counterexample at even cardinality. With no center a pin on that circle gives at least $\lceil(n-1)/2\rceil$ lengths. With the center, the $2d+1$ circle sites would have exactly $d$ chords, each appearing twice from each circle site. Hence every rotation giving any realized chord, in either direction, preserves the finite circle set. These rotations act transitively since they realize every difference of site arguments. The sites form one regular $(2d+1)$-gon. The circumradius is a chord only when the order is divisible by six, impossible here.

It follows that for
\[
n\ \ge\ 5\max\{K(3),\,11+156L(48)\}
\]
every such starting core determines the full squared-palette field and all the affine coordinates. Indeed a stalled reconstruction would have $n=2(d+1)<24s/5<5s$ and the stated upper bound on $s$. This gives a uniform implication from failed hereditary field reconstruction to an actual rich circle. It does not guarantee failure of reconstruction in an arbitrary counterexample; for instance all points of a rational configuration can already belong to a very small core field.
