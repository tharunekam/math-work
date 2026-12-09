# A diameter barrier with quadratically many movable sites

There are arbitrarily large, triangle-free, unit-separated planar configurations with exactly $n$ sites for which all the following hold. Write $D$ for the diameter and $\kappa=\pi/(2\sqrt3)$.

- The number of sites with no unit neighbor is $n-O(D)=\kappa D^2-O(D)$. They can all move independently in open disks.
- Every continuous path of unit-separated configurations of the same cardinality that reaches a diameter below $D$ must first increase the diameter by a positive, explicit amount.
- Even if every free site is replaced, reaching a smaller diameter also requires replacing more than half the sites of the original boundary polygon.
- At the same cardinality there exists a configuration of diameter at most $D-c$, for every fixed $0<c<2-\sqrt3$ and all sufficiently large members of the family.

Thus the number of free sites, even at its full quadratic scale, does not imply a nonincreasing path to a better same-cardinality packing. Global optimality of a putative Erdős 99 counterexample would have to enter any argument excluding this mechanism.

## When an exact-cardinality exchange does work

Write a finite configuration of at least two sites as fixed sites $S$ and mobile sites $p_1,\ldots,p_f$. Suppose each $p_i$ belongs to an open set $U_i$, and that every independent choice of one point from each $U_i$, together with $S$, gives distinct sites with separation at least one and diameter at most $D>1$. For each $i$, suppose $U_i$ contains $b_i\ge1$ sites with separation at least one and internal diameter strictly below $D$. Let $\tau$ be the minimum vertex-cover size of the diameter graph on $S$. A vertex cover meets every pair at distance $D$.

If $\sum_i(b_i-1)\ge\tau$, there exists an admissible configuration of the original cardinality and strictly smaller diameter. Indeed, a distance from an interior point of a pocket to a fixed point or to a different pocket must lie strictly between one and $D$. At either equality a small displacement within the open pocket would violate the assumed bounds. Remove the fixed sites in a minimum cover, and insert all $b_i$ points in each pocket. Every remaining pair has distance at least one and strictly below $D$. The resulting cardinality is at least the original one. Select the required number of points, and if their minimum separation exceeds one, rescale by its reciprocal. This proves the claim.

Consequently every global optimizer requires $\sum_i(b_i-1)<\tau$. There is an explicit geometric upper bound on $\tau$. Let $h$ count the endpoints of diameter pairs. They are all extreme points because a point strictly between two distinct points of the convex hull cannot maximize a positive distance from another site, by strict convexity of the Euclidean disk. The hull of those endpoints has perimeter at most $\pi D$ by the Cauchy width formula. If $h\ge3$, its $h$ sides all have length at least one, giving $h\le\pi D$. The same bound holds for $h=2$ and $D>1$.

Choose a diameter segment $ab$. Every diameter segment with endpoints disjoint from $\{a,b\}$ crosses $ab$. Otherwise the two segments would be opposite sides of the convex quadrilateral on their extreme endpoints. Its diagonals together have strictly greater total length than these two sides, by applying the triangle inequality at their intersection, contradicting the diameter bound. No third diameter endpoint lies on the line $ab$ because points interior to its segment cannot be extreme, while points on its two extensions would be farther than $D$ from $a$ or $b$. Removing $a,b$ therefore leaves a bipartite diameter graph, with the two open half-planes as its parts. The smaller part covers all remaining edges. Together with $a,b$ this gives

$$
 \tau\le 2+\left\lfloor\frac{h-2}{2}\right\rfloor
      =1+\left\lfloor\frac h2\right\rfloor
      \le1+\left\lfloor\frac{\pi D}{2}\right\rfloor .
$$

In particular any disk of radius greater than $1/2$ contains a unit pair and can contribute $b_i=2$. A global optimizer therefore has at most $\lfloor\pi D/2\rfloor$ such disks in any independently moving family. Applied to the contact-minimal family with $f>19D+1$, more than $(19-\pi/2)D+1$ disks in any such choice have radius at most $1/2$. Positive radii alone give no lower bound on the summed excess capacities. The following family also shows that the cover bound has the correct leading constant among separated configurations.

## A regular odd boundary

For an odd integer $m\ge5$, take the vertices of a regular $m$-gon of side one. Its circumradius and diameter are

$$
R_m=\frac1{2\sin(\pi/m)},\qquad
D_m=2R_m\cos\frac{\pi}{2m}
   =\frac1{2\sin(\pi/(2m))}.
$$

Reinhardt's perimeter inequality says that a convex polygon with $j\ge3$ vertices and diameter $d$ has perimeter at most $a_j d$, where $a_j=2j\sin(\pi/(2j))$. The regular polygon attains equality for odd $j$. One proof takes the difference body of the polygon. Its perimeter is twice the original perimeter by the Cauchy width formula. Its edges have directions among those of the polygon and its negative, so it has at most $2j$ vertices, all in the disk of radius $d$. Radially extend its vertices to the circle. Their convex hull contains the original difference body since its vertices occur in antipodal pairs. Perimeter is monotone under convex inclusion. Jensen's inequality for the sines of the half angular gaps bounds the new perimeter by $4jd\sin(\pi/(2j))$. The quantity $a_j$ strictly increases with $j$ because $\sin x/x$ strictly decreases on $0<x<\pi/2$. [Reinhardt's inequality and the odd case, equation (2)](https://link.springer.com/content/pdf/10.1007/s00454-006-1238-y.pdf)

Consider any continuous path of configurations with all interpoint distances at least one, tracking the $m$ original boundary sites. While those sites remain in strictly convex position in the original cyclic order, their convex hull has perimeter at least $m$, so the entire configuration has diameter at least $m/a_m=D_m$. A path ending below $D_m$ therefore has a first exit from this open set of shell configurations. At the exit the sites are still distinct. They form a weakly convex polygon in the limiting cyclic order, and the limit perimeter is the sum of $m$ side lengths, each at least one. Some site has ceased to be extreme. The convex hull now has at most $m-1$ extreme vertices, so the diameter at that time is at least

$$
D_m^{\rm exit}=\frac{m}{2(m-1)\sin(\pi/(2(m-1)))}>D_m .
$$

For a collinear limit, the perimeter is twice the segment length and the same conclusion holds since $2<a_{m-1}$. In particular the connected-path obstruction applies even to motions of all sites acting together, and the positive barrier $D_m^{\rm exit}-D_m$ is asymptotic to $\pi/(12m^2)$. Paths of unlabeled separated sets have the same obstruction because the labels lift continuously: locally the disjoint balls of radius less than one half around the current sites uniquely match nearby sites.

The graph of diameter pairs on the shell joins indices differing by $(m-1)/2$ modulo $m$. This displacement generates the cyclic group since it is coprime to $m$, and the graph is a single odd cycle. Its largest independent set has $(m-1)/2$ vertices. Hence a configuration of diameter below $D_m$ can retain at most that many original shell locations, regardless of what happens elsewhere. This last assertion concerns arbitrary replacements and requires no continuity hypothesis.

## Filling the interior at the leading optimal density

Set $s=1+m^{-2}$. In the concentric disk of radius $R_m-s$, choose a translate of a triangular lattice of spacing $s$ with at least

$$
f=\left\lfloor\frac{2\pi(R_m-s)^2}{\sqrt3\,s^2}\right\rfloor
$$

sites, and retain exactly $f$. Such a translate exists by averaging its point count over a fundamental cell. Take $m$ large enough that $R_m>s$. Distinct interior sites are at least $s>1$ apart. Their distances to shell sites are at least $s$ and at most $2R_m-s<D_m$ for large $m$, since $2R_m-D_m=O(m^{-1})$. Every distance with an interior endpoint therefore lies strictly between one and the diameter. Finiteness gives a common positive radius for arbitrary independent motions of all interior sites while retaining these strict inequalities. The shell fixes both the diameter and an attained minimum distance one. The full unit-contact graph consists of a cycle and $f$ isolated vertices, so there is no unit triangle.

Because $R_m=D_m/2+O(D_m^{-1})$, $s=1+O(D_m^{-2})$, and $m=\pi D_m+O(D_m^{-1})$, the resulting exact cardinality satisfies

$$
n=m+f=\kappa D_m^2-
\left(\frac{2\pi}{\sqrt3}-\pi\right)D_m+O(1).
$$

To see a genuinely better packing exists at this same cardinality, take any $0<c<2-\sqrt3$. The mean unit triangular-lattice count in a disk of diameter $D_m-c$ equals $\kappa(D_m-c)^2>n$ for all sufficiently large $m$, by the preceding expansion. Some translate contains at least $n$ sites. Select $n$ and divide their coordinates by their attained minimum separation if it exceeds one. This preserves cardinality, gives minimum distance exactly one and diameter at most $D_m-c$. The path barrier and the necessary boundary replacements thus hold even when a fixed positive global improvement is available.

At $n=8$, Bezdek and Fodor's actual global optimizer is a regular unit heptagon with an additional site that can vary near the center. This finite case supplies a published instance of coexisting global optimality and independent motion. The large configurations above are only local minima and have a strictly better competitor. [Bezdek and Fodor, 1999](https://doi.org/10.1006/jcta.1998.2889) · [Statement of the heptagon characterization](https://ac.inf.elte.hu/Vol_025_2005/doi/025_25.pdf)
