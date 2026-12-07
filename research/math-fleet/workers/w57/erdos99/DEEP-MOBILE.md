# Sites at distance greater than two from the original skeleton

Let $G$ be the drawing of a finite connected planar straight-line unit graph on $s\ge3$ one-separated sites. Suppose its unit graph is triangle-free. Write $m$ for the number of edges, $k_0$ for the length of its exterior face walk, and $k_H$ for the length of the walk around a bounded face $H$. Count each incidence of a bridge separately. Assume
$$
2s\le m+d+2,
$$
where $d$ counts diameter pairs among the skeleton sites. Place $f$ further sites so that the union is one-separated. Define
$$
b=\frac{4(3-\sqrt3/2)}\pi,\qquad c=21+2\sqrt3.
$$
At most $2bd+c$ of the additional sites lie within distance two of $G$. The additional sites may have unit contacts.

For a sufficiently large triangle-free contact-minimal diameter optimizer the pinned skeleton reduction supplies this edge bound, $d\le\pi D$ and $f>19D+1$, where $D$ is the optimizer diameter. In every one-separated placement of those same labels retaining the original skeleton up to translation, the number whose distance from the drawing is strictly greater than two exceeds
$$
 (4\sqrt3-5)D-(20+2\sqrt3).
$$
This applies to the original configuration. In a connected completion each such label needs at least three unit edges on any path to an old skeleton vertex. The identities of the distant labels may change with the placement.

## Parallel areas of finite graph faces

For a face $H$ define $U_H(t)$ as the area of its points at distance at most $t$ from $G$. Within a face the distance to the drawing equals distance to its boundary. For the outer face $H_0$, $U_{H_0}(t)$ is finite for finite $t$. At zero the right derivative is the length $k_H$ of the facial walk, also for the unbounded face with length $k_0$. Here is a direct polygonal justification. Away from the endpoints of an edge, the collar occupies a width-$t$ rectangle for each incident side belonging to the face. For all sufficiently small $t$, nonincident edges have disjoint collars. Near a common vertex the only overlap between different rectangles, or a sector omitted by the rectangles, lies in a disk of radius $C_Gt$. To bound $C_G$, take a maximum of the reciprocal of the sine of half each nonzero angle between incident edge rays, increasing the bound to at least one. Opposite rays give no exceptional overlap away from the vertex. The total discrepancy has area $O_G(t^2)$. Hence $U_H(t)=k_Ht+O_G(t^2)$. A slit contributes one rectangle on each side and length two per unit bridge.

For a bounded face $H$, $H^c$ is connected and contains the whole exterior of a large disk. To see connectivity, it is the union of $G$ with the closures of all other faces, each of which is connected and intersects the connected set $G$. Thus the complement has zero bounded components even if the face has a slit joining two polygonal cycles. For the unbounded face its complement $E$ is the union of $G$ and the closures of all bounded faces. It is a compact connected set. These two facts determine the quadratic terms in the parallel-area theorem.

Béla Sz.-Nagy's 1959 Satz 2 gives concavity of $U_H(t)+\pi t^2$ for $0\le t<\rho_H$ in the bounded-face case, where $\rho_H$ is the inradius. His Satz 1 applied to $E$ gives concavity of $U_{H_0}(t)-\pi t^2$ for all $t\ge0$. In his notation the closed complement has type $(0,1)$ in the first application and $E$ has type $(1,0)$ in the second. The statements apply even when the eroded open face disconnects. A modern form gives the inner level-length estimate directly in Theorem 3.6, equation (3.8), with the exposed slit length counted twice. [Sz.-Nagy, Sätze 1 and 2 and inequalities (14)–(15), pp. 42–46](https://acta.bibl.u-szeged.hu/13873/1/math_020_036-047.pdf) · [Briani, Buttazzo and Prinari, Corollary 3.4 and Theorems 3.5–3.6](https://doi.org/10.1007/s10957-021-01870-7)

Concavity and the derivative at zero imply
$$
 U_H(v)-U_H(l)\le k_H(v-l)-\pi(v^2-l^2)
 \quad (0\le l<v\le \rho_H).
$$
The endpoint $v=\rho_H$ follows by a limit. The level set at any positive distance has area zero, since it is contained in finitely many lines parallel to edges and circles about their endpoints. Above $\rho_H$ the inner collar has constant area. Hence the displayed upper bound also applies with $v=u>\rho_H$ provided $k_H\ge 2\pi u$, by integrating the nonnegative function $k_H-2\pi t$ up to $u$. If $\rho_H\le l$ the collar difference is zero. The corresponding exterior bound is
$$
 U_{H_0}(u)-U_{H_0}(l)\le k_0(u-l)+\pi(u^2-l^2).
$$
For a domain with genuinely disconnected complement, each bounded complementary component changes the quadratic coefficient in Satz 2. The connectivity of the original graph establishes the zero-hole coefficient for its bounded faces.

## Counting the near sites

For any extra site $q$ and old unit segment $[a,b]$, squared-distance interpolation gives
$$
 |q-((1-t)a+tb)|^2
 =(1-t)|q-a|^2+t|q-b|^2-t(1-t)\ge 3/4 .
$$
Thus every extra site is at least $\sqrt3/2$ from $G$. The open half-unit disks around sites within distance two of $G$ are pairwise disjoint. Each belongs to the same face as its center and has boundary distance strictly between
$$
 l=(\sqrt3-1)/2,\qquad u=5/2.
$$
Dividing the preceding area bounds by $\pi/4$ yields at most $bk_0+c$ near sites in the exterior. For any bounded face with $k_H\ge16>5\pi$ it yields at most $bk_H-c\le b(k_H-4)$, since $c>4b$.

Small faces obey the same bound. A bounded face containing an additional site contains its open disk of radius $\sqrt3/2$. The convex hull of its walk consequently has perimeter at least $\pi\sqrt3>5$ and at most its length, so faces of length four and five contain no such site. For $6\le k\le15$, Oler's inequality and the same disk-clearance argument give the bound $k^2/(2\pi\sqrt3)-k/2+1$ from the previous face note. This is at most $2(k-4)$, since the convex polynomial $k^2/(2\pi\sqrt3)-5k/2+9$ is negative at 6 and 15. Since $b>2$, the claimed small-face bound follows. [Folkman and Graham, Oler's packing inequality](https://doi.org/10.4153/CMB-1969-096-7)

Euler's formula gives
$$
 \sum_{H\ \mathrm{bounded}}(k_H-4)=4s-2m-4-k_0\le 2d-k_0 .
$$
Adding the bounded and exterior counts gives $2bd+c$. Substitution of the optimizer inequalities gives the claim.

## Simultaneous clearance from the convex hull boundary

Let $A$ be an original optimizer with this contact-minimal skeleton and $K=\operatorname{conv}(A)$ with nonempty interior. The same argument applies to any diameter-$D$ configuration retaining $S$ pointwise. Each of the $h$ distinct endpoints of the $d$ old diameter pairs is an extreme point of $K$. For the pinned contact-minimal skeleton $h\ge d$: apply the pinned diameter-pair bound to just the set of those endpoints. Its diameter pairs are exactly the old ones, and every such endpoint is extreme. In cyclic order the $h$ marked boundary points determine arcs of lengths $L_i\ge1$ with sum $P(K)\le\pi D$. For $h=2$ these are the two boundary arcs. In a degenerate hull the population bound of interest cannot hold at large $D$.

Suppose a mobile site $p$ is farther than two from $G$ but has distance $t\le1$ from $\partial K$. Choose a nearest boundary point $x$. If $t>0$, the closed disk $\overline B(p,t)$ is contained in $K$ and tangent at $x$ to any support line there, so $(p-x)\cdot(a-x)\ge0$ for every $a\in K$. For $t=0$ the inequality also holds. Each marked endpoint $a$ belongs to $G$, so
$$
 4<|p-a|^2\le t^2+|x-a|^2.
$$
Thus $x$ lies on an arc of length $L_i>2\sqrt3$, at boundary arclength greater than $\sqrt3$ from each end. After trimming $\sqrt3$ from each end, the remaining subarc has length $L_i-2\sqrt3$.

The open half-unit disk about $p$ lies in the radius-$3/2$ neighborhood of that subarc. The radius-$r$ neighborhood of a polygonal arc of length $L$ has area at most $2rL+\pi r^2$. Start with the disk at its first endpoint, then adjoin each segment's capsule; the disk at the starting point of that segment already belongs to the union. Dividing this bound by $\pi/4$, the number assigned to this gap is at most
$$
 \frac{12}{\pi}(L_i-2\sqrt3)+9
 \le\frac{12}{\pi}(L_i-1),
$$
since $9\pi<12(2\sqrt3-1)$. The smaller gaps contain no assigned points and have $L_i\ge1$. Therefore at most $\tfrac{12}{\pi}(P(K)-h)$ mobile sites are deep relative to $G$ but within one of the hull boundary. This argument allows any choice of nearest boundary point in case of ties.

Since $h\ge d$, $2b>12/\pi$ and $d\le\pi D$, the number of sites excluded by either of the two clearance conditions is at most
$$
 2bd+c+\frac{12}{\pi}(\pi D-d)\le 2b\pi D+c .
$$
Consequently more than $(4\sqrt3-5)D-(20+2\sqrt3)$ mobile labels satisfy **both** $\operatorname{dist}(p,G)>2$ and $\operatorname{dist}(p,\partial K)>1$. This estimate includes the unbounded face.

## Seven-site exchanges

For each site $p$ satisfying both clearances, put $M(p)=\#(A\cap B(p,2))$. All of these sites belong to the mobile labels. The center $p$ and the six vertices of a regular hexagon of circumradius one about $p$ form seven one-separated trials. They lie in the interior of $K$. After deleting the $M(p)$ mobile sites, every retained site is at least one from each trial. The distance to any retained site is strictly less than $D$ for each trial: its closed $D$-ball contains $K$, and a positive-radius neighborhood of the trial is inside $K$. Trial-trial distances satisfy the same strict bound. The same test applies to every site with $\operatorname{dist}(p,G)>2$ in a bounded face directly, because $B(p,2)$ then lies in that face and hence in $K$.

If $M(p)\le7$, this gives a diameter optimizer of the same cardinality containing a unit triangle. Retain a triangle in the seven trials and trim any surplus sites. Hence, if every optimizer at that cardinality is triangle-free, each of the stated linearly many centers has at least eight original mobile sites in $B(p,2)$.

There is also a strict-diameter test for an individual optimum. Take finitely many such centers at pairwise distances at least four, all with $M(p)\le7$. Their deleted disks are disjoint, and trials from different centers are at least two apart. Let $\tau$ be the size of a minimum vertex cover of the original diameter pairs. At a contact-minimal optimizer their endpoints belong to the old skeleton. Deleting the cover removes every retained diameter pair; trials create none. If $\sum_p(7-M(p))\ge\tau$, the result has at least the original number of sites, separation at least one, and diameter strictly below $D$. Trimming and normalizing by the minimum distance if necessary gives a contradiction. Consequently every such family in a contact-minimal optimizer satisfies $\sum_p(7-M(p))<\tau$.

Rotating each hexagon allows a more precise test. For $r\ge1$ define
$$
 w(r)=\begin{cases}
 1&1\le r\le\sqrt3,\\
 (6/\pi)\arccos(r/2)&\sqrt3<r<2,\\
 0&r\ge2.
 \end{cases}
$$
For a uniformly oriented hexagon, a fixed site $q\ne p$ with $r=|q-p|$ is blocked with this probability. A vertex at angle $\theta$ relative to $q-p$ is closer than one precisely when $\cos\theta>r/2$. The smallest absolute angle to a hexagon vertex lies in $[0,\pi/6]$, so the formula follows, including equality cases up to angles of probability zero. The expected number of deleted sites is $1+W_p$, where $W_p=\sum_{q\in A\setminus\{p\}}w(|q-p|)$. Some angle therefore deletes at most $1+\lfloor W_p\rfloor$ sites, including $p$.

If every optimizer of the same cardinality has no unit triangle, then $W_p\ge7$ for every one of the stated centers. For the unrestricted single-optimizer problem the corresponding necessary bound, for every family of these centers at pairwise distances at least four, is
$$
 \sum_p \max(0,6-\lfloor W_p\rfloor)<\tau .
$$
Choose an orientation for each beneficial center independently and repeat the exact-cardinality exchange. Actual configurations with many mobile sites crowded around these centers can satisfy both restrictions; the clearance count alone gives no lower bound on the surplus.
