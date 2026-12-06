# Area left available after deleting a diameter cover

Let $A$ be a finite planar configuration with attained minimum distance one, cardinality $n$, and least diameter $D$ among all such $n$-point configurations. Let $H\subseteq A$ meet every pair of sites at distance $D$. Take any set $K$ containing $A$ with every pair of its points at distance at most $D$. The convex hull of $A$ is one such choice. Define the region available after the deletion by
$$
 U_H=\operatorname{int}K\ \setminus\!
       \bigcup_{p\in A\setminus H} B(p,1),
$$
where $B(p,1)$ denotes the open disk. Then
$$
 \operatorname{area}(U_H)\ \le\ \frac{\sqrt3}{2}\bigl(|H|-1\bigr).
$$
The bound holds for each choice of the cover. A site at distance exactly one from a retained site is eligible.

## Finite exchange

Any finite one-separated set $X\subseteq U_H$ satisfies $|X|<|H|$. To see this, take $x\in\operatorname{int}K$ and $y\in K$. The inclusion $K\subseteq\overline B(y,D)$ gives $x\in B(y,D)$, since $D\ge1$ and interior is monotone. Distances between retained sites are also strictly less than $D$, since $H$ met every diameter pair. Distinct points of $(A\setminus H)\cup X$ are therefore at distances in $[1,D)$. The two sets are disjoint by their mutual separation. If $|X|\ge |H|$, select any $n$ points from this union. They have diameter strictly below $D$ by finiteness. Their minimum separation $s\ge1$ is attained because $n\ge2$. Scaling by $1/s$ gives an admissible configuration with a smaller diameter, contradicting optimality. The corresponding Lean theorems are W57.UnusedArea.finite_filling_lt_cover and W57.UnusedArea.convexHull_filling_lt_cover, using W57.PocketExchange.exists_exact_trial for this selection.

## Averaging over translations

Take the triangular lattice $\Lambda=\mathbb Z u+\mathbb Z v$ with $u=(1,0)$ and $v=(1/2,\sqrt3/2)$. Its distinct sites have distances at least one, since the squared length of a nonzero $i u+j v$ is the positive integer $i^2+ij+j^2$. Write $P=\{a u+b v:0\le a,b<1\}$. Its half-open translates by $\Lambda$ partition the plane, and its area is $\delta=\sqrt3/2$.

The set $U_H$ is bounded and Borel, being an open interior intersected with the complement of finitely many open disks. For each $t\in P$, count $N(t)=|(\Lambda+t)\cap U_H|$. Only finitely many $\lambda\in\Lambda$ can contribute for any $t\in P$, since $U_H-P$ is bounded and $\Lambda$ is a lattice. Each count is a finite sum of indicator functions and its points are one-separated. The finite exchange gives $N(t)\le |H|-1$ for every $t$. Tiling and translation invariance of area now give
$$
 \operatorname{area}(U_H)
 =\sum_{\lambda\in\Lambda}\int_{\lambda+P}\mathbf 1_{U_H}(z)\,dz
 =\int_P\sum_{\lambda\in\Lambda}\mathbf 1_{U_H}(t+\lambda)\,dt
 =\int_P N(t)\,dt
 \le \delta(|H|-1).
$$
The finite exchange and the integral calculation are formalized. The theorem `W57.UnusedMeasure.convexHull_area` specializes the fundamental-domain integral to a triangular lattice with cell area √3/2. The complete Lean 4.37.0-rc2 development replay reported zero errors and only `propext`, `Classical.choice`, and `Quot.sound`. The pinned Lean 4.33.1 check is queued. [Lean source](outer/W57UnusedMeasure.lean) · [Reproducible development receipt](receipts/development-20261206/full-area-receipt.json)

## Consequences for the original sites

Write $\tau$ for the minimum size of a diameter cover and take $K=\operatorname{conv}A$. The region $U=\operatorname{int}K\setminus\bigcup_{p\in A}B(p,1)$ satisfies
$$
 \operatorname{area}(U)\le \tfrac{\sqrt3}{2}(\tau-1).
$$
For $D>1$, the planar cover estimate $\tau\le1+\lfloor\pi D/2\rfloor$ gives $\operatorname{area}(U)\le\pi\sqrt3\,D/4$. In particular every open disk of radius $r$ contained in $U$ satisfies $r^2\le\sqrt3\,D/4$. The cover estimate is proved in [the diameter-cover and free-site analysis](W57FreeSiteObstruction.md).

The area estimate also bounds distances to the original sites near the hull boundary. Suppose $K$ contains an open disk of radius $\rho>0$. For any $x\in K$, write $d=\min_{p\in A}|x-p|$. If $d>1$, put $t=(d-1)/D$. Then $0<t<1$, as $d\le D$. The homothety about $x$ with ratio $t$ sends the open disk to an open disk of radius $t\rho$ inside $K$ by convexity. Each image point is at most $tD=d-1$ from $x$, hence at least one from every old site. The image disk belongs to $U$. For all $x\in K$ it follows that
$$
 \min_{p\in A}|x-p|
 \le 1+\frac D\rho
       \sqrt{\frac{\sqrt3}{2\pi}(\tau-1)}.
$$
