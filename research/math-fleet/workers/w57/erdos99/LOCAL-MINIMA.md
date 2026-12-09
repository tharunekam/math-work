# A finite obstruction to local deformation in Erdős 99

For every odd integer $K\ge201$ there is a finite unit-separated set $A_K$ with a connected, triangle-free unit-distance graph and exactly $K$ diameter pairs. All its points belong to the contact component. Its circumradius is strictly greater than half its diameter. Write $N=|A_K|$ and $D=\operatorname{diam}A_K$. Then
$$
 N=\frac{\pi}{2\sqrt3}D^2+O(D).
$$
Although an $N$-point competitor has diameter at most $D-1$, the packing $A_K$ is a local minimum. Any unit-separated competitor that moves each of its $K$ boundary labels by less than $\tfrac12\sin(\pi/K)$ still has diameter at least $D$, regardless of where the interior points move. A positive fraction of the points can be grouped into disjoint triples with two sides exactly 1 and the third as close to 1 as prescribed.

These are local minima of the diameter on the space of labeled unit-separated configurations. The underlying bound applies throughout the region where the designated $K$ points remain in convex position. The Erdős question concerns global minima.

## Construction

Take a regular $K$-gon of side 1, centered at the origin, with radius $R=1/(2\sin(\pi/K))$ and one vertex $z=(R,0)$. Its diameter is
$$
 D=2R\cos(\pi/(2K))=1/(2\sin(\pi/(2K))).
$$
Choose any $0<\eta\le K^{-2}$. Put $u=(1,0)$, $v=(c,s)$, where $c=1/2-\eta$ and $s=\sqrt{1-c^2}$. Set $q=(R-3)u$ and take the points of $q+\mathbb Zu+\mathbb Zv$ strictly inside the disk of radius $R-3$, together with $q$. Join $q$ to $z$ by including $q+u$ and $q+2u$.

For a nonzero lattice difference $iu+jv$, the squared length is $i^2+j^2+2cij$. Equality to 1 occurs only for $\pm u,\pm v$. If $ij>0$ the squared length exceeds 2. If $ij<0$ it strictly exceeds $i^2+j^2-|ij|=(|i|-|j|)^2+|ij|\ge1$. Hence the core contact graph is a subgraph of the square grid, with parity $i+j\bmod 2$. On the ring only consecutive vertices have distance 1. Between the radial chain and either part, the reverse triangle inequality gives all distances greater than 1 except for the prescribed joining edges. For equality across radial levels differing by 1, the points must be on the same outward ray, and the only retained core point on the bounding circle is $q$. Thus the complete contact graph has no triangle.

The core is connected. Among the four directions $\pm u,\pm v$, some direction makes an angle strictly smaller than $\pi/3$ with any given inward radius. The largest gap between consecutive directions is strictly less than $2\pi/3$. From any core point with norm at least 1, taking the corresponding unit step strictly reduces its squared norm. Iteration in a finite set reaches norm less than 1. Let $q_0=q-mu$, with $m$ the closest integer to $R-3$, so $\|q_0\|\le1/2$. If $\|p\|<1$, then $p-q_0=iu+jv$ has norm less than $3/2$. Consequently $|j|<3/(2s)<2$ and $|i|<3/2+c<2$. At most two grid steps connect $p$ to $q_0$, staying in the disk of radius 3. This also treats the initial step from $q$, which lands strictly inside its bounding circle.

For any non-ring point $p$, $\|p\|\le R-1$. Since $2R-D=(1-\cos t)/\sin(2t)<1$ for $t=\pi/(2K)$, no pair involving such a point is diametral. For the displayed inequality one may use $1-\cos t<\sin t<\sin(2t)$ when $0<t<\pi/4$. Thus the $K$ longest diagonals of the odd ring are exactly the diameter pairs. The ring has circumradius $R$, by averaging squared distances to a prospective center, and all other points are inside its circle.

## Density and a globally better competitor

A centered fundamental cell of the rhombic lattice has area $s$ and is contained in the closed unit disk about its center. Tiling gives bounds on the number $M$ of core sites, including $q$.
$$
 \frac{\pi(R-4)^2}{s}\le M\le\frac{\pi(R-2)^2}{s}.
$$
Indeed, almost every point of the open disk of radius $R-4$ belongs to a cell centered strictly inside radius $R-3$. The included cells are contained in the disk of radius $R-2$. With $N=M+K+2$, $K\le2\pi R$, $s=\sqrt3/2+O(K^{-2})$, and $D=2R+O(K^{-1})$, this gives the stated count.

In particular,
$$
 N\le\frac{2\pi}{\sqrt3}(R-2)^2+2\pi R+2
   <\frac{2\pi}{\sqrt3}(R-1)^2 .
$$
The difference in the second inequality is $(4\pi/\sqrt3-2\pi)R-6\pi/\sqrt3-2>0$ for $R\ge 30$, and $K\ge201$ ensures $R\ge K/(2\pi)>30$. Average the number of points of a translated unit triangular lattice in a disk of radius $R-1$ over translations in a fundamental cell. The mean is precisely $2\pi(R-1)^2/\sqrt3$, so some translate contains at least $N$ points. Any $N$ of them have minimum separation at least 1 and diameter at most $2R-2<D-1$. If necessary, rescale to minimum separation exactly 1. This is a finite comparison for every indicated $K$.

For every core site $p$ with $\|p\|<R-4$, the triangle $p,p+u,p+v$ has side lengths $1,1,\sqrt{1+2\eta}$. There are order $R^2$ such anchors by the cell bound. Each point occurs in at most three anchored triples. Greedily keeping a triple and removing all triples meeting it preserves at least one ninth of the candidates. As $\eta$ can be chosen arbitrarily small for each fixed $K$, no strictly positive numerical tolerance for the third side can supply exact equality from these packing properties.

## A quantitative neighborhood of local minimality

For any convex $K$-gon $P$ of diameter $d$,
$$
 \operatorname{per}P\le 2Kd\sin(\pi/(2K)).
$$
Here is a proof. The difference polygon $P-P$ is centrally symmetric, has at most $2K$ vertices and is contained in the disk of radius $d$. Its perimeter is $2\operatorname{per}P$ because the directed edge lists of $P$ and $-P$ merge in angular order, with parallel consecutive edges adding their lengths. Radially push each vertex of $P-P$ onto the circle of radius $d$. The resulting convex hull contains $P-P$, since the pushed vertices come in antipodal pairs and hence contain the origin in their convex hull. Perimeter is monotone for convex polygons, for example by the Cauchy projection formula. A cyclic $m$-gon on that circle has perimeter at most $2md\sin(\pi/m)$ by summing chord lengths and applying concavity of sine. Finally $m\sin(\pi/m)$ is increasing for $m\ge2$. This proves the inequality, including any coincident directions.

Let the regular ring vertices be $z_j$, with unit outward normals $n_j=z_j/R$. For every $i\ne j$,
$$
 n_j\cdot(z_j-z_i)\ge R(1-\cos(2\pi/K))=\sin(\pi/K).
$$
If each boundary label is moved by less than half this amount, every new $z_j'$ still uniquely maximizes its own linear functional $n_j\cdot x$ among the $K$ moved labels. All are vertices of their convex hull. In a unit-separated configuration the perimeter of this convex $K$-gon is at least $K$. The inequality just proved then gives diameter at least $1/(2\sin(\pi/(2K)))=D$. The same conclusion holds after any common rigid alignment of the labeled configurations.

The boundary also has an explicit first-order stress. For arbitrary velocities $w_j$, with indices read modulo $K$, set
$$
 E_t=\sum_j (z_j-z_{j+t})\cdot(w_j-w_{j+t}).
$$
Regrouping by $w_j$ gives $E_t=2(1-\cos(2\pi t/K))\sum_j z_j\cdot w_j$. For $h=(K-1)/2$, this says $E_h=D^2 E_1$. Every feasible velocity satisfies nonnegative first derivatives along the ring's unit edges, so the diametral squared-distance derivatives cannot all be negative. The convex-polygon proof also excludes improvements with vanishing first derivatives and arbitrary higher-order behavior within the stated neighborhood.

## Relation to previous work

The published FP19 reduction is equivalent to the full root. Its later experiments treat odd rings, including rings with an exactly triangular lattice core and one or two free rows. Their reports motivate retaining the ring while changing the contact geometry of the core. The construction here uses a connected triangle-free rhombic core and exhibits both a local exclusion radius and an explicit unit-sized global improvement. It does not establish FP19. [Reduction and experiments](https://github.com/factory-ahmet-demirbas/erdos99-reduction)
