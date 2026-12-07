# An explicit deficit below one four-point line per fourteen squared points

For every five-free set of $n\ge400$ real projective points,
$$
\left(7+\frac{3}{624403}\right)t_4\le\binom n2-3.
$$
In particular $t_4\le(1/14-1/21000000)n^2$. This quantifies the local obstruction in [MELCHIOR-GAP.md](MELCHIOR-GAP.md). It uses the same finite application of Green–Tao's [triangular-grid cubic lemma, §4](https://arxiv.org/pdf/1208.4714).

## The flat surface of regular chambers

In the dual arrangement let $D=t_2-t_4-3$. Write $B$ for the total boundary lengths of all irregular chambers **in edge occurrences**, so that $B\le43D+24t_3$ by the chamber count. The arrangement is essential as no five lines concur and $n\ge400$. Chambers are genuine projective polygons. For example, lifting signs to the sphere identifies each closed chamber with the spherical section of a pointed polyhedral cone, since the line normals span three dimensions.

Take a copy of each regular chamber, as one of the four right isosceles triangles formed by the two diagonals of a unit square. Its two quadruple vertices form the hypotenuse, of length one. Glue precisely the pairs of edges shared by regular triangles. At each original vertex separate the maximal consecutive runs of regular sectors when irregular sectors intervene. This constructs a compact polyhedral surface $U$, possibly disconnected, with boundary. Interior points of $U$ have Euclidean neighborhoods. In particular a complete vertex star consists of four right angles or eight angles of $\pi/4$. Boundary-sector angles are at most $2\pi$. Each boundary edge is incident with an irregular chamber of the original arrangement, so its total number $b$ is at most $B$. Its length is at most one. The boundary is a finite union of polygonal circles, with exactly $b$ vertices counted after the sector splitting. If there are no regular faces, the area estimates below are immediate. Otherwise each nonempty component has boundary: a component without boundary would be closed under every edge adjacency, and connectedness of the chamber graph would make all chambers regular. In that case $D=t_3=0$ gives $F=4t_4+4$ from Euler's identity, while counting the unique double corner of every regular chamber gives $F=4t_2=4t_4+12$.

## An inradius of at most thirty

Suppose an interior point $p$ of $U$ has intrinsic distance exceeding 30 from the boundary of its component. The tangent Euclidean disk of radius 30 maps locally isometrically into the component by the exponential map. Each straight initial direction continues to that distance because it encounters neither a boundary nor an interior cone singularity. The local isometry assertion follows in Euclidean charts by continuation of straight rays, or from the flat Jacobi equation. Injectivity of this exponential map is unnecessary. Align the model triangle containing its origin with the triangle containing $p$; if necessary perturb $p$ inside the latter, since the distance inequality is strict. The pulled-back marked chamber edges are those of the model square tiling with both diagonals. This follows by repeatedly matching a triangle along its shared edge; the endpoint types determine the leg or hypotenuse and hence the neighboring marked triangle.

Place the model base triangle in $[0,1]^2$ with a corner at $(0,0)$. All vertical and horizontal lines required by the two grids are $x=i$ with $-2\le i\le2$ and $y=j$ with $-12\le j\le-1$. Add diagonal directions $x+y=s$ and $y-x=t$ for every integer $-14\le s,t\le1$. These include every fourth direction at each prescribed grid intersection. Any intersection of listed different directions lies in $[-16,16]^2$: intersecting two diagonals gives $x=(s-t)/2$, $y=(s+t)/2$, possibly a square center. In particular their local germs are distinct even for an intersection of just two diagonals at a square center. For same-direction classes one may take the transversals $x=0$ or $y=0$, with all required transversal intersections in the same box. All straight segments used to connect or distinguish these incidents fit in the box by convexity. A surrounding layer of vertex stars fits in $[-17,17]^2$, which is entirely inside the radius-30 disk centered at any point of $[0,1]^2$.

Every model straight chain in this last box uses at most 68 consecutive edges: axis lines have unit spacing and on diagonals each edge changes the $x$ coordinate by $1/2$. Since $(n-1)/3\ge133$, a chain cannot complete a circuit of any arrangement line. The cyclic orders in a full star map opposite germs to opposite germs of a straight arrangement line. The transversal and pairwise-intersection checks in [MELCHIOR-GAP.md](MELCHIOR-GAP.md) therefore apply without any identifications. The two triangular grids force two coincident irreducible cubics containing four collinear dual points. This contradiction bounds the inradius of $U$ by 30.

## Area and the coefficient

Every interior point $p$ admits a shortest intrinsic path from the compact boundary. Other than its boundary source such a path is interior, since any later boundary encounter would be closer to $p$. It is a straight geodesic in the interior. At a point inside a boundary edge it starts perpendicular to that edge, by shortest-distance variation on a Euclidean half-disk. Points reached in this way from an edge of length $l$ are contained in the inward normal-ray image for distances at most 30 and area at most $30l$. At a boundary vertex the straight path starts in its sector of angle at most $2\pi$. The ray image up to length 30 has area at most $900\pi$. These bounds follow by the ordinary Euclidean area elements $ds\,dt$ and $r\,dr\,d\theta$ in the flat charts. Stop each ray on first meeting the boundary. Any overlap can only decrease the area of its image. Edge endpoints and sector rays along the boundary have zero area.

Consequently
$$
 \frac{F_{\rm reg}}4=\operatorname{area}(U)
 \le 30b+900\pi b\le(30+900\pi)B.
$$
Each irregular chamber has at least three sides, so $F_{\rm irr}\le B/3$. With $\pi<4$ this yields
$$
 F\le\bigl(4(30+900\pi)+1/3\bigr)B
 \le 624403 (D+3t_3),
$$
using $B\le43D+24t_3$ and $14521\cdot43=624403$. Finally $F\ge3t_4$ and $\binom n2=7t_4+3+D+3t_3$ give the stated inequality. Indeed $1/14-1/(14+6/624403)=6/(196\cdot624403+84)>1/21000000$.

## A smaller obstruction

The same proof gives, for every $n\ge400$,
$$
 \left(7+\frac{3}{79921}\right)t_4\le\binom n2-3,
 \qquad t_4\le\left(\frac1{14}-\frac1{2620000}\right)n^2 .
$$

In Green–Tao Lemma 4.4 take $m=5$, vertical indices $-2\le i\le2$, horizontal indices $-5\le j\le-1$, and diagonal indices $1\le k\le5$. The hypotheses $2\le i_+\le m-2$ and $2-m\le i_-\le-1$ hold for $i_+=2$, $i_-=-2$. Each cubic contains fifteen distinct dual points. Three linear components cover at most twelve. A line plus an irreducible conic would require one point of the line component in each of the following five disjoint collinear triples:
$$
 (i) =(-2,-1,0,1,2),\qquad
 (-j)=(1,3,5,2,4),\qquad
 (k)=(3,4,5,1,2).
$$
Indeed $i+j+k=0$ in each position, and all indices within each family are distinct. The two sign choices on the vertical indexing give geometrically irreducible cubics sharing all five vertical and five horizontal dual points. These ten common points force equality by Bézout. The four distinct lines at $(0,-3)$ again contradict irreducibility of the common cubic.

To verify the radius, shift the vertical coordinate to $y'=y+3$. The five vertical and horizontal lines now have coordinate levels in $[-2,2]$. At every prescribed grid intersection the other diagonal has shifted intercept in $[-4,4]$. Include both directions $x+y'=s$ and $y'-x=t$ for all integer $s,t$ in that interval. Every nonparallel pair meets in $[-6,6]^2$, by the same coordinate formulas as before. The same-direction transversal witnesses use $x=0$ or $y'=0$ and are in this box as well. A full layer of stars fits in $[-7,7]^2$. This lies strictly inside the radius-12 disk about any point of the model base triangle in $[0,1]^2$, since $8\sqrt2<12$. Even the longest model diagonal inside $[-7,7]^2$ has at most 28 consecutive half-step edges, less than the at least 133 vertices on each arrangement line when $n\ge400$. Thus the same incidence and nonwrapping proof gives inradius at most 12.

Using $\pi<22/7$ in the area estimate yields
$$
 F\le 43\left(4(12+144\pi)+1/3\right)(D+3t_3)
 \le 79921(D+3t_3).
$$
Therefore $\binom n2\ge(7+3/79921)t_4+3$. The coefficient saving is at least $6/(196\cdot79921+84)=6/15664600>1/2620000$.
