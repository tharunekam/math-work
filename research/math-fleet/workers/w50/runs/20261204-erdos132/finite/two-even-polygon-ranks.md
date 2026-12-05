# Two rare distances among the three largest for two concentric regular polygons of even orders

Consider complete concentric regular polygons with outer radius $1$, inner radius $0<r<1$, and even orders $n,m\ge4$, respectively. There are $N=n+m$ sites. The polynomial and integer inequalities are supplied in EvenRingRanks.lean. The cyclic incidence counts and transfer to the canonical distance definitions still require a Lean proof.

Write $a=\pi/n$, $c=\cos a$, and $g=\gcd(n,m)$. Thus $c<1$ and $2c^2\ge1$. For cross-ring pairs, the angular differences form a translate of the cyclic grid of order $L=\operatorname{lcm}(m,n)$, with exactly $g$ pairs per angular difference. Let $\delta\in[0,\pi/L]$ be the distance from the antipodal direction to the closest point of this grid. The largest squared cross distance is $1+r^2+2r\cos\delta$. Its multiplicity is $g$, except at a midpoint of the grid, where it is $2g$. In the midpoint case the next cross distance has squared length $1+r^2+2r\cos(3\pi/L)$.

The diameter is $2$ and occurs $n/2$ times. The second largest distinct length is the maximum of the outer second chord $2c$, the inner diameter $2r$, and the maximum cross length. Their possible contributions are $n$, $m/2$, and either $g$ or $2g$. A triple tie is impossible. If $r=c$, the maximum cross squared length is at least $1+3c^2>4c^2$. A tie solely between the outer and inner lengths contributes at most $N$. A cross maximum of multiplicity $g$ also leaves each possible two-way tie at or below $N$.

If the second largest length occurs more than $N$ times, exactly two cases remain.

1. Suppose the outer second chord equals the cross maximum. The count $n+2g>N$ forces $g=m$, so $m$ divides $n$ and $L=n$. The cross maximum occurs at the grid midpoint and $1+r^2+2rc=4c^2$. The identity
   $$
   (r-(2c^2-1))(r+2c^2-1+2c)=2(1-c)(2c^3+4c^2-1)
   $$
   gives $r>2c^2-1$, while $(c-r)(3c+r)=1-c^2$ gives $r<c$. All remaining outer chords have length at most $2(2c^2-1)$. The next cross squared length is strictly less than $4r^2$, since their difference equals $4[(1-c^2)(2c^2-1)+2c^3(c-r)]$. The inner diameter $2r$ is therefore the third largest distinct length and occurs exactly $m/2$ times.

2. Suppose the inner diameter equals the cross maximum. The inequality $m/2+2g>N$, together with $g\mid m,n$, forces $m=n=g$. Thus $1+r^2+2rc=4r^2$, whence $(r-c)(3r+c)=1-c^2$ and $r>c$. The next inner chord has length $2rc<2c$. The difference between $4c^2$ and the next cross squared length equals
   $$
   4(r-c)[2rc(3r+c)-(r+c)]>0
   $$
   because $2rc>2c^2\ge1$. The outer second chord $2c$ is the third largest distinct length and occurs exactly $n$ times.

For equal radii every site lies on one circle, including cases with overlapping sites. At a fixed positive distance, a site has at most two neighbors on that circle. Every realized distance therefore occurs at most as many times as there are distinct sites.

The equal-order outer-cross branch includes the sharp second-distance construction of Katalin Vesztergombi in *On large distances in planar sets*, Discrete Mathematics 67 (1987), 191–198. The third-distance calculation above gives the additional rare class and its exact multiplicity. https://doi.org/10.1016/0012-365X(87)90027-6
