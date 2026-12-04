# A diameter leaf of a regular odd cycle

Let a finite planar point set have a diameter cycle consisting of the vertices of a regular $m=2h+1$-gon, $m\ge3$. If an extra site is joined by a diameter to one of these vertices, the whole set has at least $m-1$ distinct positive distances. More precisely, if its distance count is less than $m$, there is at most one such extra site, and its distances to the $m$-gon share exactly the diameter with the original chord palette.

Normalize the circumradius to one, write $\delta=2\pi/m$, and let $D=2\cos(\pi/(2m))$ be the common diameter. The $h$ polygon chord lengths are $a_j=2\sin(j\delta/2)$ for $1\le j\le h$. It suffices to consider a global palette with fewer than $m$ entries. An extra point $y$ other than the polygon center has a repeat among the lengths to the $m$ vertices, and hence lies on a reflection axis of the polygon. Its argument is consequently an integral multiple of $\delta/2$. The center is not diametral to a polygon vertex.

Any outside site attached to this odd diameter cycle has only one neighbor on the cycle. Indeed two edges to different cycle vertices would create an even cycle by one of the two paths between those vertices. The absence of even cycles in the planar diameter graph follows from the [crossing property](../diameter_ten_core/reduction.md). If the ray from the polygon center to $y$ pointed toward a polygon vertex, the greatest distance from $y$ to the polygon would be attained by the two vertices closest in angle to the opposite ray. That cannot be the unique diameter. Thus the ray of $y$ bisects two adjacent vertex directions and its opposite ray points exactly at its unique diametral neighbor. In particular all attached sites are on the circle of radius $r=D-1$, strictly less than one, on the angular grid halfway between the original vertices.

Consider the $h+1$ distances to the polygon from one such leaf. Their effective unit-circle chord angles, in increasing order, are
\[
 f_j=\arccos((1-r^2)/2+r\cos((j+1/2)\delta)),\quad 0\le j\le h.
\]
The final angle satisfies $f_h=h\delta$ since this chord is the diameter. The first satisfies $f_0<\delta$. To check this, rotate the two nearest polygon vertices to $e^{\pm i\delta/2}$. The leaf is the positive real number $r$ and its opposite polygon vertex is $-1$. On the circle of radius $D$ centered at $-1$ the three arguments relative to that center are $-\delta/4,0,\delta/4$. The chord from the leaf to either of the two vertices is strictly shorter than their chord $a_1$.

The [strict angular contraction](../diameter_degree/sharp.md) gives $0<f_{j+1}-f_j<\delta$. Starting at either end proves
\[
 j\delta<f_j<(j+1)\delta\qquad (0\le j<h).
\]
Therefore the old $h$ chords and the $h+1$ leaf-to-polygon distances meet exactly at $D$. Their union has $2h=m-1$ lengths.

If two leaves occur, their mutual distance is $r a_j$ for some $1\le j\le h$. It lies strictly between the cross distance of angle $f_{j-1}$ and the old chord $a_j$. The upper bound follows from $r<1$. For the lower bound put $b=\delta/4$, $v=j\delta$, $C=\cos b$. Then $r=2C-1$, and direct expansion gives
\[
 (r a_j)^2-(2\sin(f_{j-1}/2))^2
   =4C\big[r\sin b\sin v-(1-C)(1+r\cos v)\big].
\]
The right-hand side is positive precisely when $r\sin(v-b/2)>\sin(b/2)$. Here $0<b\le\pi/6$ and $4b\le v\le\pi-2b$, so $\sin(v-b/2)\ge\sin(3b/2)$. Since $r\sin(3b/2)/\sin(b/2)=(2\cos b-1)(1+2\cos b)=4\cos^2 b-1>1$, the claim follows. The new length raises the total to at least $m$.

Consequently a global $s$-distance counterexample cannot have a regular odd diameter cycle of order $m\ge s+2$ with any attachment, and at $m=s+1$ there can be at most one. This is an attachment restriction. The existence of a sufficiently long regular cycle remains unproved for a general counterexample.
