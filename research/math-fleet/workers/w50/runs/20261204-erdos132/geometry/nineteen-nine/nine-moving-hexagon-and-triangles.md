# Two moving nine-site seven-distance geometries

The equality words below use lexicographic pairs on indices 0 through 8. They occur in the exact classification at commit 3633cd73. The companion script checks every equality symbolically over the Eisenstein coordinates and records all choices of equilateral-triangle orientation.

## A regular hexagon and two radial points

For word `000000110203245022355302542064046661`, point 0 is the center of the six unit-circle points. Their unit-chord cycle is 1,2,3,5,6,4. Six distinct points on the circle with these unit steps form the regular hexagon. Normalize the coordinates to

\[
p_1=(1,0),\quad p_2=(1/2,\sqrt3/2),\quad p_3=(-1/2,\sqrt3/2),
\]
\[
p_5=(-1,0),\quad p_6=(-1/2,-\sqrt3/2),\quad p_4=(1/2,-\sqrt3/2).
\]

The equal spokes from point 7 to points 1 and 5 force its first coordinate to vanish. Write it as \(p_7=(0,t)\). The equal spokes from point 8 to points 1 and 2 put it on the line of angle \(\pi/6\). The equalities involving the other hexagon spokes select

\[
p_8=(\sqrt3t/2,t/2).
\]

The seven squared distance labels, in the equality word's order, are

\[
1,\ t^2,\ 3,\ 4,\ 1+t^2,\ 1+t^2-\sqrt3t,\ 1+t^2+\sqrt3t.
\]

Both signs of \(t\) are included. Values causing coincident pins or equal labels are excluded by the original equality word. The exact script substitutes \(t=\sqrt3s\), so every checked coefficient is integral.

## The sum of two equilateral triangles

For word `010002310405053023001606024600050400`, let \(q=e^{\pi i/3}\) and \(|t|=1\). Its nine points are

\[
0,\ 1,\ 1+t,\ t,\ q,\ qt,\ 1+qt,\ q+t,\ q+qt.
\]

Thus the set is the Minkowski sum of the two unit equilateral triangles \(\{0,1,q\}\) and \(t\{0,1,q\}\).

The unit four-cycle on indices 0,1,2,3 is a rhombus, so it has coordinates \(0,1,1+t,t\). A reflection makes point 4 equal to \(q\). Points 5,6,7 independently have the two equilateral choices \(q\) and \(\bar q\) relative to the corresponding side. The script checks these eight orientation choices using only the first eight pins. Seven choices are excluded. Six contradict their linear equalities or \(|t|=1\). The remaining exceptional choice forces \(t=q\), identifying pins 3 and 4. Consequently the displayed moving chart covers every distinct realization.

At least three of pins 4,5,6,7 are noncollinear. If all four were collinear, the horizontal segment from 5 to 6 and the segment from 4 to 7 would force \(t\) real. The two possibilities \(t=1,-1\) each identify old pins. Hence the four unit-circle equations uniquely determine point 8, which is \(q+qt\).

Writing \(u=\cos\theta\), \(v=\sqrt3\sin\theta\), the seven squared labels are

\[
1,\ 2+2u,\ 2+u-v,\ 2+u+v,\ 2-2u,\ 2-u+v,\ 2-u-v,
\qquad 3u^2+v^2=3.
\]

After translating to the common center, the same set consists of three homothetic equilateral triangles with signed radii \(a,b,c\) satisfying \(a+b+c=0\). Their common mixed-triangle squared distance is \(Q=a^2+ab+b^2\). The remaining six values are \(3a^2,3b^2,3c^2,(a-b)^2,(b-c)^2,(c-a)^2\).

These are exact geometric identifications. The one-fresh-color extension census and its fourteen-site conclusion remain in the separate fourteen/eight lane.
