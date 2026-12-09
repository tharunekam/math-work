# Three dihedral nine-point families

Write \(\zeta=e^{2\pi i/3}\) and \(z=x+iu/\sqrt3\). All three equality patterns consist of the central equilateral triangle \(\{1,\zeta,\zeta^2\}\) and the outer set
\[
\{z\zeta^j,\overline z\zeta^j:0\le j<3\}.
\]
The input indices are recovered by the vertex maps in nine-dihedral-recognition.json.

This description is exhaustive for distinct-site realizations of each word. The recorded order-three permutation and reflection preserve every color and act on the central triangle as its rotation and reflection. Three noncollinear central sites determine every other site's position uniquely from its three distances. Therefore the same Euclidean isometries act on every outer site. Choosing one outer point \(z\) gives exactly the displayed orbit.

The checker verifies all 108 pair identities and both color-preserving permutations for each case using integer polynomials. Run node nine-dihedral-recognition.cjs from this directory.

## The conic from source 19679

The input word is 000012212134546010012221006454345643. Its site order is
\[
[1,z,\zeta,\zeta^2,\overline z,\zeta z,\zeta\overline z,
 \zeta^2z,\zeta^2\overline z].
\]
The marked spoke from 1 to \(z\) equals the central triangle side. Thus
\[
3(x-1)^2+u^2=9.
\]
The seven squared colors in input order are
\[
3,\quad3+3x+u,\quad3+3x-u,\quad
4u^2/3,\quad6x+6,\quad(3x-u)^2/3,\quad(3x+u)^2/3.
\]
All six outer sites lie on the circle of squared radius \(2x+2\).

The rational parameterization
\[
D=t^2+3,\quad x=(t^2-6t+3)/D,\quad u=(9-3t^2)/D
\]
satisfies the conic identically. Its sole omitted real point is \((1,-3)\). The last squared color vanishes there, so no distinct-site instance is omitted. Both signs of the real parameter are included.

## The fixed-height family from source 13367

The input word is 011023323214456120203330206544415614. Its site order is
\[
[1,z,\zeta,\zeta^2,\overline z,\zeta z,\zeta^2z,
 \zeta\overline z,\zeta^2\overline z].
\]
The conjugate outer chord equals the central triangle side, giving \(u^2=9/4\). The two signs give the same unmarked outer set. With \(u=3/2\), the squared colors are
\[
x^2-2x+7/4,\quad3,\quad x^2+x+13/4,\quad
x^2+x+1/4,\quad3x^2+9/4,\quad
3(x-1/2)^2,\quad3(x+1/2)^2.
\]
Both signs of \(x\) remain available.

The generic observer list from the complete eighth-color extension has six profiles. On this positive-height chart, precisely 000333707,033007073,370070330 satisfy all the old-spoke equations. Their positions are
\[
(1/2-x)\{1,\zeta,\zeta^2\}.
\]
Each has the same fresh squared length \(4x^2-2x+1\), and every mutual squared distance is the old value \(3(x-1/2)^2\). On the negative-height chart, colors 2 and 3 exchange, as do colors 5 and 6, and the other three listed profiles describe the same three geometric sites.

The remaining profiles on either chart fail two linear old-spoke identities with inconsistent roots. For example, on the positive-height chart, profile 270072002 has candidate position \(-x-1/2\) from the central distance differences. Its central norm residual is \(2x-1\), and another old-spoke residual is \(4x\). Thus it never supplies an additional point on this chart.

There are at most three generic observers. Five are required to extend the nine-point core to fourteen sites, so this generic branch closes. The independent executable and complete finite extension grades are durable at commit 8b6bb330454389db41c746e0b671c7a1a6d3d356. Its four finite grades that reach fourteen all have maximum final order eighteen.

## The circular family from source 19814

The input word is 011230323211456102203303201645564111. Its equality identifies the central triangle side with the internal side of both outer equilateral triangles. Consequently
\[
x^2+u^2/3=1.
\]
Every one of the nine sites lies on the same unit circle. This proves the nine-concyclic conclusion for every distinct-site realization. It triggers the circle-size cutoff in the fourteen-site/eight-distance argument.

These chart identifications and polynomial checks are ordinary exact geometric certificates. The final finite-set Lean transfer is tracked separately.
