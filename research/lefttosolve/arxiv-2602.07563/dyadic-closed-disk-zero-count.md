# At most order \(k\log k\) zeros in the entire closed conjectured disk

For all integer \(m,n\ge k\ge2\), count with multiplicity the zeros of the original cleared matching numerator in \(|u|\le1\). Their number is at most
\[
 \frac{(4k-2)\log 7}{\log(3\sqrt3/4)}
       \left\lceil\log_2[40k^2(1+\log k)]\right\rceil .
\]
In particular it is \(O(k\log(2k))\), whereas the numerator matrix has \(k(k-1)/2\) eigenvalues. This count includes the exact boundary. The [previous angular counting argument](closed-unit-disk-zero-count.md) gave \(O(k^{4/3}\log(2k))\). The all-rank claim that the open disk contains no zeros remains unresolved.

## A uniform count for each scale

Take any \(r>0\) and set \(t=1-r\). The normalized tilted transform \(F(t+rv)/F(t)\) is again a convex mixture of holding products, with at most \(2k-1\) positive factors per path. Indeed the original positive trajectory weights are multiplied by their positive transform values at \(t<1\), and each scale \(0\le\alpha\le1\) becomes \(\alpha'=r\alpha/(1-t\alpha)\in[0,1]\). This is an identity of rational functions and is valid up to analytic continuation on the slit plane. In particular the [slit-plane estimate](limiting-spectral-law.md) applies uniformly in \(r\).

For a point with \(\Re u\le1,\ r/2\le |1-u|\le r\), put \(v=(u-t)/r\). Then \(\Re(1-v)\ge0,\ 1/2\le|1-v|\le1\). The principal root \(b=\sqrt{1-v}\) satisfies \(|b|^2\le1\) and \(\Re b\ge |b|/\sqrt2\ge 1/2\). Its disk coordinate \(w=(1-b)/(1+b)\) therefore satisfies
\[
 |w|^2=\frac{1+|b|^2-2\Re b}{1+|b|^2+2\Re b}\le1/3 .
\]
In the lifted \(w\)-disk the transform at zero is one. Its modulus on radius \(3/4\) is at most \(7^{\,4k-2}\), since each normalized holding factor is bounded by \(((1+3/4)/(1-3/4))^2\). Jensen's formula thus bounds the number of transform zeros in the entire indicated half-annulus by \((4k-2)\log7/\log(3\sqrt3/4)\). Its points in \(|u|\le1,\ u\ne1\) have no denominator roots, so every numerator zero there is counted.

## A common innermost cap

Write \(H=1+\log k\), and take \(r_*=1/(20k^2H)\). The intersection of the closed unit disk with \(|1-u|\le r_*\) has no numerator zeros.

* If both board dimensions exceed \(k\), the [partial rectangle strip](RECTANGULAR_FIRST_POLE_STRIPS.md) applies. In its denominator, \(\frac m{m-k}+\frac n{n-k}\le2(k+1)\le3k\), and \(kH_{k-1}-k+1\le kH\). Its strict half-width is consequently at least \(\pi/(6k^2H)>r_*\).
* If \(n=k<m\), write \(g=m-k\). In the saturated half-strip from the same note, only the imaginary term \(B|\Im u|/\pi\) remains for \(\Re u\le1\). Its first sum is at most \((k+1)kH\). Its second sum is \(\sum_{e=0}^{k-2}m(k-1-e)/(g+e)\). Since \(m/(g+e)=1+(k-e)/(g+e)\le1+k/(1+e)\), that sum is at most \(k^2(1+H)\). Thus \(B\le4k^2H\), giving strict nonvanishing throughout the stated cap. Transpose if the other side is saturated.
* For \(m=n=k\), the [square terminal proof](square-terminal.md) already gives a cap of radius \(1/[3k(k-1)]\) on the disk side, with its normalized pole coefficient positive. On the unit-circle arc itself other than the pole the same estimate holds: its induction uses \(\Re (1-u)^{-1}\ge1/2\), which includes \(|u|=1,\ u\ne1\). Alternatively the [bilateral square estimate](TWO_SIDED_SQUARE_CAP.md) applies on both sides of the boundary. At \(u=1\), the numerator is nonzero by the positive pole coefficient in each of the three cases.

Finally every point of \(|u|\le1\) has \(|1-u|\le2\). The annuli with outer radii \(2,1,1/2,\ldots\), through the first inner endpoint at most \(r_*\), number at most \(\lceil\log_2(2/r_*)\rceil\). Applying the same tilted Jensen bound to each proves the result. Overlaps of neighboring closed annuli can only increase the upper bound.
