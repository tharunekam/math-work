# Only order k zeros in the closed unit disk away from saturation

For all integer boards with \(2\le k<\min(m,n)\), put
\[
                        S=\frac{m}{m-k}+\frac{n}{n-k}.
\]
The number of zeros of the original cleared matching numerator in
\(|u|\le1,\ u=kz/(mn)\), including multiplicities and boundary zeros, is
at most \(Ck(1+\log S)\) with an absolute \(C\). In particular it is
\(O_\epsilon(k)\) whenever \(k/m,k/n\le1-\epsilon\) for a fixed
\(\epsilon>0\), including boards of linear size in the rank. This
improves the [all-board \(O(k\log k)\) estimate](dyadic-closed-disk-zero-count.md)
on these families. The proof uses which holding states can occur *together*
on a true matching path. It gives no positive lower bound on the actual
number of zeros in the disk.

## How many almost maximal holdings can one path visit?

In the original matching death queue, a path advances its row \(i\) or
increments its death count \(d\) at each jump. Both coordinates are
nondecreasing. The normalized holding scale at a state \(0\le d<i\le k\) is
\[
 \alpha_{i,d}=\frac{mn(i-d)}{k(n-k+i)(m-d)}.
\]
There are at most \(2k-1\) positive holdings. At each row the scale
decreases with \(d\), and at each \(d\) it increases with \(i\). In particular
\[
 1-\alpha_{i,d}\ \ge\
 \frac{(n-k)(k-i)}{k(n-k+i)}
 \ \ge\ (1-k/n)\frac{k-i}{k},\qquad
 1-\alpha_{i,d}\ \ge\
 \frac{d(m-k)}{k(m-d)}
 \ \ge\ (1-k/m)\frac{d}{k}.
\]
For any \(0\le y\le1\), states with deficit \(1-\alpha_{i,d}\le y\)
therefore occupy a rectangle of width at most \(ky/(1-k/n)\) in \(i\)
and height at most \(ky/(1-k/m)\) in \(d\). The sum \(i+d\) strictly
increases along the path, so no path can visit more than
\[
                            1+k S y
\tag{1}
\]
such states. This is a bound on path occupancy; simply counting all
triangle cells would give a different estimate.

The exact maximum can also be read off. Set
\(B_d(y)=\min\{k-1,\lfloor kdy/(d-k+ky)\rfloor\}\) for \(d>k\).
Then the maximum is \(1+B_m(y)+B_n(y)\). Indeed, solving the two exact
first inequalities above yields \(k-i\le B_n(y),\,d_{\rm deaths}\le B_m(y)\).
The trajectory taking no deaths before the last row, then all \(k\) deaths
there before its finite last horizon exits, visits the requisite portions
of both coordinate axes of this rectangle. Along the first leg \(d_{\rm deaths}=0\)
and along the second \(i=k\), so each of the corresponding extremal scale
inequalities is an equality. This trajectory has positive probability.

## A Jensen estimate sensitive to the actual holdings

Use [the scale-by-scale tilt](dyadic-closed-disk-zero-count.md).
At radius \(r\) around the pole 1, each path is renormalized by its
positive value at \(t=1-r\). Its transformed scales are
\[
 b=\frac{r\alpha}{1-\alpha+r\alpha},\qquad
 0\le b\le\min\{1,r/(1-\alpha)\},
\]
with the last term read as one when \(\alpha=1\).
The conformal coordinate \(v=4w/(1+w)^2\) satisfies \(|v|\le48\) on
\(|w|\le3/4\). A single lifted holding factor then obeys the dimension-free
estimate
\[
                 \log^+ |1-bv|^{-1}\le C_0 b .
\tag{2}
\]
For \(0\le b\le1/96\), use \(-\log(1-48b)\le96b\).
For \(1/96\le b\le1\), the [conjugate-root bound](limiting-spectral-law.md)
gives \(|1-bv|^{-1}\le49\), hence (2) with \(C_0=96\log49\).
Positivity of the tilted mixture bounds its circle logarithm by
\(C_0\max_{\rm paths}\sum b\). Each half-annulus \(r/2\le|1-u|\le r\),
\(\Re u\le1\), maps to \(|w|\le1/\sqrt3\), so Jensen gives at most
\(C_0\max_{\rm paths}\sum b /\log(3\sqrt3/4)\) zeros on that scale.

If \(a=Sr\le1\), separate deficits at most \(r\), those between \(r\)
and \(1/S\), and those at least \(1/S\). The first group contributes
at most \(1+ka\) by (1); the last contributes at most \(2ka\).
Partition the middle range into dyadic bands
\(2^jr<1-\alpha\le2^{j+1}r\), stopping at \(1/S\).
Each contributes at most
\(2^{-j}(1+2^{j+1}ka)\). Thus pathwise, uniformly in the board and path,
\[
         \sum b\le C[1+k a(1+\log(1/a))]\qquad(0<a\le1).
\tag{3}
\]
At all other scales the trivial bound is \(2k\).

## Sum all scales, including the boundary

The [prior nonsaturated strip](RECTANGULAR_FIRST_POLE_STRIPS.md) covers
the intersection of the closed unit disk with \(|1-u|\le r_*\) for
\(r_*=1/[20k^2(1+\log k)]\), including the pole itself after clearing
the denominator. The remaining dyadic half-annuli have outer radius
\(2,1,1/2,\ldots\), and there are \(O(\log(2k))\) of them. At most
\(O(1+\log S)\) have \(Sr>1\). On the rest, the values \(a=Sr\le1\)
decrease geometrically, so \(\sum a(1+\log(1/a))\) is bounded by an
absolute constant. Summing (3) costs \(O(\log(2k)+k)\); summing the
larger scales costs \(O(k(1+\log S))\). This proves the theorem, with
no assumption that the original unit disk is zero-free.
