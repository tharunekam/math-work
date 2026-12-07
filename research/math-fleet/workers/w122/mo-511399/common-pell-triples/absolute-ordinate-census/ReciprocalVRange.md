# Excluding every reciprocal V through ten million

For five distinct positive marked inputs, every integral reciprocal presentation has \(V>10^7\), with no bound on \(K\). For two distinct positive inputs the least possible \(V\) is 40572, attained only on the primitive chart \((1,2,23)\) at \(x=1,10\).

## Bounds from a marked ordinate

Let \(d=b-a,\ e=c-b,\ D=k_0-n_0\), using the [primitive reciprocal normalization](../huff-progressions/stock/ReciprocalRightInverse.md). Each marked ordinate divides \(D\). From \(D^2\ge y^2>abc x^3\) and the formulas for the base scales one obtains
\[
 K=\frac{ac^2D^2}{e(c-a)^2}>a^2 b x^3,\qquad
 V=\frac{a^2cD^2}{d(c-a)^2}>(ax)^3 .
\]
The [first-product proof](ReciprocalKRange.md) gives \(D\le(l-1)^2(l^2+1)<l^4\), so \(K> D^{5/4}\ge\operatorname{lcm}(y_i)^{5/4}\). The exponent \(5/4\) is sharp for the base-row equations by themselves. For \(l=t\ge2,n=t-1,w=t(t-1)+1,k=t(t-1)w\), direct substitution gives \(D=(t-1)^2(t^2+1)\) and \(K\sim t^5\). These base rows have primitive chart \((1,w,tw)\).

## Complete second-product reduction

If three positive marked ordinates are at most \(10^6\), the [319 complete charts](ThreeSmallOrdinates.md) give just six possibilities with five inputs. Each of the six has primitive five-input \(V>10^7\), verified directly from its full marked set. In every other case a five-input witness must have at least three distinct ordinates greater than \(10^6\). Since they divide \(D\), at least one of their complementary divisors is at least three and \(D>3000000\).

In the base row \(w>n>0\) and \(1/k+1/l=(w-n)/V\). Write \(s=w-n\). Both factors in
\[
(sk-V)(sl-V)=V^2
\]
are positive. For each positive \(n<w\) with \(nw=V\le10^7\), the primary verifier enumerates the positive divisors \(P=sl-V\). The complement \(Q=V^2/P\) determines \(k\). The threshold \(D>D_0\) gives \(Q\ge s(D_0+n+1)-V\); if that lower bound is not positive, one still has \(P\le V^2\). Congruence modulo \(s\) and substitution give every integral \(k,l\), without a bound on \(K\).

A row with fewer than three divisors \(y\mid D,\ y>10^6\) cannot supply the required marks. For the rest, recover the positive primitive chart from \(l(k+w),lw,w(l-n)\) by lcm. An integral abscissa at a proposed ordinate is forced to be \(x=\lfloor\sqrt[3]{y^2/(abc)}\rfloor\), because \(abc x^3<F(x)<abc(x+1)^3\) for positive \(x\). The code verifies the integer cube-root bounds by exact multiplication and substitutes the single candidate back into \(F\).

The integer range for the enumeration is explicit: \(D\le n^2(w^2+1)/(w-n)\le V^2+V<(V+1)^2\). Thus the sieve of primes through the current upper product bound suffices for factoring every candidate \(D\). All ordinate squares, model coefficients and cubic evaluations use integer arithmetic with arbitrary precision.

The second implementation instead enumerates each integer \(V\), enumerates all its divisor pairs \(n,w\), reduces \((w-n)/V=r/t\) before factoring \((rk-t)(rl-t)=t^2\), and recovers the integral candidates independently. Across the full range, 7882470 rows have \(D>3000000\); of these 6417701 have at least three candidate large divisors. Exactly 6029249 pass the necessary size check \(F(1)\le D^2\). The remaining 102268880 direct cubic tests yield no marked input. The specified five-input presentation is therefore impossible throughout this range.

## Sharp two-mark control

The separate absolute ordinate census through 100000 recovers 5042 primitive charts with at least two small marks after 9815852 direct smaller-input tests. The unique pair whose exact minimum \(V\) is smallest has \(y=12,231\) on \((1,2,23)\), with \(D=924,V=40572\). If an alternative pair with \(V\le40572\) had an ordinate \(y>100000\), then \(D>100000\). A separate complete reduced-factor run in this smaller rectangle examined 38223 base rows and tested 173484 possible ordinates on 37630 eligible rows. It found none. At the attainable base \((k,l,n,w)=(966,46,42,966)\), both independent implementations recover \(x=1,10\).

Run `node verify-reciprocal-V.mjs` and `node independent-reciprocal-V.mjs` beside the receipt. Small control data, actual per-block counts and all exceptional five-chart scales are available in the machine-readable record.
