# A growing zero-free band of surplus coefficients

Use the normalized cleared polynomial \(V(x,y,u)\) and its leading row-surplus coefficient \(L=[x^d]V\) from [the path and boundary-face proof](cayley-coefficient-faces.md), with \(x=m-k,\ y=n-k,\ d=k(k-1)/2\). Let \(C_h=[x^{d-h}]V\), so \(C_0=L\).

For every \(k\ge2,\ y\ge0,\ |u|\le1\), the first ratio satisfies \(\Re(C_1/L)>0\). More generally, there is an absolute \(c>0\) such that all \(C_h\), \(0\le h\le ck\), are nonzero on the closed \(u\)-disk, for every real \(y\ge0\). The corresponding angular polynomials satisfy
\[
 [x^{2d-h}]\ A(x,y,it)A(x,y,-it)>0\qquad (t\in\mathbb R,\ 0\le h\le ck).
\]
The same statements hold after transposition. This second inequality is pointwise in \(y,t\). On the saturated edge \(y=0\), the layer \(h=1\) also has strictly positive coefficients at every power of \(t^2\). Neither the middle surplus layers nor nonvanishing of \(V\) on all finite boards follow.

## The exact second layer

Write \(H_i=n-k+i,\ a_i=ni/(kH_i)\) and \(\beta_{ij}=n(i-j)/(kH_i)\) for \(1\le j<i\le k\). The \(j=0\) pivots are independent of \(m\) after normalization. Divide the full transform by its infinite-row-dimension limit \(\prod_i(1-a_i u)^{-1}\) to obtain \(T\). Clearing the \(j>0\) pivots gives the identity
\[
 V=L\prod_{j<i}(x+b_{ij})\,T,\qquad
 b_{ij}=k-\frac{j}{1-\beta_{ij}u},\qquad 1\le j<i\le k. \tag{1}
\]
Initially take \(|u|<1\). The leading factors and the \(b_{ij}\) extend across its boundary since \(\beta_{ij}\le(i-j)/i<1\).

In the [exact queue recurrence](queue-cayley.md) put \(Q_{i,1}=f_i/m+O(m^{-2})\) and \(d_i=i(i-1)/2\). Contributions from two or more deaths are \(O(m^{-2})\) at fixed interior \(u\), by (1) of the boundary-face proof or by the recurrence. The no-death horizon product is \(\prod_i(1-i/m)\). Therefore
\[
 T=1+g_k/m+O(m^{-2}),\qquad g_i=f_i-i(i+1)/2.
\]
Equating the one-death terms yields
\[
 g_0=0,\qquad g_i=R_i g_{i-1}+(1-R_i)d_i,\qquad
 R_i=\frac{1-a_i u}{1-\beta_{i1}u}.
\]
Here \(\beta_{11}=0\); the term with \(i=1\) is zero. For an immediate algebra check the unshifted recurrence is
\((kH_i-n(i-1)u)f_i=(kH_i-niu)f_{i-1}+ikH_i\).
Consequently
\[
 g_k=\sum_{r=2}^k(r-1)\left(1-\prod_{i=r}^kR_i\right),\qquad
 \frac{C_1}{L}=\sum_{j<i} b_{ij}+g_k. \tag{2}
\]

The maximum of \(|(1-au)/(1-bu)|\) on the unit disk for \(0\le b\le a\le1,\ b<1\), occurs at \(-1\); this follows by differentiating its squared boundary modulus in \(\cos(\arg u)\). Since \(\beta_{i1}=a_i(1-1/i)\) and \(a_i\le1\), this gives \(|R_i|\le 2i/(2i-1)\). These maxima are attained simultaneously when \(n=k,\ u=-1\). In the saturated case the explicit solution of the displayed unshifted recurrence is \(f_i=i(i+1-u)/(2-u)\), hence \(g_k=d\,u/(2-u)\). The positive weights in (2) now give \(\Re g_k\ge-d/3\) on every board.

Also \(\Re b_{ij}\ge k-j/(1-\beta_{ij})\ge k-i\). Thus
\[
 \Re(C_1/L)\ \ge\ \binom{k}{3}-d/3 .
\]
This is positive for \(k\ge4\). For \(k=3\), equality in the bound for \(g_k\) requires \(u=-1\) (use its \(r=k\) summand, where \(a_k=1\)), while equality for \(\Re b_{k1}\) requires \(u=1\). For \(k=2\), \(V=(m-1)(n-1)(2-u)\) and \(C_1/L=1\).

### Coefficient signs on the saturated second layer

For \(n=k\) set \(\beta=(i-j)/i\), \(s=t^2\), and \(D_\beta(s)=(1+\beta)^2+(1-\beta)^2s\). Under \(u=(it-1)/(it+1)\),
\[
 i-j\Re\frac1{1-\beta u}=\frac{2(i-j)(1+\beta)}{D_\beta(s)},\qquad
 \Re\frac{u}{2-u}=-\frac13+\frac{4s}{3(s+9)}.
\]
Thus \(\Re(C_1/L)\) is the sum of \(\binom{k}{3}-d/3\), the displayed positive fractions over all \(j<i\), and \(4ds/[3(s+9)]\). The angular second layer is \(2|(1+it)^d L(u)|^2\Re(C_1/L)\). The common multiplier is a positive constant times \(\prod_{j<i}D_\beta(s)\). Since \(\beta_{21}=1/2\), it includes \((s+9)/4\). For \(k\ge3\) the constant is nonnegative, the positive fractions cover degrees \(0,\ldots,d-1\), and the last term covers \(1,\ldots,d\). The direct rank-two identity covers the remaining case.

## A uniform analytic bound for the actual transform

Set \(z=1/x\), and write \(T(z,u)\) for the factor in (1), with \(m=k+1/z\), extended at zero by \(T(0,u)=1\). For every real \(n\ge k\), \(T\) is analytic and bounded by 2 on \(|z|\le1/(200k^2)\), uniformly over \(|u|<1\). The variable \(m\) here is a complex continuation parameter. Probabilities enter only in identifying the real-parameter recurrence.

Here are the details extending the [binomial-translation argument](uniform-quadratic-rectangles.md). For \(M=|m|\ge100k^2,\ \theta=k/M\), in row \(i\), degree \(a>0\), use \(v=a/i,\ X=1-a_i u\). The pivot is \(D(m)=(1-v)X+v(1-i/m)\). At the positive real parameter \(M\), the disk ratio bound gives
\[
 |D(M)|/|X|\ge1-v+(1/2-\theta)v .
\]
Indeed \(D(M)=(1-a/M)(1-\gamma u)\) with \(a_i(1-v)\le\gamma\le a_i\). Also \(|D(M)|\ge v(1-i/M)\), since \(\Re X>0\). Hence
\[
 |D(m)|\ge(1-\varepsilon)|D(M)|,\qquad \varepsilon=2k/(M-k).
\]
As \(v\ge1/k\), \(\theta+k\varepsilon<1/6\), and the preceding real lower bound is at most one, we obtain \(|D(m)|/|X|\ge1-v+v/3\).

Write \(q_{i,a}=Q_{i,a}/\binom ia\), normalizing by the complete no-death path. For \(|u|\le2/3\), the recurrence gives
\[
 |q_{i,a}|\le \frac{(1-v)|q_{i-1,a}|+3a|q_{i,a-1}|/M}{1-v+v/3}.
\]
Induction gives \(|q_{i,a}|\le(9\theta)^a\). For \(2/3\le|u|<1\) use the binomial translation by \(p_i=H_i/(mnu/k-H_i)\) from the linked argument. Its algebraic identity holds at complex \(m\). For precision, after translation at \(p_i\) the new moment is
\(X[(1-v)S_a-vp_iS_{a-1}]/D(m)\), where the previous row is translated from \(p_{i-1}\) to \(p_i\) to give \(S_l\). Put \(p_0=p_1,\ p_*=\max_i|p_i|\). The binomial theorem and the \(v/3\) pivot margin bound the translated degree-\(a\) moment by
\((3p_*+\sum_{j=2}^i|p_j-p_{j-1}|)^a\). Translating back adds \(p_*\) to the base. In fact \(p_*\le\theta/(|u|-\theta)\) and the total variation is at most \((k/n)\theta |u|/(|u|-\theta)^2\), using the derivative of \(s/(mnu/k-s)\), \(0\le s\le n\). Since \(\theta\le1/200\), this gives \(|q_{i,a}|\le(9\theta)^a\) again. All divisions use nonzero pivots and the calculation bounds the entire rational continuation on the stated exterior \(m\)-region.

Finally
\[
 T=\prod_{i=1}^k(1-i/m)\sum_{a=0}^k Q_{k,a},\qquad
 |T|\le \exp(10k^2/M)<2.
\]
On the required \(z\)-disk one has \(M\ge200k^2-k\ge100k^2\). This proves analyticity and the bound, including the removable point \(z=0\).

## Extract the growing band

For \(k\ge4\) put \(S=\sum b_{ij}\). The estimates above give
\(\Re S\ge\binom k3\ge k^3/16\) and \(|b_{ij}|\le2k\). Write \(U(z)=z^dV(1/z,y,u)/L\). From (1),
\[
 U(z)=e^{Sz} W(z),\qquad
 W(z)=T(z,u)\exp\left(\sum_{j<i}\,[\log(1+b_{ij}z)-b_{ij}z]\right).
\]
For a convergent series let \(\|f\|_r=\sum_{a\ge0}|[z^a]f|r^a\). This norm is submultiplicative. At \(r=h/|S|\) the logarithmic correction in brackets has norm at most \(2k^4r^2/(1-2kr)\) provided \(2kr<1\). The preceding Cauchy bound gives
\(\|T-1\|_r\le2q/(1-q)\), with \(q=200k^2r\). As \(r\le16h/k^3\), these errors are \(O(h^2/k^2)\) and \(O(h/k)\), respectively.

Choose, for instance, \(h\le10^{-5}k\). Then \(q\le0.032\), and the exponential correction times the \(T\) bound yields \(\|W-1\|_r<1/4\). If \(W=\sum w_a z^a\), the normalized coefficient is
\[
 \frac{h![z^h]U}{S^h}
 =1+\sum_{a=1}^h \frac{(h)_a\,w_a}{S^a},
\]
where \((h)_a\) is falling factorial. Its deviation from one is at most \(\|W-1\|_r\); this proves strict nonvanishing of \(C_h\).

For the angular assertion apply the same estimate directly to \(U(z,u)U(z,\bar u)\). Its linear exponent is the positive number \(2\Re S\). Use \(r=h/(2\Re S)\le16h/k^3\), twice the logarithmic correction bound, and the bound
\(\|T_u T_{\bar u}\|_r\le(1+2q/(1-q))^2\) with constant term one. Explicitly, the norm of the total nonlinear factor minus one is at most
\(\exp(4k^4r^2/(1-2kr))(1+2q/(1-q))^2-1<1/4\).
The \(h\)-th normalized coefficient is real and exceeds \(3/4\). This is a paired calculation; estimating the separate complex coefficients and then adding could lose the real lower bound. The prefactor \(|(1+it)^dL|^2\) is positive. The estimates extend to \(|u|=1\) by continuity of the polynomial coefficients and the nonvanishing of \(L\). For \(k=2,3\) the specified growing band only includes \(h=0\), already covered by the leading-face result.

The proof addresses coefficients of the original, unconditioned transform. It does not assert stability for a transform conditioned on a death cutoff. Independent exact finite differences from the literal triangle agree with the rational identity (2) at 112 choices of rank (2–8), shorter-side surplus, and argument; these samples are checks of the formula only.
