# A fixed-interval equation and pressure derivative for the dense balanced law

In the setting of DENSE_BALANCED_LIMIT_ODE.md, the limiting pressure has an explicit holomorphic continuation to \(|v|<3/8\), equivalently \(|u|<3/16\), given by a scalar integral equation on a fixed real interval. This continuation is a property of the limiting log transform; by itself it cannot exclude finite-rank zeros in that disk.

## Eliminate the unknown terminal time

For real \(0<v<2\) the ODE variables are positive. Write \(x=1-X\), \(y=Y-1/2\) along the orbit. The coordinates both increase strictly from 0 to 1/2, so \(y=y(x)\). Since \((X-E)'=-vE\) and \((Y-D)'=vD\), division by \(X'=-YE\) and \(Y'=XD\), using the terminal and initial boundary conditions respectively, gives
\[
 X-E=v f(x),\qquad Y-D=v g(x),\qquad
 f(x)=\int_x^{1/2}\frac{dr}{1/2+y(r)},\qquad
 g(x)=\int_0^x\frac{y'(r)}{1-r}dr
      =\frac{y(x)}{1-x}-\int_0^x\frac{y(r)}{(1-r)^2}dr.
\]
The conserved quantity now reads simply
\[
                         y(x)=x+v f(x)g(x).                                 \tag{1}
\]
All integrals in (1) are on the fixed interval \([0,1/2]\) with no differentiation of the unknown required.

Let \(Q(v)=\log v+P(v)-P(1)\) denote the limiting normalized pressure of the companion note. Differentiation at a positive real v gives \(Q'(v)=1/v+\mathbb EU-\mathbb EV\); uniqueness of the maximizer justifies the envelope derivative. More directly fixed-reference uniform cutoff localization and the Gibbs exponential V tails allow the two one-sided difference quotients to be squeezed by the means of nearby unique maximizers. In the old time variable \(\mathbb EU=\int_0^T A\) and
\[
 \mathbb EV=\int_0^T B+\frac1v\int_0^T b(t)dt .
\]
Indeed \(V=M+(V-U)_+\), and integrating the exponential overshoot on \(V>U=t\) contributes \(b(t)dt/v\) with \(b=f_{\rm old}S/Z\) as in the companion note. Thus
\[
 v Q'(v)=1+\int_0^T[v(2X+2Y-3)-2ED]dt
      =2\int_0^T XY,dt-1 .
\]
For the second equality insert the invariant and integrate \(XD=Y'\) and \(YE=-X'\), each having integral 1/2. The change \(dx=YE,dt\) gives the fixed-interval formula
\[
                   Q'(v)=2\int_0^{1/2}\frac{f(x)}{1-x-v f(x)}dx .         \tag{2}
\]
At zero \(y=x\), \(f(x)=-\log(1/2+x)\); the original time orbit is logistic with \(X+Y=3/2, E=X,D=Y\).

## Explicit complex continuation

Use the norm \(\|w\|=\sup_{0<x<1/2}|w(x)|/[x(1/2-x)]\), on the Banach space of continuous functions on the open interval with finite norm (extended by zero at both endpoints). Treat \(w=y-x\). In the closed norm-two ball, \(|1/2+y(x)|\ge 1/2+x-2x(1/2-x)\ge1/2\); hence \(|f(x)|\le2(1/2-x)\). At \(w=0\) the second functional is \(g_0=-\log(1-x)\le 2(\log2)x\). For a perturbation in w its change is bounded by \((5/8)x\|\Delta w\|\), since \((1/2-x)/(1-x)\le1/2\) and \(\sup_{0\le r\le1/2}r(1/2-r)/(1-r)^2=1/8\). The change of f is at most \((1/4)(1/2-x)\|\Delta w\|\) by \(4r(1/2-r)\le1/4\). Thus the map \(w\mapsto v f g\) has norm at most
\[
   2 |v|(2\log2+5/4)<2\quad (|v|\le3/8)
\]
and Lipschitz constant at most \(|v|[(2\log2+5/4)/4+5/4]<1\) on the ball. Iteration from zero proves existence, uniqueness on the ball and holomorphic dependence in its interior spectral disk by locally uniform convergence. The real physical solution is on this branch near zero: from its positive survival form \(f\le 2(1/2-x),\ g\le2y\), hence \(y\le x/(1-2v)\) and \(\|w\|\le4v/(1-2v)\) for small positive v. Formula (2) is regular on this whole complex disk since \(|v f|\le(3/4)(1/2-x)<1-x\). Integrating (2) gives the stated continuation. No assertion about positivity of its Taylor coefficients is required.

Conversely if all sufficiently large finite physical boards in this family obeyed the natural zero-free disk, the limiting pressure germ would have a single-valued holomorphic continuation to its whole interior \(|v|<2\). Indeed in the forward physical event queue there are at most \(2k\) positive holdings, each with normalized pivot \(1-a u\), \(0\le a\le1\), averaged over a probability distribution of paths. In particular \(|F_k(u)|\le F_k(r)\le(1-r)^{-2k}\) on \(|u|\le r<1\). The holomorphic logs at zero divided by k are then a normal family by the elementary real-part bound and their common zero normalization. Their real positive ratio limits identify any subsequential analytic limit up to the irrelevant additive constant. A certified failure of continuation of the pressure itself inside \(|v|<2\) would therefore force zeros of infinitely many finite boards in the original disk. No such failure is proved here.
