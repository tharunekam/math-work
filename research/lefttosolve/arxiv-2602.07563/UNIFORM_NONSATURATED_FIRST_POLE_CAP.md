# A rank-independent first-pole cap on every uniformly nonsaturated rectangle

For each \(\epsilon>0\) there is \(\delta_\epsilon>0\) such that for every integer \(m\ge n\ge(1+\epsilon)k,\ k\ge2\), the literal matching transform has no zero in
\[
              |u|<1,\qquad |1-u|\le\delta_\epsilon,\qquad u=kz/(mn). \tag{1}
\]
There is no additional lower bound on \(m/k\) and no upper bound on either dimension. Transposition is allowed. The proof treats the remaining compact dimension ratios by an expansion around rare early U events in the exact conditional partition. For positively separated rates it sums stars of every size. The conclusion concerns the fixed cutoff in (1); it does not control the entire natural disk at every comparable aspect.

The established UNIFORM_NONSATURATED_LINEAR_DISK.md (25c854c185c92e8b68b18bece895e2db3ba475c0) handles all \(m\ge C_\epsilon k\), in the entire disk. It suffices to prove an eventual fixed cap on an arbitrary compact set of ratios \(n/k,m/k\) with \(1<n/k\le m/k<\infty\). In this proof all constants may depend on that compact set. Use that manuscript's exact normalization
\[
 \beta=1-k/n,\quad \tau=k/m,\quad g_0=(1-\beta-\tau)/\beta,\quad
 t=\frac{k(1-u)}{\beta-1+u},\quad
 g=g_0(1+t/k),\quad\chi=1+g,\quad
 \alpha=\frac{\tau(1-\beta)}{\beta}(1+t/k),\quad d=1-q=\tau/u.
\]
In particular \(\beta,\tau\) belong to compact subintervals of \((0,1)\). We may impose any sufficiently small fixed bound on \(|t|/k\) by reducing the cap. Then \(|q|\le1-c,\ |\alpha|+|d|\le C\), and \(\Re(gy)\ge c g_0 |y|\) on \(|\arg y|<\pi/3\).

## Coordinate bounds and integration of one edge

Retain the sector coordinates \(a=(s,r)\), \(Y=\Re y,\ R=|y|\), and symmetric overlap kernel \(K=R L_{ij}\) from BALANCED_FIXED_ASPECT_FIRST_POLE_CAP.md (d6e7cfb9033479b3d021e1e8cffc57985026e2e7). The V density now has rate \(\chi y\). Put \(Y'=\Re(\chi y)\ge Y+c g_0Y\). At all sufficiently large heights the normalized marked single-label measures are dominated by
\[
 d\nu=C[\delta_1(ds)+Y e^{-(1-s)Y}ds]\,Y'e^{-rY'}dr .
\]
The ordinary and distinguished normalization denominators are separated because their differences from one are \(O((1+Y)e^{-Y})\). Put
\[
 H_R=R/(1+g_0R),\quad
 w_+(a)=e^{-Y's},\quad w_-(a)=e^{-Y(1-\min(s,r))},\quad w=w_++w_- .
\]
Integrating the two directed lengths separately gives \(K1\le Cw\), and
\[
 \int w\,d\nu\le C(1+H_R)e^{-Y},\qquad
 \int w^2d\nu\le C e^{-Y},\qquad \|Kw\|_\infty\le C e^{-Y/2}. \tag{2}
\]
For the first moment the ordinary U integral contains \(Y e^{-Y}\int_0^1e^{-(Y'-Y)s}ds\); the V integral is bounded by \(e^{-Y}\int_0^1Y'e^{-(Y'-Y)r}dr+Ce^{-Y'}\). The squared integrals are as in the balanced bound, since \(Y'\ge Y\) and \(Y'/Y\) is bounded. The two directed terms are disjoint, and \(K(a,b)\le R[(1-s_b)+r_b]\) has bounded second moment in \(b\). This proves (2). Also the sum of the errors from linearizing each dimer factor is \(O((1+H_R)e^{-Y})\): integrating \(R^2(r_b-s_a)_+^2\) first in \(r_b\) gives \(C e^{-Y's_a}\).

All rooted tree estimates from d6e7cfb apply at arbitrary fixed coupling (also with any fixed exponential size weights). In particular the attachment sum is \(\le Cw(a)\) and the total over connected trees with at least three vertices is \(O(k e^{-Y})\). The site-deletion logarithm differs from the sum of all integrated connected-graph activities by \(O(k(1+H_R)^2 e^{-2Y})\). Throughout, holomorphy of the complete conditional \(G(y,t)\) in the sector follows by the original unnormalized compact label formula with an infinity atom for the V tail; the tree logarithm is used only at large heights.

Write \(B_g(z)=(1-e^{-gz})/g\), by continuity when \(g=0\). The marked ordinary one-label normalization times its cutoff is \(1-e^{-y}(1+d B_g(y))\). The normalized directed linear dimer mean is exactly
\[
 I_g=\int_0^y
 \frac{[e^z-1-dB_g(z)]\,[e^{-\chi z}(e^y-e^z)-d(B_g(y)-B_g(z))]}
      {[e^y-1-dB_g(y)]^2}\,dz
           = e^{-y}[B_g(y)+O(1)]. \tag{3}
\]
The factors are respectively the marked U-expiry and marked joint-survival masses. To check the uniform asymptotic, expand the product. The leading integral is \(e^y B_g(y)\). Terms involving \(e^ye^{-\chi z}(1+dB_g(z))\) integrate to \(O(e^Y)\), since \(|B_g(z)|\le |z|\). Terms involving \(e^z(B_g(y)-B_g(z))\) also integrate to \(O(e^Y)\), since \(|B_g(y)-B_g(z)|\le |y-z|\) along the segment. The \(e^z e^{-gz}\) term obeys the same bound. The rest is polynomially bounded in \(1+Y\). Squaring the denominator preserves the error since \(|B_g(y)|\le C H_R\).

## Small side difference

First restrict \(g_0\le g_*\) with a sufficiently small fixed \(g_*>0\) to be chosen. The dimer calculation and the bound for all trees of larger size, with the \(k-1\) distinguished edges bounded by (2), give \(G=\exp[-k e^{-y}D(y)]\) and
\[
 D(y)=(d+\alpha)B_g(y)+O(1+(1+H_R)/k). \tag{4}
\]
Here the exact coefficients from the ordinary single-label and pair factors are \(d(k-1)/k\) and \(\alpha(k-1)(k-2)/k^2\). The distinguished one-label factor is \(1-d e^{-\chi y}\). This proves (4) uniformly even as \(g_0\downarrow0\).

On \(|\arg y|\le0.95\), \(B_g(y)\) has positive real part comparable to \(H_R\), as in 25c854c1 (the full blob is cited above). This follows by expansion for small \(|gy|\) and from \(1-|e^{-gy}|\) and the small argument of \(g\) otherwise. At bounded imaginary height its argument is \(O(|t|/k+1/Y)\). The coefficient \(d+\alpha\) is near the positive number \(\tau+\tau(1-\beta)/\beta\), uniformly separated from zero. By choosing \(g_*\) small and the lower height \(Y_0\) large, \(H_R\) is above any fixed constant needed to dominate the error in (4), for every \(Y\ge Y_0\). Consequently \(\Re D\asymp |D|\asymp H_R\). Cauchy disks of radius \(cY\) give \(|D^{(j)}|\le C_j H_R/Y^j\) through order three, since \(H_R\) is comparable on each disk. The bounded-height arguments of \(D,U=D-D'\) are as small as required. This supplies the same saddle inputs as in the varying-rate proof, without a weak-coupling assumption on \(\tau,\alpha\).

## Positive side difference and complete star resummation

Now suppose \(g_*\le g_0\le G_*\) with \(G_*\) the compact upper bound. Constants may depend on \(g_*\). In particular \(\int w=O(e^{-Y})\). There is \(c_1>0\) with
\[
          \int w_-^2d\nu\le C e^{-(1+c_1)Y}. \tag{5}
\]
Indeed the \(r\le1\) part is at most \(C Y'e^{-2Y}\int_0^1 e^{(2Y-Y')r}dr\), and the tail costs \(C e^{-Y'}\); use \(Y'\ge(1+c g_*)Y\) and decrease the exponent to absorb a possible linear factor.

We analyze the sum of integrated connected activities from the tree partition by Kruskal's algorithm. The total contribution in absolute value of all terms whose tree is not a star is \(O(kR e^{-2Y})\). Every such tree contains an edge with a further nontrivial branch at each end. Sum its two labeled ends, pay \(C K/k\) for that edge, and bound the other nonempty branch sets by \(e^{A(a)}-1\le C w(a)\) at both ends. Thus the sum is bounded by \(Ck\iint K(a,b)w(a)w(b)d\nu_a d\nu_b\le CkR e^{-2Y}\), since \(K\le R\). Choosing more than one center edge for a tree only enlarges this upper bound. For a spanning star of size \(l\), the extra permitted edges in its Kruskal interval are all between leaves. Replacing their Boltzmann product by one costs at most \(C l^2 R/k\), because each factor has modulus at most one and \(|f|\le C R/k\). Summing this error costs \(O(R e^{-Y})\), by rooted tree sums with exponential size weights absorbing \(l^2\). Thus we may keep exactly the individual star graphs with no extra edges, including dimers. All trees containing the distinguished label together have size \(O(e^{-Y})\) after absolute summation: root them at that label and use (2) with its own dominated measure. They may be dropped here.

For two ordinary labels, the exact edge splits as two directed \(f\)'s, since their lengths cannot both be positive. With the center label \(a\) held fixed, let \(a_+(a)\) and \(a_-(a)\) be their integrated weights over one ordinary leaf, outgoing or incoming from the center. Then \(|k a_\pm|\le Cw_\pm\). For a \(p\)-leaf star, \(p\ge2\), discard the terms containing any incoming edge. The total discarded contribution over all such stars is at most
\[
 C k\int (w_-^2+w_-w_+)d\nu
             \le Ck e^{-(1+c_2)Y}
\]
for some \(c_2>0\), by (2), (5), and Cauchy–Schwarz. The factorial in \(\binom{k-2}{p}\le k^p/p!\) absorbs all higher powers, since \(w_\pm\le1\). A dimer has two possible center choices; summing only the outgoing orientation over both choices counts its two actual directed terms exactly. A star of degree at least two has a unique center. Thus after summation over ordinary centers the remaining star contributions are exactly
\[
  (k-1)\int [(1+a_+(a))^{k-2}-1]\,d\mu(a). \tag{6}
\]
This identity also gives the correct number of ordinary dimers.

For \(z=s_a y\), the outgoing edge depends only on \(z\). Its marked linear mean \(\ell_y(z)\), before multiplying by \(-\alpha/k\), is
\[
 \ell_y(z)=\int_z^y
 \frac{e^{-\chi v}(e^y-e^v)-d(B_g(y)-B_g(v))}
      {e^y-1-dB_g(y)}\,dv .
\]
Uniformly along the integration ray,
\[
 |\ell_y(z)-e^{-\chi z}/\chi|
 \le C e^{-Y}e^{-c_3\Re z}+C e^{-(1+c_3)Y}.
\]
To see this, integrate the leading \(e^{-\chi v}\) explicitly, and use \(|e^{-g v}|+|B_g(y)-B_g(v)|\le C e^{-c_3\Re v}\) at positive \(g_0\). The denominator changes the leading coefficient by \(O(e^{-Y})\). Integrating the right side against \(\nu\) costs \(O(e^{-(1+c_4)Y})\), since the ordinary U is exponentially concentrated near \(s=1\). The quadratic single-edge estimate conditional on \(z\) also gives \(|k a_+(a)+\alpha\ell_y(z)|\le C e^{-Y's_a}/k\). The approximation \((1+a_+)^{k-2}\) by \(\exp(k a_+)\) costs \(C(|k a_+|+|k a_+|^2)/k\), where \(|k a_+|\le C\). The integrated error is \(O(e^{-Y}/k)\). The marginalized complex U measure at \(z\) is
\[
              \frac{e^z(1-d e^{-\chi z})\,dz}{e^y-1-d B_g(y)} .
\]
Applying these estimates in (6), completing the radial integral to infinity and rotating it to the positive real axis gives the analytic coefficient
\[
 D_\infty=1+\int_0^\infty e^z
    \left[1-(1-d e^{-\chi z})\exp\{-\alpha e^{-\chi z}/\chi\}\right]dz . \tag{7}
\]
The tail integrand is \(O(e^{-c_3\Re z})\) on the whole intervening sector. In particular the piece \(d/g\) of this integral is exactly the limiting explicit one-label contribution. Quantitatively, combining (6), the discarded graph estimates, the \(O(k e^{-2Y})\) hard-core logarithm error and the explicit label factors proves
\[
           D(y)=D_\infty+O(e^{-c_5Y}+(1+Y)/k). \tag{8}
\]
Here and above one may reduce the positive exponents to absorb powers of \(Y\). For all large \(Y\) the crude absolute tree and one-label bounds also give \(|D(y)|\le C\), without the \((1+Y)/k\) term. This follows directly from \(\int w=O(e^{-Y})\).

At \(t=0\), the parameters \(d,\alpha,\chi\) are real, \(0<d<1,\alpha>0,\chi>1\). Thus \(D_\infty\ge1\) at this point. For small \(|t|/k\), (7) remains uniformly close to its positive value there by continuity on the compact parameter set and the integrable uniform majorant provided by \(g_0\ge g_*\). At \(Y_0\le Y\le 2\sqrt{k}\), (8) consequently gives \(\Re D\asymp|D|\asymp1\), bounded-height arguments as small as needed, and the derivative bounds \(C_j/Y^j\) on the smaller sector and \(Y\le\sqrt{k}\). The crude global bound controls all greater heights on the outgoing contour.

## Nonvanishing and the uniform cap

For clarity the large-\(|t|\) saddle is needed when \(T_0\le|t|,\ |t|/k\) small. Its height \(Y_*\asymp\log(k/|t|)+O(\log(1+\log k))\) is \(O(\log k)\). In the positive-gap case (8) is therefore fully effective on the saddle disk, the entire incoming horizontal region \(Y\in[Y_*/2,Y_*]\), and every bounded outward displacement. The outgoing remainder only needs the global upper bound for \(|D|\). In the small-gap case use (4) and \(H_{R/2}\ge H_R/2,\ H_{R+x}/H_R\le1+x/R\) throughout. In each case the normalized saddle phase and its nonzero Gaussian term with relative error \(O(|t|^{-1/2})\) are exactly the ones established in BALANCED_LINEAR_FULL_DISK.md and UNIFORM_NONSATURATED_LINEAR_DISK.md. The real initial segment incurs at most \(\exp(Cg_0^2 |t|^2/k)\) from the complex V density, which is absorbed by the original strict damping. The physical disk yields \(\Re t>-(2-\beta)|t|^2/(2k)\). First choose the requisite minimum height, then take \(\delta_\epsilon\) small enough and \(T_0\) large enough for these estimates, uniformly on the compact aspect set.

For bounded \(t\), sequences with \(g_0\) tending to a positive limit are covered by the positive-gap immigration theorem (066cbebe2fe27867b0010d3fcc11c960bba06323). Its \(B=(n-k)/k\) stays in a compact positive interval, its side gap stays positive, and its \(A=n(1-u)\) is bounded with positive real part. If \(g_0\to0\), use the bounded-\(t\) real-V replacement and regularized Mellin proof in 25c854c1: along a subsequence \(\tau\) tends to a positive limit and \(P=1+(\tau+\alpha_0)b_0(\log k)\to\infty\), with \(b_0(v)=(1-e^{-g_0v})/g_0\), \(\alpha_0=\alpha/(1+t/k)\). This bounded-\(t\) subargument uses only bounded parameters, \(|q|\le1-c\), and the stated lower bound on \(\tau\), all valid here. In particular \(kx\to0\) at fixed \(s\) in \(x=s/(kP)\); the binomial and price terms jointly yield \(e^{-s}\), and the same small-\(s\) subtraction and large-\(s\) domination give \(P^t R_k\to1\). Thus all sequences of bounded physical \(t\) are covered.

This proves (1) for large \(k\). For each of the finitely many other ranks, the unhandled compact-aspect boards form a finite set of integer triples. On each, \(m,n>k\); the unique physical state with normalized holding rate one is the final-stage state with zero earlier deaths, and the event reaching it has positive probability. Every other holding rate is strictly larger than one. The natural numerator at the first pole is therefore nonzero, by the simple positive leading pole coefficient, so a further finite reduction of \(\delta_\epsilon\) gives (1) at every rank.
