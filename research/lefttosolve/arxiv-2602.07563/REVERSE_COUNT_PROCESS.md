# Reverse count process for the unconditioned matching transform

Let \(1\le k\le n\), \(m>k\), \(b=n-k\), \(u=kz/(mn)\),
\(v=nu/k\), \(h=1-v\), \(r_s=(b+s)/m\), and
\[
 a_s=\frac{ns}{k(b+s)},\qquad
 \lambda_s=b+sh=(b+s)(1-a_su),\qquad
 H_k(u)=\prod_{s=1}^k\frac{1-s/m}{1-a_su}.
\]
There is no ordering requirement on \(m,n\). The factor \(H_k\) is the physical no-death path transform. The queue normalization used below requires \(m>k\). The formula includes \(n=k<m\) by setting \(b=0\).

For real \(0<u<1\), define an exchangeable positive vector \(U\) with \(k\) labelled coordinates as follows. Their increasing order statistics have independent successive spacings of rates \(\lambda_k,\lambda_{k-1},\ldots,\lambda_1\); independently choose a uniform order of the labels. Let \(V_i\) be iid exponentials of rate \(v\), independent of \(U\), and put \(L_i=\min(U_i,V_i)\). Then the literal iid \(\mathrm{Exp}(1)\) matching transform satisfies
\[
 \boxed{\quad \frac{F(mnu/k)}{H_k(u)}
   =\mathbb E\exp\left\{\frac1m\left[
       \sum_{i,j=1}^k\min(U_i,L_j)+ b\sum_{j=1}^k L_j\right]\right\}. \quad}       \tag{1}
\]
All \(\lambda_s>0\) even when \(h\le0\). The finite recursion in the proof is the rational continuation of the right side to \(|u|<1\). In particular no complex probability law is required.

## Binomial translation and first-event recursion

Use the physical forward queue row of [uniform-quadratic-rectangles.md](uniform-quadratic-rectangles.md). Write \(q_{s,l}\) for the joint transform with \(l\) deaths divided by the no-death transform through stage \(s\) and by \(\binom{s}{l}\). Thus \(q_{s,0}=1\), \(F/H_k=\sum_l\binom{k}{l}q_{k,l}\); the no-death transition factor in stage \(s\) is \((1-s/m)/(1-a_su)\). Clearing \(b+s\) times the row's denominator gives
\[
 [\lambda_s+l(v-r_s)]q_{s,l}
  =(1-l/s)\lambda_s q_{s-1,l}+r_s l q_{s,l-1}.                         \tag{2}
\]
An absent old degree \(s\) has coefficient zero.

For \(0\le d\le s\) set \(Z_{s,d}=\sum_{l=0}^d\binom dl q_{s,l}\), so that \(Z_{s,0}=1\) and \(F/H_k=Z_{k,k}\). Binomial translation gives exactly
\[
 [\lambda_s+d(v-r_s)]Z_{s,d}
 =\lambda_s[(1-d/s)Z_{s-1,d}+(d/s) Z_{s-1,d-1}]+v d Z_{s,d-1}.        \tag{3}
\]
Indeed \(\sum\binom dl l q_l=d(Z_d-Z_{d-1})\) and
\(\sum\binom dl l q_{l-1}=dZ_{d-1}\). The old-row mixture has coefficient \(\binom dl(1-l/s)\). The \(d=s\) boundary is well defined. The pivot is
\[
 (b+s)(1-d/m)-v(s-d).
\]
It has strictly positive real part for \(|u|<1\): at \(u=1\) this real expression is \(b(1-s/k)+d(n/k-(b+s)/m)\ge0\), with strict positivity if \(s=d\ge1\). For \(s>d\) the interior of the disk makes the bound strict.

At time \(t\), let \(s\) count labels with \(U_i>t\), and \(d\) count labels with \(L_i>t\). A \(U\)-exit occurs at total rate \(\lambda_s\), removing a uniform live label. It removes a doubly live label with probability \(d/s\). An additional doubly live label expires at total rate \(vd\) through its \(V\)-clock. The instantaneous reward is \(r_s d\). The positive discounted pivots ensure finite exponential reward by elementary backward induction on \(s+d\). Conditioning on the first event gives (3), with value one when \(d=0\). The total accumulated reward is exactly the exponent in (1) by integrating \((b+s(t))d(t)/m\).

At \(u=0\) use \(V_i=\infty\). The exponent is \(\sum_s (b+s)s\,\Delta_s/m\) with independent \(\Delta_s\sim\mathrm{Exp}(b+s)\); (1) gives \(F(0)=1\) directly.

## One common cutoff

The joint labelled density of \(U\), by sorting coordinates, is
\[
 \frac1{k!}\prod_{s=1}^k\lambda_s\,
       \exp\{-h\sum_{i=1}^k U_i-b\max_i U_i\}.
\]
For \(b>0\), insert \(e^{-b\max U}=\int_{\max U}^\infty b e^{-bT}\,dT\). Conditional on \(T\), the \(U_i\) are iid on \([0,T]\) with density \(e^{-h t}/\int_0^T e^{-h x}dx\). The mixing density of \(T\) is proportional to \(b e^{-bT}(\int_0^T e^{-h x}dx)^k\). This remains a finite positive density for \(h\le0\) because \(b+kh>0\), interpreting the integral by continuity at \(h=0\). For \(b=0\) one has \(h=1-u>0\), and the \(U_i\) are simply iid exponentials of rate \(h\).

Formula (1) identifies the normalized transform exactly. Its integrand is positive for real \(0<u<1\); zero-freeness for all complex \(|u|<1\) does not follow from the representation alone.
