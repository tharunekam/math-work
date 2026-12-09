# A critical first-pole profile on genuinely balanced nonsaturated boards

Consider equal integer side lengths \(m=n>k\), put \(\tau=k/n,\ \beta=1-\tau,\ u=kz/(mn),\ \delta=1-u\), and suppose \(0<\tau_0\le\tau\le\tau_1<1\). Write
\[
  a=k\delta,\qquad t=\frac{a}{\beta-\delta},\qquad
  z_0=\frac{u}{\beta-\delta},\qquad
  H_0=\prod_{s=1}^k\frac{1-s/m}{1-[ns/(k(n-k+s))]u}.
\]
For each fixed \(M<\infty\) there is \(k_0(\tau_0,\tau_1,M)\) such that on all these boards of rank \(k\ge k_0\) the natural numerator is nonzero in the full half-cap
\[
                         \Re(1-u)\ge0,\qquad k|1-u|\le M.                 \tag{1}
\]
In particular this applies, for example, to the \(2k\)-by-\(2k\) board. It makes no long-side separation or large-aspect assumption. The stronger assertion is the asymptotic formula
\[
 (\log k)^t\,F/(H_0z_0^k)-(\tau/\beta)^{-t}\ \longrightarrow\ 0,           \tag{2}
\]
uniformly for \(\tau\) in the stated compact interval and \(t\) in any compact subset of \(\Re t>-1/2\). Positive real bases use their real logarithms. The rational normalization is used at candidate poles. The factor involving \(\log k\) is specific to the balanced case; the positive-gap immigration limit has a different normalization.

## Exact common cutoff and the true price variation

Use the [reverse count identity](REVERSE_COUNT_PROCESS.md), initially at real \(0<u<1\) near one. With time normalized by \(n/k\), the U rates are \(a+(\beta-\delta)e\), where \(e\) counts expired U labels. The finite comparison in [the reverse-cap proof](REVERSE_COUNT_FIRST_POLE_CAP.md) divides the reverse transform by \(z_0^k\): a U removal whose V label survives receives factor \(q=1/z_0\), V expiries now have constant rate \(\beta-\delta\), and the residual continuous killing rate is \((\tau^2/k)e d\), where \(d\) is the number alive in both coordinates. Divide all these rates by \(\beta-\delta\). U rates become exactly \(t+e\), V rates one, and
\[
 q=\frac{\beta k}{k+\tau t},\qquad
 \alpha=\frac{\tau^2}{\beta-\delta}=\frac{\tau^2(k+t)}{\beta k}.
\]
Thus the normalized transform \(R_k=F/(H_0z_0^k)\) has weight
\(q^N\exp[-\alpha\int e(y)d(y)dy/k]\), where \(N\) counts U events preceding their own V expiry. The continuous term retains the varying physical price.

Let \(G_0\sim\mathrm{Gamma}(t,1)\) and let \(G_j\) be \(G_0\) plus \(j\) independent rate-one exponentials. The ratios \(G_e/G_{e+1}\) are independent beta variables of parameters \(t+e,1\), by beta-gamma factorization inductively. Hence the ordered U times have precisely the law of \(\log(G_j/G_0)\), \(1\le j\le k\). Now \(x=G_0/G_k\) is \(\mathrm{Beta}(t,k)\). Conditional on \(x\), the intermediate \(G_j/G_k\) are the order statistics of \(k-1\) iid uniforms on \([x,1]\), because the \(k\) exponential increments have independent normalized Dirichlet spacings. Since the marked functional is invariant under simultaneous label permutations, assign the endpoint \(Y_k=1\) and take \(Y_i\) for \(i<k\) iid uniform on \([x,1]\), with \(U_i=\log(Y_i/x)\). Give all labels independent rate-one V lifetimes.

Put \(T=\log(1/x)\), \(J_k=\int_0^T e(y)d(y)dy/k\), and let
\(W_k(x,t)=\mathbb E_x[q^N e^{-\alpha J_k}]\) under these real uniforms and exponentials. The exact scalar formula is
\[
 R_k(t)=\frac1{\mathrm B(t,k)}
                   \int_0^1 x^{t-1}(1-x)^{k-1}W_k(x,t)\,dx.                  \tag{3}
\]
The expectation defining \(W_k\) uses the actual prices through \(\alpha J_k\). For bounded complex \(t\), \(k\) sufficiently large gives \(\Re\alpha>0,\ |q|\le1-c\), with \(c>0\) uniform in the aspect interval. Equality continues from real \(t>0\) first into the right half-plane locally and then into the strip below by the explicit regularization.

## The empirical loss at the critical cutoff

For \(s>0\) fixed, take \(x=s/(k\log k)\). At \(0\le y<T\) a nondistinguished label has probability \(p(y)=x(e^y-1)/(1-x)\) to have expired in U. Thus \(\mathbb E_x e(y)=(k-1)p(y)\), and given the U history, \(d(y)\) is binomial with \(k-e(y)\) trials and success probability \(e^{-y}\). We claim
\[
             J_k-k\int_0^T p(y)(1-p(y))e^{-y}dy\longrightarrow0
                         \quad\hbox{in }L^1(\mathbb P_x).                     \tag{4}
\]
Bound the mean absolute integrand difference by
\[
 e^{-y}\,[\sqrt{k p(y)}+p(y)]
       +p(y)[\sqrt{k e^{-y}}+p(y)e^{-y}].
\]
Indeed, split \(ed/k-kp(1-p)e^{-y}=(e/k-p)d+p(d-k(1-p)e^{-y})\). For the first term condition on U and use the binomial bound for \(e(y)\); for the second, the joint survival indicators of the different labels are independent, have total variance at most \(k e^{-y}\), and their mean differs from \(k(1-p)e^{-y}\) by \(p e^{-y}\). Since \(p(y)\le xe^y/(1-x)\), the integrals of the terms with square roots are \(O(\sqrt{kx})\) for \(x\le1/2\); the other two cost \(O(xT/(1-x))\). Each tends to zero. The deterministic integral in (4) is
\[
 \frac{kx}{1-x}\int_0^T(1-e^{-y})(1-p(y))dy
            =\frac{kx}{1-x}\,[T+O(1)]\ \longrightarrow\ s,
\]
using \(\int_0^T p(y)dy=O(1)\). This proves \(J_k\to s\) in \(L^1\).

Independently across labels under the conditional law, U precedes V with probability \(xT/(1-x)\) for each of the \(k-1\) uniform labels and \(x\) for the endpoint label. Hence
\[
 \mathbb E_x q^N=[1-(1-q)x]\left[1-(1-q)\frac{xT}{1-x}\right]^{k-1}.
\]
For \(\Re\alpha\ge0\), replacing \(J_k\) by \(s\) costs at most \(|\alpha|\mathbb E_x|J_k-s|\), since the mark has modulus at most one. Therefore along any \(\tau\to\tau_\infty\) in the aspect interval and bounded \(t\),
\[
             W_k(s/(k\log k),t)\longrightarrow
                         e^{-(\tau_\infty/(1-\tau_\infty))s}.                  \tag{5}
\]
Here \(1-q\to\tau_\infty\) and \(\alpha\to\tau_\infty^2/(1-\tau_\infty)\).

## Mellin continuation at the imaginary boundary

Set \(G_k(s,t)=(1-x)^{k-1}W_k(x,t)\) for \(0<s<k\log k,\ x=s/(k\log k)\), and zero beyond that interval. Uniformly on a fixed compact set of \(t\) the following estimates hold, for \(k\) large:
\[
       |G_k(s,t)-1|\le C s^{1/2}\quad(0<s\le1),\qquad
       |G_k(s,t)|\le C e^{-c\sqrt{s}}\quad(s\ge1).                           \tag{6}
\]
For the first bound, the losses from the three factors \((1-x)^{k-1},q^N,e^{-\alpha J_k}\) are at most \(kx\), \(|1-q|\mathbb E_x N\), and \(|\alpha|\mathbb E_x J_k\). Their sum is at most \(Ckx(1+T)/(1-x)\): for the last one condition on U to bound the mean integrand by \(k p(y)e^{-y}\). For \(x=s/(k\log k)\) with \(s\le1\) this gives at most \(C s[1+\log(1/s)]\). For the large-\(s\) bound use \(\mathbb E_x|q|^N\le\exp[-c(k-1)xT/(1-x)]\). If \(1\le s\le\sqrt k\), then \(T\ge\tfrac12\log k\) for large \(k\), giving exponential decay in \(s\). If \(s>\sqrt k\), use \((1-x)^{k-1}\le e^{-(k-1)x}\), and \(s/\log k\ge c\sqrt{s}\) since \(\log k<2\log s\).

Write \(D_k(t)=\Gamma(k+t)/[\Gamma(k)k^t]\), which tends to one uniformly on compact sets by the gamma-ratio asymptotic. Changing variables in (3) and subtracting the elementary Mellin transform of \(e^{-s}\) yields
\[
 (\log k)^t R_k(t)
   =D_k(t)\left[1+\frac1{\Gamma(t)}
                \int_0^\infty s^{t-1}(G_k(s,t)-e^{-s})ds\right].              \tag{7}
\]
The integral is holomorphic locally in \(\Re t>-1/2\) for all sufficiently large \(k\), by (6) and the explicit holomorphic dependence of \(q,\alpha\). Equation (7) thus gives the rational continuation, including at \(t=0\). By (5)–(6) and dominated convergence on compact subsets, the bracket tends to \((\tau_\infty/(1-\tau_\infty))^{-t}\) along every convergent sequence of aspects and \(t\)'s. The evaluation follows from the gamma integral at \(\Re t>0\) and then holomorphy. Compactness proves the uniform assertion (2).

In (1), \(t=a/(\beta-a/k)\) stays bounded and \(\Re t\ge -O_M(1/k)\), uniformly in the aspect interval. The nonzero limit in (2) has modulus bounded away from zero on that parameter set. Finally the unused physical pivots are positive-real-scaled copies of \(t+e+d(1+\alpha e/k)\), \(d\ge1\), after multiplication by the nonzero \(\beta-\delta\). Their real parts before this last multiplication are positive for large \(k\). All \(d=0\) factors cancel against \(H_0\). This proves (1) for the natural numerator, and thus for the original transform on its physical domain.
