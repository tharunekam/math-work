# A Poisson immigration limit in a growing neighborhood of the first pole

Fix \(0<B_0\le B_1<\infty\) and \(\eta_0>0\). Consider integer boards with
\[
 B=(n-k)/k\in[B_0,B_1],\qquad \eta=1-n/m\ge\eta_0.
\]
Put \(A=n(1-u)\), \(c=1+B\), \(\tau=k/m\), \(\theta=n/m\),
\(\omega=c-\theta=B+\eta\), \(v=c-A/k\), \(w=\omega-A/k\), and \(z_0=v/w\). Use the no-death normalization \(H_0=\prod_s(1-s/m)/(1-A_su)\) of [the reverse-count cap](REVERSE_COUNT_FIRST_POLE_CAP.md), where \(A_s=ns/[k(n-k+s)]\). Then there are constants \(\kappa,\gamma,C>0\) depending only on the three fixed bounds such that, uniformly for sufficiently large \(k\),
\[
 \Re A\ge0,\quad |A|\le\kappa\log k
 \quad\Longrightarrow\quad
 \left|\frac{F}{H_0z_0^k}-\exp\{A L(B,\tau)\}\right|
     \le C e^{C|A|} k^{-\gamma},\qquad P(u)\ne0.                  \tag{1}
\]
Here \(P\) is the natural physical numerator. The explicit real quantity \(L\le0\) below is uniformly bounded. In particular the half-disk about the first pole has radius \(\kappa\log(k)/n\); the part within \(|u|<1\) is a region for the literal physical transform. At fixed \(A\) this also gives the limiting normalized profile with its complete dependence on the complex argument. The theorem concerns aspect ratios with a positive shorter-side surplus fraction and a positive difference between the sides.

## Finite normalized process

Start \(k\) U labels. Write \(e=k-s\) for the count of expired U labels. The next U expiry is uniform among the remaining labels with total complex rate
\[
 \lambda_e=A+Be-Ae/k,\qquad 0\le e<k
\]
and there are no U events after \(e=k\). Independently give each label a V lifetime of rate \(w\); \(d(t)\) counts surviving U labels with a surviving V. Calling the U event times \(t_j\) and the V lifetime of the label expired at \(t_j\) by \(V_j\), define
\[
 W_{k,T}=\prod_{t_j\le T}(w/v)^{1_{\{V_j>t_j\}}}
     \exp\left[-\tau\int_0^T e(t)d(t)/k\,dt\right].                  \tag{2}
\]
Uniformly permuting iid V labels lets us use the fixed expiry order \(j=1,2,\ldots\). For real \(A\ge0\) in the stated window these are positive intensities. For complex parameters the expectation throughout means integration of the explicit holding densities, with the survival factor for the last unfinished hold. V lifetimes use density \(w e^{-wt}\) on the positive axis. Write \(R_{k,T}\) for this expectation. For \(K=\max(1,|A|)\le 1+\log k\), sufficiently large \(k\) has \(\Re w>0\) and \(|w/v|\le1\).

The first-event generator for (2) has three jump coefficients \(\lambda_e(1-d/s),\lambda_e(d/s)(w/v),wd\), and diagonal \(-D=-\lambda_e-d(w+e/m)\). It is zero on the constant value at \(d=0\). The positive real parts of the \(d>0\) pivots and triangularity imply that \(R_{k,T}\) tends as \(T\to\infty\) to the stationary solution \(R_k=F/(H_0z_0^k)\) from the reverse-count cap. Equivalently, the finite matrix semigroup applied to the constant one has derivative equal to that same semigroup applied to
\[
 h=-ed/m-\lambda_e(d/s)\theta/v,                                   \tag{3}
\]
with \(h=0\) at \(s=0\) or \(d=0\).

For the absolute value estimates, the first U survival has modulus at most one and its first jump has absolute density at most \(K\,dt\). After this first jump, use real rates \(\Re\lambda_e\ge Be\) at all nonabsorbing \(e\ge1\). Each count is visited only once. Thus the path density, including its last survival, has modulus at most the corresponding real density times
\[
 \prod_{e\ge1}\left(1+\frac{K^2}{B_0^2e^2}\right)^{1/2}\le e^{C K}.  \tag{4}
\]
The bound follows by comparison of the sum of decreasing logarithms to the integral on \((0,\infty)\), which is finite after scaling by \(K/B_0\). It also applies to the infinite complex birth process of rates \(A+Be\). Either real comparison birth chain started at one at time \(r\) has mean count at time \(t\) at most \((1+K/B_0)e^{B(t-r)}\) by its drift inequality. Consequently the absolute U-path mass through \(t\) is at most \(e^{CK}(1+Kt)\), and the absolute integrals of \(e(t)\) and of \(|\lambda_e|1_{e<k}\) are each at most \(C e^{C K}(1+K)^2 e^{Bt}\). This uses \(\int_0^t e^{B(t-r)}dr\le e^{Bt}/B_0\), and includes the history with no first event.

For the tail of the true finite process use real comparison V lifetimes of rate \(\Re w\). Their joint density incurs at most \((|w|/\Re w)^k\le e^{C K^2/k}\) in absolute value. The absolute value of (2) is at most one. Conditional on the U history under these real V lifetimes, \(d(t)\) is binomial with \(s(t)\) trials and success probability \(e^{-(\Re w)t}\). Formula (3), the preceding U bounds, and \(\Re w-B\ge\eta_0/2\) imply
\[
 |R_k-R_{k,T}|\le C e^{C K}(1+K)^2e^{-\eta_0 T/2}.                 \tag{5}
\]
Indeed integrate the bound for the semigroup applied to \(h\) from \(T\) to infinity. The loss from imaginary U rates is paid once for each distinct count in (4), uniformly in elapsed time.

## Exact scalar integral for the immigration limit

Give the infinite U process rate \(A+Be\) at count \(e\). For real \(A\ge0\), this is a Poisson immigration process of rate \(A\) in which each individual already born independently produces offspring at rate \(B\) and persists. Write \(I_T(A)\) for the expectation of
\[
 G_T=\prod_{t_j\le T}(1-\tau e^{-\omega t_j})
       \exp\left[-\tau\int_0^T e(t)e^{-\omega t}\,dt\right].
\]
Every individual contributes \(\int_{t_j}^T e^{-\omega t}dt\) to the last integral. Thus this observable is exactly \(\prod_{t_j\le T}g_T(t_j)\), where
\[
 g_T(t)=(1-\tau e^{-\omega t})
     \exp[-(\tau/\omega)(e^{-\omega t}-e^{-\omega T})],\qquad
 g(t)=(1-\tau e^{-\omega t})\exp[-(\tau/\omega)e^{-\omega t}].
\]
On a history with \(j\) births, the product of all holding survival factors through \(T\), including the one after the final birth, is \(\exp[-AT-B\sum_{j:t_j\le T}(T-t_j)]\). Multiplying by the birth rates and integrating the \(j\) ordered event times therefore gives
\[
 I_T(A)=e^{-AT}\sum_{j=0}^\infty
  \frac{(A/B)^{\overline j}}{j!}
       \left[Be^{-BT}\int_0^T e^{Bt}g_T(t)\,dt\right]^j.
\]
The superscript denotes the rising factorial. The quantity in square brackets lies in \([0,1-e^{-BT}]\), so the binomial series converges absolutely for every complex \(A\). With real logarithms of positive quantities this proves
\[
 I_T(A)=\exp(A L_T),\qquad
 L_T=-\frac1B\log\left[1+B\int_0^T e^{Bt}(1-g_T(t))dt\right],
\]
directly for the complex holding densities as well. In particular the arbitrary number of U events has been summed, including all their offspring.

The explicit infinite-time scalar is
\[
 \boxed{\displaystyle
 L(B,\tau)=-\frac1B\log\left[1+B\int_0^\infty e^{Bt}
   \left(1-(1-\tau e^{-\omega t})e^{-(\tau/\omega)e^{-\omega t}}\right)dt\right].}
\]
Since \(0\le1-g(t)\le C e^{-\omega t}\) and \(\omega-B\ge\eta_0\), \(L\) is real, nonpositive, and uniformly bounded. For \(0\le t\le T\) we have \(0\le g_T(t)-g(t)\le C e^{-\omega T}\). In the two real logarithms this costs at most \(Ce^{-\omega T}\int_0^T e^{Bt}dt\), and the omitted tail costs at most \(C\int_T^\infty e^{(B-\omega)t}dt\). Hence \(|L-L_T|\le C e^{-\eta_0T}\). As \(L,L_T\le0\) and \(\Re A\ge0\), we obtain
\[
                  |I_T(A)-e^{A L}|\le CK e^{-\eta_0 T}.                 \tag{6}
\]

## Quantitative comparison on a finite time interval

Choose \(T=\log(k)/[16(1+B_1)]\), \(M=\lfloor k^{1/4}\rfloor\). Under either U process, the absolute mass of paths with \(e(T)>M\) is at most
\[
 C e^{CK}(1+K)^2(1+T)e^{BT}/M.                                         \tag{7}
\]
Indeed after the first event use (4) and the real first-moment bound, then Markov's inequality. The absolute V integration on the finite side adds only \(e^{CK^2/k}\).

On histories with \(e(T)\le M\) the ratio of the finite to the infinite U densities differs from one by at most \(C K M(T+1)/k\). The very first rate agrees. At each visited \(e\ge1\) the jump-rate ratio differs from one by at most \(K/(kB_0)\), and the exponential for the difference of holding rates is \(\exp[(A/k)\int_0^T e(t)dt]\). The elementary bound \(e^x-1\le2x\) for small \(x\ge0\) applies uniformly here. When \(A=0\) only the empty history contributes.

For any fixed such U history, compare the V integral to iid real exponentials of rate \(\omega\). The product likelihood \(D_V\) of the complex densities relative to these real densities has mean one and
\[
 \mathbb E_\omega |D_V|^2
 =\left(\frac{|w|^2}{\omega(2\Re w-\omega)}\right)^k
 =\left(1+\frac{|w-\omega|^2}{\omega(2\Re w-\omega)}\right)^k
 \le e^{C K^2/k}.
\]
Thus (2), which has modulus at most one, suffers error at most \(C K/\sqrt{k}\) by Cauchy–Schwarz. Replacing \(w/v\) by \(1-\tau\) in its marked factors costs at most \(CKM/k\). Under the real V law,
\(\mathbb E|d(t)/k-e^{-\omega t}|\le e(t)/k+1/(2\sqrt{k})\) by the binomial variance and the missing U labels. Replacing the density inside the real negative exponential in (2) therefore costs at most
\[
                       C T(M^2/k+M/\sqrt{k}).
\]
After this replacement the expectation of the marked product factors over the distinct V labels, giving exactly \(\prod_{t_j\le T}(1-\tau e^{-\omega t_j})\). The comparison integrand thus becomes \(G_T\).

Integrate these errors against the U mass \(e^{CK}(1+KT)\), include (7) for the two omitted sets of histories, and use (5) and (6). Since \(e^{BT}\le k^{1/16}\), there is \(\gamma>0\) depending only on the three aspect bounds such that
\[
              |R_k-e^{A L(B,\tau)}|\le C e^{C K} k^{-\gamma}
\]
whenever \(K\le 1+\log k\), for all sufficiently large \(k\). All powers of \(K\) are absorbed into \(e^{CK}\), and the fixed powers of \(1+T\) are absorbed by decreasing \(\gamma\). From the uniform bound \(|L|\le C_1\) we have \(|e^{AL}|\ge e^{-C_1 K}\). Taking \(\kappa>0\) sufficiently small proves \(R_k\ne0\) throughout (1). The omitted physical denominator factors with \(d>0\) are positive-real-scaled \(D=\lambda_e+d(w+e/m)\), which has positive real part on this region; the \(d=0\) factors cancel against \(H_0\). This proves the natural numerator assertion, including \(A=0\).
