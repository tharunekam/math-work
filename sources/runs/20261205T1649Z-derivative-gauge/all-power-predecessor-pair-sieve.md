# The paired inverse-prime upper sieve for every positive-power preceding offset

Let \(q\) be real and large, \(0<\theta_0<\theta_1<1\) fixed, \(q^{\theta_0}\ll U\ll q^{\theta_1}\), and
\[
 f(n)=q+\frac{q(q-1)}{n-q}.
\]
There exists \(c=c(\theta_0,\theta_1)>0\) such that whenever \(\ell\ge q^{-c}\),
\[
 \#\{n,t\text{ prime}: U<n-q\le2U,\ |t-f(n)|\le\ell,\ 
               t\asymp q^2/U\}
       \ \ll_{\theta_0,\theta_1} \ell U/(\log q)^2 .                 \tag{1}
\]
The restriction \(\theta_0>1/2\) in paired-sibling-prime-sieve.md can therefore be removed. That argument used the third derivative; a higher fixed order covers intervals \(U\) at any prescribed positive power.

Choose \(k=\lceil4/\theta_0\rceil\), \(D=2^k\), and \(0<\rho<\min(\theta_0/4,1/[4(k+1)])\). For divisors \(d,e\le q^\rho\) and an integer frequency \(1\le j\le q^\rho\), take \(n=dv\), \(N=U/d\), \(g(v)=j f(dv)/e\). On the interval of length \(N\), \(|g^{(k)}|\) lies between \(\lambda\) and \(O_k(\lambda)\), with constant sign and
\[
 \lambda\asymp_k j q^2d^k/(eU^{k+1}).
\]
Uniformly \(N\gg q^{\theta_0-\rho}\), \(\lambda\ll_k q^{-1}\), and \(\lambda N^k\gg_k q^{2-\theta_1-\rho}\gg q^{1/2}\). The \(k\)-th derivative estimate bounds the normalized exponential sum by
\[
 O_k\!\left(\max\{N^{-2/D},\lambda^{1/(D-2)},(\lambda N^k)^{-2/D}\}\right)
 \ll q^{-\sigma}
\]
for some \(\sigma>0\) depending only on the fixed exponent bounds. One reference is J. Arias de Reyna, *Explicit van der Corput’s d-th derivative estimate*, Theorem 11, [arXiv:2407.02094](https://arxiv.org/abs/2407.02094). Erdős–Turán with this frequency range gives discrepancy \(O(q^{-\tau})\) for the fractional parts \(f(dv)/e\), after taking any sufficiently small fixed \(0<\tau<\min(\rho,\sigma)\).

Let \(A_{d,e}\) count integer pairs in the strip with \(d\mid n,e\mid t\), dropping the outer size restriction on \(t\). The count of integers \(t/e\) in an interval of length \(2\ell/e\) is a constant integer plus an interval indicator in the fractional part of \(f(dv)/e\), with mean \(2\ell/e\); at closed endpoints discrepancy controls a possible point mass. Thus
\[
 A_{d,e}=\frac{2\ell U}{de}
             +O\big((U/d)q^{-\tau}+\ell/e+q^{-\tau}\big).            \tag{2}
\]
In \(U/d\gg1\), the last error is already absorbed. Fixed constant multiples in the \(U\) bounds affect only constants and the onset. The sign of the derivative is harmless by conjugation.

Set \(Z=q^\eta\) for \(0<\eta<\min(\rho/4,\tau/32,\theta_0/32)\). Use the two independent Selberg square upper weights from paired-sibling-prime-sieve.md, each supported on divisors \(\le Z\), with \(\lambda_1=1,\ |\lambda_d|\le d\), and \(\sum_{a,b\le Z}\lambda_a\lambda_b/[a,b]=1/G,\ G=\sum_{r\le Z}\mu^2(r)/\varphi(r)\gg\log Z\). Both primes counted in (1) exceed \(Z\). Expanding the weights and applying (2) to the least common multiples \(\le Z^2\) yields
\[
 {2\ell U\over G^2}+
 O\!\left(Z^8(Uq^{-\tau}+\ell)\right).
\]
Taking \(c=\tau/4\) makes the error \(o(\ell U/\log^2 q)\). This proves (1). The positive power \(c\) depends on \(\theta_0\); it need not remain bounded away from zero as \(\theta_0\downarrow0\).

## Contribution at the terminal scale

Use \(h=x/H,\ P=H^3\), and the prefix parent weights and last two ordered prime insertions of paired-sibling-prime-sieve.md. At an ordinary finite positive derivative point \(x\), suppose that the first insertion has offset \(q^{\theta_0}\le p_1-q\le q^{\theta_1}\). Among the two closest primes, one on each side of \(y=f(p_1)\), the whole contribution to \([x-h,x+h]\) with \(y\ge H^{1/2-\epsilon}\) is
\[
 O_{x,d,\theta_0,\theta_1}\!\left(
 h\big(\epsilon+\log\log H/\log H\big)\right)
\]
for \(0\le\epsilon\le\epsilon_0(\theta_0,\theta_1)\), uniformly in \(\epsilon\).

Indeed dyadically \(q\asymp Q,\ p_1-q\asymp U,\ y\asymp Y=Q^2/U\). The parent weights in a \(Q\)-bin sum to \(O_x(1/Q)\) by bounded upper density; the two prime odds are \(O(1/(QY))\). In \(H^{1/2-\epsilon}\ll Y\ll\sqrt H\log H\), the final hit requires \(|p_2-f(p_1)|\ll Y^2/H\). By choosing \(\epsilon_0<\min(\theta_0/8,c/16)\) we have \(Q\gg H^{1/4}\) and \(Y^2/H\gg q^{-c}\). Estimate (1) gives \(O(h/\log^2 H)\) per joint dyad. Each \(Q\) has \(O(1+\epsilon\log H+\log\log H)\) relevant \(U\)-dyads and there are \(O(\log H)\) possible \(Q\)-dyads. For \(Y>\sqrt H\log H\), the two chosen neighbors have size comparable to \(Y\). The first band has \(O(U/\log Q)\) possibilities by Brun–Titchmarsh since \(\theta_0>0\) is fixed. The contribution per joint bin is \(O(1/(Y^2\log Q))\); summing geometrically over \(U\), then over \(Q\), gives \(O(h/\log^2 H)\). These are the original positive-weight summations; (1) is the only place previously requiring a half-power preceding offset.

The estimate applies to a specified last-two-prime pattern. If the final offset is polynomially subunit with exponent beyond \(c\), or the preceding offset has no positive-power width, the estimate does not bound the corresponding terms. In particular it does not imply the full weighted upper comparison sought in real-successor-prime-excess.md.
