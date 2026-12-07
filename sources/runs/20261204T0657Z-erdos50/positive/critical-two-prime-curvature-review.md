# Independent review of the two-prime curvature bound

Fix an interior point \(x\), constants \(\eta>0\) and \(0<\varepsilon<1/2\), and \(h=\eta/P^2\). Uniformly for \(P^{1/2+\varepsilon}\le T\le P\), a fixed \(v\in[0,1]\) gives at most
\[
 O_{x,\eta,\varepsilon}\!\left(\frac{T^2}{P\log^2P}\right)
\]
ordered prime pairs \(T<p\le2T,\ P<q\le2P\) with \(|v(1-1/p)(1-1/q)-x|\le h\). The constants can depend on the displayed fixed parameters. This is a paper argument.

## The interval used for discrepancy

If a pair exists then \(v-x\asymp_x 1/T\). Put \(A=v/(v-x)\) and \(L=T^2/P\). For each eligible \(p\), set \(w=v(1-1/p)\). Then \(w-x=w/q+O(h)\asymp_x P^{-1}\), and
\[
 f(p)=\frac{w}{w-x}= A+\frac{A(A-1)}{p-A},\qquad |q-f(p)|\ll_x\eta .
\]
Also \(p-A=p(w-x)/(v-x)\asymp_x L\). Take a fixed positive \(H=C_x\eta\) strictly larger than the actual error bound. All eligible pairs occur in the half-open strip \(-H\le q-f(p)<H\) on the **entire** interval \(I=[A+c_xL,A+C_xL]\), with fixed \(0<c_x<C_x\). Enlarge to this interval before counting. Its length is comparable to \(L\) even when very few eligible \(p\)'s meet the original dyadic endpoints. For \(t\in I\), \(|f^{(k)}(t)|=k! A(A-1)/(t-A)^{k+1}\asymp_{k,x} PL^{-k}\) for each fixed \(k\).

## A uniform power saving with explicit order of choices

Set \(a=\min(\varepsilon/4,1/16)\), \(k=\lceil4/\varepsilon\rceil\) and \(B=k(k-1)\). First handle **all** integer divisors \(d,e\le P^a\) and harmonics \(1\le j\le P^a\). Translate the integers with \(dn\in I\) to an interval of length \(M\asymp_x L/d\). Shifting the endpoints by at most one stays at distance comparable to \(L\) from the pole since \(d=o(L)\). For sufficiently large \(P\), \(P^\varepsilon\le M\le P^2\). The phase \(j f(dn)/e\) has constant-sign \(k\)-th derivative with magnitude comparable to \(\lambda=(jP/e)M^{-k}\).

In Heath-Brown's Theorem 1 the three terms in the bound for the exponential sum divided by \(M^{1+\nu}\) are bounded by a constant times
\[
 \lambda^{1/B},\qquad M^{-1/B},\qquad (M^k\lambda)^{-2/(kB)} .
\]
Use the negative phase if needed. Here \(\lambda\le P^{-2}\) for all sufficiently large \(P\), \(M^{-1}\le P^{-\varepsilon}\), and \(M^k\lambda=jP/e\ge P^{1-a}\). Let \(s=\min(1,\varepsilon,1/k)/(8B)\). These terms are all \(O(P^{-8s})\). Setting \(\nu=s\) absorbs \(M^\nu\le P^{2s}\), leaving an exponential-sum bound \(O_{x,\varepsilon}(M P^{-6s})\). All constants here are independent of \(d,e,j,T,v\). [Heath-Brown, Theorem 1](https://arxiv.org/pdf/1601.04493)

For each \(p=dn\), the number of \(e\)-multiples in the half-open strip is a periodic interval-count function of \(f(dn)/e\). It equals an integer constant plus the indicator of a circular interval, with mean exactly \(2H/e\). The half-open choice deals with endpoints and exact residues. Erdős–Turán with \(J=\lfloor P^a\rfloor\) gives an absolute counting error \(O(M(P^{-a}+P^{-6s}\log P))\). Replacing the number of integers in the interval by \(|I|/d\) adds \(O_H(1)\). Thus the number satisfying \(d\mid p, e\mid q\) in the enlarged strip is
\[
  \frac{2H|I|}{de}+O_{x,\eta,\varepsilon}(L P^{-\theta}),\qquad
  \theta=\min(a/2,3s)>0 .
\]
The absolute error does not require \(H/e\) to exceed the discrepancy. The sieve sums **absolute errors** below.

Only now set \(u=\min(a/4,\theta/10)\) and \(z=P^u\). Apply the classical one-dimensional Selberg upper-bound square independently to each coordinate, using the optimal divisor coefficients supported on squarefree \(m\le z\), with \(\lambda_1=1\) and \(|\lambda_m|\le1\). For squarefree \(d\), the optimal coefficient has magnitude \((d/\varphi(d))G_d(z/d)/G(z)\), where \(G_d\) restricts the sum to integers coprime to \(d\). Summing the terms of \(G(z)\) with index \(mn\), \(m\mid d\), \(n\le z/d\) and \((n,d)=1\), proves the coefficient bound since \(\sum_{m\mid d}1/\varphi(m)=d/\varphi(d)\). Each target prime exceeds \(z\). The two quadratic main terms each equal \(1/G(z)\), where \(G(z)=\sum_{m\le z}\mu^2(m)/\varphi(m)\gg\log z\). After expanding both squares, the two lcm moduli are at most \(z^2\le P^a\). There are at most \(z^4\) ordered quadruples of coefficients, hence total absolute error \(\ll L P^{-\theta+4u}\le L P^{-3\theta/5}\). The main term is \(2H|I|/G(z)^2\ll_{x,\eta,\varepsilon}L/(\log P)^2\). Both Selberg sums use the same integer sequence of all lattice points in the enlarged strip. Discarding the original dyadic cutoffs enlarges the positive upper-bound count. No primorial limit is necessary.

## What the conditional estimate gives

In the independent Bernoulli prime model, put \(A_h=\{|X-x|\le h\}\). Delete two distinct marked primes and multiply by the exact insertion odds \(1/((p-1)(q-1))\). Drop the two absence indicators only after expressing the event in the deleted configuration. The unmodified integration variable \(v=X\) then has the original law, and every eligible \(v\) satisfies \(|v-x|\ll_x 1/T\). If the measure has finite upper symmetric density at \(x\), its mass in this interval is \(O_x(1/T)\), with the density bound included in the constant. Thus the expected number of ordered distinct selected pairs on \(A_h\), in the specified dyadic shells, is
\[
 \ll \frac{1}{T}\frac{1}{TP}\frac{T^2/P}{\log^2P}
 = O_{x,\eta,\varepsilon}\!\left(\frac{h}{\log^2P}\right).
\]
It is safe to count the diagonal in the upper-bound sieve and omit it in deletion. Summing over the \(O(\log P)\) dyadic choices for \(T\) gives \(O(h/\log P)=o(h)\) for this **one specified** large-prime shell \((P,2P]\). For a positive finite tangent this gives vanishing conditional probability of the corresponding marked-pair event. No lower bound for that event has been established. Allowing a second independent summation over \(O(\log P)\) large-prime shells at the same target width would require another estimate.
