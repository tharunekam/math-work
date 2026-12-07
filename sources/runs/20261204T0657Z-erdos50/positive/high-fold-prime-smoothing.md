# Exponential moments of the conditional prime count above every fixed power

**Paper-level estimate.** Independent review checked the one-dimensional sieve, the uniformity in the number of marks, the signed continuous main term, the factorial-moment summation, and the finite-band combination.

Let \(0<x<1\). Write \(X=\prod_p(1-1/p)^{B_p}\), where the bits are independent with means \(1/p\). Suppose \(\mathbb P(|X-x|\le r)\le D r\) for all small \(r>0\), and enlarge \(D\) so that the bound holds for all \(r>0\). Put \(h=1/Z\), \(E=\{|X-x|\le h\}\). For every fixed \(0<a<1\) and \(s>0\),
\[
 \mathbb E\left[{\bf1}_E\exp\left(s\sum_{Z^a<p\le Z} B_p\right)\right]\ll_{a,s,x,D}h. \tag{1}
\]
In particular, if \(F'(x)>0\) is finite, the corresponding conditional exponential moments stay bounded. The earlier one-prime argument gave this for \(a>1/2\). Here many marked primes are counted simultaneously, permitting every fixed positive \(a\). The constants deteriorate as \(a\) decreases and this result gives no Poisson asymptotic.

## A uniform sieve for many inserted prime factors

Write \(w(t)=\log(t/(t-1))\) and \(e(t)=\exp(2\pi i t)\). Fix \(B>1\). We first show that for some constants \(C,K_0\) depending on \(B\) and the fixed window multiplier \(C_x\), all \(K\ge K_0\), sufficiently large \(T\) independently of \(K\), \(T=\min_i T_i\), \(\max_i T_i\le T^{17/16}\), and \(T^{-B}\le h\le T^{-1}\), one has uniformly in the centre \(u\)
\[
 \#\left\{p_i\in(T_i,2T_i]\text{ prime}:
   \left|\sum_{i=1}^K w(p_i)-u\right|\le C_x h\right\}
 \ll_{B,x} h T (K+1)
 \left(\frac C{\log T}\right)^K\prod_i T_i . \tag{2}
\]
All tuples are ordered and repeated prime values may be counted on the left. The positive constant \(C_x\) in the window can be any fixed one; constants in the proof may depend on it.

Use the real Selberg weights \(\lambda_d\) of [the two-prime sieve](critical-two-prime-curvature.md) with \(z=T^\theta\), \(G=\sum_{r\le z}\mu(r)^2/\varphi(r)\gg_\theta\log T\) and \(\lambda_1=1\), \(|\lambda_d|\le z\). We also use \(G\ll\log z\), which follows by expanding \(r/\varphi(r)=\sum_{d\mid r}\mu^2(d)/\varphi(d)\) and summing over \(r\le z\) with \(1/r\); the series \(\sum_d\mu^2(d)/(d\varphi(d))\) converges by its Euler product. Thus \(W(n)=(\sum_{d\mid n}\lambda_d)^2\) majorizes the prime indicator on each interval. Put
\[
 S_i(\xi)=\sum_{T_i<n\le2T_i}W(n)e(\xi w(n)),\qquad
 I_i(\xi)=\int_{T_i}^{2T_i}e(\xi w(t))\,dt .
\]
All choices of parameters below depend on \(B\) and do not depend on \(K\).

**Low frequencies.** Set \(V=T^{5/4}\). Expanding the two sieve weights and applying elementary sum–integral comparison on multiples of \([d,e]\) gives
\[
 S_i(\xi)=I_i(\xi)/G+O\bigl(z^4(1+|\xi|/T_i)\bigr). \tag{3}
\]
In fact the variation of the phase exponential is \(O(|\xi|/T_i)\), independently of the progression modulus, and \(\sum_{d,e}\lambda_d\lambda_e/[d,e]=1/G\). Choose \(\theta\le1/100\), to be decreased below. For \(|\xi|\le V\) the absolute error is \(O(T^{0.29})\), at most \((T_i/G)T^{-3/5}\) for large \(T\). Consequently both \(|S_i|\) and \(|I_i/G|\) are at most \(2T_i/G\) there. Telescoping the product in (3) shows that replacing \(\prod S_i\) by \(\prod I_i/G^K\) costs at most
\[
 K(2/G)^K T^{-3/5}\prod_i T_i
\]
pointwise. Even after integration over the full low-frequency interval of length \(2V\), this is \(O(K(2/G)^K T\prod_i T_i)\).

**High frequencies.** For \(V\le|\xi|\le C_x'/h\), one has \(|\xi|/T_i\gg T^{3/16}\) and \(|\xi|/T_i\ll_{x}T^B\). Each progression sum after expanding \(W\), on writing \(n=\ell j\), has \(N\asymp T_i/\ell\) terms with \(\ell\le z^2\). The absolute \(r\)-th derivative in \(j\) of its phase is comparable to
\[
 \Lambda=(|\xi|/T_i)N^{-r},
\]
with fixed sign. Indeed \(w(t)=\int_0^1(t-v)^{-1}\,dv\). Choose an integer \(r>4(B+2)\). Uniformly for every initial \(\theta\le1/100\), \(N\gg T^{0.98}\), \(\Lambda\ll T^{-1}\), and \(N^r\Lambda\gg T^{3/16}\). Heath-Brown's derivative estimate gives \(O_{B,x}(N T^{-c_0})\) for each progression for some fixed \(c_0=c_0(B)>0\). Its three power-saving factors are \(\Lambda^{1/[r(r-1)]}\), \(N^{-1/[r(r-1)]}\) and \((N^r\Lambda)^{-2/[r^2(r-1)]}\); take its auxiliary \(N^\varepsilon\) sufficiently small. Complex conjugation covers negative derivative. [Primary source, Theorem 1](https://arxiv.org/pdf/1601.04493).

Now take \(0<\theta<\min(1/100,c_0/16)\). The total absolute sieve coefficient is at most \(z^4\). Thus for some \(\sigma>0\) independent of \(K\),
\[
 |S_i(\xi)|\le (C/G)T_i T^{-\sigma}
 \quad (V\le|\xi|\le C_x'/h).
\]
Choose \(K_0\ge2\) with \(K_0\sigma>B+2\). Integration of the product on this remaining interval, of length \(O(T^B)\), is \(O((C/G)^K T\prod_i T_i)\) for every \(K\ge K_0\).

**Returning to the window.** Use a nonnegative majorant \(\Psi_h(s)=C_1(\sin(\pi s/(C_2h))/(\pi s/(C_2h)))^2\), with fixed \(C_1,C_2\) chosen so that it is at least one for \(|s|\le C_xh\). Its Fourier transform is bounded by \(O_x(h)\) and supported in \([-C_x'/h,C_x'/h]\), and its integral is \(O_x(h)\). Fourier inversion gives the majorant sum with integrand \(\widehat\Psi_h(\xi)e(-u\xi)\prod_i S_i(\xi)\), up to the immaterial Fourier sign convention. The preceding errors therefore acquire the factor \(h\).

To extend the low-frequency continuous main term to its whole Fourier integral, use \(|I_i(\xi)|\ll T_i\min(1,T_i/|\xi|)\), by integration by parts. Beyond \(V\), take the two decay factors belonging to the smallest scale and any other scale. Integration there costs at most \(C^K(\prod_i T_i)T(\max T_i)/V\). After Fourier inversion the full continuous main is the integral of \(\Psi_h(\sum_i w(t_i)-u)\) over the box, divided by \(G^K\). In the coordinate with \(T_i=T\), change variable by \(w\); its inverse derivative is \(O(T^2)\). Integrating the other coordinates trivially gives \(O(hT\prod_i T_i/G^K)\). Combining the bounds proves (2). In particular there is no \(\log(T_2/T_1)\) loss from integrating the absolute Fourier transform of a single smallest-scale factor.

## Deletion and summation

Partition \([a,1]\) into finitely many exponent intervals \([b,c]\) with \(c/b<1+1/32\). Let \(N\) count the marks in \((Z^b,Z^c]\) for one such interval. Subdivide the prime range into \(O_a(\log Z)\) dyadic blocks, enlarging the two endpoint blocks if needed. Their lower endpoints satisfy \(T\gg Z^a\), \(\max T_i\le T^{17/16}\) in any tuple for all large \(Z\), and \(h\ge T^{-B}\) for e.g. \(B=2/a\). Also \(T\le Z\).

For ordered distinct primes in a tuple, delete every mark using the Bernoulli identity. Drop the absence factors; their remaining insertion odds multiply to at most \(2^K/\prod T_i\). At a common remaining value \(v=X\), eligibility implies \(v\prod_i (1-1/p_i)\in[x-h,x+h]\), hence \(|\sum_i w(p_i)-\log(v/x)|\le C_x h\) and \(|v-x|\le h+K/T\). This last window has prior probability at most \(D(K+1)/T\); the bound remains valid if the right side exceeds one. Apply (2) before integrating to obtain, for the given ordered box of dyadic scales, an upper bound
\[
 C_{a,x,D}\,h(K+1)^2(C_a/\log Z)^K .
\]
There are at most \((C_a'\log Z)^K\) such ordered boxes. Thus
\[
 \mathbb E[\mathbf1_E (N)_K]\le C_{a,x,D}\,h(K+1)^2 C_{a,x}^K
 \qquad(K\ge K_0)
\]
for all sufficiently large \(Z\) independently of \(K\), where \((N)_K=N(N-1)\cdots(N-K+1)\). For each smaller order use \((N)_j\ll_{K_0}1+(N)_{K_0}\) and \(\mathbb P(E)\ll h\). The factorial-moment expansion of \(e^{sN}\) now converges to an upper bound \(O_{a,s,x,D}(h)\) on the restricted expectation. For the finite union of exponent bands, convexity gives \(e^{s\sum_j N_j}\le J^{-1}\sum_j e^{sJ N_j}\) when there are \(J\) bands. This proves (1).

Combining with [the deterministic prime-count barrier](../negative/prime-count-barrier.md) and [the tail bound at cutoff \(Z\)](../negative/local-tail-depletion.md), a positive-derivative centre must therefore have, in the conditional laws given \(E\), at least \((1/\log 2-o_{\Pr}(1))\log\log Z\) selected primes below \(Z^a\) for *every fixed* \(a>0\). The proof gives no useful uniformity down to a cutoff tending to zero in logarithmic exponent and does not exclude such exceptional conditional patterns.
