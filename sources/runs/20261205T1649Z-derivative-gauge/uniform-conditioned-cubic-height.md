# Uniform cubic moment control in the actual conditioned Euler prefix

Let \(u_p=\log p/\log H\), \(L=\log H,\ \ell=\log L\),
\[
 N=\sum_{p\le H}B_p,\qquad Z_3=\sum_{p\le H}B_p u_p^3,\qquad
 R=\sum_{p\le H}B_p u_p=\frac{\log D_H}{L}.
\]
Use the independent Bernoulli Euler law, conditioned on \(E_H=\{Y\in y+I/H\}\) in log coordinates as in polynomial-mesoscopic-occupancy.md. Assume a finite positive ordinary derivative at \(y\). For every fixed \(s>0\),
\[
 \mathbb E[Z_3^s\mid E_H]\ll_{s,y,I}1,\qquad
 \mathbb E[R^s\mid E_H]\ll_{s,y,I}(L/\ell)^{2s/3}.                    \tag{1}
\]
These bounds include primes at exponents moving to zero with \(H\). The proof uses a uniform version of the Vinogradov estimate in place of a fixed-order derivative estimate. It gives a quantitative improvement in prefix height while leaving open bounded height and the derivative question.

## Uniform cancellation on a prime dyad

Write \(w(p)=\log(p/(p-1))\). If \(Q^{1/20}\le |\zeta|\le Q^A\), \(A\ge1\), the normalized characteristic function of the odds measure on a complete dyad \([Q,2Q)\) obeys
\[
 \left|\frac{\sum_{Q\le p<2Q}(p-1)^{-1}\exp(i\zeta Qw(p))}
                  {\sum_{Q\le p<2Q}(p-1)^{-1}}\right|
 \ll (\log(2Q))^{C}\exp\left\{-\frac{c\log Q}{(1+A)^2}\right\},        \tag{2}
\]
with absolute constants, uniform in \(A\). Incomplete exponential sums with the full-dyad normalization have the same upper bound. The Vinogradov estimate used here is [T. Tao, 254A Notes 5, Theorem 2(ii), including hypothesis (3)](https://terrytao.wordpress.com/2015/02/07/254a-notes-5-bounding-exponential-sums-and-the-zeta-function/). For an interval of length at most \(M\) and a phase whose derivative of every order \(j\ge1\) has magnitude \(\exp(O(j^2))TM^{-j}\), it bounds the integer sum by \(O(M^{1-c/k^2})\) if \(M\ll T\le M^k\), with absolute saving for absolute derivative-comparison constants. Its proof is a uniform Vinogradov mean-value estimate, avoiding order-dependent constants from fixed-\(k\) decoupling estimates.

We verify its hypotheses for the Type I and Type II phases of prime-reciprocal-exponential-sum.md. In a dyadic box \(mn\asymp Q,\ m\asymp M,\ n\asymp U\) we have
\[
 \left|\partial_m^j w(mn)\right|
 = j!\int_0^1\frac{dt}{n(m-t/n)^{j+1}} .
\]
For the single phase \(\zeta Q w(mn)/(2\pi)\) the derivative condition follows with \(T=|\zeta|\): the factors apart from \(T M^{-j}\) lie between \(\exp(-Cj^2)\) and \(\exp(Cj^2)\). For two distinct \(n,n'\) in one dyad, the same condition holds for their phase difference with \(T=|\zeta|\,|n-n'|/U\). Indeed the integrand decreases in \(n\), and the magnitude of its \(n\)-derivative is
\[
 n^{-2}(m-t/n)^{-j-1}+(j+1)t n^{-3}(m-t/n)^{-j-2}.
\]
Use the first term for the lower bound and both terms for the upper bound. These comparisons are uniform for all \(j\), since endpoints change geometric factors by at most \(C^{j+1}\) and \(j!(j+1)\le \exp(Cj^2)\).

Vaughan's identity with the two dividing cutoffs \(\lfloor Q^{1/3}\rfloor\) reduces to incomplete integer sums of length \(M\ge Q^{1/4}\) exactly as in prime-reciprocal-exponential-sum.md. The Type II pairs with \(|n-n'|\le UQ^{-1/40}\), including the diagonal, occupy \(O(U^2Q^{-1/40}+U)\) positions. Otherwise \(Q^{1/40}\ll T\ll Q^A\); absorb fixed constants by slightly shrinking the fixed lower margin and enlarging \(A\) by 1. If \(T<M\), the ordinary second derivative test gives the normalized bound \(O(T^{1/2}/M+T^{-1/2})\). Otherwise the uniform Vinogradov estimate gives \(O(\exp(-c\log Q/(1+A)^2))\) with \(k\le 4A+O(1)\). The Type I sums have \(T=|\zeta|\) and obey the same alternative. In the Type II Cauchy inequality use \(\sum_{m\le 2M}\tau(m)^2\ll M(1+\log M)^3\), because \(\tau(m)^2\le d_4(m)\) by prime powers and summing fourfold divisors gives this elementary bound. Thus all coefficient costs, dyadic decompositions, partial summations, and the conversion from von Mangoldt weights to normalized odds cost only a fixed power of \(\log(2Q)\). The Type II square root decreases the absolute \(c\). This proves (2).

## A growing tuple with a uniform upper bound

Fix \(r=1.02\). Use geometric bands of exponents \([b_j,rb_j)\) below an endpoint at most 1. Choose
\[
         t_0=D(\ell/L)^{1/3}
\]
with the absolute \(D\) sufficiently large. Suppose the lowest band starts at \(a\ge t_0\) and \(n_0>0\). For nonnegative integer multiplicities \(n_j\) let \(m=\sum_jn_j\le2L/\ell\). Assume the certificate
\[
 \sum_{rb_j\le t/1.12}n_j b_j^3\ge B t^3\qquad(1.2a\le t\le4),          \tag{3}
\]
with \(B\) above a sufficiently large absolute constant. Then uniformly in the bands and multiplicities,
\[
 \Pr(E_H,\ N_j\ge n_j\ \hbox{for all }j)
       \ll_{y,I}H^{-1}(1+m)\prod_j\frac{\lambda_0^{n_j}}{n_j!}         \tag{4}
\]
for a fixed absolute \(\lambda_0\). Here \(N_j\) is the actual mark count in that band.

Indeed majorize each count event by \(\binom{N_j}{n_j}\). Expand and delete the designated distinct primes. Dropping required zero-bit conditions and allowing repetitions gives an upper bound by independent unrestricted insertions with their odds; the positive window test can be majorized by a fixed nonnegative smooth compactly supported test. Enlarge each prime range to all complete ordinary dyads meeting it. Their total odds are at most an absolute \(\lambda_0\), uniformly, by Mertens' bound on this fixed-ratio exponent band (or the elementary dyadic prime upper bounds). It remains to treat any prescribed list of \(m\) full dyads, each with its odds normalized to probability one. Denote their scales by \(Q_i\), and their minimum by \(Q\).

Rescale the inserted sum by \(Q\). At normalized Fourier frequency \(Q^{1/4}\le|\xi|\le H^2\) let \(t=\log_H(Q|\xi|)\). Then \(1.2a<t<4\) for all large \(H\), uniformly, since \(a\ge t_0\). Every variable in a band with \(rb_j\le t/1.12\) satisfies (2) at \(\zeta=Q\xi/Q_i\), with \(A=2t/b_j\) and lower margin \(1/20\). The constant-factor dyad enlargements are harmless uniformly because \(t_0L\to\infty\). The saving in the exponential of (2) is at least \(c b_j^3 L/t^2\), whereas its prefactor has logarithm at most \(C\ell\). Our choice of \(D\) absorbs the prefactor and the absolute implied constant into half the saving since \(b_j^3 L\ge D^3\ell\) and \(t\le4\). Hence the product of the normalized transforms is bounded by \((Q|\xi|)^{-c'B}\), uniformly even for these growing \(m\).

For clarity, the fine density test has width \(\eta=Q/H\) in the rescaled coordinates. Its normalized convolution with the law of the tuple has sup norm \(O_I(1)\). To check the low frequencies, take a fixed Schwartz kernel \(K\) with Fourier transform equal to 1 on \([-1,1]\) and zero outside a fixed compact interval, and use \(K_V(z)=V K(Vz)\), \(V=Q^{1/4}\). For a single minimum-dyad variable, every interval of length \(1/V\) has normalized mass \(O(1/V)\). The inverse prime intervals have length \(O(Q^{3/4})\); the ordinary prime upper bound for intervals of that length (Brun--Titchmarsh suffices), and the PNT full-dyad lower normalization, give the assertion. The Schwartz decay shows that convolution with \(K_V\) has uniformly bounded sup norm. Subsequent convolutions with the other probability laws and the normalized fine test preserve this bound up to an absolute test constant. The difference from the desired fine convolution is supported in Fourier space above \(V\), where its inversion integral through \(H^2\) is \(O(1)\) by the preceding product bound, taking \(c'B>3\). Beyond \(H^2\) use rapid decay of the fixed test at scale \(\eta\ge1/H\). No constant here grows with the tuple length.

The rescaled tuple sum is in \([0,Cm]\), so the residual Euler law is used within distance \(O((1+m)/Q)\) of \(y\). Differentiability bounds that mass by \(O_{y,I}((1+m)/Q)\), uniformly since \((1+m)/Q\to0\) even at \(t_0\). Multiplying this bound by the fine width \(O(Q/H)\) proves (4). Only a majorant is needed, which is why repeated-index or growing-order factorial-moment convergence is not required.

## Summation and height

As in mixed-mesoscopic-cubic-sum.md, if a finite string of complete bands ending at \(w\le1\) has total actual cubic weight greater than \(M\), move its points to their lower grid endpoints, losing at most a factor \(r^3\). With \(A=30 B\), the maximizer of \(As^3-\sum_{b_j<s} n_j b_j^3\) between the smallest endpoint and 4 yields a starting band satisfying (3) whenever \(M>r^3 A4^3\). This is a deterministic argument valid for a growing number of bands.

Fix a starting band that lies \(n+1\) grid intervals below \(w\). Sum (4) over all its certificate count vectors with \(m\le2L/\ell\), divide by \(\Pr(E_H)\asymp 1/H\), and bound \(1+m\le2^{m+1}\). Assign independent \(\mathrm{Pois}(2\lambda_0)\) variables to the \(n+1\) bins. The resulting upper bound is at most a constant times \(\exp(2\lambda_0(n+1))\) times the ordinary probability of a certificate for these auxiliary Poisson counts.

By (3) at \(t=4\), their weighted cubic sum is at least \(64B\). The logarithm of the exponential moment of this auxiliary cubic sum divided by \(w^3\) is bounded by \(2\lambda_0\sum_{i\ge0}(\exp(r^{-3i})-1)<\infty\), so this costs \(O(\exp(-64B/w^3))\). Also summing (3) divided by \(t^3\) at successive grid endpoints \(1.2a\le t\le w\) forces at least \(B(1-r^{-3})(n-O_r(1))\) marks. Their ordinary total is Poisson with mean \(2\lambda_0(n+1)\). Choose the absolute lower threshold for \(B\) so large that its Chernoff tail is \(O(\exp(-(4\lambda_0+4)n))\); bounded \(n\) are absorbed in the constant. Taking the geometric mean of the two upper bounds and summing over starts gives \(O_{y,I}(\exp(-32B/w^3))\). The factorial union prefactor is included in this summation.

Take \(w=1\), stopping at its lowest grid endpoint in \([t_0,rt_0)\). On \(N\le2L/\ell\), primes below that endpoint contribute at most \(2(rD)^3\) cubic weight. A possible prime exactly at the upper endpoint \(H\) is assigned to the last band (an extra complete dyad can be included), or costs at most 1 directly. We have shown, uniformly for all \(M\) exceeding an absolute constant and all large \(H\),
\[
       \Pr(Z_3>M,\ N\le2L/\ell\mid E_H)\ll_{y,I} e^{-c''M}.
\]
Here take \(B\) proportional to \(M-2(rD)^3-1\), with enough room for strict extraction. The constants in (4) and the count summation are uniform above their fixed lower threshold for \(B\).

Finally \(N\) has ordinary mean \(O(\ell)\). For \(k\ge2L/\ell\) the elementary bound \(\Pr(N\ge k)\le(e\,O(\ell)/k)^k\) gives \(\mathbb E[N^s1_{N>2L/\ell}]\le H^{-2+o(1)}\) for every fixed \(s>0\), by summing the resulting geometric tail with polynomial weights. Thus the discarded event contributes \(o(1)\) to the conditioned \(s\)-th moment of \(Z_3\le N\). Integration proves the first estimate in (1). On the remaining event Hölder gives \(R\le N^{2/3}Z_3^{1/3}\); on the discarded event use \(R\le N\). This proves the height estimate in (1). The change of coordinate from \(Y\) to the ordinary Euler ratio uses local endpoint squeezing; the upper estimates alone also follow by enlarging its bounded signed window by a fixed constant.
