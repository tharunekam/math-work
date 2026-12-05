# First crossings with large denominators at \(3/4\) and \(5/8\)

Write \(R_P=\prod_{p\le P}(1-1/p)^{B_p}\) with independent probabilities \(1/p\). Put \(H=1/h,\ \alpha=30/43,\ P=H^t\), where \(\alpha<t<1\). Let \(D_P=\prod_{p\le P}p^{B_p}\), so \(R_P=\varphi(D_P)/D_P\). Take \(x=a/b=3/4\) or \(5/8\) and one of the signed half-window events \(E_\pm=\{0<\pm(R_P-x)\le h\}\).

Assume that the full ordinary CDF has a finite strictly positive derivative at \(x\). Fix
\[
\alpha<c<d<u<v<t,\qquad C>0,\qquad \eta>0,\qquad
W=\exp\!\left((t+\eta)\frac{(\log H)^2}{\log\log H}\right).
\]
For \(k=\max(0,\lfloor(C-u)/c\rfloor+1)\) and \(N\) Poisson of mean \(\log(d/c)\),
\[
\liminf_{H\to\infty}
\Pr\{H^C<D_P\le W,\ H^u<P^+(D_P)\le H^v\mid E_\pm\}
\ \ge\ \frac{v-u}{t}\Pr(N\ge k)>0. \tag{1}
\]
Without a denominator restriction the limiting conditional fraction in this largest-prime band is exactly \((v-u)/t\). Each fixed polynomial truncation in the denominator thus omits a positive fraction under the derivative hypothesis, even when the last prime is restricted to a prescribed visible band and the side is fixed.

## Conditional marked-law input

The input is the conditional Poisson theorem for prime exponents \(\log p/\log H\) in compact subsets of \((\alpha,1)\), at a full signed \(h\)-window and a positive finite derivative. It extends to compacts of \((\alpha,\infty)\). For exponents above \(1+\delta\), deleting any fixed tuple translates the window by \(o(h)\) in log-ratio coordinates. Ordered factorial moments therefore have the ordinary prime-odds sum, with coincident or reselected primes costing \(O(H^{-1-\delta})\) in relative mass. Mixed moments across the two separated ranges use the smallest-prime kernel from the same proof. The larger primes contribute \(o(h)\) to the fixed translation. The slice at exponent 1 can be removed in probability: for \(H^{1-\delta}\le p\le c_0H\) with a sufficiently small fixed \(c_0>0\), the one-prime inverse kernel is \(O(h/(w\log(1/w)))\), \(w=\log(p/(p-1))\). The PNT upper bound applies since the inverse interval has length comparable to \(hp^2\) throughout. Its integral against the local \(O(w)\) cumulative bound is \(O(h(\delta+1/\log H))\). On \(c_0H\le p\le H^{1+\delta}\), each translated window has mass \(O(h)\) and the prime odds sum is \(O(\delta+1/\log H)\). Markov's inequality after dividing by the window mass makes the slice negligible. The same arguments apply on either side and to windows enlarged by fixed factors. Changing between the ratio and its logarithm uses endpoint squeezing and the local differentiability of the exponential.

Apply the extension to the full window together with the event that \((H^t,H^3]\) contains no marks. This event has limiting conditional probability \(t/3>0\) and is independent in the limit of the points in \([c,t]\). The absolute probability that the tail beyond \(H^3\) shifts the ratio by more than \(\epsilon h\) is \(O_\epsilon(h^2)\). Squeezing enlarged and contracted full windows therefore gives the same marked limit under \(E_\pm\) for the prefix through \(P\), after division by the unconditional mark-absence probability \(\prod_{P<p\le H^3}(1-1/p)\to t/3\). In particular \(\Pr(E_\pm)\sim Lh\), with \(L\) the ordinary derivative.

For the limiting process on \([c,t]\), absence on \((v,t]\) has probability \(v/t\), and the probability of at least one point on \((u,v]\) is \(1-u/v\). Independently the count on \((c,d]\) has law \(N\). The three conditions force the last prime into its prescribed band and \(D_P>H^C\). The upper truncation in (1) costs \(o(h)\) in unconditional probability by the following independent estimate.

## Sharp unconditional denominator scale

For every fixed \(t,C_0>0\), without any density assumption,
\[
 \lim_{H\to\infty}\frac{\log\Pr\left\{\log D_{H^t}>
 C_0(\log H)^2/\log\log H\right\}}{\log H}=-C_0/t . \tag{2}
\]
For the upper bound let \(L_0=\log H\) and \(z=(\log L_0-2\log\log L_0)/(tL_0)\). Then
\[
 \log\mathbb E D_{H^t}^{\,z}\le
 (H^t)^z\sum_{p\le H^t}\frac1p=O(L_0/\log L_0)=o(L_0)
\]
by Mertens. Exponential Markov gives the upper exponent. For the lower bound choose \(0<s<t\) and \(j=\lfloor C_0 L_0/(s\log L_0)\rfloor+1\). Selecting exactly \(j\) primes in \((H^s,H^t]\) forces the claimed size. Their total odds \(V=\sum 1/(p-1)\) tend to \(\log(t/s)>0\). Their elementary symmetric sum of order \(j\) is at least \(V^j(1-O(j^2 H^{-s}/V))/j!\), by deleting tuples with a repeated entry from independent sampling with replacement. The empty-pattern probability in the band tends to \(s/t\). Stirling yields the lower exponent \(-C_0/s\). Let \(s\uparrow t\). At \(C_0=t+\eta\), (2) gives \(o(h)\). Equation (2) concerns the unconditional distribution and does not claim that \(W\) is an optimal conditional truncation.

## Arithmetic version and a falsification criterion

Every sufficiently small hit has odd squarefree \(m=D_P\), since containing 2 forces \(R_P\le1/2\). The even denominator in lowest terms excludes exact equality for odd \(m\). Write \(m=np,\ p=P^+(m),\ A=\varphi(n),\ e=bA-an\). At a hit, \(R_n=R_m/(1-1/p)>x\), since \(p\le H^t\) and the maximal possible deficit is \(h\); hence \(e>0\). On the lower side the last marked prime is exactly the first prime at which the decreasing prefix crosses \(x\). Both sides satisfy the exact one-prime test
\[
 0<\pm(ep-bA)\le bnp/H .
\]
Conversely this test, \(P^+(n)<p\le H^t\), and odd squarefree \(n\) characterize the applicable hits with \(e>0\); put \(P^+(1)=1\). The prefix probability is the common Mertens factor times the sum of \(1/(\varphi(n)(p-1))\).

Accordingly, one may test (1) by the ratio of two finite all-rank arithmetic sums restricted to \(np\le W\). The denominator counts all hits on the chosen side. The numerator further restricts \(np>H^C\) and \(H^u<p\le H^v\). If along any sequence the denominator is zero or the ratio has lower limit strictly below the positive right side of (1), a finite positive ordinary derivative is impossible. This supplies a criterion at both nonattained centres. No such violating subsequence has been established.
