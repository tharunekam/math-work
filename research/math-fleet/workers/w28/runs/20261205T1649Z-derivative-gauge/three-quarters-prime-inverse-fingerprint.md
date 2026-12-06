# A fixed-depth inverse-prime fingerprint at three quarters

Use \(Y=\sum_p B_p\log(p/(p-1))\), \(X=e^{-Y}\), \(H=1/h\). The independent marks have probabilities \(1/p\). Fix \(x\in(0,1)\), \(y=-\log x\). A finite positive two-sided CDF derivative \(d\) for \(X\) at \(x\) gives derivative \(D=xd\) for \(Y\) at \(y\). Use either the full law or its linear prefix \(p\le H\). All limiting statements below assume this derivative.

## Multiplicative shells at fixed depth

Fix \(m\), \(U_0=H,\ U_s=c\sqrt{U_{s-1}}\) for fixed \(c>0\), \(D_s=[U_s,(1+\epsilon_s)U_s]\) for fixed \(\epsilon_s>0\), and \(M_s=[U_{s-1}^a,U_{s-1}^b]\). Choose \(30/43<a<b<1/(2(30/43))\); for example \(a=.70,\ b=.71\). These regions become disjoint. Let \(E_m\) mean exactly one marked prime in each \(D_s\) and \(M_s\), and \(p_s\) the prime in \(D_s\). For a fixed bounded interval \(I\) and nonnegative continuous weights \(g_s\) on their respective closed mantissa intervals,
\[
 \mathbb E\left[{\bf1}_{X\in x+I/H}{\bf1}_{E_m}\prod_sg_s(p_s/U_s)\right]
 ={d|I|\over H}
 \left({a\over b}\log{b\over a}\right)^m
 \prod_s{\int_1^{1+\epsilon_s}g_s(v)\,dv/v\over\log U_s}
 +o\left({1\over H}\prod_s{1\over\log U_s}\right).                   \tag{1}
\]
For a fine log-ordinate window \(Y\in y+I/H\) replace \(d\) by \(D\). If the one prime in \(M_s\) is required to have log-exponent in a smaller fixed interval \([a',b']\subset[a,b]\), replace that bridge's \(\log(b/a)\) by \(\log(b'/a')\) and retain its void factor \(a/b\).

Here is the justification that rare shell restrictions are estimated with relative precision. Remove all marks in \(\mathcal A=\bigcup_s(D_s\cup M_s)\), and let \(Y'\) have the independent law of the remaining primes. The exact-one statistic is the void factor times the expectation of the sum over one ordered insertion per region with odds \(1/(p-1)\). The void factor tends to \((a/b)^m\) by Mertens. Every ground scale \(U_m\) tends to infinity at fixed \(m\); for a fixed compact smooth test \(F\) the coarse comparison in the companion lower-bound note gives
\[
 U_m\mathbb E F(U_m(y-Y'))\longrightarrow D\int F
\]
uniformly for such erasures (including prefix truncation beyond \(H\)).

Choose a smooth nonnegative dyadic partition \(\sum_d\beta(v/2^d)=1\), with fixed compact positive support and \(\int\beta(v)dv/v=\log2\). Partition each bridge by this partition; at most \(O(1)\) dyads touch either boundary. For target shells first use fixed smooth profiles compactly supported in their mantissa interval. For a smooth fine test \(f\), the one-insertion kernel, at successive scales \(P,Q\) in a fixed compact exponent sector \(30/43<\log Q/\log P<1\), is
\[
 \sum_p{\beta_1(p/Q)\over p-1} f(P(z+w(p)-y))
 = {Q\over P\log Q}
 \left[(\int f)\,K_{\beta_1}(Q(y-z))
       +o(1){\bf1}_{|Q(y-z)|\le C}\right],\quad
 K_{\beta_1}(s)={\beta_1(1/s)\over s}
\]
with the kernel smoothly extended by zero for \(s\le0\). For a fine window on the opposite sign convention reflect its profile. The estimate is uniform in \(z,P,Q\) and all dyad indices, for each fixed pair of smooth profiles. In the contributing region \(p/Q=1/(Q(y-z))+o(1)\); the mass in a fixed fine-test subinterval is evaluated by the short-interval PNT, since its prime length is comparable to \(Q^2/P\gg Q^{17/30+\eta}\) for some \(\eta>0\). Smooth approximation by fixed step subdivisions proves the kernel uniformly, followed by refinement. The kernel has integral \(\int\beta_1(v)\,dv/v\).

For a fixed tuple of bridge dyads \(Q_i\), apply these kernels from fine to coarse to the \(2m\) prime insertion operators. At each step bound the error indicator by a fixed smooth compact majorant; apply the positive later operators also to that majorant, using the same estimates. Induction at fixed depth thus bounds each error by \(o(1)\) times the product of *all* remaining scale factors. The number of smooth profiles needed for majorization is finite depending on \(m\) and the fixed tests; all constants and small errors are uniform over the chosen dyads. The ratios for the two sorts of steps tend into \([a,b]\) and \([1/(2b),1/(2a)]\), respectively, both compactly inside the valid sector. At the ground, use the preceding coarse law. Scale ratios telescope and the result per tuple is \(D(\int f)/H\) times the product of the profile integrals divided by the \(2m\) individual log scales, with an additive \(o(H^{-1}/\prod_i\log Q_i)\) uniform in the tuple. Boundary dyads, estimated by smooth upper profiles, contribute \(O(1/\log U_{s-1})\) of a full bridge sum. The complete dyads give \(\sum_d(\log2)/\log(2^d)\to\log(b/a)\) per bridge. Sandwich sharp fine windows and profiles with fixed smooth bounds, then let the approximation error tend to zero. The same argument for expanding or shrinking the fine interval by a fixed small amount transfers the smooth coordinate change \(X=e^{-Y}\). This proves (1).

## An integer test without a derivative normalization

At \(x=3/4\) let \(U=\sqrt H\), \(D_1=[U,5U/4]\), \(M_1=[H^{.70},H^{.71}]\). In the ordinary law on the finite prime prefix let \(u=\prod_{p\le H}p^{B_p}\), so its mass is \(V(H)/\varphi(u)\), \(V(H)=\prod_{p\le H}(1-1/p)\). Define \(\mathcal R_H\) as the probability of the following entirely finite test.

* \(u\) has no selected prime in \(D_1\), and exactly one in \(M_1\).
* \(K=4\varphi(u)-3u>0\). Compute \(p=\lceil4\varphi(u)/K\rceil\) using integers.
* \(p\) is prime, \(U\le p\le5U/4\), and \(0\le4H(pK-4\varphi(u))\le up\).

If the derivative \(d=F_X'(3/4)\) is finite positive then
\[
 \lim_{H\to\infty} U\log U\ \mathcal R_H
 ={d\over64}{70\over71}\log(71/70).                                  \tag{2}
\]
To see this, the completed pattern \(up\), obtained by inserting one prime in \(D_1\), hits \([3/4,3/4+1/(16H)]\) exactly when the displayed two-sided integer inequality holds, since the ratio offset is \((pK-4\varphi(u))/(4up)\). A hit implies \(K\ge4\varphi(u)/p\ge3u/p\), so
\[
 0\le p-{4\varphi(u)\over K}\le {p^2\over12H}\le25/192<1.
\]
There is at most one candidate prime and it is the stated ceiling. Conversely an accepted test supplies the completed pattern since the candidate is absent in the residual. Weight each completed pattern by \((p-1)/U\). Its insertion odds \(1/(p-1)\) cancel exactly, so the weighted hit probability equals \(\mathcal R_H/U\), with all original no-other-mark and bridge conditions. In (1) the shell profile is \(v-1/U\); the second term is negligible by (1) with \(g=1\). Its limiting profile integral is \(1/4\), the fine interval has length \(1/16\), and \(H=U^2\); these give (2).

On the residual event put \(T=4H(pK-4\varphi(u))/(up)\in[0,1]\) and \(v_B=\log q/\log H\) for the unique bridge prime \(q\). Under this finite conditional law,
\[
 (T,p/U,v_B)\ \Rightarrow\
 \mathrm{Unif}[0,1]\ \otimes\ \mathrm{Unif}[1,5/4]\
 \otimes\ { {\bf1}_{[.70,.71]}(v)\,dv\over v\log(71/70)} .
\]
Indeed restrict the fine interval, target mantissa, and inserted bridge exponent to arbitrary fixed subintervals in (1), retaining the original void on the whole macro bridge. Ratios to (2) give the rectangle probabilities. Here \(T=16H(X_{up}-3/4)\) exactly. Thus either a little-oh failure of the correct mass scale along a subsequence or a failure of these parameter-free proportions would rule out a positive finite derivative at \(3/4\). The rational \(3/4\) is nonattained: the reduced denominator of any squarefree Euler product has squarefree denominator, whereas \(4\) is not squarefree. These results specify a discriminator; they do not show a failure of (2) or of the joint limit.

Internal inputs: W28 largest-prime-ladder.md and cross-accuracy-palm-reset-model.md (coarse law and short-interval prime kernel); square-root-shell-derivative-lower.md (uniform arbitrary erasures and growing-depth estimate).
