# Independent review of the W28 dimension and mean estimates

I checked the two December 7 notes at fleet commit `16377247`. Their Git blob IDs are `480facbaddc4f2776e105a596834bc43e9a08169` for *Full dimension critical short parents* and `e68fa9b4b0a52f11ed44b275bc8940aa129c59c5` for *Critical short mean threshold*. Both arguments go through, including the divergent equality case \(\alpha+\beta=1\) and the claim on every interior open interval.

## Dimension, separation and contribution

Write \(X=X_j=M_jB(M_j)\). Uniformly over eligible parents \(A\), the prime interval has length comparable to \(X\) and contains \(N\asymp X/\log X\) primes. For \(t\le Y\), partition it into at most \(C_0X/t\) cells. Cauchy–Schwarz gives at least \((N^2t/(C_0X)-N)/2\) unordered same-cell pairs. At most \(N(DB+1)\) have separation at most \(DB\). With \(t\ge C B\log X\) and \(C\) large relative to \(D\), at least \(cXt/(\log X)^2\) pairs remain. Integrating in \(dt/t^2\) up to \(Y\) and dividing by \(N\) gives the required lower bound \(c/\log\log X\) on the average of \(g(P)\). The maximum \(g(P)\le 1+\log Y\) supports the stated good-prime count. Greedy spacing by a fixed \(K\) loses a bounded factor.

The centre of a \(P\)-child is \(R_A(1-1/P)\). Distinct \(K\)-separated choices therefore put their centres at distance at least \(cK/X_j^2\). Each child interval has length \(C/X_{j+1}\), and \(X_{j+1}/X_j^2=B(M_{j+1})/B(M_j)\to4\). Choose \(K\) after \(C\) so that \(cKX_{j+1}/X_j^2-C\ge1\). Siblings then have gap at least \(1/X_{j+1}\); children of distinct parents inherit the previous, larger gap. Nesting follows from the first decrement \(O(1/X_j)\) and the smaller child-interval width.

For \(u_j=\log X_j\) write \(u_{j+1}=2u_j+d_j\) with \(d_j=O(1)\). Telescoping yields \(\sum_{i<j}u_i=u_j-u_0-\sum_{i<j}d_i\). The logarithms of branching losses cost \(O(\sum_{i<j}\log u_i)=O(j^2)\). The mass at a level-\(j\) node is therefore at most \(e^{O(j^2)}/X_j\). At intermediate radius \(X_{j+1}^{-1}\le r\le X_j^{-1}\), the gap estimate bounds the mass by \(2r e^{O((j+1)^2)}\). For each \(s<1\), \(X_j^{1-s}\) absorbs this factor since \(u_j\asymp2^j\). Conversely the full level-\(j\) cover has total length at most \(\exp(-\sum_{i<j}\log u_i+O(j))\), which tends to zero.

Writing the descendant ratio as \(x=R_A(1-1/P)(1-\theta)\), the tail bound gives \(0\le\theta=O(1/X_{j+1})\) and
\[
Q_A=\frac{P}{1+(P-1)\theta},\qquad 0\le P-Q_A=O(X_j^2/X_{j+1})=O(1).
\]
Hence \(T_A\asymp X_j\), \(e_A\asymp1/B\), and \(e_{Aq}=e_A(q-Q_A)\asymp(q-P)/B\). Large \(D\) makes this last quantity at least one uniformly. Irrationality follows because for a rational \(x=a/b\) each strictly positive \(e_A=\varphi(A)-Ax\) is at least \(1/b\), whereas these \(e_A\) tend to zero. For selected \(q\), \(\log T_{Aq}=(2+o(1))\log A\), and their total contribution per generation is bounded below by \(c B g(P)/(\log A)^2\). Labels in generation \(j\) have sizes in \([M_{j+1},(1+\varepsilon)M_{j+1}]\), so different generations cannot count the same label. The resulting lower bound holds at every sufficiently large cutoff because generation \(j\) has height at most \(C X_j^2\) and \(\log X_j\asymp2^j\).

## Localized mean and its endpoint

For \(L=\log m\), \(h=\log L\), and \(u=\log e\), the single-label integral is exactly
\[
\frac1m\int_0^{L/h^\alpha}
  \left(\frac{L}{L-u}+\frac14\right)\frac{du}{(L-u)^2}.
\]
The integrand equals \((5/4+O(h^{-\alpha}))/L^2\) uniformly over the integration interval. The upper endpoint in \(e\) is eventually less than \(\varphi(m)\), so the full interval in \(x\) is contained in \((0,1)\). This proves the displayed coefficient \(5/4\).

For \(M\le m\le2M\) the allowed primes have logarithms within \(O(\log M/(\log\log M)^\beta)\) of \((\log M)/2\). Per dyadic prime block their reciprocal sum is \(O(1/\log M)\), giving \(O(M/(\log\log M)^\beta)\) labels. The smaller window \(2\sqrt M\le q\le\sqrt M\exp((\log M)/(2(\log\log M)^\beta))\) gives the matching lower reciprocal sum. All cofactors in \([M/q,2M/q]\) are smaller than \(q\), so the products counted for different \(q\) are disjoint.

Localization in a prescribed \(J\Subset(0,1)\) is valid with a fixed squarefree multiplier \(S\) chosen so that \(R_S\) is interior to \(J\). For \(A=Su\) first avoid all primes through \(K\). Their excluded-free density is \(\asymp1/\log K\). Square divisors \(p^2\mid u\) with \(p>K\) and reciprocal-divisor-prime sum exceeding fixed \(\delta\) together discard at most \(O_\delta(\sum_{p>K}p^{-2})+o(1)\) of *all* \(u\), which is \(O_\delta(1/K)+o(1)\). The ordering of choices is important: fix \(S,\delta\), then \(K\), then take \(M\) large. The cofactor interval lower endpoints tend uniformly to infinity as \(q\) varies in the smaller window. The retained \(R_m\) lie a fixed positive distance from the boundary of \(J\), and the full \(x\)-integration interval has width \(m^{-1+o(1)}\). Thus each label dyad \(M=2^t\) contributes \(\asymp_J1/(t(\log t)^{\alpha+\beta})\). At \(\alpha+\beta=1\), the divergent harmonic logarithm is present in every \(J\).

For the exceptional-centre extension, \(B=(\log M)^2(\log\log M)^\gamma\) and \(\gamma>\max(\alpha,\beta,1)\) preserve the scale ratio and all separation estimates. The reciprocal-gap average loses the factor \((\log\log X)^\gamma\) that \(B\) supplies. Along retained labels \(\log e\le \log Y+O(1)\), while \(\log(q/\sqrt{Aq})=\tfrac12\log(q/A)=O(\log\log(Aq))\). Both envelope restrictions follow eventually. Divergence on this null set of dimension one is compatible with integrability when \(\alpha+\beta>1\). The chosen parents have \(T_A/(A\log A)\to\infty\), so they do not meet the cylinder condition for an ordinary finite derivative.
