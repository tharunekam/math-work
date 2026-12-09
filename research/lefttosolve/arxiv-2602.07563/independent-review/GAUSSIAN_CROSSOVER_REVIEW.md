# Gaussian crossover: independent review and saturated profile

I checked the [Gaussian crossover argument](../three-halves-gaussian-crossover.md) against the original death-count row and [the factorial-moment bounds](../uniform-three-halves-rectangle.md). The argument establishes ordinary mathematical nonvanishing for each fixed \(c>0\) on all sufficiently large ranks with \(\max(m,n)\ge c k^{3/2}\). This does not give a value of \(k_0(c)\) or cover all square boards.

**Translation sign.** Let \(D=w\partial_w\). Translating the old moments multiplies the scaled exponential generating polynomial by \(e^{\delta\sqrt{k}w}\), where \(\delta=r_{j-1}-r_j\). In the right-hand side the differentiation contributes \(-\delta/j\) to the linear multiplier, which joins \(-r_j/j\) to give \(-\rho=-r_{j-1}/j\). The left multiplier is then exactly \(\delta-\rho\). Their first-order terms cancel; their quadratic terms give \(k(\delta^2/2-\delta\rho)\), a complex square, not a modulus square. Applying the inverse linear operator affects the remaining \(O_d(k^{-1})\) difference by only \(O_d(k^{-3/2})\) on a compact regular interval.

**Domination and endpoints.** For \(d\le k^{2/3}\), \(d e_j^2/b_j^2=O(k^{-1/3}\log^2 k)=o(1)\) uniformly. Thus the stage budget saves a constant multiple of \(d e_j^2/b_j^2\) even under \(\sqrt{d!}\) normalization. For larger \(d\) the successive ratios of the coarse exponential tail are \(O(k^{-1/6})\); its first term tends to zero by \(d!\ge(d/e)^d\). In the regular limit, \(\Re(1/x)\ge1/2\) kills any nonzero homogeneous coefficient from the left endpoint. At \(v=1,\xi<1\), fix a terminal layer of macroscopic width \(\tau\), damp on its compact interior, then use the uniform \(k e_j^2\) layer estimate and send \(\tau\) to zero. These limits cannot simply be interchanged. At the joint singularity \(\xi=v=1\), uniform variation of **\(k p_j\)** on fixed macroscopic intervals tends to zero, since each positive monotone increment in its quotient converges uniformly to a constant and the denominator stays away from zero. I checked the exact identity \((1-A_2)Y_j=3T_2/k\); no lower bound on \(|x_j|\) is necessary. In higher degree the only order-two translation term carries the lower degree \(d-2\), which vanishes. The constant term first contributes at order at least three when \(d\ge3\). This gives the claimed vanishing without any assumption on the speed of a tangential approach.

**A uniform marked version.** Write \(Z(h)=\sum_{d=0}^k\binom kd\theta^d v_{k,d}h^d\), \(V_k=k t_{k,2}\), and \(p(h)= (\lambda/\sqrt{k})h/(1+\theta h r_k)\). For fixed \(A,H<\infty\), the proof gives
\[
 \sup_{\lambda/\sqrt{k}\le A,\ |u|<1,\ |h|\le H}
 \left|\frac{Z(h)}{(1+\theta h r_k)^k}-\exp\{V_k p(h)^2/2\}\right|\longrightarrow0 .
\]
Here the supremum also ranges over feasible integer boards with the longer side named \(m\). To see uniformity, take a hypothetical violating sequence, extract also \(h\to h_*\), and apply the same finite-degree limits and summable majorant with \(A\) replaced by \(AH\). Because \(|V_k|\) and \(|p(h)|\) are uniformly bounded, so is the reciprocal exponential; the error therefore also tends uniformly to zero in relative terms.

**Explicit profile at saturation.** If \(k/n\to1\), \(u\to v\), and \(\lambda/\sqrt{k}\to L\), then at \(v\ne1\) the regular coefficient \(x=1-v\) is constant in the row-time coordinate \(s\). Solving the two unique bounded equations gives
\[
 f(s)=s/(1+x),\qquad W(s)=3xs/[(1+x)^2(2+x)] .
\]
Indeed \(f'=(1-f/s)/x\) and \(W'=-2W/(sx)+3/(1+x)^2\); their homogeneous terms vanish by boundedness at zero. The Gaussian exponent at a fixed complex mark \(h\) is consequently
\[
 \frac{3(1-v)L^2 h^2}{2(2-v)^2(3-v)}.
\]
This formula extends to \(v=1\) by the separately proved joint endpoint estimate, with exponent zero. At \(v=0\), the same profile \(W(1)=1/4\) holds for every limiting aspect because \(x(s)\equiv1\). None of these claims constitutes an official catalog check.
