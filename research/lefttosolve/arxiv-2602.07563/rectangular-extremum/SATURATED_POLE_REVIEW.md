# Independent review of the first two saturated-rectangle poles

The stated bounds on the first positive real numerator zero hold for integers \(3\le k<m\). I checked the two critical divisors, all one-deficit transitions, sign at both endpoints, finite transfer factors, and the double pole at \(m=k+1\). The auxiliary sign is the coefficient in powers of \((1-u/u_j)^{-1}\). At a simple pole with positive such coefficient \(C\), the residue in the usual \(u-u_j\) coordinate is \(-u_j C<0\).

**Divisors and all possible deficits.** With \(a=m-k\), residual states of positive pending count \(T-b=k-s-b\) contribute divisors at \(1+s(a+b)/[m(k-s-b)]\). These match the physical cleared factors indexed by \((s,b)\). Its omitted \(s=0\) factors are the \(k\) independent poles at one. At \(s=1\) the ratio strictly increases with \(b\). For \(s\ge2\) its numerator is at least \(2a\) and its pending count at most \(k-2\), with equality simultaneously only at \((2,0)\). Thus the first residual critical state is uniquely \((1,0)\). The second is uniquely \((1,1)\) when \(a>1\), and precisely \((1,1),(2,0)\) when \(a=1\). This includes \(k=3\).

On departure the deficit increases by skipped births plus thinned children, and each preceding child death increases it by one. Relative to the full transfer \(A_s\), one skipped birth contributes \((m-s+1)/(s-1)\). One child lost in thinning with a successful birth contributes \(T/(s-1)\) by the ratio of adjacent binomial probabilities. One child death followed by a maximal departure contributes \(Ts/[(s-1)D_{s,T-1}]\). These mutually exclusive events exhaust a unit increase. The full one-deficit to full zero-deficit departure ratio is \(g_s=sD_{s,T}/[(s-1)D_{s,T-1}]\). At \(T=0\), only the first alternative occurs.

**The telescoping holds at every spectral value.** Put \(f_s=T(T-1)/s\), let \(h_s\) be the sum of those three unit-deficit ratios and write \(H_s=(m-s+1)/(s-1)\). Without substituting the pole,
\[
 h_s+g_s f_s-f_{s-1}-H_s
 =\frac{T}{(s-1)D_{s,T-1}}
   \bigl[s+(T-1)D_{s,T}-T D_{s,T-1}\bigr]=0.
\]
The bracket vanishes identically because \(D_{s,t}=s+c_s t\). At \(u_2\) and \(a>1\), every prefix \(\prod_{j=2}^{s-1}g_j\) and the full path transfer \(W\) are positive. Summation of this identity cancels exactly the negative terminal excess \(f_1=q(q+1)\), \(q=k-2\). The resulting simple coefficient is \(W(q+1)^{q-1}\sum H_s\prod_{j<s}g_j>0\), with products starting at two. Before the first residual pole every reachable-state divisor and the terminal expectation are positive. At the first simple pole the normalized coefficient is positive by the unique all-retained path. Consequently the first zero is strictly between the two poles by continuity and the two opposite one-sided infinite limits.

**Independent recovery of the double coefficient by coalescence.** Treat \(a>1\) as a real parameter in this finite rational recurrence. Its thinning probabilities are well-defined for real \(m=k+a\) and the spectral identities above still apply. The physical recurrence also depends rationally on \(m\). Put \(L=\lambda_{1,1}\) and \(M=\lambda_{2,0}\). As \(a\downarrow1\), \(L,M\) approach the same value while the remaining factors stay nonzero there. The finite rational function \((1-u/L)(1-u/M)R_{k,0}(u)\) therefore extends continuously to their collision. This follows directly by clearing all the acyclic state divisors. Its value there is the limit of the simple-coefficient formula at \(u=L\), multiplied by \(1-L/M\).

Along \(u=L\), \(D_{2,q}=k(1-L/M)\), and \(D_{2,q-1}\) tends to \(2/q\). Thus \(g_2\) tends to zero. Only the \(s=2\) term \(H_2=m-1\) survives in the positive sum in the previous paragraph. Also \((1-L/M)A_2=2^{1-q}/(mk)\). With \(W_2\) the full transfer of rows \(s\ge3\), the double coefficient is therefore
\[
 (q+1)^{q-1}\,W_2\,\frac{2^{1-q}(m-1)}{mk}\quad (m=k+1).
\]
At the collision \(W_2=k!\,2^{k-3}[(k-2)/(k(k+1))]^{k-2}\), by direct multiplication. This yields exactly
\[
 \frac{k!}{k+1}\left(\frac{k-2}{k(k+1)}\right)^{k-2}(k-1)^{k-3}>0 .
\]
Directly on the colliding row, the incoming coefficient in units of the simpler critical row is \((2^{1-q}/m)[q^2+(m-1+q)-q(q+1)]=2^{1-q}(m-1)/m\), in agreement with the limiting computation.

The companion program propagates leading Laurent coefficients in the original, uncleared \((i,j)\) physical equations and compares both exact rational outputs with the asserted formulas. The receipt covers 152 parameter pairs and 304 exact coefficients, including nonintegral surplus values approaching one. It uses no residual-chain recursion to obtain its independent coefficient values.
