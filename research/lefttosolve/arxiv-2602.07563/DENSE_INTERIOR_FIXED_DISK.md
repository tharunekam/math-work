# A fixed complex neighborhood of an interior point on the 2k by 2k boards

There is an absolute \(r>0\) such that, for every k, the literal iid exponential size-k matching transform on \(m=n=2k\) has no zero on
\[
                          |u-1/2|<r .
\]
This is an interior result at an actual fixed aspect ratio. It leaves the intervening region between this neighborhood, the neighborhood of zero and the first-pole cap open.

We use the convex reverse integral, cutoff tails, and quantitative cube Prékopa lemma of [the variance argument](DENSE_INTERIOR_VARIANCE_TUBE.md). Recall \(v=2u\), \(M_i=\min(U_i,V_i)\), and that the physical transform divided by \(v^k\) is a positive constant times
\[
 I(v)=\int_0^\infty k e^{-kT} Z(T,v)dT,\qquad
 Z(T,v)=\int_{[0,T]^k\times[0,\infty)^k}
 e^{(v-1)\sum U_i-v\sum V_i+R}\,dU,dV,
\quad R=\tfrac12\sum_i M_i+\tfrac1{2k}\sum_{ij}\min(U_i,M_j).
\]
Set \(a=1/5,A=16/5\). For \(v=1\), \(p_k(T,v)=k^{-1}\log Z(T,v)-T\) is strongly concave on \([a,A]\), with modulus bounded below independent of k. Its maximizer lies in a fixed interior subinterval: the upper comparison \(p_k(T,1)\le\log(T+T^2/2)-T\) is strictly less than −1 in fixed neighborhoods of a and A, whereas \(p_k(1,1)\ge-1\). For complex v with \(|v-1|\) small, the parts of the real integration line outside \([a,A]\) have absolute integral at most \(Ck e^{-k(1+c)}\), with an absolute c>0, using \(|Z(T,v)|\le Z(T,\Re v)\) and the explicit tail comparison in the companion proof. We establish analyticity estimates strong enough to do an ordinary uniform nondegenerate complex saddle on the middle interval.

## A complex conditional contraction with the real Dobrushin constant

For positive real T write \(s_i=U_i/T, r_i=\min(V_i/T,1)\). The common site space is \([0,1]^2\), with base measure \(ds\,[\mathbf1_{[0,1)}dr+\delta_1(dr)]\). Write \(l_i=\min(s_i,r_i)\). The site weight is T times \(T e^{-vTr_i}\) on the continuous part, and T times \(e^{-vT}/v\) at the atom. Multiply on both parts by
\[
           \exp[(v-1)Ts_i+T(1/2+1/(2k))l_i].
\]
The pair log weight at i,j is
\[
       \phi_{ij}=(T/(2k))G(x_i,x_j),\qquad
       G(x_i,x_j)=\min(s_i,l_j)+\min(l_i,s_j).
\]
All weights thus extend analytically near the compact positive T interval and v=1, on fixed bounded spin spaces. At a real reference point \(T_0\in[a,A],v_0=1\), the one-site log weight changes uniformly by \(O(\delta)\) when \(|T-T_0|+|v-1|\le\delta\), including its atom. Each pair log weight changes by \(O(\delta/k)\).

Allow a subset S of active sites and let every exterior site h contribute to each active site's field the average \(\int \phi_{hi}(x,x_i)d\nu_h(x)\) for an arbitrary real probability \(\nu_h\) on the spin space. Do not include pairs of exterior sites. Field averages use identical probabilities in the complex and reference ensembles. The following induction proves that all these partition functions are nonzero and that the one-site conditional marginal at any active i has density proportional to \(e^{H_i}\) relative to its real reference marginal, with \(\operatorname{osc}H_i\le\eta\). Here \(\operatorname{osc} f=\sup_{x,y}|f(x)-f(y)|\). We fix a small absolute \(\eta>0\), then choose \(\delta\) sufficiently small independently of k and the frozen fields.

For a real reference probability P, if \(H\) has oscillation \(\eta\), then \(P_c=e^H P/P(e^H)\) has bounded variation at most 2 for small \(\eta\). More precisely for any *real* f,
\[
 |P_c(f)-P(f)|\le\frac{e^\eta}{2-e^\eta}\frac{\eta}{4}\operatorname{osc} f .
 \tag{1}
\]
Subtract one fixed value of H. Then \(|P(e^H)|\ge 2-e^\eta\), while \(\operatorname{osc} e^H\le e^\eta\eta\) by integration along line segments. Project \(e^H\) in a complex phase that makes its covariance with f real. The real covariance is bounded by the product of oscillations divided by four, by Cauchy–Schwarz and the variance bound for a bounded real random variable. This proves (1).

With no active sites the integral is one. For an active i, integrate over \(S\setminus\{i\}\) at fixed \(x_i=x\). By induction these lower partition functions are nonzero and have analytic logarithms determined from their real values. Their relative log (complex minus reference), plus the relative one-site log weight at i including its exterior fields, gives \(H_i(x)\) up to an irrelevant additive constant. For two choices x,x', interpolate the exterior field of i in the smaller system using \((1-t)\delta_x+t\delta_{x'}\), \(0\le t\le1\). The derivative of the smaller relative log partition is
\[
 \sum_{j\in S\setminus i}\{P_{c,j}(f_j^c-f_j^0)+(P_{c,j}-P_{0,j})(f_j^0)\},
\quad f_j^c=\phi_{ij}(x',\cdot)-\phi_{ij}(x,\cdot),
\]
where 0 denotes the reference value and each P is the corresponding one-site marginal of the smaller system with this interpolated exterior field. This identity follows by differentiating finite, nonzero bounded-spin integrals; the logarithms can equivalently be chosen by continuation from the reference parameters so differentiation in the real interpolation parameter is consistent. The first sum costs \(O(\delta)\) by the absolute mass bound and the pair perturbation. For the second, \(f_j^0\) is real and its oscillation is at most \(2T_0/(2k)\); each min difference in G has oscillation at most the change of its fixed argument, at most one. Thus (1), followed by integration in t, bounds
\[
               \operatorname{osc}H_i
     \le C\delta+\frac{e^\eta}{2-e^\eta}\frac{T_0}{4}\eta .
\]
The first term absorbs the change of the relative one-site log across x,x', including all exterior fields. Since \(T_0/4\le4/5\), choose \(\eta\) so the second coefficient is below \(9/10\), then choose \(C\delta\le\eta/10\). The resulting \(H_i\) proves nonvanishing of the new partition function on integration in i, since the conditional multiplier has normalized expectation bounded away from zero after subtracting a constant. It also gives the claimed marginal comparison. This proves the induction for every site, including systems with one or two new fixed spins.

On the resulting fixed complex neighborhood of the real interval, the first derivatives of \(\log Z\) with respect to T and v are \(O(k)\). Indeed the derivatives of site log weights are bounded, those of pair log weights are \(O(1/k)\), and the complex total variations of the one- and two-site marginal measures are at most 2 and 4, respectively. For the latter, integrate a conditional marginal at fixed first spin. Taking a smaller fixed neighborhood, Cauchy's estimate now bounds every fixed positive-order partial derivative of \(p_k\) uniformly. Local logarithms glue on a simply connected thin neighborhood of the interval since Z is nonzero there; choose the branch real for real parameters.

## Uniform scalar saddle

Let \(s_k\) maximize \(p_k(\cdot,1)\) on the real interval. It stays a fixed distance from both ends. Analyticity and strong concavity give \(p_{k,T}(s_k,1)=0\) and \(-C\le p_{k,TT}(s_k,1)\le-c\). Bounded third derivatives give an absolute \(\rho>0\) so small that the second derivative on \(|T-s_k|\le3\rho, |v-1|\le\rho'\) differs by less than \(c/4\) from the one at \((s_k,1)\), with fixed small \(\rho'\). For a further fixed shrinkage of \(\rho'\), the implicit equation \(p_{k,T}(s,v)=0\) has a unique solution \(s=s(v)\) near \(s_k\), with \(|s-s_k|\le C|v-1|\). For example apply contraction to \(s\mapsto s-p_{k,T}(s,v)/p_{k,TT}(s_k,1)\) on a disk of radius \(C|v-1|\). In particular \(\Re p_k(s,v)\ge p_k(s_k,1)-C|v-1|\).

Deform the middle real segment \([s_k-\rho,s_k+\rho]\) to the horizontal segment \(s+[-\rho,\rho]\) and two straight connectors at its ends. All deformations remain in the analytic neighborhood. By real strong concavity, on the real complements in \([a,A]\) the reference exponent is at most \(p_k(s_k,1)-c'\rho^2\). The same fixed loss, up to a factor two, holds in the real part relative to \(\Re p_k(s,v)\) on both complements and connectors, since first derivatives are bounded and \(|v-1|\) can be chosen much smaller than \(\rho^2\). The noncompact real tails already have a strict exponential loss since \(p_k(s_k,1)\ge-1\). On the shifted segment,
\[
 \Re[p_k(s+h,v)-p_k(s,v)]\le-c' h^2,\qquad -\rho\le h\le\rho,
\]
by the bound on the real part of the second derivative. Taylor at s and rescaling \(h=w/\sqrt k\) give, uniformly,
\[
 \int_{-\rho}^{\rho} e^{k p_k(s+h,v)}dh
 =\frac{e^{k p_k(s,v)}}{\sqrt{k}}
 \left(\sqrt{\frac{2\pi}{-p_{k,TT}(s,v)}}+o(1)\right).
\]
For example first integrate on bounded w using the uniform third derivative and then send the w cutoff to infinity using the displayed Gaussian bound. The root is the branch positive on positive real curvature parameters; its modulus is bounded below by an absolute constant. Exponentially small tails and connectors cannot cancel this main term for large k, proving the theorem there. The finitely many smaller k have positive transform at v=1 and each transform is analytic near v=1; a final absolute shrinkage covers all of them.
