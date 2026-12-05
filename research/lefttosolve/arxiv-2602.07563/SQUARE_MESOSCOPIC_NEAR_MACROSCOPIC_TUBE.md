# A finite-square tube through the scale \(k^2/(\log k)^3\)

There are absolute positive constants \(c_0,c_1,x_0\) such that the physical exponential \(k\)-by-\(k\) assignment transform is nonzero at \(u=1-(x+iy)/k^2\) whenever
\[
 x_0\le x\le \frac{c_0k^2}{(\log(2k))^3},\qquad
 |y|\le \frac{c_1 x^{3/4}}{(\log x)^{1/4}}.                    \tag{1}
\]
Here the physical argument of the unnormalized cost is \(ku\). This bounds a tube along the real direction near the first pole. It leaves other points of the unit disk open.

For \(x\le k\) use the [first-hazard crossing argument](SQUARE_MESOSCOPIC_FIRST_HAZARD_CROSSING.md). Consider \(k\le x\), put \(B=x/k\), \(p=\lceil4B\rceil+1\) and \(N=\lceil L\sqrt{x\log x}\rceil\) with \(L\) an absolute large constant. Increase \(x_0\) as needed. Then \(p\ll N\le k/2\), \(N\le x/2\), \(B\le c_0k/\log^3(2k)\) and \(k^2-x\ge k^2/2\). All constants below are absolute.

Use the [finite physical Poisson product](SQUARE_FINITE_POISSON_TUBE.md) \(S_k(t)=\mathbb E\prod_{j<k}(1+J_j(t)/k)\), \(t=x+iy\), with independent unit exponential gaps \(E_i\), hazards \(c_i(t)=(ki/t-1)/(k-i)\), and \(J_j\) the integral of the resulting attenuation through gap \(j\). The physical transform differs by its nonzero pole factor. Let \(h=y/x,\ r=x(1+h^2)\). The tube width gives \(Nh^2\le C L c_1^2\).

## Dyadic cutoff and real tails

Use the early coordinates \(w_i=E_i/k\), \(1\le i\le p\). For dyadic \(d=1,2,4,\ldots\le p\), form the consecutive block \(I_d=[d,2d)\cap[1,p]\). Write \(W_d=\sum_{i\in I_d}w_i\). Take \(M=1+\lfloor\log_2 p\rfloor\), \(\tau=1/M\) and impose \(W_d\le\tau\) on every block, calling the resulting event \(H\). In particular \(\sum_{i\le p}w_i\le1\). The real domain is a product of simplexes; the constraint \(\sum_{i\in I_d}\exp(s_i)\le\tau\) is convex in log coordinates.

At both \(t_0=x,r\), the real early hazards \(\sigma_i(t_0)=k c_i(t_0)\) have bounded absolute value, since \(p\le6B\) and \(k-i\ge k/2\). In block \(I_d\),
\[
  1+\sigma_i(t_0)=\frac{i(k^2-t_0)}{t_0(k-i)}\ge c d/B .
\]
Choose \(0<\eta=c'd/B\le1\) below this bound. Condition on every gap outside that block, with no restrictions on other early gaps. Each factor of the full \(t_0\)-product divided by its value at zero block lengths is between \(e^{-C W_d}\) and \(1+g_{-(1-\eta)}(W_d)\), where \(g_\sigma(v)=\int_0^v e^{-\sigma z}\,dz\). Indeed an incoming attenuation \(D\) and previous integral \(P\) in units \(w=E/k\) satisfy \(D\le1+P\) by integrating \(D'=-\sigma D\le D\). The integrated block reward is at most \(g_{-(1-\eta)}(W_d)\); its final attenuation is between \(e^{-C W_d}\) and \(e^{(1-\eta)W_d}\), also for a factor ending inside the block. Comparing the initial and the future portions separately gives the ratio bounds.

For \(f(v)=\log(1+g_{-(1-\eta)}(v))\), one has \(f(0)=0,\ f'(0)=1\) and \(f''(v)=-\eta e^{(1-\eta)v}/(1+g_{-(1-\eta)}(v))^2\). Thus \(f\) is concave and \(f(v)\le(1-c\eta\tau)v\) for \(v\ge\tau\), by first integrating \(f''\le-c\eta\) on \([0,\tau]\). Write \(l=|I_d|\le d\). Against the original gamma density \(k^l W^{l-1}e^{-kW}/(l-1)!\), the product over at most \(k\) factors on \(W\ge\tau\), relative to the zero-block value, integrates to at most
\[
  (2/(c\eta\tau))^l e^{-c k\eta\tau^2/2}.
\]
The full conditional integral divided by the zero-block value is at least \(e^{-C l}\): integrate over \(w_i\le1/k\) for every block index and use the lower bound. Since \(\log(1/(\eta\tau))\le C\log(2k)\), the conditional relative excluded mass is at most
\[
 \exp\left(Cd\log(2k)-\frac{c k d}{B M^2}\right)\le k^{-3d}
\]
after choosing \(c_0\) small enough. The fixed-\(c_0\) inequality is uniform, also for bounded \(B\). A union bound gives \(o(1)\) relative mass outside \(H\). Absolute values of physical complex factors are bounded by the full real factors at \(r\), since \(\Re c_i(t)=c_i(r)\).

On \(H\), truncate each factor at gap \(\min(j,N)\). The early attenuation is bounded uniformly. All later real hazards satisfy \(c_i(r)\ge i/(2r)\) for \(i>p\). The remainder of each integrated discount after gap \(N\) has modulus at most
\[
 (C r/N)\exp\left(-\sum_{i=p+1}^N i E_i/(2r)\right).
\]
Telescope the products, using \(1/k\) per difference. Every other factor is bounded by its full real value, at least one. Conditional on the prefix, the full real product is increasing in all suffix gaps, by telescoping the decreasing positive reciprocal hazards. Independent coordinates and opposite monotonicity bound the relative error by
\[
 (Cr/N)\prod_{i=p+1}^N(1+i/(2r))^{-1}=o(1).
\]
Here \(p/N\to0,\ N\le x/2,\ r\le2x\), and \(L\) can be chosen large. The common comparison factor is \(S_k(r)\). The positive Laplace estimate in the [finite product proof](SQUARE_FINITE_POISSON_TUBE.md) gives \(S_k(r)/S_k(x)\le\exp(Cy^2/x^{3/2})=O(1)\). Thus it suffices to prove a fixed relative lower bound for the complex truncated product on \(H\) compared to its real counterpart there.

## Uniform estimates for the truncated positive tilt

Use \(v_i=c_i(x)E_i,\ d_i=1/c_i(x)\) for \(p<i\le N\), and \(Q_i=e^{-\sum_{p<l<i}v_l}(1-e^{-v_i})\). For each factor let \(l=\min(j,p)\) and let \(b=k^{-1}\sum_{p<i\le\min(j,N)}d_iQ_i\) be its discounted suffix. Then \(0\le b\le d_{p+1}/k\le1\). Below, sums over early \(i\) for this factor end at \(l\). Write \(\sigma_i=\sigma_i(x),\ A_i=(-\sigma_i)_+,\ \lambda_i=1-A_i\). For \(i\le p\) put \(\gamma_i=k^2i/[(k-i)x]\); then \(\gamma_i\le C\lambda_i\), since for negative hazards their ratio is \(k^2/(k^2-x)\) and for nonnegative hazards \(\gamma_i\le C\). Write \(M_{\le i}=\sum_{s\le i}\lambda_s w_s,\ W_{>i}=\sum_{i<s\le l} w_s\), and \(M_l=M_{\le l}\).

Use the factorization \(L_j=1+J_{\min(j,N)}(x)/k=e^{Z_j}(1+T_j)\), \(Z_j=\sum_{i\le l}A_iw_i\), from the signed-prefix argument for fixed multiples of the rank. For clarity its negative-prefix part is
\[
 T^-_j=\sum_{v=1}^{l_-}(A_v^{-1}-A_{v-1}^{-1})
       \left(1-e^{-\sum_{s=v}^{l_-}A_s w_s}\right),
 \quad A_0^{-1}=1 ,
\]
where the negative hazards form the initial block \(1,\ldots,l_-\). The rest is the ordinary forward discounted sum over nonnegative hazards and the suffix, telescoping with decreasing reciprocal rates. Zero hazards contribute their lengths additively. Thus \(T=T_j\) is increasing and concave and its derivative at an early coordinate is at most \(\lambda_i\). On \(H\), all early attenuations and their inverses are bounded by absolute constants, so
\[
 c(M_l+b)\le T\le C,\qquad
  G_i:=\lambda_i-\frac{\partial_{w_i}T}{1+T}
      \ge c\{M_{\le i}+\lambda_i(W_{>i}+b)\}.                     \tag{2}
\]
For the lower bound on \(T\) integrate the negative derivative lower bound \(e^{-\sum A_s w_s}\lambda_i\); each positive-hazard length and the final \(b\) have bounded-below attenuation. For (2), when \(A_i>0\), applying \(1-e^{-z}\ge c z\) for \(0\le z\le1\) in the differentiated reverse sum gives
\[
 \lambda_i-\partial_{w_i}T
 \ge c\left[A_i\sum_{s\le i}\lambda_s w_s+
       \lambda_i\sum_{i<s\le l_-}A_s w_s\right].
\]
This follows by summing the reciprocal increments up to \(\min(s,i)\). Add \(\lambda_i T\), divide by \(1+T\), and use \(A_s+\lambda_s=1\). For \(A_i=0\), all subsequent early \(\lambda_s\) equal one, and \(\lambda_i T\) alone gives (2).

The convex tilted potential equals
\[
 U=\sum_{i\le p}(k-(k-i)A_i)w_i+\sum_{p<i\le N}d_iv_i-\sum_{j<k}\log(1+T_j).
\]
Hence \(U_{w_i}=i+\sum_{j\ge i}G_{ij}\). For a suffix index, put \(D_i=\partial_{v_i}b\) and \(P=\sum_{s\le l}(\sigma_s)_+w_s\); then \(0\le D_i\le d_i/k\) and
\[
 E_{ij}=d_i/k-e^{-P}D_i/(1+T)\ge c D_i(M_l+b),\qquad
 \sum_{j\ge i}E_{ij}\le U_{v_i}.
\]
Every coordinate derivative of \(U\) is positive. Set \(R=\nabla U\cdot(w,v)\). The radial third derivative of each \(\log(1+T_j)\) is nonnegative by the telescoping representations. The chord inequality consequently gives \(R\le2U\). Integration by parts on the simplex product gives \(\mathbb E R\le N\), since the boundary flux from the vector field of coordinates is nonnegative, and exponential tails handle the unbounded suffix. The dilation \((w,v)\mapsto(1-2s)(w,v)\) stays in \(H\), giving \(\mathbb E e^{sR}\le(1-2s)^{-N}\) for \(0\le2s<1\). Also \(\sum_j T_j^2/(1+T_j)^2\le R\) by concavity and the tangent bounds for \(T_j\).

## Phase gradient and remainder without a surplus-dependent loss

As in the signed-prefix proof, use the complex versions of \(\sigma_i\) and the \(d_i\) in the truncated integral, leaving the early and transformed suffix coordinates fixed. The identity follows on the disk \(|t|^2/\Re t<(p+1)k\) by analytic continuation from the positive real change of variables, since early lengths are bounded there and every complex suffix rate and reciprocal has positive real part.

Write \(a_i=1+x/(ki-x)\le2\) on the suffix and \(b^a=k^{-1}\sum a_i d_iQ_i\). In an early path of length \(W=\sum_{i\le l}w_i\), write \(D(s)\) for the attenuation and \(\Gamma(s)\) for the integral of the piecewise constant \(\gamma_i\) through time \(s\). The first prefix variation in \(L_j\) is
\[
 H_j=\int_0^W D(s)\Gamma(s)\,ds+D(W)\Gamma(W)b.
\]
In particular
\[
 |H_j|\le C\left(\sum_{i\le l}w_i M_{\le i}+M_l b\right)
       \le C\sum_{i\le l} w_i G_{ij}.                              \tag{3}
\]
The phase, apart from the constant Jacobian, has real first variation
\(V=\sum_{i>p}a_i d_iv_i-\sum_j[e^{-P}b^a/(1+T_j)+H_j/L_j]\) in the coefficient of \(-ih\).

For each early index \(i\), factor the remaining prefix at the endpoint of gap \(i\). Write \(L=L_{\le i}+D_*b_*\), where \(D_*\) is the attenuation through \(i\) and \(0\le b_*\le C(W_{>i}+b)\). The corresponding marked decomposition is
\[
 H=H_{\le i}+D_*[\Gamma_i b_*+H_*].
\]
Here \(\Gamma_i=\Gamma(\sum_{s\le i}w_s)\), and the marked future \(H_*\) has modulus at most \(C(W_{>i}+b)\). The future \(b_*,H_*\) are independent of \(w_i\). The bound \(|H_{\le i}|+|\partial_{w_i}H_{\le i}|\le C M_{\le i}\) follows by differentiating only the endpoint of its terminal interval. On \(H\), \(L\ge1\) and \(|\partial_{w_i}L|\le C\). Crucially
\[
 |\partial_{w_i}\log(D_*/L)|\le C\lambda_i .
\]
For a negative hazard \(-\sigma_i-\partial_{w_i}\log L=-\partial_{w_i}T/(1+T)\); for a nonnegative hazard both terms are bounded and \(\lambda_i=1\). Since \(\partial_{w_i}\Gamma_i=\gamma_i\le C\lambda_i\), (2) bounds \(|\partial_{w_i}(H/L)|\le C G_{ij}\). The same normalized attenuation estimate at the end of the full prefix bounds \(|\partial_{w_i}(e^{-P}b^a/(1+T))|\le C\lambda_i b\).

For a suffix coordinate only \(b\) varies inside \(H/L\). Its derivative with respect to \(b\) is \(D(W)(\Gamma(W)-H/L)/L=O(M_l)\); hence \(|\partial_{v_i}(H/L)|\le C E_{ij}\). For the other quotient one has \(b^a\le2b\) and \(|a_iD_i-\partial_i b^a|\le2(d_i/k-D_i)\), by the decreasing suffix weights. Differentiation gives \(|\partial_i(e^{-P}b^a/(1+T))-a_i e^{-P}D_i/(1+T)|\le C E_{ij}\). Altogether \(|\partial_i V|\le C \partial_i U\) for every coordinate, with an absolute constant. On the convex log-coordinate domain the Hessian of \(U(e^s)-\sum s_i\) dominates \(\operatorname{diag}(e^{s_i}U_i)\). The convex-domain Brascamp–Lieb variance inequality gives \(\operatorname{Var}(V)\le C\mathbb E R\le CN\).

For completeness the complex error after this first variation satisfies \(|W_{\rm err}|\le C h^2R\). The early hazard changes are \(-ih\gamma_i+O(h^2\gamma_i)\), and a second marked derivative of the prefix integrals is controlled by the right hand side of (3), because \(\Gamma(s)^2\le C\Gamma(s)\) and complex attenuations are uniformly bounded. The cross term from changing the suffix is \(O(h^2 M_l b)\), also covered by (3). The suffix coefficients satisfy \(d_i(t)/d_i=1+ih a_i+e_i,\ |e_i|\le Ch^2\). Their terms linear in \(e_i\) cost at most \(Ch^2\sum v_iU_{v_i}\): for each affected \(i\), \(d_iQ_i/k\ge v_iD_i\) and \(Q_i\le v_i\), giving
\[
 0\le d_i v_i-\sum_{j\ge i}e^{-P_j}d_iQ_i/[k(1+T_j)]
       \le v_i U_{v_i}.
\]
Finally \(|L_j(t)-L_j(x)|\le C|h|(M_l+b)\le C|h|T_j\) and \(L_j(x)\ge1+T_j\). The quadratic logarithmic errors sum to \(Ch^2R\). This proves the asserted bound after summing (3).

Each suffix Jacobian satisfies \(|d_i(t)/d_i|\ge1\). Centering the real phase and using its variance gives a loss at most \(h^2\operatorname{Var}(V)/2\); the additional exponential remainder costs at most \(\mathbb E(e^{C h^2 R}-1)=O(N h^2)\). Choose \(c_1\) so these two losses total less than \(1/4\). The complex truncated integral has modulus at least \(3/4\) of the real truncated integral. The two physical tail estimates above are \(o(S_k(x))\), giving (1).
