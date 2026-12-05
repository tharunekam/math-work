# Finite-square zero-free tubes through any fixed number of hazard crossings

Let \(F_k(ku)\) be the exponential assignment transform of the independent rate-one \(k\)-by-\(k\) board, and put \(t=x+iy=k^2(1-u)\). For every fixed \(B>0\) there are constants \(c_B>0\) and \(x_B>1\) such that
\[
 x_B\le x\le Bk,\quad |y|\le c_B\,x^{3/4}/(\log x)^{1/4}
 \quad\Longrightarrow\quad F_k(ku)\ne0.                              \tag{1}
\]
The constants can depend on \(B\). This extends the [first-hazard endpoint argument](SQUARE_MESOSCOPIC_FIRST_HAZARD_CROSSING.md) to any fixed finite number of sign changes. The proof uses the finite [physical Poisson product and real growth estimate](SQUARE_FINITE_POISSON_TUBE.md). We keep its notation \(J_j(t)\) for the integrated hazard discount up to gap \(j\) and \(S_k(t)=\mathbb E\prod_{j<k}(1+J_j(t)/k)\) for the normalized physical transform.

It suffices to consider \(B\ge1,\ k/2\le x\le Bk\); the smaller range follows from [the positive-hazard estimate](SQUARE_MESOSCOPIC_LINEAR_TUBE.md). Choose \(p=\lceil4B\rceil+1\), \(N=\lceil L_B\sqrt{x\log x}\rceil\), and increase \(x_B\) so \(p<N\le \min(x,k)/2\), \(k\ge8B\). Write \(h=y/x\), \(r=x(1+h^2)\), and choose \(c_B\) so \(Nh^2\) is sufficiently small. All constants denoted \(C_B,c'_B\) below are independent of \(k,x,N,y\).

## Real potential with signed prefix hazards

Keep \(w_i=E_i/k\) for \(i\le p\), cutting off at \(w_i\le1\) for every such \(i\); denote this event by \(H\). For \(p<i\le N\) use \(v_i=c_i(x)E_i\), \(d_i=1/c_i(x)=(k-i)x/(ki-x)\), and \(Q_i=e^{-\sum_{p<l<i}v_l}(1-e^{-v_i})\). Truncate \(J_j\) at gap \(\min(j,N)\). For each \(j\), define \(l=\min(j,p)\) and \(b_j=\sum_{p<i\le\min(j,N)} d_iQ_i/k\), zero if the sum is empty. The \(b_j\) are nonnegative increasing concave functions, with \(b_j\le d_{p+1}/k\le C_B\), by telescoping the decreasing weights.

The prefix hazards in the \(w_i\) coordinates are \(\sigma_i=k(ki/x-1)/(k-i)\), increasing with \(i\) since \(x<k^2\). They satisfy \(|\sigma_i|\le C_B\) and \(1+\sigma_i=i(k^2-x)/(x(k-i))\ge c'_B>0\). The same bounds (with new constants) hold at \(r\le2Bk\). Put \(A_i=\max(0,-\sigma_i)\), \(\lambda_i=1-A_i\ge c'_B\), and
\[
 l_-=\#\{i\le l:\sigma_i<0\},\quad
 Z_j=\sum_{i\le l_-}A_iw_i,\quad P_j=\sum_{l_-<i\le l}\sigma_i w_i,\quad W_j=\sum_{i\le l}w_i .
\]
Set \(g_\sigma(w)=\int_0^w e^{-\sigma s}\,ds\). The real factor \(L_j=1+J_{\min(j,N)}(x)/k\) is
\[
 L_j=1+\sum_{i\le l}e^{-\sum_{a<i}\sigma_aw_a}g_{\sigma_i}(w_i)+e^{Z_j-P_j}b_j
    =e^{Z_j}(1+T_j).
\]
In this manuscript \(T_j\) denotes the nonnegative remainder in this last display.

To see its geometry, split \(T_j=D_j^-+D_j^+\). The part from the negative hazards is explicitly
\[
 D_j^-=\sum_{i=1}^{l_-}(A_i^{-1}-A_{i-1}^{-1})
       (1-e^{-\sum_{i\le a\le l_-}A_aw_a}),\qquad A_0^{-1}:=1.
\]
This is summation by parts in reverse order after removing \(e^{Z_j}\). The coefficients are nonnegative because \(1>A_1\ge A_2\ge\cdots\) on that prefix. The positive part \(D_j^+\) is the ordinary sum of forward discounted intervals for the nonnegative hazards followed by the suffix. Its nonzero reciprocal rates \(1/\sigma_i\) then \(d_i/k\) decrease, so forward summation by parts writes it as a nonnegative sum of \(1-e^{-\text{linear form}}\). An initial zero hazard contributes its \(w_i\) additively. Thus \(T_j\) is increasing and concave jointly in all coordinates. Every term on any ray has nonnegative first and third derivatives and nonpositive second derivative. The zero-gradient bounds at the origin propagate everywhere: \(0\le\partial_{w_i}T_j\le\lambda_i\) for \(i\le l\), \(0\le\partial_{v_i} T_j\le d_i/k\) on affected suffix indices. This follows directly by differentiating the positive telescoping representations; in particular negative-prefix derivatives at the origin equal \(A_i(A_i^{-1}-1)=1-A_i\).

On \(H\), \(c'_B(W_j+b_j)\le T_j\le C_B\). For the lower bound, the derivative of \(D_j^-\) in each negative coordinate is at least \(e^{-\sum_{a\le l_-}A_aw_a}(1-A_i)\), hence at least a positive constant there. Each positive prefix interval contributes at least \(c'_B w_i\) in the forward sum, and \(e^{-P_j}b_j\ge c'_B b_j\). All upper bounds follow from bounded prefix coordinates, hazards, and \(b_j\), including when a hazard equals zero.

The real negative log density for the truncated tilted expectation on \(H\) is
\[
 U=\sum_{i\le p}(k-(k-i)A_i)w_i+\sum_{i>p}d_i v_i-\sum_{j<k}\log(1+T_j).
\]
The Jacobian \(k^p\prod_{i>p}d_i\) is constant. This potential is convex. For an early coordinate
\[
 U_{w_i}=i+\sum_{j\ge i}\left[\lambda_i-\partial_{w_i}T_j/(1+T_j)\right]
 \ \ge\ i+c'_B\sum_{j\ge i}(W_j+b_j) \quad\text{on }H.               \tag{2}
\]
For suffix coordinate \(i\), \(U_i=d_i-\sum_{j\ge i} e^{-P_j}\partial_i b_j/(1+T_j)\ge d_i/k\). These bounds give strict positivity on the full positive orthant even without the \(H\)-specific second term. Write \(R=\nabla U\cdot(w,v)\). The chord argument of the positive-hazard estimate applies because the third radial derivative of each \(\log(1+T_j)\) is nonnegative. It gives \(R\le2U\), whence in the normalized real density on \(H\),
\[
 \mathbb E R\le N,\qquad \mathbb E e^{sR}\le(1-2s)^{-N},\quad 0\le2s<1.  \tag{3}
\]
The first assertion follows by integration by parts with nonnegative outgoing boundary contributions. The scaled box lies inside \(H\) for the second. Also
\[
 \sum_j T_j^2/(1+T_j)^2\le R.                                          \tag{4}
\]
Indeed, \(\nabla T_j\cdot(w,v)\le T_j\) by concavity, and \(\sum_jT_j\) is bounded by the linear term in \(U\) by the tangent bounds at the origin, since \(k-(k-i)A_i=i+(k-i)\lambda_i\).

## Uniform phase control

In the complex truncated integral vary the \(\sigma_i\) and the \(d_i\) using their same rational formulas at \(t\); keep the early \(w_i\) fixed. Analytic continuation from the positive axis up to the chosen \(t\) follows on the disk \(r<(p+1)k\). There all suffix reciprocal hazards have positive real parts, the early times are bounded, and the finite products have a common integrable majorant on compact subsets in both representations. Let \(Q(t)\) and \(Q(x)\) denote these truncated expectations including the cutoff.

Write \(\beta_i=x/(ki-x)\), \(a_i=1+\beta_i\) for suffix indices only. They satisfy \(0\le\beta_i<1\), and \(\delta_i=d_i(t)/d_i-1=ih a_i+e_i\), \(|e_i|\le C h^2\). Set \(b_j^a=\sum a_i d_i Q_i/k\) over the indices of \(b_j\). For early indices,
\(\sigma_i(t)-\sigma_i=-i\gamma_i h/(1+ih)\) with \(\gamma_i=k^2 i/[(k-i)x]\le C_B\). If \(H_j\) denotes the first-order coefficient from changing the prefix hazards in \(L_j\) alone, namely \(H_j=-\sum_{i\le l}\gamma_i\partial_{\sigma_i}L_j\) with suffix \(b_j\) fixed, the coefficient of \(-ih\) in the log integrand excluding the Jacobian is
\[
 V=\sum_{i>p}a_i d_iv_i-\sum_j
    \left[\frac{e^{-P_j}b_j^a}{1+T_j}+\frac{H_j}{L_j}\right].        \tag{5}
\]

Here are bounds for the prefix terms, with their dependence on the number of coordinates explicit through the fixed constant \(B\). The original sum defining \(L_j\) can be viewed as an integral over a path of length \(W_j\), followed by its final attenuation times \(b_j\). Differentiating an attenuation with respect to \(\sigma_i\) multiplies it by minus the elapsed length of time in that interval, at most \(w_i\). On \(H\), all attenuations and their inverses are bounded by \(C_B\). Therefore \(|H_j|\le C_B W_j(W_j+b_j)\). Differentiating this explicit integral in an affected \(w_i\) introduces an endpoint term of size \(O_B(W_j)\), and derivatives of elapsed times bounded by one and of attenuations bounded by \(C_B\) on later intervals. Thus \(|\partial_{w_i}H_j|\le C_B(W_j+b_j)\). Differentiating in a suffix coordinate only differentiates the final \(b_j\), giving \(|\partial_{v_i}H_j|\le C_B W_j\,\partial_i b_j\). The same integral differentiated twice in bounded combinations of the \(\sigma_i\) has modulus at most \(C_B W_j^2(W_j+b_j)\), also along their complex segment.

It follows from (2) that \(|V_{w_i}|\le C_B U_{w_i}\): each derivative of the suffix numerator term in (5) costs \(O_B(b_j)\), and each \(H_j/L_j\) term costs \(O_B(W_j+b_j)\), since \(1\le L_j\le C_B\) with bounded first derivatives on \(H\). For an affected suffix coordinate \(i\) write \(D=\partial_i b_j\). The quantity
\[
 E_{ij}=d_i/k-e^{-P_j}D/(1+T_j)
\]
controls \(D(W_j+b_j)/C_B\) on \(H\), because \(D\le d_i/k,\ e^{-P_j}\le1\), and \(T_j\ge c'_B(W_j+b_j)\). Hence \(|\partial_i(H_j/L_j)|\le C_B E_{ij}\). For the suffix term use \(b_j^a\le2b_j\) and \(|a_iD-\partial_i b_j^a|\le2(d_i/k-D)\), from telescoping the decreasing suffix rates exactly as for the all-positive tilt. Differentiating that quotient and subtracting \(a_i e^{-P_j}D/(1+T_j)\) gives two errors bounded by \(C_B E_{ij}\), using \(e^{-P_j}b_j\le T_j\). Since \(\sum_{j\ge i}E_{ij}\le U_i\), we have \(|V_i|\le C_B U_i\) in every coordinate.

In log coordinates the Hessian of the negative log density is at least the positive diagonal of coordinate times corresponding \(U_i\); the additional matrix is a congruence of \(\nabla^2 U\succeq0\). The log-coordinate cutoff domain is convex. The Brascamp–Lieb variance inequality on convex domains, or smooth bounded convex exhaustion followed by convergence of the integrals, gives \(\operatorname{Var}V\le C_B\mathbb E R\le C_B N\). The original and gradient-square integrals exist by the coordinate exponential tails and the gradient bound. [Convex-domain variance inequality, Theorem 2.1](https://www.numdam.org/article/M2AN_2009__43_3_445_0.pdf)

The complex log integrand relative to the real one is \(-ihV+W\), with \(|W|\le C_B h^2R\). The suffix changes linear in \(e_i\) cost at most \(Ch^2\sum v_iU_i\), by \(d_iQ_i/k\ge v_i\partial_i b_j\) and \(\sum_{j\ge i} e^{-P_j}/[k(1+T_j)]\le1\). For the prefix Taylor remainder, including its cross term with varying \(b_j\), the preceding differentiated integral bounds give \(C_B h^2 W_j(W_j+b_j)\) per factor. On summing, (2) bounds this by \(C_B h^2\sum_{i\le p} w_iU_{w_i}\). Finally \(|L_j(t)-L_j|\le C_B|h|(b_j+W_j(W_j+b_j))\le C_B|h|T_j\); use (4) for the quadratic logarithmic error (on \(H\), \(L_j\ge1+T_j\)). All logs lie in their Taylor disks for sufficiently small \(c_B\).

Since every suffix Jacobian factor has \(|d_i(t)/d_i|\ge1\), centering the phase using its variance and inserting the exponential remainder with (3) proves \(|Q(t)|\ge(3/4)Q(x)\) when \(Nh^2\) is sufficiently small depending only on \(B\).

## Relative errors for the physical product

The cutoff error at the positive real parameter \(r\) is exponentially small relative to \(S_k(r)\). Condition on all gaps other than a given prefix coordinate. In each affected full factor the dependence on \(w=w_i\) has form
\[
 L(w)=1+P+D\,[g_\sigma(w)+e^{-\sigma w}b],\qquad P,b\ge0,\quad 0<D\le1+P.
\]
Here \(P\) is the accumulated discounted integral in the preceding intervals, \(D\) their terminal attenuation, and \(b\) the succeeding portion. The inequality for \(D\) follows by integrating \(D'=-\sigma D\le D\) along the preceding path in units \(E/k\), since all its hazards satisfy \(\sigma\ge-1\). Thus \(L(w)/L(0)\le 1+g_{-a}(w)\), choosing \(0<a<1\) with \(-\sigma_i(r)\le a\) for all early indices, uniformly depending only on \(B\). Indeed the ratio is a weighted average of \(1+[D/(1+P)]g_\sigma(w)\) and \(e^{-\sigma w}\), each bounded by \(1+g_{-a}(w)\). It is also at least \(e^{-C_B w}\). For \(w\ge1\), concavity of \(\log(1+g_{-a}(w))\), which equals \(aw+\log(1+(a^{-1}-1)(1-e^{-aw}))\), gives \(\log(1+g_{-a}(w))\le w\log(1+g_{-a}(1))\) with \(\log(1+g_{-a}(1))<1\). The integral against \(k e^{-kw}\) over \(w\ge1\) thus costs at most \(C_B e^{-c'_B k}\) times the conditional product at zero. The integral on \(0\le w\le1/k\) dominates a fixed positive multiple of that product. A union bound over the fixed \(p\) prefix gaps bounds the total cutoff error. Absolute values of complex factors are dominated by their full real counterparts at \(r\).

On \(H\) the prefix attenuation has modulus at most \(C_B\). Beyond the prefix, \(c_i(r)\ge i/(2r)\) since \(p>4B\) and \(r\le2Bk\). For \(j>N\),
\[
 |J_j(t)-J_N(t)|\le (C_B r/N)\exp[-\sum_{i=p+1}^N iE_i/(2r)] .
\]
Telescope products as in the positive tilt proof. Every untouched factor is dominated by its full real counterpart, which is at least one. Conditional on the prefix, the full real product increases in every suffix gap by its positive-hazard telescoping representation. The tail bound is decreasing in those independent gaps. Opposite-monotonicity association therefore gives a truncation error at most \(S_k(r)(C_B r/N)\prod_{i=p+1}^N(1+i/(2r))^{-1}=o(S_k(r))\), by \(r\le2x,\ N\le x/2,\ N\gg p\) and large fixed \(L_B\). Taking \(r=x\) gives \(Q(x)\ge(1-o(1))S_k(x)\). The finite positive-Laplace growth estimate gives \(S_k(r)/S_k(x)\le\exp(Cy^2/x^{3/2})=O(1)\). Hence the complex truncation and cutoff errors are uniformly \(o(S_k(x))\); the finite physical factorization now proves (1).
