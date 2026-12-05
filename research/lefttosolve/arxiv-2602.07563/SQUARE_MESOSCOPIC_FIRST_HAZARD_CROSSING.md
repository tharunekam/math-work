# A uniform finite-square edge tube through the first hazard crossing

Let \(F_k\), \(t=x+iy=k^2(1-u)\), and \(S_k\) be the finite-square matching transform and its pole-normalized Poisson product as in [the physical construction](SQUARE_FINITE_POISSON_TUBE.md). There are absolute \(x_0,c>0\) such that
\[
 F_k(ku)\ne0\qquad
 \left(x_0\le x\le k,\quad |y|\le c\,x^{3/4}/(\log x)^{1/4}\right).       \tag{1}
\]
In particular the width in (1) persists at \(x=k\), where the first real hazard vanishes. For \(x\le k/2\) this follows from [the finite-dimensional tilt estimate](SQUARE_MESOSCOPIC_LINEAR_TUBE.md). We prove it for \(k/2\le x\le k\) using a real coordinate for the first holding time. All constants in this argument are absolute.

## The truncated integral

Take \(N=\lceil L\sqrt{x\log x}\rceil\le x/2\) with \(L\) large and \(x_0\) chosen afterward. Write \(h=y/x\) and \(r=x(1+h^2)=1/\Re(1/t)\). Choose \(c\) small enough that \(Nh^2\) is a small absolute constant and \(r\le1.01k\). Keep the physical first holding time in units \(w=E_1/k\), putting
\[
 \sigma=k c_1(x)=\frac{k}{k-1}(k/x-1),\quad
 \gamma=\frac{k^2}{(k-1)x},\quad e=e^{-\sigma w},\quad
 g=\int_0^w e^{-\sigma s}ds,\quad G=\int_0^w s e^{-\sigma s}ds.
\]
Here \(0\le\sigma\le2\) and \(0<\gamma\le4\). Use \(v_i=c_i(x)E_i\) and \(d_i=1/c_i(x)\) for \(2\le i\le N\), \(c_i(x)=(ki/x-1)/(k-i)\). For \(j=1,\ldots,k-1\), let \(I_j=\{i:2\le i\le\min(j,N)\}\) and
\[
 Q_i=e^{-\sum_{2\le p<i}v_p}(1-e^{-v_i}),\quad
 b_j=\sum_{i\in I_j}(d_i/k)Q_i,\quad
 L_j=1+g+eb_j,\quad
 U=kw+\sum_{i=2}^N d_i v_i-\sum_j\log L_j .
\]
Use the region \(0\le w\le1\) and \(v_i\ge0\). Its integral of \(e^{-U}\), times \(k\prod_{i\ge2}d_i\), is the real expectation \(P_N^<(x)\) of the physically truncated product on \(E_1\le k\). In its analytic continuation keep \(w\) fixed and replace \(d_i\) and \(\sigma\) in the integrand and Jacobian by their values at \(t\). This gives the physical truncated integral \(P_N^<(t)\). Indeed on the connected disk \(r<2k\) the suffix reciprocal hazards have positive real parts. On compact subsets the bounded first holding interval and the finite product give a common integrable majorant in both representations. The formulas agree at positive real \(x<k\) by substitution, and the identity theorem applies, including at \(x=k\).

For the real base \(0\le b_j\le d_2/k\le1\); \(e\ge e^{-2}\) on \(w\le1\). Each \(L_j-1\) is increasing and concave in all variables. For \(\sigma>0\) this follows by telescoping the decreasing list \(1/\sigma,d_2/k,d_3/k,\ldots\) against the successive attenuation intervals \(\sigma w,v_2,\ldots\); at \(\sigma=0\) the expression is \(w+b_j\). The same representation shows along any ray that the odd derivatives of orders one and three are nonnegative and the second derivative is nonpositive. In particular \(0\le (L_j)_w=e(1-\sigma b_j)\le1\), and \(0\le\partial_i L_j\le d_i/k\) for \(i\ge2\). Thus \(U\) is convex, all coordinate derivatives are strictly positive, and \(U(0)=0\).

Write
\[
 R=wU_w+\sum_{i=2}^N v_iU_i,\qquad
 \ell_j=1-(L_j)_w/L_j.
\]
On \(0\le w\le1\), \(1\le L_j\le3\) and \(L_j-1\ge e^{-2}(w+b_j)\); hence \(\ell_j\ge c_0(w+b_j)\) and \(U_w=1+\sum_j\ell_j\). The chord argument for the ray derivative of \(\sum_j\log L_j\) in the tilt estimate gives \(R\le2U\) verbatim. Scaling shrinks this domain, so in its normalized real density
\[
 \mathbb E e^{sR}\le (1-2s)^{-N}\quad(0\le2s<1),\qquad \mathbb E R\le N.   \tag{2}
\]
Integration by parts gives the second inequality; the omitted boundary at \(w=1\) subtracts a nonnegative term.

## The phase and the remainder with the first time fixed

For \(i\ge2\) put \(\beta_i=x/(ki-x)<1\), \(a_i=1+\beta_i\le2\). Define \(b_j^a\) by inserting \(a_i\) into the sum for \(b_j\), and \(H_j=G+web_j\). The coefficient of \(-ih\) in the complex log integrand, excluding the Jacobian, is
\[
 V=\sum_{i\ge2}a_i d_i v_i-\sum_j (e b_j^a+\gamma H_j)/L_j.
\]
Indeed \(d_i(t)/d_i=1+ih a_i+O(h^2)\) and \(\sigma(t)-\sigma=-i\gamma h/(1+ih)\). All these remainder constants are uniform.

We show \(|\partial_i V|\le C U_i\) in every coordinate. For \(i\ge2\) and \(i\in I_j\), write \(D_j=\partial_i b_j\). Telescoping the suffix gives \(0\le D_j\le d_i/k\) and \(|a_iD_j-\partial_i b_j^a|\le2(d_i/k-D_j)\) as in the tilt estimate. These bounds control the first numerator \(e b_j^a\) after subtracting \(a_iU_i\): the two errors per term are at most \(2e(d_i/k-D_j)/L_j\) and \(2(e b_j)eD_j/L_j^2\). Both are at most \(2(d_i/k-eD_j/L_j)\). For the other numerator,
\[
 \partial_i(H_j/L_j)=eD_j\,[w(1+g)-G]/L_j^2 .
\]
This is at most \(C(d_i/k-eD_j/L_j)\), since \(0\le w(1+g)-G\le2w\le C(L_j-1)\). The sums of the comparison terms over affected \(j\) are at most \(U_i\). For the \(w\) derivative, \(|\partial_w(e b_j^a/L_j)|\le C b_j\) and \(|\partial_w(H_j/L_j)|\le C(w+b_j)\). These follow by differentiating, using \(G'=we\), \(H_j=O(w^2+wb_j)\), and \(0\le (L_j)_w\le1\). Summing and using the lower bound for \(\ell_j\) gives \(|V_w|\le C U_w\).

Use coordinates \((\log w,\log v_2,\ldots,\log v_N)\). The Hessian of the negative log density is bounded below by the diagonal with entries \(wU_w,v_2U_2,\ldots,v_NU_N\). The Brascamp–Lieb variance inequality and (2) give \(\operatorname{Var}V\le C\,\mathbb E R\le CN\). For the restriction \(\log w\le0\), one may approximate its indicator by adding smooth convex penalties \(M(\max(\log w,0))^4\) to the potential on all of \(\mathbb R^N\), then take \(M\to\infty\). The real potential is convex in log coordinates on the entire domain \(w>0\), as the same telescoping and derivative sign bounds hold there. To justify passing to the limit outside \(w\le1\), every gradient is bounded by a polynomial in \(w\) for fixed \(k,x\), with denominators \(L_j\ge1\), and \(U_w\ge1,\ U_i\ge d_i/k\). The diagonal inverse-Hessian estimate therefore supplies an integrable polynomial majorant times the original density in \(w,v\). At \(\sigma=0\) the factors \(L_j\) grow at most linearly in \(w\); exponential tails still hold.

For completeness, the finite log likelihood relative to the real integrand has the form \(-ihV+W\) with \(|W|\le Ch^2R\) on \(w\le1\). Here are the three estimates ensuring uniformity. First the \(O(h^2)\) errors in the suffix multipliers \(d_i(t)/d_i\) have linear contribution at most \(Ch^2\sum_{i\ge2}v_iU_i\), by \(d_iQ_i/k\ge v_i\partial_i b_j\) and \(\sum_{j:i\in I_j}e/(kL_j)\le1\). Next Taylor expansion of \(g\) and \(e\) in \(\sigma\), including the cross term with the suffix, gives per factor an error \(O(h^2(w^2+wb_j))\). Indeed \(G\le w^2/2\), \(|\partial_\sigma^2 g|\le Cw^3\), the second derivative of \(e\) is bounded by \(Cw^2\) along the complex segment, and the suffix variation is \(O(|h|b_j)\). Division by \(L_j\) and summation cost at most \(Ch^2 wU_w\). Finally \(|L_j(t)-L_j|\le C|h|(b_j+w^2+wb_j)\le C'|h|(L_j-1)\), so the quadratic logarithm costs \(Ch^2\sum_j (L_j-1)^2/L_j^2\le Ch^2 R\). For this last inequality use concavity \(\nabla L_j\cdot(w,v)\le L_j-1\) and \(\sum_j(L_j-1)\le kw+\sum d_i v_i\), since \(g\le w\), \(e\le1\), \(Q_i\le v_i\). Taking \(c\) small puts every logarithm in its Taylor disk.

Centering \(V\), using its variance bound, and then using (2) to insert \(e^W\) yields \(|P_N^<(t)|\ge\tfrac34 P_N^<(x)\) for sufficiently small \(Nh^2\). The suffix Jacobian can only increase that lower bound: all \(\beta_i<1\) give \(|d_i(t)/d_i|\ge1\).

## Removing the real cutoff and truncation

At real parameter \(r\in[k/2,1.01k]\) the suffix hazards are positive and satisfy \(c_i(r)\ge i/(3r)\) for \(i\ge2\). Although \(\sigma(r)\) can be negative, \(\sigma(r)\ge-0.02\). Conditional on all suffix gaps, the full real product is \(\prod_j L_j(w;r)\) with suffix integrals \(b_j\ge0\). Every factor increases in \(w\). If \(\sigma(r)\ge0\), this is because \(b_j\le d_2(r)/k\le1/\sigma(r)\) when \(\sigma(r)>0\); if \(\sigma(r)\le0\), the derivative has the same sign directly. Moreover
\[
 L_j(w;r)\le(1+w)e^{0.02w}L_j(0;r).
\]
The conditional integral over \(w\ge1\) against \(k e^{-kw}dw\) is therefore at most \(Ce^{-c_1k}\prod_j L_j(0;r)\), using \(\log(1+w)\le w\log2\) there. The integral over \(0\le w\le1/k\) is at least \((1-e^{-1})\prod_j L_j(0;r)\). The contribution of the excluded region to the full real product is at most \(Ce^{-c_1 k}S_k(r)\), uniformly in the suffix. Since the full complex product is dominated by the full real one at \(r\), the same upper bound controls this discarded contribution at \(t\).

When \(w\le1\), the first attenuation has modulus at most \(e^{0.02}\). Thus for \(j>N\),
\[
 |J_j(t)-J_N(t)|\le e^{0.02}(3r/N)\exp[-\sum_{i=2}^N iE_i/(3r)].
\]
Telescope the difference of the full and truncated products on this event. Each untouched factor is bounded by its corresponding full real factor, which is at least one. The full real product increases in each suffix holding time by the positive-hazard telescoping there; the first factor multiplying the suffix is positive even if \(\sigma(r)<0\). Opposite-monotonicity association in the independent suffix gaps, dropping the cutoff on this nonnegative bound, gives an error
\[
 S_k(r)\,\frac{C r}{N}\prod_{i=2}^N(1+i/(3r))^{-1}=o(S_k(r)).
\]
Indeed \(x\le r\le 2x\), \(N\le x/2\), and the product is at most \(e^{-N^2/(48x)}\). This argument also applies at \(t=x\), so \(P_N^<(x)\ge(1-o(1))S_k(x)\). The uniform finite Laplace growth estimate in the tilt proof gives \(S_k(r)/S_k(x)\le\exp(C y^2/x^{3/2})=O(1)\). The two discarded errors are consequently \(o(S_k(x))\), while the truncated complex product has modulus at least \((3/4)(1-o(1))S_k(x)\). This proves (1).
