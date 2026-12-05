# A widening zero-free tube for the finite square assignment transform

Let \(C_k\) be the optimum perfect matching cost on a \(k\)-by-\(k\) board with independent rate-one exponential costs. Write \(F_k(z)=\mathbb E e^{zC_k}\) and \(t=x+iy=k^2(1-u)\). There are absolute \(c>0\) and \(x_0>1\) such that
\[
 F_k(ku)\ne0\quad\text{if}\quad
 x_0\le x<k,\qquad
 |y|\le c(1-x/k)\,\frac{x^{3/4}}{(\log x)^{1/4}}.                 \tag{1}
\]
In particular, for every fixed \(0<\rho<1\) the tube of width \(c(1-\rho)x^{3/4}/(\log x)^{1/4}\) holds throughout \(x_0\le x\le\rho k\). The narrower finite-square bound \(|y|\le\sqrt{x}/256\) from the input remains available arbitrarily close to \(x=k\). These are sufficient regions inside the open problem for complex arguments.

## Physical input and truncation

The exact finite-square product, its positive Laplace representation, and its uniform real growth bound are proved in [the finite Poisson construction](SQUARE_FINITE_POISSON_TUBE.md). In full, let \(E_i\) be independent unit exponentials and \(T_j=\sum_{i=1}^j E_i\). On the \(i\)th interval \([T_{i-1},T_i)\) put \(c_i(t)=(ki/t-1)/(k-i)\). If \(c(v;t)\) denotes this step function, set
\[
 J_j(t)=\int_0^{T_j}\exp\!\left(-\int_0^v c(w;t)\,dw\right)dv,\qquad
 S_k(t)=\mathbb E\prod_{j=1}^{k-1}(1+J_j(t)/k).
\]
For \(\Re(1/t)>0\), \(F_k(ku)=[(k-1)!/k^{k-1}](1-u)^{-(2k-1)}S_k(t)\). Moreover \(Z_k(\lambda)=S_k(1/\lambda)\) is the Laplace transform of a positive measure having mass at least one at zero, and \(0\le\log S_k(s)\le64\sqrt s\) at every real \(s>0\).

Let \(N=\lceil L\sqrt{x\log x}\rceil\) with a sufficiently large absolute \(L\), and let \(P_N(t)\) be the expectation of the product in which \(J_j\) is replaced by \(J_{\min(j,N)}\). Increase \(x_0\) so that \(2\le N\le x/2<k\). Put \(h=y/x\), \(\delta=1-x/k\), \(A=1/\delta\), \(r=1/\Re(1/t)=x(1+h^2)\). In (1), \(A^2Nh^2\le 2Lc^2\). Taking \(c\) small gives \(h^2<\delta\), so \(r<k\) and \(x\le r\le2x\). Constants below are absolute.

## A finite-dimensional tilted density

At real \(x\), change variables to \(v_i=c_i(x)E_i\), \(1\le i\le N\). Set \(d_i=(k-i)x/(ki-x)\), \(Q_i=e^{-\sum_{p<i}v_p}(1-e^{-v_i})\), \(I_j=\{1,\ldots,\min(j,N)\}\), and
\[
 B_j=\sum_{i\in I_j}d_iQ_i,\qquad
 U(v)=\sum_i d_i v_i-\sum_{j=1}^{k-1}\log(1+B_j/k).
\]
Thus \(P_N(x)=(\prod_i d_i)\int_{\mathbb R_+^N}e^{-U}dv\). Its complex counterpart uses \(d_i(t)=(k-i)t/(ki-t)\) everywhere in the integrand and Jacobian, keeping \(Q_i\) fixed. To justify continuation, the domain \(r<k\) is the open disk \(|t-k/2|<k/2\) and \(\Re d_i(t)>0\) there. On compact subsets the finite product is uniformly bounded in \(v\), and the new exponential density has a common integrable majorant. The original truncated expectation is holomorphic there too: \(\Re c_i(t)=c_i(r)>0\), hence \(|J_j|\le T_j\), whose products have finite expectation. The real change of variables and the identity theorem identify the two analytic functions.

The \(d_i\) are positive and decrease. With \(l=\min(j,N)\) and \(S_i=\sum_{p\le i}v_p\), telescoping gives
\[
 B_j=\sum_{i<l}(d_i-d_{i+1})(1-e^{-S_i})+d_l(1-e^{-S_l}).
\]
Consequently \(B_j\) is increasing and concave, \(0\le\partial_iB_j\le d_i\), and \(U\) is convex with \(U(0)=0\), \(U_i=\partial_iU\ge d_i/k>0\). We use expectation in the density proportional to \(e^{-U}\) in the next two sections.

With \(R=\sum_i v_iU_i\), one has \(R\le2U\). Indeed write \(C=\sum_i d_i v_i\) and \(G(s)=\sum_j\log(1+B_j(sv)/k)\). The first and third derivatives of \(B_j(sv)\) are nonnegative, and the second is nonpositive. The three terms of the third derivative of the logarithm therefore give \(G'''\ge0\). Integrating the chord upper bound for \(G'\) on \([0,1]\) gives \(2G(1)\le G'(0)+G'(1)\le C+G'(1)\). Subtract from \(2C\). Convexity gives \(U((1-2s)v)\le(1-2s)U(v)\); scaling the integral yields
\[
 \mathbb E e^{sR}\le(1-2s)^{-N}\quad(0\le 2s<1),\qquad \mathbb E R=N.       \tag{2}
\]
The equality is integration by parts in each \(v_i\); \(B_j\le d_1\) ensures exponential tails at fixed \(k,x\).

## A variance bound for the first variation

Set \(b_i=x/(ki-x)\), \(a_i=1+b_i\le A\), and \(B_j^a=\sum_{i\in I_j}a_i d_iQ_i\). The linear phase of the complex integrand, excluding its Jacobian, is \(-ihV\), where
\[
 V=\sum_i a_i d_i v_i-\sum_j B_j^a/(k+B_j).
\]
For \(i\in I_j\), write \(D_j=\partial_iB_j=d_i e^{-S_i}-\sum_{l\in I_j,l>i}d_lQ_l\). Then \(|a_iD_j-\partial_iB_j^a|\le A(d_i-D_j)\). Also \(B_j^a\le AB_j\) and
\[
 \frac{B_jD_j}{(k+B_j)^2}\le\frac{d_i}{k}-\frac{D_j}{k+B_j}.
\]
Summing the latter inequality bounds its left side by \(U_i\); likewise \(\sum_{j:i\in I_j}(d_i-D_j)/(k+B_j)\le U_i\). These are the two error terms in \(V_i-a_iU_i\), proving \(|V_i|\le3A U_i\).

In coordinates \(w_i=\log v_i\), the negative log density is \(U(e^w)-\sum_i w_i+\mathrm{const}\). Its Hessian is at least \(\mathrm{diag}(v_iU_i)>0\), because the remaining term is a diagonal congruence of the positive semidefinite Hessian of \(U\). The Brascamp–Lieb variance inequality thus gives
\[
 \operatorname{Var}V\le\mathbb E\sum_i v_iV_i^2/U_i\le9A^2N.                 \tag{3}
\]
For an approximation justification, apply the inequality to the smooth potential with \(\varepsilon|w|^2\) added, using density normalization and then \(\varepsilon\downarrow0\). The quadratic form on the right remains bounded by \(9A^2R\), integrable by (2), and \(V\) has finite second moment by the fixed-parameter exponential tails in \(v\). See [Carlen, Cordero-Erausquin and Lieb, equation (1.3)](https://arxiv.org/abs/1106.0709).

## Controlling the complex product

The exact relative change is
\[
 d_i(t)/d_i=(1+ih)/(1-ihb_i)=1+ih a_i+e_i,\qquad |e_i|\le A^2 h^2.
\]
Its departure from one is at most \(A|h|\). In the logarithm of the ratio of integrands the real density cancels and the exponent becomes \(-ihV+W\). The part of \(W\) linear in \(e_i\) is bounded by
\[
 A^2 h^2\sum_i d_i\left[v_i-Q_i\sum_{j:i\in I_j}(k+B_j)^{-1}\right]\le A^2 h^2 R .
\]
The brackets are nonnegative because \(Q_i\le v_i\) and the reciprocal sum is at most one. For the displayed upper bound use \(d_iQ_i\ge v_i D_j\), from \(1-e^{-v_i}\ge v_i e^{-v_i}\). The remaining logarithmic Taylor error is at most \(C A^2 h^2\sum_j B_j^2/(k+B_j)^2\), since every logarithm argument differs from one by at most \(A|h|B_j/(k+B_j)<1/2\). This last sum is at most \(R\): concavity gives \(\sum_i v_i\partial_iB_j\le B_j\), and \(\sum_j B_j/k\le C_0:=\sum_i d_i v_i\), whence
\[
 R\ge\sum_j\left(B_j/k-B_j/(k+B_j)\right)\ge\sum_j B_j^2/(k+B_j)^2.
\]
We have \(|W|\le C A^2h^2R\). Centering \(V\) and using \(\cos v\ge1-v^2/2\) in (3) bounds \(|\mathbb E e^{-ihV}|\) below by \(1-\tfrac92 A^2Nh^2\). Inserting \(e^W\) costs at most \((1-2CA^2h^2)^{-N}-1\) by (2). In the Jacobian all factors \(|d_i(t)/d_i|\) for \(i\ge2\) are at least one since \(b_i<1\). The first factor is at least \((1+A^2h^2)^{-1/2}\). Choose \(c\) so \(A^2Nh^2\) is a sufficiently small absolute constant. It follows that
\[
                         |P_N(t)|\ge\tfrac34P_N(x).                 \tag{4}
\]

## Relative transfer to the physical product

For \(r<k\) the first real hazard is nonnegative. For \(i\ge2\), \(c_i(r)\ge i/(2r)\) follows from \(ki-r\ge ki/2\) and \(k-i\le k\). Thus for \(j>N\),
\[
 |J_j(t)-J_N(t)|\le(2r/N)\exp\left[-\sum_{i=2}^N iE_i/(2r)\right]=:D.
\]
For all \(j\), \(|1+J_j(t)/k|\le1+J_j(r)/k\). A truncated factor obeys the same bound, since the real integrals increase with \(j\). Telescope the difference of products, bounding each of the other factors by its full real counterpart. These counterparts are at least one, so the sum of the \(k-1\) terms is at most \(D\prod_j(1+J_j(r)/k)\). The full real product increases in every \(E_i\), as seen from the telescoping formula for \(B_j\) at parameter \(r\) without truncation. The random variable \(D\) decreases in every \(E_i\). Product-measure association with opposite monotonicities bounds the expected difference in modulus by
\[
 S_k(r)\mathbb ED
 =S_k(r)\frac{2r}{N}\prod_{i=2}^N(1+i/(2r))^{-1}
 \le S_k(r)\frac{4x}{N}\exp[-N^2/(32x)].
\]
Here \(N\le x/2\) and \(\log(1+s)\ge s/2\) for \(0\le s\le1\). For large enough fixed \(L\) the last multiplier is \(o(1)\) uniformly. Taking \(t=x\) gives \(P_N(x)\ge(1-o(1))S_k(x)\).

Finally Jensen in the probability measure tilted by \(e^{-\lambda a}\) gives \(-(\log Z_k)'(\lambda)\le 2[\log Z_k(\lambda/2)-\log Z_k(\lambda)]/\lambda\le128\sqrt2\,\lambda^{-3/2}\). Thus \((\log S_k)'(s)\le128\sqrt2/\sqrt s\), so
\[
 S_k(r)/S_k(x)\le\exp(128\sqrt2\,(r-x)/\sqrt x).
\]
This is bounded throughout (1), since \((r-x)/\sqrt{x}=y^2/x^{3/2}\le c^2/\sqrt{\log x}\). The transfer error is uniformly \(o(S_k(x))\) and (4) proves \(S_k(t)\ne0\). The physical prefactor is finite and nonzero here because \(x>0\).
