# Full zero-free disk at a four-thirds dimension scale away from short-side saturation

Put \(u=kz/(mn)\). There is an absolute \(C\) such that the **unconditioned** matching MGF has no zero anywhere in \(|u|<1\) if
\[
 m\ge n>k\ge2,\qquad \beta=(n-k)/n,\qquad
 m\ge C\,\beta^{-1/3} k^{4/3}\log^{4/3}(2k).                              \tag{1}
\]
In particular every fixed positive short-side surplus fraction needs only \(O_\beta(k^{4/3}\log^{4/3}k)\) on the longer side. The estimate permits \(\beta\) to depend on \(k\). It improves on the earlier three-halves sufficient scale when \(\beta\) is sufficiently larger than \(k^{-1/2}\log^4(2k)\). Other known results still apply in their respective regimes. This is a sufficient full-disk result, not an unrestricted proof.

## Finite logarithms of the binomially normalized endpoint moments

As in [uniform-quadratic-rectangles.md](uniform-quadratic-rectangles.md), \(Q_{j,d}\) is the joint transform of the physical queue at the end of stage \(j\) with \(d\) deaths divided by the nonzero no-death transform. Define
\[
 q_{j,d}=Q_{j,d}/\binom jd,\quad
 a_j=\frac{nj}{k(n-k+j)},\quad x_j=1-a_j u,\quad
 \gamma_j=\frac{a_j u/j-1/m}{x_j},\quad \eta_j=\frac1{mx_j}.
\]
Take \(q_{j,0}=1\) and work with \(\theta=k/m\le1/30\), which (1) ensures after enlarging \(C\). Throughout \(x_j\ne0\) and \(\Re x_j>0\). The exact row is
\[
 (1+d\gamma_j)q_{j,d}-d\eta_j q_{j,d-1}=(1-d/j)q_{j-1,d}.
\]
Let \(\Phi_j(s)=\sum_{d=0}^j q_{j,d}(ms)^d/d!\), \(L_j(s)=\log\Phi_j(s)\) as a formal series, and \(D=s\partial_s\). Write \(L_{j,d}=[s^d]L_j\). The rescaling by \(m\) is included in \(\Phi\). Modulo \(s^{j+1}\) the exponentiated equation is
\[
 (1+\gamma_j D-m\eta_j s)\Phi_j=(1-D/j)\Phi_{j-1}.
\]
Define \(X_j=\gamma_j D L_j-m\eta_j s\), \(Y_j=-D L_{j-1}/j\), and \(N(v)=v-\log(1+v)\). Taking formal logarithms gives exactly
\[
 (1+d\gamma_j)L_{j,d}=(1-d/j)L_{j-1,d}
                         +m\eta_j\,\mathbf1_{d=1}+[s^d]\big(N(X_j)-N(Y_j)\big).
                                                                            \tag{2}
\]
The old degree \(j\) cancels. The nonlinear coefficient in degree \(d\) only uses degrees \(1,\ldots,d-1\). Thus no bound on an old logarithm above its row degree is required, and every pivot used is a physical \(d\le j\) pivot.

Write \(T_{j,d}=(1+d\gamma_j)^{-1}\), \(A_{j,d}=(1-d/j)T_{j,d}\). For \(d\ge2\) introduce the nonnegative scalar
\[
 S_{j,d}=\sum_{i=d}^j |T_{i,d}|\prod_{\ell=i+1}^j |A_{\ell,d}|.
\]
Equation (2) shows \(|L_{j,d}|\le S_{j,d}\max_{d\le i\le j}|[s^d](N(X_i)-N(Y_i))|\). We prove the uniform estimate
\[
 d(1/j+|\gamma_j|)\,S_{j,d}
       \le C_1 (k\log(2k)/\beta)^{1/3}\qquad(2\le d\le j).                \tag{3}
\]

## Two complementary estimates on the same forcing kernel

The physical pivot estimates \(|T_{j,d}|\le3,\ |A_{j,d}|\le1-d/(3j)\) follow from the modulus comparison in [uniform-quadratic-rectangles.md](uniform-quadratic-rectangles.md). Indeed \(|T|\le[(1-d/m)(1-d/(2j))]^{-1}\), and the last denominator is at least \(1-d/j+(1/2-\theta)d/j\). Summing a geometric series gives \(S_{j,d}\le9j/d\).

For \(j\ge d\) set
\[
 G_{j,d}=\frac{(j-d)x_j}{d(1-j/m)},\qquad
 A_{j,d}=\frac{G_{j,d}}{1+G_{j,d}},\qquad
 B_{j,d}=\frac{G_{j-1,d}}{1+G_{j,d}}\quad(j>d).
\]
One has
\[
 |B_{j,d}|\le 1-\frac{d}{4j}.                                               \tag{4}
\]
In fact \(B_{j,d}\) is a nonnegative constant times
\((1-a_{j-1}u)/(1-\sigma u)\), with
\(\sigma=(1-d/j)a_j/(1-d/m)\le (1-1/j)a_j/(1-1/m)\le a_{j-1}\).
The last inequality uses \(n-k+j\le m\). The modulus of this ratio on the disk attains its maximum at \(-1\) (or is constant); at \(-1\), \(0\le G_{j-1,d}\le G_{j,d}\le3j/d\), proving (4). A zero numerator constant causes no issue. Also \(|A_{j,d}|\le |A_{j,1}|\): \(A_{j,d}=x_j/(x_j+(1-j/m)d/(j-d))\), with the magnitude of the denominator nondecreasing in its nonnegative real addend. At \(d=j\) the statement reads \(0\le |A_{j,1}|\).

First compare all factors of a path with degree one. In the sum for \(S_{j,d}\) every initial index is at least two, so \(G_{i,1}\ne0\). Telescoping the replaced products gives
\[
 S_{j,d}\le |G_{j,1}|\sum_{i=d}^j \frac{|T_{i,d}|}{|G_{i,1}|}
                                    \prod_{\ell=i+1}^j|B_{\ell,1}|.
\]
Here \(|T_{i,d}|/|G_{i,1}|\le C/(1+|G_{i,1}|)\): use \(|T|\le3\) and \(|T|\le i|x_i|/[d(1-i/m)]\), the latter from \(|1+G_{i,d}|\ge1\). The product is at most one by (4), and \(|\gamma_j G_{j,1}|\le2\). Since \(1-a_i\ge\beta(k-i)/k\), \(|G_{i,1}|\ge(i-1)\beta(k-i)/k\). Splitting the reciprocal sum at \(k/2\) and comparing each half with a harmonic sum yields
\[
                    d|\gamma_j|S_{j,d}\le C\,d\log(2k)/\beta .              \tag{5}
\]

For the second comparison keep degree \(d\) itself. One has, for \(j>d\ge2\),
\[
                 |1+G_{j,d}|^{-2}\le 3(1-|B_{j,d}|).                       \tag{6}
\]
To prove it, write \(G_{j,d}=p_j+t_j(1-u)\) with \(p_j,t_j\ge0\). The coefficients \(t_j=(j-d)a_j/[d(1-j/m)]\) are nondecreasing. Moreover \(p_j=(k-j)K_j\), with
\[
 K_j=\frac{(j-d)(n-k)}{kd(n-k+j)(1-j/m)}
\]
nonnegative, nondecreasing, and at most \(1/[d(1-\theta)]\le15/29\). Hence \(p_{j-1}\le p_j+15/29\). Because \(\Re(1-u)\ge0\), squared modulus of \(p+t(1-u)\) increases in each nonnegative variable \(p,t\). Therefore \(|G_{j-1,d}|\le |G_{j,d}+15/29|\). Squaring gives
\(|1+G_{j,d}|^2-|G_{j-1,d}|^2\ge1-(15/29)^2>2/3\), and then (6) follows from \(1-|B|^2\le2(1-|B|)\).

If \(d\le j\le2d\), then \(S_{j,d}=|T_{j,d}|[1+(1-d/j)S_{j-1,d}]\) with the old contribution absent at \(j=d\). The geometric bound above and \(d|\gamma_j T_{j,d}|=|1-T_{j,d}|\le4\) give \(d|\gamma_j|S_{j,d}\le C\). If \(j>2d\), set \(U_j=S_{j,d}/|G_{j,d}|\). At \(j=2d\), \(|T_{2d,d}|/|G_{2d,d}|\le2\) and \(S_{2d-1,d}\le18\), so \(U_{2d}\le C\). For larger \(j\),
\[
 U_j=|B_{j,d}|U_{j-1}+|T_{j,d}|/|G_{j,d}|,\qquad
 |T_{j,d}|/|G_{j,d}|=\frac{j}{j-d}|1+G_{j,d}|^{-1}.
\]
With \(P_i=\prod_{\ell=i+1}^j|B_{\ell,d}|\) this gives
\(U_j\le C+2\sum_{i=2d+1}^j P_i/|1+G_{i,d}|\).
Here \(\sum_iP_i(1-|B_{i,d}|)\le1\) by telescoping and \(\sum_i P_i\le4j/d\) by (4). Cauchy–Schwarz and (6) give \(U_j\le C\sqrt{j/d}\). Since \(d|\gamma_jG_{j,d}|\le2\), we have
\[
                         d|\gamma_j| S_{j,d}\le C\sqrt{k/d}.                 \tag{7}
\]
The minimum of the bounds (5) and (7) is at most their first power \(1/3\) times their second power \(2/3\), namely \(C(k\log(2k)/\beta)^{1/3}\). Together with \(dS/j\le9\) this proves (3).

## Close the formal hierarchy and sum the unconditioned endpoint

Let \(\Lambda=\log(2k)\) and \(M=(k\Lambda/\beta)^{1/3}\). At degree one, [the uniform degree-one increment estimate](uniform-log-rectangle.md) gives \(\max_j k|r_j-r_{j-1}|\le C\Lambda\), where \(m q_{j,1}=k r_j,\ r_0=0\). Hence \(|L_{j,1}|/j\le C\Lambda\), and (2) or the original row gives
\[
 X_{j,1}=(1-1/j)k r_{j-1}-k r_j,\qquad |X_{j,1}|\le C\Lambda .
\]
The same bound applies to \(Y_{j,1}\). For higher degrees, (3) bounds the coefficients of \(X_j\) and \(D L_j/j\) by \(C_1 M\) times the maximal degree-\(d\) nonlinear forcing. For \(Y_j=-D L_{j-1}/j\) use the preceding row whenever the degree is at most \(j-1\). The sole instance needing an old formal coefficient of degree \(j\) in the linear part was already canceled in (2); \(N(Y_j)\) only needs coefficients of degrees less than \(j\).

For an explicit convergent scalar majorant take \(A\ge C\Lambda\) above all degree-one bounds and \(B\ge\max(1,2C_1M)\), adjusting absolute constants to absorb the estimate for \(Y\). Let \(H(t)\) be the unique formal series with zero constant term satisfying
\[
                    H=A t+B H^2/(1-H).
\]
It has nonnegative coefficients. As \(|[v^l]N(v)|\le1\) for \(l\ge2\), induction in (2) gives \(|[s^d]X_j|,\ d|L_{j,d}|/j\le [t^d]H\) for \(1\le d\le j\). For clarity, \(H\) converges at \(t_0=1/(8AB)\): iteration from zero stays between zero and \(1/(4B)\) there, since \(At_0+(1/(16B))/(1-1/(4B))<1/(4B)\). Thus \([t^d]H\le (8AB)^d\), and
\[
                       d |L_{k,d}|\le k(8AB)^d .                              \tag{8}
\]

On the \(k\) labelled positions form a hard-core set partition function with activity \(v_d=d! L_{k,d}/m^d\) for each nonempty subset of size \(d\); unused elements contribute one. The exponential formula on each chosen union gives the literal identity
\[
  Z=\sum_{\mathcal C\ {\rm pairwise\ disjoint}}\ \prod_{S\in\mathcal C}v_{|S|}
     =\sum_{d=0}^k \binom kd q_{k,d}
     =\sum_{d=0}^k Q_{k,d}.
\]
Indeed \(d![s^d]\exp L_k=m^d q_{k,d}\). Activities depend on the full board and may be signed or complex. No inclusion-compatibility of the physical stage rows is assumed. To prove nonvanishing use the partition function of this **same** activity list on each smaller label set. By (8),
\[
 \sum_{d=1}^k \binom{k-1}{d-1}2^{d-1}|v_d|
   \le \tfrac12\sum_{d\ge1}(16kAB/m)^d .
\]
If \(m\ge64kAB\), the right side is at most \(1/6\). In the usual deletion induction, an \(s\)-element component containing a fixed label costs at most \(2^{s-1}\) in ratios of previously nonvanishing partition functions; each new deletion ratio thus differs from one by at most \(1/6\). This proves \(Z\ne0\). The no-death physical factor is nonzero on the open disk, so the original full transform is nonvanishing. Since \(AB=O(\Lambda M)\), this proves (1).
