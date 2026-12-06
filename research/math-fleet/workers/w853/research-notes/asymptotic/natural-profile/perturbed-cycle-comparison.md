# A finite perturbed-permanent correction for intermediate displacement

Let \(A_{ij}=f(|i-j|)\) with zero diagonal, where \(f\) permutes the positive distances of the natural order-\(n\) path \(D\). Set \(\delta_d=f(d)-d,\ L=\sum_d\delta_d^2,\ q=L/n^2\). For every \(n\ge1500\) and \(.065\le q\le.182\),
\[
             \log(\operatorname{per}A/\operatorname{per}D)\ge q/256 .
\]
This range is below the large-displacement comparison then available at these orders. The proof bounds the permanent of the actual permuted stochastic scaling above van der Waerden where needed. The paired-partition expansion and its even-cycle leading terms also occur in Peter McCullagh, *An asymptotic approximation for the permanent of a doubly stochastic matrix*, §§4.2–4.3 (https://www.stat.uchicago.edu/~pmcc/pubs/dspermanent.pdf). The estimates here bound every omitted term at the stated finite dimensions.

## Numerical inputs for the two scalings

Write \(S_0=U_0DU_0,\ S=UAU,\ B_0=J-S_0,\ B=J-S,\ P=I-J\), where \(J_{ij}=1/n\) and both \(S_0,S\) are doubly stochastic. Use \(a_i=n(U_0)_{ii}, b_i=nU_{ii}, v_i=b_i/a_i,\ V=\mathrm{diag}(v_i)\). Put \(m=2.56,\ l=1.075,\ e=1.10\). Earlier W853 profile bounds give \(l<a_i<m,\ a_0<e,\ n|\Delta a_i|<4.14,\ \min\mathrm{overlap}(S_0)>.38\), and \(n\max S_0<1.78\). Also \(B_0\succeq0,\ B_0{\bf1}=0,\ \operatorname{tr}B_0=1,\ \operatorname{tr}B_0^2<.315,\ \|B_0\|_{\rm op}<\lambda_0=.562\).

Three additional profile inputs are
\[
 \max_i\sum_j|(B_0)_{ij}|<.605,\quad \tfrac1n\sum_i a_i^2<3.65,\quad
 \operatorname{tr}B_0^2>.307 .
\]
They follow from the same 4096-point extrapolated linear profile \(g\) and its log accuracy .00013 (natural-radial-strata.md, 38cc2adac85c7304dfa4d9d1c638bebb39cd296e). For the latter two use the signed lower and upper midpoint errors from large-displacement-3000.md for the mean square and its central second moment. The additional \(1/(12\cdot4096^2)\) term in the exact second moment of the step function is nonnegative, so omitting it is safe for the lower bound here. For the first, \(F(x,y)=\bigl|1-g(x)g(y)|x-y|\bigr|\) is \(16.71\)-Lipschitz in each variable. Use 1024 equal intervals on each axis, represented by the fine profile knot at offset \(3/8\) of each interval. The maximum \(x\)-error is \(5/(8\cdot1024)\), the integrated \(y\)-error is \(17/(64\cdot1024)\). The finite \(n\)-grid midpoint error adds at most \(16.71/(4n)\); the multiplicative scale change adds less than .000262 by the raw row-target bound. The exact array calculation gives a total one-norm upper bound .602568806.

For clarity, the checker obtains the scale ratios \(v_-\le v_i\le v_+\) separately in each displacement cell. Use the row bounds \(r_-=1-m(4.14)q/n,\ r_+=1+m(4.14)q/n+2me(.656)(q/n)^{2/3}\) of capacity-displacement-024.md. The raw natural-scaled row perturbation has absolute sum at most \(m\sqrt{2(3.65)q/n}\), by Cauchy and the fact that a distance occurs at most twice. Its negative mass is at most half this plus \((1-r_-)/2\), since its signed sum is at least \(r_--1\). Only negative masses can reduce the overlap. Thus the row-normalized raw overlap is at least \(\alpha=(.38-m\sqrt{2(3.65)q/n}-(1-r_-))/r_+\). As in capacity-displacement-024.md, put \(R=r_+/r_-, X=R\alpha/[1-R(1-\alpha)]\); then \(v_-=(r_+X)^{-1/2},\ v_+=(X/r_-)^{1/2}\) are valid. Set
\[
 M=mv_+,\ e'=ev_+,\ V_2=3.65v_+^2,\ \rho=\sqrt{q/n},\ \gamma=(v_+-v_-)^2/4.
\]
These bound \(\max b_i\), its endpoints, its mean square and the variance of \(v\) as appropriate. The interior total variation of \(b\) is at most
\[
 W=\frac{v_+^3(2.97)+2M^2 e'\rho}{1-2M^2\rho}.
\]
Indeed the neighboring inverse-scale equations give the signed natural distance difference as a sum over one unmatched central interval by reflection; its absolute contribution to \(\sum|\Delta b|\) is at most \(v_+^3\sum|\Delta a|\le v_+^3(2.97)\). Transferring the differences of the perturbation to \(b\) bounds its sum by \(2M^2\rho(\mathrm{TV}_{\rm int}(b)+e')\): each inner shift sees any distance at most twice, while each boundary sees each positive distance only once. This proves the displayed estimate.

## Covariance domination for a uniform high-degree tail

Embed the Toeplitz displacement \(E=A-D\) as a principal block of the real \(2n\)-circulant with first row \(0,\delta_1,\ldots,\delta_{n-1},0,\delta_{n-1},\ldots,\delta_1\). Let \(T\) be the restriction of the *spectral absolute value* of that circulant. Then \(T\pm E\succeq0\), all its diagonal entries are at most \(\sqrt{2L}\) by the mean-square bound on the eigenvalues, \(\|T\|_{\rm op}\le2\sum|\delta_d|\), and \(\|T\|_F\le2\sqrt{nL}\). Define
\[
 X=PV B_0 V P,\quad Y=PVJVP,\quad C=X+Y+PUTUP .
\]
Here \(Y\succeq0\) has trace and Frobenius norm at most \(\gamma\). Since \(B=X-Y-PUEUP\), both \(C+B\) and \(C-B\) are positive semidefinite. Also \(C{\bf1}=0\) and
\[
 \|C\|_F\le\Lambda:=\lambda_0v_+^2+2M^2\rho+\gamma,\qquad
 \operatorname{tr}C\le T_*:=v_+^2+\gamma+V_2\sqrt{2q}.
\]
The same Frobenius bound holds for \(B\) by its displayed decomposition; the signed Toeplitz perturbation has even smaller Frobenius norm than the bound just used.

For the coefficient of degree \(k\) in the normalized Wick polynomial for \(J-B\), take joint circular complex Gaussians of marginal covariances \(C,C\) and cross-covariance \(B\). These exist since \(C\pm B\succeq0\); both coordinate sums vanish. Cauchy–Schwarz bounds the absolute coefficient by the corresponding positive marginal coefficient. By the phase-averaged AM–GM argument in natural-newton-bound.md (182dd3f4ff02fd67fc0f0b55fc38a9b8699bb1db), this is bounded by \(e\sqrt k\,\mathbb E\|Z\|^{2k}/k!\). For \(j\ge2,\ \operatorname{tr}C^j\le\Lambda^j\). The coefficientwise exponential-moment calculation of that note gives \(\mathbb E\|Z\|^{2k}/k!\le\Lambda^k\exp(T_*/\Lambda-1)\). Therefore the absolute tail from \(k_0=39\) onward is at most
\[
 \frac{e\sqrt{k_0}\,\Lambda^{k_0}\exp(T_*/\Lambda-1)}
      {1-\Lambda\sqrt{1+1/k_0}}.
\]
All denominators in this proof are positive on the certified cells.

## Low-degree diagrams and a positive squared-norm term

Let \(h=\max\{\Lambda,.605+\max(1-v_-^2,v_+^2-1)+M\sqrt{2V_2}\rho\}\) and \(D_*=\max\{1,1.78v_+^2+M^2\sqrt q-1\}\). The first bounds both \(\|B\|_F\) and the maximum absolute row sum of \(B\), comparing \(S=VS_0V+UEU\) to \(S_0\). The second bounds \(n\max |B_{ij}|\). 

The \(k\)-th coefficient before its common factor \((-1)^k n^k/(n)_k\) is \(1/k!\) times the sum over ordered \(k\) distinct row indices and \(k\) distinct column indices of the product of their matched entries of \(B\). Apply partition-lattice inclusion–exclusion to the row and column indices independently; the coefficient of a partition is \(\prod_b(-1)^{|b|-1}(|b|-1)!\). Every singleton vanishes by the zero row and column sums. A pair of partitions therefore defines a bipartite multigraph of minimum degree two with \(k\) edges and \(v\) vertices. Each connected component contains a cycle, including a two-edge cycle of parallel edges. Keep a spanning connected subgraph with exactly one cycle in each component and bound its \(k-v\) omitted edges by \(D_*/n\). Summing indices at leaves of the remaining graph costs at most \(h\) per edge. An even cycle of length \(p\) costs at most \(h^p\), since the absolute entry matrix has Frobenius norm \(\|B\|_F\le h\), and the cycle sum for it is the trace of its \(p\)-th power. Altogether the unrestricted graph sum has absolute value at most \(h^v(D_*/n)^{k-v}\).

When every block of both partitions has size two, the actual graph is a union of even cycles and its actual contribution is nonnegative (even powers of the real symmetric \(B\), with positive combined inclusion–exclusion sign). Let \(c_0=p_0=1,\ p_{2j+1}=0\), and put
\[
 c_k=\frac hk\sum_{a=2}^k (D_*/n)^{(a-2)/2}c_{k-a},\qquad
 p_{2j}=h p_{2j-2}/(2j).
\]
These are the exponential generating coefficients counting the weighted one-side partitions with no singleton, and all-pair partitions, respectively. The absolute contribution of *all other* diagrams at this degree, including the normalization, is at most \(n^k k!(c_k^2-p_k^2)/(n)_k\). The subtraction removes only the bounds counted for the nonnegative all-pair diagrams. Keep the true degree-two pairing and the three identical-pairing choices at degree four, and discard the remaining nonnegative diagrams. Before the loss above, the lower bound is at least \(1+w/2+w^2/8\), where \(w=\operatorname{tr}B^2\), since \(n^k/(n)_k\ge1\).

## A displacement-sensitive lower bound for the squared norm

Put \(T_0=UDU,\ N_0=UEU\), and \(g_i=\sum_j(N_0)_{ij}\). Then the row sums of \(T_0\) are \(1-g_i\), and
\[
 \langle PT_0P,PN_0P\rangle_F
 =\langle T_0,N_0\rangle_F-\bar g+2n^{-1}\sum_i g_i^2-\bar g^2
 \ \ge\ \langle T_0,N_0\rangle_F-\bar g .
\]
For \(R_d=\sum_i b_i b_{i+d}\), \(H_d=\sum_i b_i^2 b_{i+d}^2\) (sums over valid sites), the right side is \(2n^{-2}\sum_d\delta_d[dH_d/n^2-R_d/n]\). Adjacent differences of the bracket have absolute value at most \(C_*/n\), with
\[
 C_*=V_2 M^2+2M^3W+M^2(e')^2+M(W+e').
\]
Indeed \(H_d/n\le M^2 V_2\), \(|\Delta H_d|\le2M^3W+M^2(e')^2\), and \(|\Delta R_d|\le M(W+e')\), by separating the unmatched endpoint. Summing by parts against \(P_d=\sum_{j\le d}\delta_j\ge0\) with \(\sum_dP_d=L/2,\ P_{n-1}=0\) yields a lower bound \(-C_*q/n\). Also \(PT_0P=Y-X\), and \(\|X\|_F\ge v_-^2\|B_0\|_F\), because \(PVP\) on the centered subspace has minimum eigenvalue at least \(v_-\). The nonnegative omitted square and \(\langle X,Y\rangle_F\le\lambda_0v_+^2\gamma\) give
\[
 w=\|P(T_0+N_0)P\|_F^2
 \ge .307 v_-^4-2\lambda_0v_+^2\gamma-2C_*q/n .
\]

## Exact comparison

The replay takes the upper endpoint of each of the 117 cells of width .001 when bounding all perturbations and uses \(n=1500\) for the dimension-dependent estimates. It sums the adverse low-degree terms through 38 and the absolute tail from 39, and subtracts both from the lower bound from degrees zero, two and four. The unscaled capacity gap is at least \((lv_-)^2q\) by the endpoint quantitative rearrangement. Thus the remaining factor to compare with \(H_n=\operatorname{per}S_0/(n!/n^n)\) is the resulting lower bound for \(\operatorname{per}S/(n!/n^n)\) times \(\exp[((lv_-)^2-1/256)q]\); here use the lower endpoint for \(q\). All estimates are uniform in each cell and dimension. The smallest certified lower is 1.2183121, above the previously verified \(H_n<1.210013\). Run `node perturbed-cycle-comparison.js profile.json` to replay the profile and the rational ledger.
