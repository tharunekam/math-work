# Uniform comparison of the stochastic permanents for bounded band displacement

For \(n\ge3\) let \(D_{ij}=|i-j|\) and \(A_{ij}=f(|i-j|)\), where \(f(0)=0\) and \(f\) permutes \(1,\ldots,n-1\). Let \(S_0=U_0DU_0,\ S=UAU\) be the positive symmetric doubly stochastic scalings. Define
\[
 \delta_j=f(j)-j,\quad L=\sum_{j=1}^{n-1}\delta_j^2,\quad q=L/n^2,\qquad
 H(S)=\operatorname{per}S/(n!/n^n).
\]
Uniformly for \(0<q\le32\) and all sufficiently large \(n\),
\[
 \left|\log H(S)-\log H(S_0)\right|
 \le C\left(\frac qn+\frac{\sqrt q}{n^{3/2}}\right)=o(q).
\]
The last equality is uniform over nonidentity permutations because \(L\ge2\). This compares the actual stochastic permanents for every band permutation in the indicated range. It does not use omitted minors, specific medium-sector calibrations, finite shell computations, or a finite-onset estimate.

## Natural estimates

For any band permutation let \(T_1=\sum_i U_{ii},\ v_i=U_{ii}/T_1,\ C=n\max v_i,\ m=\min U_{ii}\). Each raw row has one zero and at most two copies of each positive integer, hence its row sum is at least \(\lfloor n^2/4\rfloor\). Row normalization gives \(m\ge1/[(n-1)T_1]\) and \(U_{ii}\le1/[m\lfloor n^2/4\rfloor]\), so \(C<4\). In any row, under \(v\), the probability of a value at most \(k\) is at most \((2k+1)C/n\). Therefore its mean is at least \((1/H-H)/4\) for \(H=C/n\): the sum of the first \(r\) lower tail bounds is \(r-r^2H\); take the integer nearest \(1/(2H)\). Use the row of largest \(v_i\) in \(T_1^{-2}=v_i(Av)_i\) to obtain \(T_1^{-2}\ge(1-C^2/n^2)/4\). In particular
\[
 .49<n U_{ii}<9 \qquad(n\ge21)
\]
by the previous bounds. These elementary coarse constants suffice.

Write \(J=\mathbf1\mathbf1^T/n,\ \Pi=I-J,\ B_0=J-S_0,\ u_i=(U_0)_{ii}\). Reflection preserves the unique positive natural scaling. Existence and uniqueness follow for \(n\ge3\) by minimizing the strictly convex off-diagonal scaling functional in log coordinates, or by symmetric Sinkhorn scaling; direct coercivity is proved at the start of natural-path-limit.md. Alternatively express the functional as a sum over unordered pairs of \(D_{ij}\exp(y_i+y_j)-(y_i+y_j)/(n-1)\); each summand is coercive with a finite lower bound and the list of pair sums determines \(y\). The same holds for \(A\). For the natural scales, \(1/(n u_i)=n^{-1}\sum_j (n u_j)|i/n-j/n|\); both scale bounds just proved give \(|u_{i+1}-u_i|=O(n^{-2})\).

For any \(x\perp\mathbf1\), add a constant \(c\) so that \(y_i=u_i(x_i+c)\) has zero sum. The path quadratic identity \(y^TDy=-2\sum_{j<n}(\sum_{i\le j}y_i)^2\) and \((x+c\mathbf1)^T S_0(x+c\mathbf1)=x^T S_0x+nc^2\) give \(B_0\succeq0\). It is centered with trace one and all diagonal entries \(1/n\). To show a strict order-independent Frobenius gap, take \(\ell=\lfloor n/16\rfloor\) for \(n\ge64\). Make two vectors on the separate blocks of sites \(1,\ldots,2\ell\) and \(2\ell+1,\ldots,4\ell\), respectively. On each block set \(x_i=1/(nu_i)\) on its first half, \(-1/(nu_i)\) on its second half, and extend by odd reflection across the full grid, zero elsewhere. Both the coordinates and the weighted coordinates \(u_ix_i\) sum to zero. The two cumulative functions of the weighted coordinates have disjoint supports and are triangular with increments of magnitude \(1/n\). Each Rayleigh quotient is at least
\[
 \frac{2\ell^3/(3n^2)}{4\ell/(.49)^2}
 =\frac{(.49)^2\ell^2}{6n^2}>10^{-5}.
\]
This uses just the first increasing block for the numerator and \(\ell\ge n/32\). Disjoint supports make the two vectors orthogonal for both forms. By the min-max principle, \(\lambda_2(B_0)>10^{-5}\), hence \(\|B_0\|_F^2\le\|B_0\|_{\rm op}\operatorname{tr}B_0\le1-10^{-5}\). Fix \(\beta_0=\sqrt{1-10^{-5}}\). The natural estimates above imply \(|(B_0)_{ij}|\le C/n\); its first adjacent row or column difference is at most \(C/n^2\). Its stochastic rows have overlap at least a fixed \(\alpha>0\): exclude the sites within \(n/16\) of either row index and use \(u_i\ge .49/n\) on the remaining positive fraction of sites.

For \(E_0=B_0^2(I-B_0^2)^{-1},\ R_0=B_0(I-B_0^2)^{-1}\), their entries and first adjacent differences obey the same bounds. For \(k\ge2\),
\[
 |(B_0^k)_{ij}|\le C\beta_0^{k-2}/n,\qquad
 |(B_0^k)_{i+1,j}-(B_0^k)_{ij}|\le C\beta_0^{k-2}/n^2.
\]
Use the Euclidean row norms \(O(n^{-1/2})\) and adjacent row difference norms \(O(n^{-3/2})\), with \(B_0^{k-2}\) between the two end rows. Summing the geometric series proves the claim.

## Scaling and a single positive majorant

Write \(T_{ij}=\delta_{|i-j|}\), \(\delta_0=0,\ D'=U_0 T U_0,\ V=UU_0^{-1}=I+W\) and \(B=J-S,\ \Delta=B-B_0\). The raw matrix \(S_0+D'\) is nonnegative, has row sums \(1+O(\sqrt{q/n})\), and its normalized rows have overlap at least \(\alpha/2\) for all large \(n\). In fact \(\sum_j|D'_{ij}|\le 2(C/n)^2\sum_d|\delta_d|\le C\sqrt{q/n}\). The multiplicative scale oscillation bound proved in positive-natural-correction.md (tree f7ac443891fed4bd048f9b080d2d695d496ceb42) applies: with row-sum ratio \(R\), overlap \(\alpha'\), and scaling ratio extrema \(m,M\), one has \(M/m\le\alpha'R/[1-(1-\alpha')R]\) and \(1/r_{\max}\le mM\le1/r_{\min}\). Therefore
\[
 e=\|W\|_{\rm op}=O(\sqrt{q/n}),\qquad \|D'\|_F=O(\sqrt{q/n}),\qquad
 \|\Delta\|_F=O(\sqrt{q/n}).
\]
For the second estimate sum the squared diagonal weights times \(\delta_d^2\) over the at most \(2n\) sites of each distance. For the third use \(S=V(S_0+D')V\), \(\|S_0\|_F=O(1)\).

There is one real centered PSD matrix \(C_\Delta\) satisfying all three of
\[
 C_\Delta\pm\Delta\succeq0,\qquad
 \|C_\Delta\|_F=O(\sqrt{q/n}),\qquad \max_i(C_\Delta)_{ii}=O(\sqrt q/n).
\]
To prove this embed \(T\) as a principal block of the symmetric \(2n\)-circulant with first row \((0,\delta_1,\dots,\delta_{n-1},0,\delta_{n-1},\dots,\delta_1)\). Its spectral absolute has the same Frobenius norm \(2\sqrt{nL}\); each diagonal equals its average eigenvalue magnitude, at most \(\sqrt{2L}\) by Cauchy–Schwarz. Compress to the original sites, multiply on both sides by \(VU_0\), then compress on the left and right by \(\Pi\). This majorizes both signs of \(\Pi V D' V\Pi\) with the required two norm bounds. For any PSD \(M\), projecting by \(\Pi\) increases its largest diagonal by at most a factor four: represent it as a Gram and replace each vector by itself minus the mean. Compression contracts the Frobenius norm.

Use \(B_0\mathbf1=0,\ S_0=J-B_0\) to expand
\[
 \Delta=\Pi(VB_0V-B_0)\Pi-\Pi VJV\Pi-\Pi VD'V\Pi .
\]
The first part is majorized in both signs by
\(\Pi[eB_0+(1+1/e)WB_0W]\Pi\), using Cauchy–Schwarz for the two mixed terms. For \(e=0\) omit this part. Its Frobenius norm is \(O(e)\) and its diagonal \(O(e/n)\). The rank-one middle part has Frobenius norm \(O(e^2)\) and diagonal \(O(e^2/n)\) since \(\Pi V\mathbf1=\Pi W\mathbf1\). Adding all three positive majorants proves the assertion. In particular the diagonal bound and the Frobenius bound refer to the very same matrix.

## Uniform analytic remainder on the complex disk

For the rest of the proof \(q>0\). Set \(M(z)=B_0+z\Delta\), \(\rho=12/\sqrt q\), and \(G=B_0+\rho C_\Delta\). For every \(|z|\le\rho\), the Hermitian block with diagonal \(G,G\) and cross-block \(M(z),M(z)^*\) is positive. Indeed combine the PSD block with both auto- and cross-Grams \(B_0\) with the block for \(\rho C_\Delta\) and \(z\Delta\). For the latter use \(C_\Delta\pm\Delta\succeq0\), multiplication by the appropriate complex phase on one side, and convex combination with the zero-cross block for amplitudes below the radius. These blocks are centered. Uniformly over the disk,
\[
 \|G\|_F\le\beta_0+C/\sqrt n\le\beta<1,\qquad \max_i G_{ii}\le d/n
\]
for fixed \(\beta,d\) and sufficiently large \(n\), independent of \(q\). The radius cancels \(\sqrt q\) in both estimates; the extra \(n^{-1/2}\) in the Fourier majorant's Frobenius bound is essential.

Here is the complex form of the uniform-second-order.md expansion, verified directly from its proof. The Wick pairings are bilinear between analytic and antiholomorphic families; their physical cross-contraction is \(M\), so the pair determinant uses \(M^T M\), with transpose. All four exact generating identities in signed-cross-resolvent.md are polynomial coefficient identities and extend from real entries to complex entries. All error estimates in the proof use the two *positive* auto-Grams \(G\), symmetric tensor product bounds, and absolute values. They therefore hold unchanged with this joint Hermitian realization. The covariance on each individual side is real \(G\). The block Gram factors \(M=G^{1/2}KG^{1/2}\) for a contraction on the support of \(G\), giving \(\|M\|_{\rm op}\le\beta,\ \|M\|_F\le\|G\|_F\) by the Schatten product inequality. Since \(M^T=M\), define the holomorphic functions
\[
 F(M)=\exp\!\left(\tfrac12\sum_{j\ge1}\operatorname{tr}(M^{2j})/j\right),\
 E=M^2(I-M^2)^{-1},\ R=M(I-M^2)^{-1},\ d_M=\operatorname{diag}E .
\]
The trace series is absolutely uniformly bounded using \(\|M\|_F^2\|M\|_{\rm op}^{2j-2}\), and \(|F|,|1/F|\) are bounded. Define
\[
 C_n(M)=
 \frac{\operatorname{tr}(E^2)+(\operatorname{tr}E)^2/2+\operatorname{tr}E/2}{n}
 -\tfrac32\sum_i(d_M)_i^2-d_M^T(E+R)d_M
 -\tfrac23\sum_{ij}(E_{ij}^3+R_{ij}^3).
\]
All contractions here are ordinary algebraic ones, without complex conjugations. The uniform proof gives
\[
 H(J-M)/F(M)=1+C_n(M)+O(n^{-2}),\qquad |C_n(M)|=O(n^{-1})
\]
throughout this disk. The coefficient bound also follows from the marked partition estimates there. Consequently the branch of \(\log[H(J-M)/F(M)]\) given by its power series at one exists uniformly for large \(n\), and \(\mathcal E(z)=\log[H(J-M(z))/F(M(z))]-C_n(M(z))\) is holomorphic and bounded in magnitude by \(C/n^2\). By Cauchy's coefficient inequality at zero,
\[
 |\mathcal E(1)-\mathcal E(0)|\le C/[n^2(\rho-1)]=O(\sqrt q/n^2).
\]
One can first use radii below \(\rho\) and pass upwards. On the real endpoints the branch agrees with the real logarithm. A bare \(O(n^{-2})\) endpoint error would not suffice at the least nonzero displacement.

## Change of the explicit terms

Put \(t=\sqrt{q/n}\). At the real endpoints, \(\|\Delta\|_F=O(t)\), and
\[
 \|E-E_0\|_1=O(t),\qquad \|R-R_0\|_F=O(t)
\]
where the first norm is the trace norm. Indeed \(B^2-B_0^2\) has trace norm bounded by \((\|B\|_F+\|B_0\|_F)\|\Delta\|_F\); apply the resolvent identity to \(E=(I-B^2)^{-1}-I\). The second estimate follows from \(R=B(I+E)\). The entries of both \(B,B_0\) are \(O(1/n)\) by the row- and actual-scale bounds above and \(f(d)\le n\). All entries of \(E,R,E_0,R_0\) are likewise \(O(1/n)\): both end-row Euclidean norms are \(O(n^{-1/2})\), and all intermediate powers are bounded by a geometric sequence. Their Frobenius norms and the traces of the two positive \(E\)'s are \(O(1)\).

The explicit trace terms in \(C_n\) therefore change by \(O(t/n)\). The absolute sum of the diagonal differences is bounded by the trace norm \(O(t)\), while each diagonal entry is \(O(1/n)\); this proves the same bound for the diagonal squares. For the quadratic form each of \((E+R)d_M\) and the cross combinations with \(d_{B_0}\) is entrywise \(O(1/n)\). Changing the two vectors costs \(O(t/n)\), and changing the matrix costs \(O(t/n)\) using its operator-norm difference and \(\|d_M\|_2=O(n^{-1/2})\). For the entry cubes use Frobenius Cauchy–Schwarz: the entrywise squares of each matrix have Frobenius norm at most its maximum entry magnitude times its Frobenius norm, hence \(O(1/n)\). Thus
\[
 |C_n(B)-C_n(B_0)|=O(t/n).
\]

For the determinant, differentiation gives \(D\log F(B_0)[\Delta]=\operatorname{tr}(R_0\Delta)\). The same resolvent identity bounds the second-order remainder by \(C\|\Delta\|_F^2=O(q/n)\) along the straight real segment.

## The natural first variation

For every distance \(1\le d<n\), let \(P_d=\sum_{j\le d}\delta_j\). The distinct positive values \(f(1),\ldots,f(d)\) have sum at least \(1+\cdots+d\). Thus \(P_d\ge0,\ P_{n-1}=0,\ \sum_d P_d=-\sum_d d\delta_d=L/2\), the last equality following from \(\sum f(d)^2=\sum d^2\). Any scalar lag sequence \(t_d\) therefore satisfies
\[
 \left|\sum_d\delta_dt_d\right|\le(L/2)\max_d|t_{d+1}-t_d|.
\]
The lag weights \(2\sum_{i\le n-d}u_i u_{i+d}(R_0)_{i,i+d}\) have adjacent difference \(O(n^{-3})\). Each term is \(O(n^{-3})\); changing an index by one changes a retained term by \(O(n^{-4})\). Hence \(\operatorname{tr}(R_0D')=O(L/n^3)=O(q/n)\).

Write \(h=W\mathbf1\). Expanding \(S=V(S_0+D')V\) leaves, beyond the first terms \(D'+WS_0+S_0W\), an error whose sum of absolute entries is \(O(q)\): \(\sum_{ij}|D'_{ij}|\le n\|D'\|_F=O(\sqrt{nq})\), \(\sum(S_0)_{ij}=n\), and \(e=O(\sqrt{q/n})\). Its trace against \(R_0\) is \(O(q/n)\). Its row sums form a vector \(r\) of \(\ell^1\) norm \(O(q)\). Exact row normalization gives
\[
 (I+S_0)h=-D'\mathbf1-r.
\]
The linear scale contribution in the trace is \(2k^Th\) with \(k_i=(S_0R_0)_{ii}=-(E_0)_{ii}\). Set \(g=(I+S_0)^{-1}k=[I-J/2+E_0+R_0]k\). By the natural estimates \(\max|g_i|=O(1/n)\) and \(\max|g_{i+1}-g_i|=O(1/n^2)\). Thus \(g^Tr=O(q/n)\). Moreover \(g^TD'\mathbf1\) has lag weights \(\sum_{i\le n-d}u_i u_{i+d}(g_i+g_{i+d})\) whose adjacent differences are also \(O(n^{-3})\). The same prefix summation gives \(g^TD'\mathbf1=O(q/n)\), and hence \(\operatorname{tr}(R_0\Delta)=O(q/n)\). Combining the determinant, the explicit corrections and the analytic remainder proves the theorem. Dividing by \(q\) leaves \(O(n^{-1}+1/(\sqrt q\,n^{3/2}))=O(n^{-1/2})\) since \(q\ge2/n^2\).

## Consequence for the unscaled comparison and limits of the reduction

The finite Toeplitz bilinear rearrangement \(y^TAx\ge (y^*)^TDx^*\), where the star arranges coordinates in the centered decreasing order, is proved in research/math-fleet/workers/w853/proofs/toeplitz-rearrangement-capacity.md. Its quantitative use is particularly short. For \(u=\operatorname{diag} U,\ m=\min u\), split \(u=m\mathbf1+v\). The mixed and residual terms of \(u^TAu-(u^*)^TDu^*\) are nonnegative by the same bilinear inequality. The uniform term is \(m^2\mathbf1^T(A-D)\mathbf1=m^2L\). Since \(u^TAu=n\), \((u^*)^TDu^*\le n-m^2L\). From \(\operatorname{cap}(A)=1/\prod u_i^2\) and the bilinear product-one variational characterization of \(\operatorname{cap}(D)^{1/n}\), evaluation at \(u^*\) gives
\[
 \log(\operatorname{cap}A/\operatorname{cap}D)\ge-n\log(1-m^2L/n)\ge m^2L.
\]
The denominator is positive since \((u^*)^TDu^*>0\). These capacity definitions give exactly \(\operatorname{per}A/\operatorname{per}D=[\operatorname{cap}A/\operatorname{cap}D]\,H(S)/H(S_0)\). A related stronger finite floor is documented in research/math-fleet/workers/w853/research-notes/asymptotic/global-scale-order21.md and audited at 9005d01ea819d1cc85096ebc5397db44b045e39d; the coarse floor used here has already been proved directly.

For \(0<q\le32\), the comparison proved above and the elementary \(m>.49/n\) give the target \(\log(\operatorname{per}A/\operatorname{per}D)\ge q/256\) for all sufficiently large \(n\). For \(q\ge32\), the van der Waerden bound gives \(H(S)\ge1\). From uniform-second-order.md applied to \(G=B_0\), \(\log H(S_0)=\log F(B_0)+O(n^{-1})\). Since \(\sum_i\lambda_i^2\le\beta_0^2\) and \(0\le\lambda_i^2\le\beta_0^2\), the secant bound for \(-\log(1-x)\) gives \(\log F(B_0)\le-\tfrac12\log(1-\beta_0^2)=\tfrac12\log 10^5<6\). Thus \(\log H(S_0)<7\) eventually, while \(32(.49^2-1/256)>7\). The identity has zero gap.

This proves a qualitative all-sufficiently-large-order comparison using the two stated classical/previously proved ingredients (discrete rearrangement and van der Waerden) and the polynomial expansion. It uses no finite profile calibration or continuum determinant evaluation. It does not specify the first valid \(n\) and cannot on its own bridge a particular finite checker interval to infinity.
