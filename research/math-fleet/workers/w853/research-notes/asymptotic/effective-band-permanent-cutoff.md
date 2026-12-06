# An explicit all-large cutoff for the original band-permutation problem

Let \(D_{ij}=|i-j|\) for \(0\le i,j<n\), \(A_{ij}=f(|i-j|)\), where \(f\) permutes \(1,\ldots,n-1\) and \(f(0)=0\), and \(L=\sum_{d=1}^{n-1}(f(d)-d)^2\). Put
\[
                      N=2^{\,2^{70}}.
\]
For every \(n\ge N\) one has
\[
            \log(\operatorname{per}A/\operatorname{per}D)\ge L/(64n^2).
\]
This is an explicit integer cutoff; no asymptotic expansion or unspecified onset is used below. The cutoff is too large for direct enumeration below it. The full all-orders conjecture remains unresolved.

### Finite scaling inputs

Write \(\delta_d=f(d)-d,\ V=\sum_d|\delta_d|\le\sqrt{nL}\), and \(A_t=D+t(A-D)\). Let \(U_t=\operatorname{diag}(u)\) be the symmetric positive Sinkhorn scaling, \(S=U_tA_tU_t\), and \(J\) have every entry \(1/n\). All estimates in this note hold for every \(0\le t\le1\). The earlier finite capacity comparison proves
\[
 \log(\operatorname{cap}A/\operatorname{cap}D)\ge3L/(64n^2),\qquad
 \log(\operatorname{per}A/\operatorname{per}D)
       \ge3L/(64n^2)-(20/19)\log20 .
\]
The latter suffices when \(L\ge256n^2\). Assume henceforth \(L\le256n^2\).

The finite scaling bounds are \(1/(32n)\le u_i\le32/n\), \(\max S_{ij}\le1024/n\), and every two row distributions of \(S\) have overlap \(\sum_k\min(S_{ik},S_{jk})\ge\alpha=2^{-16}\). Briefly, one endpoint of the interpolation has coefficient at least \(1/2\), so in each row at most \(n/4+1\) entries are below \(n/16\). The mass of the doubly stochastic matrix on the square of the remaining indices is at least \(n/4\) and at most \(n(\sum_{j\ {\rm remaining}}u_j)^2\). Row normalization gives the upper bound on \(u_i\), and \(1\le n u_i\sum_j u_j\) gives the lower bound. At least \(n/4\) columns are good in both rows, giving the stated overlap. The latter gives \(\operatorname{osc}(Sx)\le(1-\alpha)\operatorname{osc}(x)\). Thus \(\|S-J\|_{\rm op}\le1-\alpha\) and \(\|(I+S)^{-1}\|_{\infty\to\infty}\le1/2+2/\alpha<2^{18}\), by taking means and oscillations in \((I+S)x=v\). Symmetry gives the same bound in vector 1-norm. These arguments only require \(n\ge32\).

Put \(B=J-S,\ \beta_i=(|B|)_{ii}\), where the matrix absolute value applies to eigenvalues. We need the explicit bounds
\[
          \operatorname{tr}|B|<2^{42},\qquad \beta_i\le32/\sqrt n.
\]
The second follows from \(\beta_i\le\sqrt{(B^2)_{ii}}\) and \(\sum_j(S_{ij}-1/n)^2\le1024/n\). For the first, at \(t=0\) the distance kernel is conditionally negative definite by summation of squared partial sums on the line. It has at most one positive eigenvalue, as does its diagonal congruence. The doubly stochastic scaling has eigenvector \(\mathbf1\) of eigenvalue one. Therefore \(B_0\) is positive semidefinite with trace one. Set \(\eta=\sqrt L/n^{3/2}\), \(T=U_t(A-D)U_t\) and \(w=(\log u)'\). The row equations give \((I+S)w=-T\mathbf1\), and \(S'=\operatorname{diag}(w)S+S\operatorname{diag}(w)+T\). The scaling is differentiable by the implicit function theorem since \(I+S\) is invertible. Each row of \(A-D\) has absolute sum at most \(2V\) and its Frobenius norm is at most \(\sqrt{2nL}\). Thus \(T\) has Frobenius norm and largest absolute row sum at most \(2^{11}\eta\). Since \(\|S\|_F\le32\), we get \(\|S'\|_F<2^{36}\eta\). Integration and \(\|H\|_*\le\sqrt n\,\|H\|_F\) give \(\operatorname{tr}|B|\le1+2^{36}\sqrt L/n<2^{42}\).

### A Gaussian estimate for omitted rows and columns

Fix \(S\) and write \(P=\operatorname{per}S\), \(M_{RC}=\operatorname{per}S_{R^c,C^c}/P\) for equal-size sets \(R,C\) of size \(r=1,2\). Define
\[
 K=2^{\,2^{63}},\qquad
 \left|M_{RC}-\tfrac12(M_{RR}+M_{CC})\right|
              \le K\sum_{i\in R\mathbin{\triangle}C}\beta_i.                 \tag{1}
\]
Here the displayed inequality is a conclusion, proved next; \(B\) can be indefinite.

Take a centered circular complex Gaussian vector \(Z\) of covariance \(|B|\). The map \(O=\operatorname{sgn}B\), taken as \(+1\) on the zero eigenspace, is a real symmetric orthogonal involution preserving its law. Then \(W=OZ\) has cross covariance \(\mathbb E Z_i\overline W_j=B_{ij}\), and \(\sum Z_i=0\) almost surely. Let \(g\) be an independent standard circular complex Gaussian scalar with mean squared modulus one. Wick's identity applied to the two lists \(g/\sqrt n+\sqrt s\,Z_i\) and \(g/\sqrt n+\sqrt s\,W_j\) gives the omitted minor of \(J+sB\) for real \(s\ge0\), hence identically as a polynomial. Integrating the phase and modulus of \(g\) gives the coefficients
\[
       w_k\,\mathbb E[e_k(Z_{R^c})\overline{e_k(W_{C^c})}],
           \qquad w_k=(n-r-k)!/n^{n-r-k}.
\]
Put \(F_R=(\sqrt{w_k}\, e_k(Z_{R^c}))_k\) in the direct sum of complex Gaussian \(L^2\) spaces. The involution \(H\mapsto H(OZ)\), multiplied by \((-1)^k\) on summand \(k\), is a selfadjoint isometry \(\mathcal U\). Evaluating at \(s=-1\) gives \(PM_{RC}=\langle F_R,\mathcal U F_C\rangle\). Symmetry and reality therefore bound the left-hand side of (1) by \(\|F_R-F_C\|^2/(2P)\).

When \(R,C\) differ by exchanging \(a,b\), the squared norm is exactly
\[
  \mathbb E\left[|Z_a-Z_b|^2
              \prod_{i\notin R\cup C}|g/\sqrt n+Z_i|^2\right].
\]
The omitted product has \(k_0=n-r-1\) factors and is at most \(((|g|^2+\|Z\|^2)/k_0)^{k_0}\), by AM--GM and the zero sum of \(Z\). Integration in \(g\) yields an upper bound \((k_0!/k_0^{k_0})\mathbb E[|Z_a-Z_b|^2e^{\|Z\|^2}]\). In the tilted Gaussian the normalizing factor is \(\det(I-|B|)^{-1}\le\exp(2^{42}/\alpha)\), and its covariance is \(|B|(I-|B|)^{-1}\preceq |B|/\alpha\). Therefore its second moment of the difference is at most \(2(\beta_a+\beta_b)/\alpha\). Van der Waerden gives \(P\ge n!/n^n\), and \((k_0!/k_0^{k_0})/(n!/n^n)\le2e^3\) for \(n\ge32\): split off \((n/k_0)^{k_0}\le e^3\) and the at most three falling-factorial ratios. For arbitrary \(R,C\) join them by at most two single exchanges of precisely the indices in their symmetric difference, then square the triangle inequality. The resulting constant is at most \(4e^3\exp(2^{58})/\alpha<K\). This proves (1).

### The medium and large displacement range

For \(r=1\) write \(Q_{ij}=M_{\{i\},\{j\}}\) and \(y_i=Q_{ii}-1\). By row expansion \(1=\sum_j S_{ij}Q_{ij}\). Thus \((I+S)y=v\) with
\[
       |v_i|\le2K\bigl(\beta_i+\sum_j S_{ij}\beta_j\bigr).
\]
Summing, using stochasticity and the nuclear-norm bound, gives \(\|v\|_1\le K^2,\ \|y\|_1\le K^3\). In \(y=v-Sy\), the entries of \(S\) are at most \(1024/n\); hence \(|y_i|\le2K\beta_i+K^4/n\). From (1),
\[
 |Q_{ij}-1|\le2K(\beta_i+\beta_j)+K^4/n,\qquad
                \sum_{i<n-d}|Q_{i,i+d}-1|\le K^5.
\]
Consequently for every band
\[
 q_d(t)=2\sum_{i<n-d}u_i u_{i+d}(Q_{i,i+d}-1)
             \quad\hbox{satisfies}\quad |q_d(t)|\le K^6/n^2 .
\]
Differentiating \(\log\operatorname{per}A_t\) by cofactors gives \(\sum_{ij}\Delta_{ij}u_i u_j Q_{ij}\), where \(\Delta=A-D\). Since \(\operatorname{cap}(A_t)=(\prod u_i)^{-2}\), summing the differentiated row equations yields \((\log\operatorname{cap}(A_t))'=\sum_{ij}\Delta_{ij}u_i u_j\). Therefore the difference of these two derivatives is exactly \(\sum_d\delta_d q_d(t)\). Its absolute value is at most \(K^6\sqrt{nL}/n^2\). With \(M=K^{16}\), this is below \(L/(64n^2)\) when \(L\ge Mn\).

### The small displacement range and oscillatory profiles

Suppose \(L\le Mn\). No monotonicity of the sequence of changes is assumed. Each adjacent-column difference in \(A_t\) has absolute sum at most \(n+4V\le (1+4K^8)n\): the natural difference contributes at most \(n\), and each changed column contributes at most \(2V\). Its pointwise size is at most \(1+2\sqrt L\le1+2K^8\sqrt n\). Using \(1/u_j=\sum_i(A_t)_{ij}u_i\) and the upper bound on \(u\) gives
\[
 |u_{j+1}-u_j|\le K^9/n^2,\quad
 \sum_i|S_{i,j+1}-S_{ij}|\le K^{10}/n,\quad
 |S_{i,j+1}-S_{ij}|\le K^{10}/n^{3/2}.
\]
Indeed, in the scaled column difference the term with changed raw weights has multiplier at most \(1024/n^2\); the term with \(u_{j+1}-u_j\) has multiplier \(u_i(A_t)_{ij}\le32\) pointwise and at most \(32n\) in sum.

For \(r=2\), (1) gives error at most \(128K/\sqrt n\le K^2/\sqrt n\). The two-row expansion uses the nonnegative kernel \(T_{RC}=\operatorname{per}S[R,C]\) on unordered pairs. Its row sum \(s_R=1-\sum_k S_{ik}S_{jk}\) for \(R=\{i,j\}\) is at least \(1-1024/n\). The normalized kernel \(T_{RC}/s_R\) has pairwise overlap at least \(\alpha^2-1024/n\): arbitrarily order the two rows at each of two starting pairs, take the product of the coordinatewise minima of their two individual row distributions, discard collisions, and forget column order. Discarded mass is at most \(1024/n\). Normalizing by \(s_R\le1\) only increases the available common mass. For \(n\ge N\) this overlap is at least \(2^{-33}\).

Writing \(y_R=M_{RR}-1\), the identity \(1=\sum_C T_{RC}M_{RC}\) gives \((I+T/s)y=v\), where \(\|v\|_\infty\le2\max_R(1/s_R-1)+2K^2/\sqrt n\le K^3/\sqrt n\). For a finite stochastic kernel with row overlap \(\gamma\), the infinity norm of \((I+T/s)^{-1}\) is at most \(1/2+2/\gamma\) by oscillation and a stationary mean. Thus (1) gives \(|M_{RC}-1|\le K^4/\sqrt n\); the analogous single-minor estimate \(|Q_{ij}-1|\le K^5/\sqrt n\) already follows from the preceding section.

The common-child expansion of two single cofactors along their differing included column gives
\[
  Q_{ij}-Q_{i,j+1}
       =\sum_{k\ne i}(S_{k,j+1}-S_{kj})M_{\{i,k\},\{j,j+1\}}.
\]
The constant-one part of the minor cancels the column sums except for \(S_{ij}-S_{i,j+1}\). The column bounds therefore give \(|Q_{ij}-Q_{i,j+1}|\le K^{15}/n^{3/2}\). Put \(r_{ij}=u_i u_j(Q_{ij}-1)\). Then \(|r_{ij}|\le K^6/n^{5/2}\), and \(|r_{i,j+1}-r_{ij}|\le K^{16}/n^{7/2}\) by the product rule for differences and the bounds above. Comparing the \(n-d-1\) common starts and one extra endpoint in \(q_d\) proves
\[
                     |q_{d+1}(t)-q_d(t)|\le K^{17}/n^{5/2}.
\]
For each fixed \(t\), extend these values by linear interpolation and let \(G_t\) be any primitive. The permutation identity \(\sum_d[G_t(f(d))-G_t(d)]=0\) and the elementary Lipschitz Taylor remainder give
\[
       \left|\sum_d\delta_d q_d(t)\right|\le K^{17}L/(2n^{5/2}).
\]
This is pointwise along the entire interpolation; it requires no derivative of \(G_t\) in \(t\).

Finally \(N=K^{128}\), so in both ranges the log-permanent minus log-capacity change along the segment has absolute value at most \(L/(64n^2)\). Integrate from 0 to 1 and apply the finite capacity gain to conclude the stated inequality. The identity profile has \(L=0\).

The quantitative capacity and original finite Gaussian comparison are in W853 blob 24841e113e05d75ab76de6ba4c3bafdca050aaf8. The elementary scaling differentiation is also recorded in fedac4a04cc7c862ced3487a397c047add399e37. The argument here uses the finite Gaussian moment identity, van der Waerden's permanent theorem and Sinkhorn scaling; it does not use a limiting approximation to a permanent.
