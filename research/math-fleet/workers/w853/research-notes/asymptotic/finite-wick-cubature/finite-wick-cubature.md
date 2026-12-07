# Finite positive realization of the complex Wick functional

For every integer \(L\ge1\) there is a finite probability space carrying a complex variable \(g\) for which
\[
 {\mathbb E}g^a\overline g^{\,b}=\mathbf1_{a=b}\,a!\qquad (0\le a,b\le L).
\]
The same finite space raised to a Cartesian power realizes independent coordinates. This gives positivity, Cauchy–Schwarz and the signed-cross-covariance Wick identity in every prescribed finite bidegree, without a continuous probability construction.

## One coordinate

Index \(J\) by \(0,\ldots,L\), with \(J_{ii}=2i+1,\ J_{i,i+1}=J_{i+1,i}=i+1\), and all other entries zero. The lower bidiagonal \(T\) with \(T_{ii}=\sqrt{i+1},\ T_{i,i-1}=\sqrt i\) satisfies \(J=TT^\mathsf{T}\) and is invertible. For \(k\le L\),
\[
 (J^k e_0)_i=k!\binom{k}{i}.
\]
In the induction step \(k<L\), the identity after division by \(k!\) is
\[
 i\binom{k}{i-1}+(2i+1)\binom{k}{i}+(i+1)\binom{k}{i+1}
 =(k+1)\binom{k+1}{i}.
\]
It follows from \((k+1-i)\binom{k}{i-1}=i\binom{k}{i}\) and \((i+1)\binom{k}{i+1}=(k-i)\binom{k}{i}\), using zero binomial entries outside the row. The omitted top boundary term vanishes since \(k<L\).

Diagonalize \(J=U\operatorname{diag}(\lambda_r)U^\mathsf{T}\) with \(U\) orthogonal. Then \(\lambda_r>0\), and \(p_r=U_{0r}^2\) are nonnegative with sum one. The law assigning weight \(p_r\) to \(X=\lambda_r\) has \({\mathbb E}X^k=k!\) through \(L\). Independently let \(\omega\) be uniform on the \(L+1\) roots of unity and set \(g=\sqrt X\,\omega\). The phase average kills \(a-b\ne0\) in the specified range, and the remaining moments are the integer moments above. All data are algebraic and the support has at most \((L+1)^2\) points. If smaller support is desired, retain the leading \(m=\lfloor L/2\rfloor+1\) rows of \(J\). In a matrix-power closed walk from zero, visiting index \(m\) and returning costs at least \(2m>L\) steps. Thus the first \(L\) diagonal moments are unchanged.

## Joint and signed contractions

For independent copies \(g_1,\dots,g_N\), polynomials \(P(z)=\sum_\alpha p_\alpha z^\alpha,\ Q(z)=\sum_\alpha q_\alpha z^\alpha\) of total degree at most \(L\) satisfy
\[
 {\mathbb E}P(g)\overline{Q(g)}=\sum_\alpha \alpha!\,p_\alpha\overline{q_\alpha}.
\]
For linear forms \(a_i g,b_j g\), expand both products. Pairing equal coordinate counts gives, for \(0\le k\le L\),
\[
 {\mathbb E}\prod_{i=1}^k(a_i g)\ \overline{\prod_{j=1}^k(b_j g)}
 =\operatorname{per}\big[(ab^*)_{ij}\big]_{i,j=1}^k .
\]
Indeed, for each pair of coordinate lists of the same multiplicities \(\alpha\) there are precisely \(\prod_l\alpha_l!\) permutations matching the lists. Rows may repeat. Additional marked holomorphic and antiholomorphic factors obey the same formula upon increasing \(L\) by their degrees.

If \(C=C^*\) and \(B=B^*\) satisfy \(C+B,C-B\succeq0\), the block matrix with diagonal blocks \(C\) and off-diagonal blocks \(B\) is positive semidefinite by sum-and-difference coordinates. A square root supplies row vectors with auto-Grams \(C,C\) and cross-Gram \(B\). The finite Wick formula realizes the possibly indefinite cross permanent by such joint variables; replacing either product by its absolute-square norm uses the Gram \(C\). More generally any positive joint block with different auto-Grams works. Pointwise bounds, sums, Cauchy–Schwarz and polynomial estimates can then all be used on a finite space.

## Coefficientwise use and scope

For \(A\succeq0\) with eigenvalues \(\lambda_i\), put \(T=g^*Ag\). Expectations of every bidegree-\((k,k)\) polynomial are unchanged by a unitary coordinate change when \(k\le L\): expand in products of \(k\) coordinate linear forms and use their cross-Grams, which are unchanged. Hence
\[
 {\mathbb E}T^k/k!=\sum_{|\alpha|=k}\prod_i\lambda_i^{\alpha_i}
 =[t^k]\prod_i(1-\lambda_i t)^{-1},\qquad k\le L.
\]
More polynomial marks may be inserted with the same bidegree rule. If a proof bounds the remaining finitely many \(k\)'s by an infinite positive scalar majorant, the infinite series may be treated separately using its coefficients and real convergence. An exponential tilt or a tail *event* for the finite cubature does not have the Gaussian law merely because finitely many polynomial moments match. Methods depending on such events need their own justification. This lemma supplies a finite-dimensional route for the polynomial Wick/Fischer steps and does not certify a permanent cutoff or cofactor inequality on its own.

The companion integer check exercises the compact radial Jacobi rule, unequal marginal Gram matrices, repeated complex rows, a cross-Gram with eigenvalues of both signs, and the complete homogeneous trace formula. The proof above supplies the general result.
