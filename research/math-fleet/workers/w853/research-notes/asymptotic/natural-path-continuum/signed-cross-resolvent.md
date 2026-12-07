# Exact first corrections to the pair contribution for real signed matrices

Let \(B\) be any real \(r\times s\) matrix. Take analytic linear forms \(U_i\) and antiholomorphic linear forms \(V_j\) in independent circular Wick coordinates, with cross contraction \({\cal W}(U_iV_j)=B_{ij}\) and zero within each of the two families. They can for instance be chosen as \(U_i=g_i,\ V_j=\sum_i B_{ij}\bar g_i\). All the following equalities are formal power-series identities and require only finitely many polynomial moments for each coefficient. If the same expressions are used with another pair of auto-Grams, their mixed moments are unchanged because only the cross-Gram participates.

Write \(p_j(W)=\sum_i W_i^j,\ P_m(W)=p_2(W)^m/(2^m m!)\) for \(m\ge0\), and set \(P_m=0\) for \(m<0\). Put
\[
 K=B^TB,\quad D(z)=\det(I-zK)^{-1/2},\quad
 C=K(I-zK)^{-1},\quad L=BB^T(I-zBB^T)^{-1},\quad R=B(I-zK)^{-1}.
\]
Let \(c=\operatorname{diag}C,\ \ell=\operatorname{diag}L\). Powers in \(\sum_{ij} M_{ij}^3\) denote scalar entry powers.

The four exact identities, retaining their symmetry factors, are
\[
\begin{aligned}
 \sum_{m\ge0}z^m{\cal W}(P_m(U)P_m(V))&=D(z),\\
 \sum_{m\ge2}z^m{\cal W}(P_m(U)p_4(V)P_{m-2}(V)/4)
    &=\tfrac34 z^2 D(z)c^T c,\\
 \sum_{m\ge3}z^m{\cal W}(P_m(U)p_3(V)^2P_{m-3}(V)/18)
    &=\tfrac1{18}z^3 D(z)\big(9c^TCc+6\sum_{ij} C_{ij}^3\big),\\
 \sum_{k\ge0}z^k{\cal W}(p_3(U)P_k(U)\,p_3(V)P_k(V))
    &=D(z)\big(6\sum_{ij} R_{ij}^3+9z\,\ell^TRc\big).
\end{aligned}
\]
The first three series have nonnegative coefficients. The last one can be negative: for \(B=\mathrm{diag}(-2,1)\) its constant is \(-42\).

## Formal derivation

Let
\[
 Z={\cal W}\exp\!\left(up_2(U)/2+vp_2(V)/2+x^TU+y^TV\right),\qquad z=uv .
\]
Wick contraction of a distinguished \(U_i\) or \(V_j\) gives
\(\nabla_x Z=vB\nabla_y Z+B yZ\) and \(\nabla_y Z=uB^T\nabla_x Z+B^T xZ\). Solving these formal linear equations,
\[
 Z=D(z)\exp\!\left(vx^TLx/2+x^TRy+uy^TCy/2\right).
\]
For the factor at zero marks, orthogonal singular vectors preserve \(p_2\) in each family. A single singular value \(\sigma\) contributes \(\sum_{j\ge0}(2j)!\sigma^{2j}z^j/(2^{2j}(j!)^2)=(1-z\sigma^2)^{-1/2}\). Multiplication gives \(D\), including rectangular matrices. Formal differentiation in \(y_i\) four times, in \(y_i,y_j\) three times each, or in \(x_i,y_j\) three times each gives the stated constants \(3,6,9\). The input powers of \(u,v\) account for the shifts \(z^2,z^3,z^0\) on the three marked generating series.

There is a separate real positivity explanation. For every real homogeneous polynomial \(f\) of degree \(2m\) in the \(V\)-coordinates,
\[
 {\cal W}(P_m(U)f(V))={\mathbb E}_{\mathbb R}f(X),\qquad {\mathbb E}XX^T=B^TB .
\]
Pair the two ends of each \(U_i^2\) with entries of \(f\), and sum over \(i\). Each resulting pair carries \(\sum_i B_{ij}B_{ik}=K_{jk}\); the \(2^m m!\) orientations and orders are exactly the normalization. Real Wick moments follow from a finite positive cubature by taking independent \(\sqrt2\,\operatorname{Re}g\) and a real square root of \(K\); choose the degree large enough for each coefficient. The two even marked polynomials \(p_4p_2^{m-2}\) and \(p_3^2p_2^{m-3}\) are everywhere nonnegative on real inputs.

## Use in a signed permanent, including a remainder

Suppose now both coordinate sums are zero. For an even degree \(2m\), the Newton expansion has
\[
 (-1)^m e_{2m}=P_m-Q_m+V_m,\qquad
 Q_m=p_4 P_{m-2}/4+p_3^2 P_{m-3}/18 .
\]
The rest \(V_m\) involves at most \(m-2\) blocks. For degree \(2m+1\), \(m\ge1\), the unique \(m\)-block term is \((-1)^{m-1}J_m\), \(J_m=p_3 P_{m-1}/3\), and the others have at most \(m-1\) blocks. The even mixed inner product is the pure-pair coefficient minus the two even marked coefficients, one for each side, plus the following remainder bound.

For a family \(W=U\) or \(\bar V\), choose \(b_j(W)\ge\|p_j(W)\|/\sqrt{j!}\) in its own positive Wick norm. Write \(p_m=b_2^m/(2^m m!)\), \(c_k=[t^k]\exp(\sum_{j\ge2}b_jt^j/j)\),
\[
 r_m=c_{2m}-p_m,\qquad v_m=r_m-b_4p_{m-2}/4-b_3^2p_{m-3}/18,\quad
 j_m=b_3p_{m-1}/3,\qquad w_m=c_{2m+1}-j_m .
\]
These are unsigned scalar partition sums, nonnegative by construction; inputs on each side may differ. The normalized Fischer norm is submultiplicative. Consequently the absolute error when the pure-pair and two one-sided marked parts have been retained at degree \(2m\) is at most
\[
 \sqrt{(2m)!}\bigl(\|P_m(U)\|v_m(V)+v_m(U)\|P_m(V)\|\bigr)+(2m)!\,r_m(U)r_m(V).
\]
The conjugation on the right is understood when evaluating positive norms. At odd degree \(2m+1\) retain \(1/9\) times the coefficient \([z^{m-1}]\) of the last marked series. The absolute remainder is bounded by
\[
 (2m+1)!\big(j_m(U)w_m(V)+w_m(U)j_m(V)+w_m(U)w_m(V)\big).
\]
These follow by triangle inequality on the disjoint partition classes and Cauchy–Schwarz on the resulting mixed terms. For fixed degree, if \(b_j=O(n^{-(j-2)/2})\) on both sides, the displayed remainders are \(O(n^{-2})\), including the odd case. For a centered permanent expansion, the signed falling-factor weight \((-1)^kn^k/(n)_k\) is applied separately to each degree. Truncating, bounding the remaining high degrees, and obtaining uniform constants over a family of perturbed matrices are further obligations.

The companion check constructs the linear forms and expands their polynomials directly in commuting monomials. It compares 72 exact rational coefficients against the matrix generating formulas, including rectangular, nonsymmetric, and sign-indefinite cross-Grams, and reproduces the negative odd example.
