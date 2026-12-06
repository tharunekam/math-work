# The real joint normal kernel of every holomorphic cubic

Let \(h\) be a complex cubic on a finite-dimensional Hermitian space. On the underlying real Euclidean space, take the cubic \(\operatorname{Re}h\) and denote its symmetric product by \(C\). Assume full support. Then **every real-linear joint normal solution is a complex-linear skew element of the trilinear centroid of \(h\)**. Its unique symmetric-cubic partner is \(D=-MC/3\). This holds in every dimension, including cubics with identically singular Hessian and arbitrary nonreduced polar base scheme.

The [complex-linear classification](HolomorphicJointKernel.md) proves the assertion for complex-linear \(M\). The argument below eliminates every antilinear component. The [explicit anticommuting construction](AnticommutingNormal.md) gives the partner and the converse. In particular, a full-support orthogonally indecomposable holomorphic cubic has precisely the phase line. For an orthogonal sum, the independent phases of its indecomposable factors form the kernel.

## Separating a real-linear solution

Work in an orthonormal complex basis, write \(z\) for a vector and \(w=\bar z\). Choose the constant symmetric third-order tensor \(T\) so that
\[
 H(z)=T(z,z),\qquad F(z)=C(z,z)=\overline{H(z)},\qquad
 C(z,v)=\bar T(\bar z,\bar v).
\]
A bar on a tensor conjugates its coefficients. The matrices \(T_z v=T(z,v)\) satisfy \(T_z^t=T_z\). Full support means the values of \(H\) span the target and \(T_u=0\) implies \(u=0\). The superscripts \(t\) and \(*\) denote transpose and Hermitian adjoint respectively.

For \(G(x)=D(x,x)\), the two real normal equations are
\[
 5\langle MF,F\rangle-4\langle C_xMx,F\rangle=0,
 \qquad
 C_xG-2D_xF+2C_x^2Mx+5C_xMF-2C_{Mx}F=0. \tag{1}
\]
The unitary transformation \(z\mapsto e^{2\pi i/3}z\) fixes the real cubic. Average a solution over its order-three group. This projects \(M\) to its complex-linear part and the cubic of \(D\) to the real part of its pure holomorphic term. Subtracting this average leaves another solution with
\[
 Mz=A\bar z,\qquad
 D(z,v)=U(z,v)+U_z^*v+U_v^*z,\qquad
 G(z)=U(z,z)+2U_z^* z. \tag{2}
\]
Here \(U\) is a symmetric complex-bilinear map with \(U_zv=U(z,v)\). Every mixed real cubic has this form. Indeed its scalar polynomial is, up to normalization, \(\operatorname{Re}\langle U(z,z),z\rangle_{\mathbb C}\), whose real derivative gives the three terms in (2).

## The scalar equations

Put \(P(z)=\|F(z)\|^2\). Under \(z\mapsto e^{i\theta}z\), the two terms \(dP(z)[Mz]\) and \(\langle MF,F\rangle\) in (1) have frequencies \(\pm2\) and \(\pm4\) respectively. Each vanishes. Independence of the holomorphic and antiholomorphic variables yields
\[
 (\bar H(w))^t T_z A w=0 \quad\text{for all }z,w,
 \qquad H(z)^t A H(z)=0. \tag{3}
\]
Full symmetry of \(T\) turns the first identity into \(T(Aw,\bar H(w))=0\). Its complex conjugate gives \(C_{Mz}F=0\).

A matrix \(V\) is in the infinitesimal stabilizer of the cubic with coefficient tensor \(\bar T\) if \((\bar H(w))^t Vw=0\) for every \(w\). Differentiation gives
\[
 2\bar T_w Vw=-V^t\bar H(w). \tag{4}
\]
Equation (3) puts \(T_zA\) in this stabilizer for every fixed \(z\).

## The three vector coefficients

Use (2) in the vector equation (1). The terms have frequencies \(+3,-1,-3\) under the phase of \(z\). Each of the three complex vector coefficients vanishes.

The \(+3\) term is \(-2U_F^*z-2C_{Mz}F\). Hence \(U_F^*z=0\). Conjugation and contraction with an arbitrary vector give
\[
 w^t U_z \bar H(w)=0\quad\text{for all }z,w.
\]
Thus \(U_z^t\) is in the same infinitesimal stabilizer as \(T_zA\).

The \(-1\) term, divided by two, is \(C_z U_z^*z-U(z,F)+C_z^2Mz\). Since \(\overline{U_z^*z}=U_z^t w\), its complexified form is
\[
 U_z\bar H(w)=\bar T_w (U_z^t+T_z A)w.
\]
Apply (4) to \(V=U_z^t+T_z A\). The right side is \(-\tfrac12(U_z+A^t T_z)\bar H(w)\). Since the values of \(\bar H\) span the target, this determines the entire mixed partner,
\[
 3U_z=-A^tT_z \quad\text{for every }z. \tag{5}
\]

The \(-3\) term is \(C_z U(z,z)-2U_z^*F+5C_zMF\). Insert (5) and conjugate. Its three contributions, multiplied by three, are \(-T_z A^t H(z)\), \(2T_z A H(z)\) and \(15T_z A H(z)\). Consequently
\[
 T_z(17A-A^t)H(z)=0.
\]
Differentiating the second equality of (3) also gives \(T_z(A+A^t)H(z)=0\). These independent scalar combinations imply
\[
 T_z A H(z)=T_z A^t H(z)=0. \tag{6}
\]

## Transpose symmetry and the real spectral argument

Set \(K=(A-A^t)/2\). Differentiate \(T_z K H(z)=0\) from (6) in an arbitrary direction to obtain the operator identity
\[
 T_{K H(z)}+2T_z K T_z=0.
\]
The first summand is symmetric under transpose. The second is skew under transpose. They vanish separately. Full support first gives \(KH(z)=0\) for every \(z\) and then \(K=0\). Thus \(A^t=A\), so the real operator \(Mz=A\bar z\) is self-adjoint for the original real Euclidean inner product.

The identity \(dP[Mz]=0\) in (3) implies \(P(e^{tM}x)=P(x)\) for every real \(t\). Hence \(\|F(e^{tM}x)\|\) is constant in \(t\) for each \(x\). Polarization with \(x+y\) and \(x-y\) now bounds \(C(e^{tM}x,e^{tM}y)\) for every fixed pair \(x,y\) and all \(t\in\mathbb R\). In an orthonormal real eigenbasis \(e_i\) of \(M\), this vector is \(e^{t(\lambda_i+\lambda_j)}C(e_i,e_j)\). Thus whenever
\(\langle C(e_i,e_j),e_k\rangle\ne0\), the sum \(\lambda_i+\lambda_j\) vanishes. The same statement for the other two index pairs follows from cubic symmetry. All three eigenvalues vanish. Every index occurs in a nonzero coefficient by full support. Consequently \(M=0\) on the antilinear component and (5) gives \(U=0\). The complex-linear classification completes the proof.

## An intrinsic order-three criterion

The classification also applies directly to a real cubic with a fixed-point-free orthogonal symmetry \(R\) of order three. Since \(R^2+R+I=0\), the operator \(J=(R-R^{-1})/\sqrt3\) satisfies \(J^2=-I\) and is orthogonal. In its complex structure, \(R\) acts by the scalar \(e^{2\pi i/3}\). Cubic invariance under \(R\) removes both mixed bidegrees and leaves a real part of a holomorphic cubic.

## Verification and attribution

The accompanying [exact coefficient replay](verify-universal-holomorphic-normal.mjs) tests the three-frequency decomposition, the mixed polarization, the coefficient \(17A-A^t\), the symmetric derivative and the conjugate scalar identity. It uses 95 reproducible tensors in dimensions one through five over the quadratic extension of \(\mathbb F_{1019}\). The [recorded output](universal-holomorphic-normal-verification.json) contains 475 equalities. The mathematical proof above establishes the arbitrary-dimensional conclusion. A Lean formalization of this classification is pending.

The W100 midpoint worker derived the antilinear elimination. The project lead independently expanded the original tensor identities and checked all three frequencies and the final spectral argument. The companion complex-linear proof and the earlier anticommuting construction supply the other direction of the classification.
