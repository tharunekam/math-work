# Determinants in the coupled normal equations

For a real symmetric cubic tensor on a Euclidean space \(E\), write \(C(x,y)=C_xy\) for its symmetric product and \(F(x)=C(x,x)\). Each \(C_x\) is self-adjoint. A linear map \(M\) and a second symmetric cubic \(D\), with \(G(x)=D(x,x)\), satisfy the coupled normal equations when
\[
5\langle MF,F\rangle=4\langle C_xMx,F\rangle,\qquad
C_xG-2D_xF+2C_x^2Mx+5C_xMF-2C_{Mx}F=0.\tag{1}
\]

**For the determinant on real \(3\times3\) matrices, the determinant on every rank-three Euclidean Jordan algebra with its trace metric, and the real six-dimensional Pfaffian on \(\Lambda^2\mathbb R^6\), the only solution of (1) is \(M=D=0\). For the real part of the determinant on complex \(3\times3\) matrices, the solutions are exactly \(M=tJ,\ D=-tJC/3\), where \(JX=iX\) and \(t\in\mathbb R\).**

The Pfaffian acts on a fifteen-dimensional space. In the determinant cases we normalize the product so \(F\) is the real gradient of the indicated determinant. Rescaling \(C\) by a nonzero real constant rescales \(D\) by the same constant and preserves the classification.

## The scalar equation on a frame

Suppose \(E_1,E_2,E_3\) are orthonormal and their real span is closed under \(C\), with
\[
F(s_1E_1+s_2E_2+s_3E_3)
 =\epsilon(s_2s_3E_1+s_1s_3E_2+s_1s_2E_3),\qquad \epsilon=\pm1.
\]
Write \(q(x)=\langle Mx,x\rangle\). For distinct \(i,j,k\) and \(X=sE_i+tE_j\) one has
\[
F(X)=\epsilon st E_k,\qquad
4C_XF(X)=2st^2 E_i+2s^2t E_j .
\]
Thus comparing \(st^3,s^3t,s^2t^2\) in the scalar equation gives
\[
\langle ME_i,E_j\rangle=\langle ME_j,E_i\rangle=0,\qquad
5q(E_k)=2(q(E_i)+q(E_j)).
\]
Summing the three cyclic equations yields \(\sum q(E_i)=0\), and substitution gives \(7q(E_k)=0\). Therefore \(q\) vanishes throughout the frame. If every vector lies in such a frame, \(M\) is skew-adjoint.

## A test at idempotents

Once \(M\) is skew, contraction of the vector equation in (1) with \(x\) gives \(\langle F,G\rangle=0\). Differentiation gives \(C_xG+D_xF=0\). At an idempotent \(e\) of the cubic product, meaning \(F(e)=e\), write \(L=C_e\). The last identity and the original vector equation become
\[
(L+I)G(e)=0,\qquad (L-2I)G(e)+L(2L+3I)Me=0.\tag{2}
\]
In particular, if the spectrum of \(L\) omits \(-1,0,-3/2\), both \(G(e)\) and \(Me\) vanish. Within a frame the four sign vectors \(e=\sum \epsilon_iE_i\), with \(\epsilon_1\epsilon_2\epsilon_3=\epsilon\), are idempotents. They span the frame. When the spectrum condition holds on these sign vectors and all vectors are covered by frames, \(M=0\). Any one such \(L\) is invertible, so the radical of \(C\) is zero. The full-support zero-normal elimination then implies \(D=0\). A proof of this last elimination is in [SymmetricCubicElimination.md](SymmetricCubicElimination.md).

## Real matrices and real two-forms

For \(E=M_3(\mathbb R)\) with the Frobenius metric, \(F(X)\) is the cofactor matrix. A real singular value decomposition supplies the frames above, using \(E_i=u_i v_i^\top\) and \(\epsilon=\det U\det V\). The four sign idempotents are rotations. The covariance of the cofactor under left multiplication by a rotation makes \(C_e\) orthogonally conjugate to
\[
C_I(Y)=\tfrac12\big((\operatorname{tr}Y)I-Y^\top\big).
\]
Its eigenvalues on scalar matrices, skew matrices and trace-free symmetric matrices are \(1,1/2,-1/2\), respectively. Hence the joint kernel on all nine real entries is zero.

For an oriented six-dimensional Euclidean space, take \(E=\Lambda^2\mathbb R^6\) with its induced metric and \(F(\alpha)=*(\alpha\wedge\alpha)/2\). Orthogonal block diagonalization of real skew matrices puts every two-form in the span of three unit area forms \(E_i\) on orthogonal two-planes \(U_i\). Wedge multiplication gives the required frame with its orientation sign. At a sign idempotent \(e\), \(2C_e(\beta)=*(e\wedge\beta)\). The restriction of \(C_e\) to the three-dimensional diagonal frame has eigenvalues \(1,-1/2,-1/2\), as for the polarized product of three scalars. On \(U_i\wedge U_j\), only the remaining area form \(E_k\) contributes. Up to sign this is the four-dimensional Hodge star on two-forms on \(U_i\oplus U_j\), preserving the cross space and squaring to the identity. The remaining eigenvalues of \(C_e\) are therefore among \(\pm1/2\). This proves the claim for the real Pfaffian.

## Rank-three Euclidean Jordan algebras

Use the trace metric \(\langle x,y\rangle=\operatorname{tr}(x\circ y)\) and unit \(\mathbf1\). Here \(\circ\) denotes the Jordan product, distinct from the cubic product \(C\). The Jordan spectral theorem writes each vector as \(\sum s_i p_i\) in a frame of three orthonormal primitive idempotents. The quadratic adjugate is
\[
F(x)=x\circ x-\operatorname{tr}(x)x+
\tfrac12\big((\operatorname{tr}x)^2-\operatorname{tr}(x\circ x)\big)\mathbf 1.
\]
It is the trace-metric gradient of the determinant. For example, the cubic determinant equals
\(\big((\operatorname{tr}x)^3-3\operatorname{tr}(x)\operatorname{tr}(x\circ x)+2\operatorname{tr}(x\circ(x\circ x))\big)/6\), as seen on any spectral frame. Differentiating this polynomial using associativity of the trace pairing gives the displayed \(F\). On the frame \(F\) is exactly \((s_2s_3,s_1s_3,s_1s_2)\).

For a sign vector \(e=\sum\epsilon_i p_i\) with \(\prod\epsilon_i=1\), the derivative \(2C_e\) has the formula
\[
2C_e(y)=2e\circ y-(\operatorname{tr}e)y-(\operatorname{tr}y)e+
\big((\operatorname{tr}e)(\operatorname{tr}y)-\operatorname{tr}(e\circ y)\big)\mathbf 1.
\]
As before, the diagonal part of \(C_e\) has eigenvalues \(1,-1/2,-1/2\). On the off-diagonal Peirce space \(V_{ij}\), \(p_i\circ y=p_j\circ y=y/2\), \(p_k\circ y=0\) for the remaining index, and \(y\) is orthogonal to the spectral frame. Hence \(2C_e(y)=-\epsilon_k y\). These subspaces exhaust the algebra by the Peirce decomposition. Equation (2) therefore proves the assertion in every rank-three Euclidean Jordan algebra, including the \(3\times3\) real, complex, quaternionic and octonionic Hermitian cases.

The spectral and Peirce decompositions used here are Theorems III.1.2 and IV.2.1 of Faraut and Korányi, *Analysis on Symmetric Cones*. The trace-metric normalization and the list of simple Euclidean Jordan algebras are also reviewed in the following references. [Spectral decomposition and trace metric](https://optimization-online.org/wp-content/uploads/2024/11/jordan_and_isometric_cone_automorphisms_in_euclidean_jordan_algebras.pdf) · [Peirce spaces and simple examples](https://userpages.umbc.edu/~gowda/papers/trGOW06-01.pdf)

## The real part of the complex determinant

Take \(E=M_3(\mathbb C)\) as a real Euclidean space, with inner product \(\operatorname{Re}\operatorname{tr}(X^*Y)\). Then \(F(X)=\overline{\operatorname{cof}X}\). For unitary \(U,V\),
\[
F(UXV^*)=\overline{\det U}\det V\,U F(X)V^*.
\]
In a complex singular-value basis \(E_i=u_i v_i^*\), put \(\eta=\overline{\det U}\det V\). Given a pair of indices \(i,j\), replace \(E_i,E_j\) by arbitrary unit phases times themselves and choose the phase of the third \(E_k\) so that the product of the three phases equals \(\eta\). These three rephased vectors satisfy the real frame formula with sign \(+1\). The scalar calculation therefore annihilates \(q(E_i)\) and both cross pairings of any two unchanged \(E_i,E_j\), by taking their two phases to be one. Applying this separately to each pair in a singular-value expansion proves \(q(X)=0\) for every complex matrix \(X\). Thus \(M\) is skew on the underlying real space.

For \(e\in SU(3)\), \(F(e)=e\), and left multiplication by \(e\) conjugates \(C_I\) to \(C_e\). One has
\[
2C_I(Y)=\overline{\operatorname{tr}Y}\,I-Y^*.
\]
The four eigenspaces are \(\mathbb R I,\ i\mathbb R I,\) the trace-free Hermitian matrices and \(i\) times the trace-free Hermitian matrices, with eigenvalues \(1,-1,-1/2,1/2\). Consequently the \(-1\) eigenspace of \(C_e\) is the real line \(\mathbb R\,ie\). Both \(C_e\) and \(2C_e+3I\) are invertible. The first equation in (2) puts \(G(e)\) on this line, and the second then gives \(Me\in\mathbb R\,ie\) and \(G(e)=-Me/3\).

Put \(JX=iX\). Each \(e\in SU(3)\) is a real eigenvector of \(-JM\), with eigenvalue \(t(e)=\langle Me,ie\rangle/3\). This continuous function takes values in a finite real spectrum and hence is constant on connected \(SU(3)\). The real span of \(SU(3)\) contains all real matrices: the four diagonal determinant-one sign matrices span the real diagonal subspace, and left multiplication by real rotations gives every matrix unit up to sign. The central cube root \(e^{2\pi i/3}I\) then gives the entire complex matrix space as a real span. Thus \(M=tJ\) everywhere.

The identity \(C(Jx,y)=-JC(x,y)\) holds for the real part of every holomorphic cubic. The anticommuting calculation supplies \(D=-tJC/3\); uniqueness follows from the zero-normal elimination since \(C_I\) is invertible. See [AnticommutingNormal.md](AnticommutingNormal.md).

These are pointwise tensor classifications used in the midpoint-rigidity work. Their Lean formalization remains pending. A separate finite arithmetic check for the two real matrix examples is in [verify-determinant-normal.mjs](verify-determinant-normal.mjs).
