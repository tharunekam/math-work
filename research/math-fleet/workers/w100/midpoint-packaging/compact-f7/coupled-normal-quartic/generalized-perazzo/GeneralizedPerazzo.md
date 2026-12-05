# The coupled normal equations for generalized Perazzo cubics

Let \(Y\) be an \(m\)-dimensional real Euclidean space, with \(m\ge1\), and let \(X\) be a real Euclidean space of dimension \(m(m+1)/2\). Suppose \(q:Y\to X\) is quadratic and the map
\[
 x\longmapsto C_x=\operatorname{Hess}_y\langle x,q(y)\rangle
\]
is a linear isomorphism from \(X\) onto the symmetric endomorphisms of \(Y\). Let
\[
 f(x,y)=\langle x,q(y)\rangle+r(y),
\]
where \(r\) is any real homogeneous cubic. All inner products below use the stated orthogonal splitting \(X\oplus Y\). The isomorphism \(x\mapsto C_x\) can have arbitrary Euclidean Gram matrix.

Write \(z=(x,y)\), \(F=\nabla f(z)\), \(H=\operatorname{Hess}f(z)\), and let \(g\) be any homogeneous cubic with \(G=\nabla g(z)\) and \(H_g=\operatorname{Hess}g(z)\). Suppose a real linear map \(M\) obeys the two polynomial identities
\[
 5\langle MF,F\rangle-2\langle H Mz,F\rangle=0 \tag{1}
\]
and
\[
 HG-2H_gF+H^2Mz+5HMF-2\operatorname{Hess}f(Mz)F=0. \tag{2}
\]
Then \(M=0\) and \(g=0\).

These are precisely the scalar normal and one-normal active equations for the cubic product normalized by \(F(z)=c(z,z)\). The conclusion holds in dimensions \(m(m+3)/2\). In particular, it covers every real rank-five Perazzo form of this type in any Euclidean normalization, including an arbitrary additional binary cubic. For \(m\ge2\) the Hessian determinant vanishes identically.

## Eliminate the block from X to Y

Put
\[
 M=\begin{pmatrix} A&B\\ E&L\end{pmatrix},\qquad
 R(y)=\nabla r(y).
\]
The field and Hessian are
\[
 F=(q(y),C_xy+R(y)),\qquad
 H=\begin{pmatrix}0&Dq(y)\\ Dq(y)^{\mathsf T}&C_x+\operatorname{Hess}r(y)\end{pmatrix}.
\]
Here \(Dq(y)^{\mathsf T}x=C_xy\).

The coefficient of degree three in \(x\) in (1) is
\[
 -2\langle C_xy,C_xEx\rangle.
\]
Hence \(C_x^2Ex=0\) for every \(x\). Symmetry implies \(C_xEx=0\). The set of \(x\) with invertible \(C_x\) is nonempty and open, since the isomorphism includes the identity matrix. On that open set \(Ex=0\), so \(E=0\).

Write \(L=S+K\), with \(S^{\mathsf T}=S\) and \(K^{\mathsf T}=-K\). Define \(\mathcal A(C_x)=C_{Ax}\). The coefficient of degree two in \(x\) in (1) is the symmetric matrix identity
\[
 C\mathcal A(C)+\mathcal A(C)C
 =5CSC-C^2L-L^{\mathsf T}C^2                 \tag{3}
\]
for every symmetric \(C\).

Taking \(C=I\) gives \(\mathcal A(I)=3S/2\). Polarizing (3) against \(I\) gives
\[
 \mathcal A(C)=\tfrac34(CS+SC)-[C,K].
\]
Substitution into (3) gives
\[
 [C,[C,S]]=0
\]
for every symmetric \(C\). The Frobenius inner product of the last identity with \(S\) is \(\|[C,S]\|_F^2=0\), so \(S\) commutes with every symmetric \(C\). Commuting with diagonal matrices eliminates its off-diagonal entries. Commuting with each symmetric elementary off-diagonal matrix makes all diagonal entries equal. Thus
\[
 S=\lambda I,\qquad \mathcal A(C)=\tfrac32\lambda C-[C,K].       \tag{4}
\]
For \(m=1\) the same conclusion is immediate.

## The active equation eliminates K

At \(y=0\), both \(F\) and \(H Mz\) vanish. The \(Y\)-component of (2) is \(C_xG_Y(x,0)=0\). Invertible \(C_x\) form an open set, so \(G_Y(x,0)=0\) identically. Consequently \(g\) has no term with two \(X\) arguments and one \(Y\) argument. Write
\[
 g(x,y)=p(x)+\langle x,s(y)\rangle+t(y),\quad
 P(x)=\nabla p(x),\quad N_x=\operatorname{Hess}_y\langle x,s(y)\rangle.
\]
Each \(N_x\) is symmetric.

The \(Y\)-component of (2), at degree two in \(x\) and degree one in \(y\), is
\[
 C_{P(x)}+C_xN_x-2N_xC_x+
 C_x\mathcal A(C_x)+C_x^2L+5C_xLC_x-2\mathcal A(C_x)C_x=0. \tag{5}
\]
Choose the unique \(x\) with \(C_x=I\). Equations (4) and (5) reduce to
\[
 C_{P(x)}-N_x+\tfrac92\lambda I+6K=0.
\]
The first three terms are symmetric. The last is skew, so \(K=0\). Equation (4), together with injectivity of \(x\mapsto C_x\), now yields
\[
 A=\tfrac32\lambda I_X,\qquad L=\lambda I_Y.                 \tag{6}
\]

## The remaining scalar coefficients eliminate λ and B

Substitute (6) and \(E=0\) into (1). Direct expansion gives
\[
 \tfrac72\lambda\|q(y)\|^2+
 \langle C_xy+R(y),\lambda R(y)+5B^{\mathsf T}q(y)-2C_{By}y\rangle=0. \tag{7}
\]
For each \(y\ne0\), the vectors \(C_xy\), with \(x\) varying, fill \(Y\). Therefore the coefficient linear in \(x\) forces
\[
 \lambda R(y)+5B^{\mathsf T}q(y)-2C_{By}y=0.                 \tag{8}
\]
The same holds at zero by homogeneity. Equation (7) then gives \(\lambda\|q(y)\|^2=0\). Since \(q\) has a nonzero component, \(\lambda=0\).

Let \(l(y)=\langle q(y),By\rangle\). Pairing (8) with \(y\), and using
\(\langle y,C_{By}y\rangle=2l(y)\), gives \(l=0\). Differentiation gives
\[
 C_{By}y+B^{\mathsf T}q(y)=0.
\]
Combine this with (8) to obtain \(7B^{\mathsf T}q(y)=0\). Thus
\(\langle Bv,q(y)\rangle=0\) for every \(v,y\), which implies \(C_{Bv}=0\). The isomorphism then gives \(B=0\). All four blocks of \(M\) vanish.

## The remaining cubic vanishes

For completeness the following argument uses full active support and works for every real cubic with that property. With \(M=0\), contract (2) with \(z\). Euler's identities give \(\langle F,G\rangle=0\). Differentiating and combining with (2) yields
\[
 HG=0,\qquad H_gF=0.
\]
If \(g\ne0\), maximize \(g\) on the unit sphere after changing its sign if needed. At a maximizer \(v\), \(G(v)=\mu v\) with \(\mu\ne0\). The first displayed equation implies \(F(v)=0\). Differentiate both displayed equations at \(v\), writing \(H_v=\operatorname{Hess}f(v)\) and \(L_v=\operatorname{Hess}g(v)\). The results are
\[
 \mu H_v+H_vL_v=0,\qquad L_vH_v=0.
\]
Taking transposes gives \(H_vL_v=0\), hence \(H_v=0\).

For the present \(f\), vanishing of \(H_v\) first gives \(Dq(y)=0\). Pair this with the \(x\) having \(C_x=I\) to obtain \(y=0\). The lower Hessian block then gives \(C_x=0\), so \(x=0\). This contradicts \(\|v\|=1\), proving \(g=0\).

The last argument is the independently established full-support \(M=0\) normal-derivative lemma of the W100 midpoint lane. The new contribution here is the block elimination for the generalized Perazzo family.

## Exact replay

Run `node verify-generalized-perazzo.js`. It checks 94 symbolic polynomial matrix entries and scalar identities in dimensions one through four. The source uses sparse integer polynomials and performs no floating-point polynomial calculation.

It also independently constructs the original scalar and active contractions for
\[
 f=2x_0y_0^2+2x_1y_0y_1+2x_2y_1^2.
\]
There are 25 matrix entries of \(M\) and 35 symmetric cubic coefficients of \(g\). An exact 60 by 60 integer minor has determinant
\[
 -53068727572523695953322943841871379835944780365968781397978305200978886858832866060900667583394517932866456610012316145486397440.
\]
The proof above supplies the arbitrary-dimensional and arbitrary-coefficient conclusion. The finite minor checks the standard rank-five example directly. The receipt records the selected evaluation rows and exact determinant. Lean verification of this generalized theorem remains pending.
