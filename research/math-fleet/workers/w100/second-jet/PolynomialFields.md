# Every polynomial field satisfying the two midpoint jets is constant

Let \(V\) be a finite-dimensional real Euclidean space. Let \(C:V\to\operatorname{Sym}^3(V)\) be a polynomial field satisfying JD Jones's fourth- and sixth-order midpoint jet equations on a nonempty open set. Then \(C\) is constant.

The jet equations and the twenty-term expansion used below come from JD Jones's Euclidean midpoint-rigidity development, donor commit `4929a3c843e8b8c2905581575d9d5644694e0c79`. The present argument is a polynomial-field consequence of those equations. It uses the actual coefficients of the sixth jet and the Euclidean symmetry of the cubic tensor. [JD Jones’s source](https://github.com/JD-Jones-ASES/EuclideanMidpointRigidity/tree/4929a3c843e8b8c2905581575d9d5644694e0c79)

## The leading homogeneous field

Suppose \(C\) has positive degree \(k\), with leading homogeneous part \(C_k\ne0\). Both jet expressions are polynomial in the base point and the input direction. Their vanishing on an open set makes them polynomial identities.

The highest base degree in the quartic is \(2k-1\). Thus \(C_k\) satisfies
\[
 Q_{C_k}(DC_k)(h)=0,\qquad
 Q_C(J)(h)=2C(h,J_h(h,h))+5J_{C(h,h)}(h,h)-4J_h(h,C(h,h)). \tag{1}
\]
The sixth jet is \(P(C,J)(h)/180\) plus seven terms involving either \(C\) and a third derivative or a first and second derivative. Every term of \(P\) contains three copies of \(C\) and one of \(J=DC\). Its highest base degree is \(4k-1\). The seven other terms have degree at most \(2k-3\), and vanish when the required derivatives exceed the degree.

Consequently the leading field also satisfies
\[
 P(C_k,DC_k)(h)=0.                                    \tag{2}
\]

## The literal twenty-term polynomial

At a fixed base point suppress the subscript \(k\). For an arbitrary input \(h\), define
\[
\begin{gathered}
 k_0=C(h,h),\quad l=C(h,k_0),\quad m=C(h,l),\quad n=C(k_0,k_0),\\
 L_hu=C(h,u),\quad t=J_h(h,h),\quad U=J_h(k_0,h),\quad V_0=J_{k_0}(h,h).
\end{gathered}
\]
In the table, \(k\) denotes \(k_0\), \(L\) denotes \(L_h\), and \(V\) in an expression denotes \(V_0\). The polynomial \(P\) is the sum of the second column multiplied by the first column.

The last column will be used below. It gives the coefficients of
\((\lambda^3A,\lambda^2LA,\lambda L^2A,L^3A)\) in the gradient of the scalar product of the unweighted term with \(h\), evaluated at an idempotent \(v\) under \(G=0\).

| Coefficient | Vector term | Gradient coefficients |
| ---: | --- | --- |
| -12 | \(L^3t\) | (1, 0, 0, 0) |
| 16 | \(L^2U\) | (1, 0, 0, 0) |
| -26 | \(L^2V\) | (0, 2, 0, 0) |
| 2 | \(L(C(k,t))\) | (1, 0, 0, 0) |
| 4 | \(L(J_h(l,h))\) | (1, 0, 0, 0) |
| 12 | \(L(J_h(k,k))\) | (1, 0, 0, 0) |
| -18 | \(L(J_k(k,h))\) | (0, 2, 0, 0) |
| -6 | \(L(J_l(h,h))\) | (0, 1, 2, 0) |
| 12 | \(C(k,Lt)\) | (1, 0, 0, 0) |
| -16 | \(C(k,U)\) | (1, 0, 0, 0) |
| 26 | \(C(k,V)\) | (0, 2, 0, 0) |
| -12 | \(C(l,t)\) | (1, 0, 0, 0) |
| 24 | \(J_h(m,h)\) | (1, 0, 0, 0) |
| -8 | \(J_h(n,h)\) | (1, 0, 0, 0) |
| -4 | \(J_h(l,k)\) | (1, 0, 0, 0) |
| -32 | \(J_k(l,h)\) | (0, 2, 0, 0) |
| 9 | \(J_k(k,k)\) | (0, 2, 0, 0) |
| 12 | \(J_l(k,h)\) | (0, 1, 2, 0) |
| -22 | \(J_m(h,h)\) | (0, 1, 1, 2) |
| 14 | \(J_n(h,h)\) | (0, 0, 4, 0) |

## The quartic and the vector sixth jet force G to vanish

Choose a base point \(x\) with \(C_k(x)\ne0\). The odd cubic profile
\[
 h\longmapsto \langle C_k(x)(h,h),h\rangle
\]
has a positive maximum on the unit sphere. At a maximizing unit vector \(v\), put
\[
 C(v,v)=\lambda v,\quad \lambda>0,\quad
 Lw=C(v,w),\quad G=J_v(v,v).
\]
The equality \(C(v,v)=\lambda v\) is the constrained critical-point equation. The operator \(L\) is self-adjoint.

Equation (1) at \(v\) becomes
\[
 (2L+\lambda I)G=0.
\]
In (2), the identities \(k_0=\lambda v\), \(l=\lambda^2v\), and \(m=n=\lambda^3v\) reduce the twenty terms to
\[
 \bigl(-12L^3+4\lambda L^2-10\lambda^2L-7\lambda^3I\bigr)G=0.
\]
Substituting \(LG=-\lambda G/2\) yields \(\lambda^3G/2=0\). Therefore \(G=0\).

## The input derivatives force the base derivative of the maximum to vanish

Define \(A\in V\) by
\[
 \langle A,w\rangle=\langle J_w(v,v),v\rangle.
\]
Differentiate the scalar contraction \(\langle Q_C(J)(h),h\rangle\) with respect to the input \(h\), at \(h=v\). Before setting \(G=0\), its gradient is
\[
 (11\lambda I-4L)G+(10L-2\lambda I)A.
\]
The quartic is an identity and \(G=0\), so
\[
 LA=\frac{\lambda}{5}A.                              \tag{3}
\]

Next differentiate \(\langle P(C,J)(h),h\rangle\) at the same input. Under \(G=0\), direct expansion of the literal twenty terms gives
\[
 (18\lambda^3I-98\lambda^2L+46\lambda L^2-44L^3)A=0.  \tag{4}
\]
The table displays each contribution separately. It can be obtained using only
\[
\begin{aligned}
 \delta k_0&=2Lw,\\
 \delta l&=\lambda Lw+2L^2w,\\
 \delta m&=\lambda^2Lw+\lambda L^2w+2L^3w,\\
 \delta n&=4\lambda L^2w,
\end{aligned}
\]
and cubic-slot symmetry. The vanishing \(G=0\) removes all inner products involving \(J_v(v,\cdot)\) against \(v\).

Substituting (3) into (4) gives
\[
 -\frac{14}{125}\lambda^3A=0.
\]
Thus \(A=0\).

Euler's identity for the homogeneous base dependence gives
\[
 \langle A,x\rangle
 =\langle DC_k(x)[x](v,v),v\rangle
 =k\langle C_k(x)(v,v),v\rangle
 =k\lambda.
\]
This contradicts \(A=0\), \(k>0\), and \(\lambda>0\). Hence the leading positive degree cannot occur, and the polynomial field is constant.

The argument needs a maximizing input at one nonzero value of the leading field. It applies at every active rank and includes cubics with singular Hessian.

## Exact verification and formal scope

Run `node verify-polynomial-fields.js`. The verifier constructs the literal twenty terms using exact sparse integer polynomials and first-order dual numbers. It independently checks their general vector specialization in dimensions two and three. With \(G=0\), all remaining cubic and first-jet coefficients stay formally arbitrary, and it checks each tangent component of (4), together with the twenty individual gradient rows. It also checks the differentiated scalar quartic.

The two scalar substitutions are \(\lambda^3/2\) and \(-14\lambda^3/125\). The symbolic fixture and a separate exact-integer dual-number implementation in the parent W100 lane both verified these coefficients. The table and coordinate-free expansion establish the same identities in arbitrary finite dimension.

The conclusion is a proved mathematical statement about polynomial fields. Lean verification of this new polynomial argument remains pending. The separately archived `HomogeneousDegree.md` proves degree at most three using the quartic alone.
