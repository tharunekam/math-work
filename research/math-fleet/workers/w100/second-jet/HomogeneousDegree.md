# Polynomial solutions of the midpoint quartic have degree at most three

Let \(V\) be a finite-dimensional real Euclidean space. Let \(C:V\to\operatorname{Sym}^3(V)\) be a polynomial field of symmetric real cubic tensors. Suppose
\[
 Q_{C(x)}(DC(x))(v)=0
\]
for all \(x\) in a nonempty open set and every \(v\in V\), with JD Jones's quartic
\[
 Q_C(J)(v)=2C(v,J_v(v,v))+5J_{C(v,v)}(v,v)-4J_v(v,C(v,v)).
\]
Then the total degree of \(C\) is at most three. The affine case is constant by the separate linear-field theorem.

The proof below excludes every nonzero homogeneous solution of degree \(k>3\). The cases of degree two and degree three remain outside this exclusion.

## Homogeneous identities

Assume first that \(C\) is homogeneous of degree \(k>0\), and that the quartic vanishes identically. At a fixed base point \(x\), put
\[
 F=C(x)(x,x),\quad Lw=C(x)(x,w),\quad
 Bw=DC(x)[w](x,x),\quad A=B^{\mathsf T}x,\quad
 \phi(x)=\langle x,F\rangle.
\]
The map \(L\) is self-adjoint. Define the self-adjoint map \(E\) by
\[
 \langle Ew,u\rangle=
 \langle D^2C(x)[w,u](x,x),x\rangle.
\]
Cubic-slot symmetry and differentiation give
\[
 DA=3B^{\mathsf T}+E,\qquad DF=B+2L,\qquad
 \nabla\phi=A+3F.                                      \tag{1}
\]
Euler's identity is \(DC(x)[x]=kC(x)\). The quartic with input \(v=x\) is therefore
\[
 5BF=2kLF,\qquad
 DF\,F=\frac{k+5}{k}BF,\qquad
 5\langle A,F\rangle=2k\|F\|^2.                         \tag{2}
\]

Differentiate the quartic in a base direction \(w\), while holding its input vector fixed. Evaluate that input at \(v=x\), and take the inner product with \(x\). Using
\[
 D^2C(x)[w,x]=(k-1)DC(x)[w]
\]
gives the vector identity
\[
 5EF+5B^{\mathsf T}A+(2-4k)B^{\mathsf T}F=0.             \tag{3}
\]

For clarity, the two differentiated terms before contraction are
\(Q_{DC(x)[w]}(DC(x))(x)\) and
\(Q_{C(x)}(D^2C(x)[w,\cdot])(x)\).
Their sum expands to
\[
 (4-2k)DC(x)[w](x,F)
 -(2k+2)L(Bw)+5B^2w+5D^2C(x)[w,F](x,x).
\]
Contracting this expression with \(x\) is exactly (3).

## The two scalar eliminations

Set
\[
 u=\langle A,BF\rangle,\quad
 t=\langle F,BF\rangle,\quad e=\langle F,EF\rangle.
\]
The inner product of (3) with \(F\) is
\[
 5e+5u+(2-4k)t=0.                                     \tag{4}
\]
Differentiate the last identity in (2) in direction \(F\), using (1) and the middle identity in (2). This gives
\[
 5e+5\frac{k+5}{k}u-(4k+5)t=0.                        \tag{5}
\]
Subtracting (4) from (5) proves
\[
 u=\frac{7k}{25}t,\qquad e=\frac{13k-10}{25}t.          \tag{6}
\]
Moreover (1) and (2) give
\[
 \begin{aligned}
 \operatorname{Hess}\phi(F,F)
 &=6t+e+6\langle LF,F\rangle\\
 &=\frac{(k+5)(13k+75)}{25k}\,t.                       \tag{7}
 \end{aligned}
\]

## A nonzero spherical maximum forces k at most three

Suppose \(\phi\ne0\). Replacing \(C\) by \(-C\) if necessary preserves the quartic. Compactness and homogeneity then give a unit point \(x\) with positive maximal value \(p=\phi(x)\). Since \(\phi\) is homogeneous of degree \(k+3\),
\[
 A+3F=(k+3)px.
\]
Pairing this with \(F\) and applying (2) gives
\[
 \|F\|^2=\frac{5(k+3)}{2k+15}p^2.                     \tag{8}
\]
Also
\[
 u=(k+3)p\langle x,BF\rangle-3t
   =\frac{2k(k+3)}5p\|F\|^2-3t.
\]
Combine this with (6) to obtain
\[
 t=\frac{10k(k+3)}{7k+75}p\|F\|^2.                    \tag{9}
\]

The vector \(w=F-px\) is tangent to the unit sphere. The constrained maximum gives
\[
 \operatorname{Hess}\phi(w,w)\le(k+3)p\|w\|^2.
\]
Homogeneity also gives
\[
 \operatorname{Hess}\phi\,x=(k+2)(k+3)px.
\]
Combining the last two equations yields
\[
 \operatorname{Hess}\phi(F,F)
 \le(k+3)p\|F\|^2+(k+1)(k+3)p^3.                     \tag{10}
\]
Substitute (7), (8), and (9) into (10), and cancel the positive denominators. The result is
\[
 (26k^2+245k+375)(k+3)
 \le(k+1)(7k+75)(2k+15).
\]
The left side minus the right side factors exactly as
\[
 6k(k-3)(2k+15).
\]
Thus \(k\le3\).

At \(k=3\), equality forces
\(\|F\|^2=10p^2/7\),
\(\|w\|^2=3p^2/7\), and zero spherical Hessian in direction \(w\). These are necessary equality conditions.

## Vanishing of the diagonal contraction forces C to vanish

If \(\phi=0\), equation (1) gives \(A=-3F\), and (2) gives
\((2k+15)\|F\|^2=0\). Therefore \(F(x)=C(x)(x,x)\) vanishes identically.

Differentiate this last identity in the base variable. It gives \(B=-2L\). Fix the base point \(x\), write \(J=DC(x)\), and now vary only the quartic's input as \(v=x+sw\). The coefficient of \(s\) in the three terms of the quartic is respectively
\[
 4(k-1)L^2w,\qquad -20L^2w,\qquad -8kL^2w.
\]
Their sum is \(-4(k+6)L^2w\). Hence \(L^2=0\). Self-adjointness of \(L\) implies \(L=0\).

Thus \(C(x)(x,z)=0\) for all base points and vectors \(z\). Differentiating in a base direction \(u\) gives
\[
 DC(x)[u](x,z)=-C(x)(u,z).                             \tag{11}
\]
Keep the base \(x\) fixed again and substitute \(v=x+sw\). Set \(f=C(x)(w,w)\). Then
\[
 C(x)(v,v)=s^2f,\qquad
 J_v(v,v)=(k-2)s^2f+s^3J_w(w,w).
\]
Using (11), the coefficient of \(s^3\) in the quartic is
\[
 \bigl(2(k-2)-10-4(k-1)\bigr)C(x)(w,f)
 =-2(k+5)C(x)(w,f).
\]
It vanishes. Pairing with \(w\), cubic-slot symmetry gives \(\|f\|^2=0\). Thus \(C(x)(w,w)=0\), and polarization gives \(C(x)=0\). This holds at every base point.

This argument treats the diagonal-zero case for every positive degree \(k\).

## Pass from a polynomial field to its leading homogeneous part

The quartic expression is polynomial in both the base and input variables. Vanishing on a nonempty open set of base points makes it identically zero. If \(C_k\) is the nonzero leading homogeneous part of degree \(k>0\), the homogeneous term of highest base degree \(2k-1\) is precisely
\[
 Q_{C_k(x)}(DC_k(x)).
\]
It must vanish. The preceding proof gives \(k\le3\), proving the stated degree bound.

## Exact verification

Run `node verify-homogeneous-degree.js`. It builds a completely general formal polynomial cubic field in dimensions one and two and degrees one through four. Sparse integer-polynomial arithmetic verifies 100 differential and quartic residual identities, including the base-direction contraction (3) and the scalar elimination leading to (6). A final exact polynomial check verifies the factorization \(6k(k-3)(2k+15)\), giving 101 checks in total.

The proof and its fixed-base coefficient expansions were independently audited in the parent W100 lane. Its general dimension follows from the displayed coordinate-free identities. The exact script supports those derivations on general low-dimensional formal coefficients. Lean verification of the degree theorem remains pending.
