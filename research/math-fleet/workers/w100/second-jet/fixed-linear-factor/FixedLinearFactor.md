# Quartic rigidity for cubic fields with a common real linear factor

Let \(E\) be a finite-dimensional real Euclidean space, let \(\Omega\subset E\) be connected and open, and let \(C:\Omega\to\operatorname{Sym}^3E^*\) be \(C^1\). Assume there is one nonzero real linear form that divides the homogeneous polynomial \(v\mapsto C(p)(v,v,v)\) at every \(p\in\Omega\). Its quadratic quotient may vary freely.

**Theorem.** If \(C\) satisfies the fourth-order midpoint equation at every point, then \(C\) is constant. There is no trace condition or dimension restriction, and the proof uses first derivatives only.

The fourth-order equation used here comes from JD Jones's Euclidean midpoint rigidity work. The fixed-factor intrinsic argument is additional W100 work. The earlier W403/W100 linear-factor proof treats a different question: the coupled normal jet equations at an individual reducible value. The conclusion here concerns an entire field constrained to the same linear factor. Factors rotating with the base point are outside this argument.

### Coordinates at one point

Choose a unit normal \(e\) to the fixed kernel \(T\). The polynomial hypothesis is equivalent, by polarization, to \(C|_{T^3}=0\), and the same identity holds for every derivative of \(C\). At a base point write the current product as \(c\). It has the form
\[
c(X,Y)=\langle AX,Y\rangle e,\quad c(e,X)=AX+\langle b,X\rangle e,\quad c(e,e)=b+\gamma e,\qquad X,Y\in T ,
\]
where \(A:T\to T\) is self-adjoint and \(b\in T\). The direction \(e\) and the subspace \(T\) are fixed on the domain, so \(A,b,\gamma\) are \(C^1\) coefficient fields.

Write \(J_w=D_wC\) and define
\[
Q(v)=2c(v,J_v(v,v))+5J_{c(v,v)}(v,v)-4J_v(v,c(v,v)).
\]
Use \(v=X+t e\) and equate coefficients separately in \(T\) and in \(\mathbb Re\).

### A nonzero transverse quadratic form

Suppose \(A\ne0\), and write \(q(X)=\langle AX,X\rangle\), \(d(X)=\langle (D_XA)X,X\rangle\). The constant-order tangent equation is
\[
2d(X)AX-4q(X)(D_X A)X=0 .
\]
Pairing with \(X\) gives \(q\,d=0\). As \(q\) is a nonzero polynomial, \(d=0\), and then \((D_X A)X=0\) for every \(X\). Therefore \(D_X A=0\) for every transverse \(X\). Indeed \(\langle(D_XA)Y,Z\rangle\) is symmetric in \(Y,Z\), and polarizing the zero diagonal makes it antisymmetric in \(X,Y\). Cycling these two symmetries returns its negative.

Put \(P=D_eA\), \(N X=D_X b\). The constant-order normal equation gives
\[
q(X)\bigl(5\langle PX,X\rangle-4\langle NX,X\rangle\bigr)=0 .
\]
Thus \(N=5P/4+M\) for some skew-adjoint \(M\). The linear-order tangent equation becomes
\[
7\langle PX,X\rangle AX+q(X)(P-4M)X=0 .
\]
Pairing with \(X\) again gives \(8q(X)\langle PX,X\rangle=0\), hence \(P=0\) by self-adjointness. Substitution yields \(M=0\). All derivatives of \(A\), as well as every transverse derivative of \(b\), have now vanished.

Write \(u=D_e b\in T\), \(S=\nabla_T\gamma\in T\) and \(k=D_e\gamma\). Under the relations just proved, the tangent coefficient of \(t^2\) and the normal coefficient of \(t\) are
\[
2\langle S+2u,X\rangle AX+q(X)u=0,\qquad
q(X)\langle6u-4S,X\rangle=0.
\]
Pairing the first with \(X\) gives \(S=-5u/2\), while the second gives \(S=3u/2\). Thus \(S=u=0\). The tangent coefficient of \(t^3\) now reads \(2kAX=0\), hence \(k=0\). This proves pointwise injectivity of the quartic on jets preserving the fixed factor whenever \(A\ne0\).

### Vanishing transverse quadratic form

On the interior of \(\{A=0\}\), all derivatives of \(A\) vanish. Suppose \(b\ne0\) there. With \(N X=D_X b\), the tangent coefficient of \(t^2\) becomes
\[
4\langle NX,X\rangle b-8\langle b,X\rangle NX=0 .
\]
Pairing with \(X\) gives \(\langle NX,X\rangle=0\) for every \(X\). The remaining equation implies \(N=0\), since the complement of \(b^\perp\) is dense. The tangent coefficient of \(t^3\) and normal coefficient of \(t^2\) now give
\[
2\langle S+2u,X\rangle b+2\langle b,X\rangle u=0,\qquad
\langle b,X\rangle\langle16u-6S,X\rangle=0 .
\]
Pair the first equation with \(X\). It implies \(S=-3u\), whereas the second implies \(S=8u/3\). Therefore \(u=S=0\), and the tangent coefficient \(2kb\) of \(t^4\) gives \(k=0\).

On the interior where \(A=b=0\), the cubic has the single coefficient \(\gamma\). At points where \(\gamma\ne0\) its quartic reduces to
\[
\gamma t^3\bigl(5t\,d\gamma[e]-2d\gamma[X+te]\bigr)e=0.
\]
Taking \(X=0\) and then general \(X\) gives \(d\gamma=0\). The interior of the zero set of \(\gamma\) is constant as well. These open pieces form a dense subset: first split the domain into \(\{A\ne0\}\) and the interior of its complement; inside the latter do the same for \(b\), and then for \(\gamma\). Continuity of \(DC\) extends its vanishing to all points, and connected openness yields global constancy.

### Executable coefficient checks

The companion JavaScript file evaluates the original quartic at \(t=0,\pm1,\pm2\) and recovers its five vector coefficients using exact integer divisions. Ten plane or normal projection identities are tested for nineteen integer samples in each tangent dimension one through four. The coefficient tables used in the argument are also obtained directly from
\[
c(X+te,X+te)=(2tAX+t^2 b)+\bigl(q(X)+2t\langle b,X\rangle+t^2\gamma\bigr)e
\]
and the same polarized expression with \(D_wA,D_w b,D_w\gamma\) for \(J_w\). The proof above gives the universal result; these integer controls check the signs and coefficients.
