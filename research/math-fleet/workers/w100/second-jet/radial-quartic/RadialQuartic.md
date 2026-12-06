# Radial uniqueness and polynomial degree for the Euclidean quartic obstruction

Let \(\Omega\) be an open set in a finite-dimensional real Euclidean space \(E\), star-shaped about \(0\). Suppose \(C:\Omega\to\operatorname{Sym}^3 E^*\) is \(C^1\), and use the metric to turn its values into commutative products. At \(x\) put \(c=C(x)\), \(J_w=DC(x)[w]\). Assume the fourth midpoint obstruction of JD Jones's Euclidean rigidity proof vanishes for every \(x,v\):
\[
Q_c(J)(v)=2c(v,J_v(v,v))+5J_{c(v,v)}(v,v)-4J_v(v,c(v,v))=0.
\]

**Radial uniqueness.** If the one scalar function \(h(x)=C(x)(x,x,x)\) vanishes throughout \(\Omega\), then \(C=0\). The hypotheses allow nonsymmetric first derivatives and arbitrary polar ranks. Translation gives the same result with any center. A zero of \(C\) at its center alone does not supply the scalar hypothesis.

### Radial transport

Write \(F(x)=c(x,x)\) and \(\mathcal E=x\cdot\partial_x\). Pair the obstruction at \(v=x\) with \(x\). Cubic symmetry reduces the result to \(5\langle J_F(x,x),x\rangle-2\langle J_x(x,x),F\rangle=0\). The equalities
\[
 dh[w]=\langle J_w(x,x),x\rangle+3\langle F,w\rangle,\qquad
 \mathcal E F=J_x(x,x)+2F
\]
give the transport identity
\[
(\mathcal E+11)\|F\|^2=5\langle\nabla h,F\rangle .
\]
For \(h=0\), boundedness near zero makes \(F\) vanish. Indeed, on any fixed ray a solution of \(r u'(r)=-a u(r)\), \(a>0\), has \(r^au(r)\) constant. Its bounded limit at zero makes this constant zero.

Set \(L=c(x,\cdot)\), \(A=J_x(x,\cdot)\), both self-adjoint. Differentiating \(F=0\) gives \(J_y(x,x)=-2Ly\). The coefficient linear in \(t\) of \(Q_c(J)(x+ty)\) is
\[
(4LA-8AL-24L^2)y .
\]
For example, the first term contributes \(4LAy-4L^2y\), the second contributes \(-20L^2y\), and the third contributes \(-8ALy\). Taking adjoints gives \(LA=AL=-6L^2\). Since \(\mathcal E L=A+L\), one gets
\[
\mathcal E\|L\|_{\rm HS}^2=2\operatorname{tr}(L(A+L))=-10\|L\|_{\rm HS}^2 .
\]
Boundedness again gives \(L=0\).

Differentiating \(c(x,w)=0\) for fixed \(w\) now gives \(J_y(x,w)=-c(y,w)\). For a fixed \(y\), put \(H=c(y,y)\), \(B=J_x(y,y)\). Then \(c(x+ty,x+ty)=t^2H\) and
\[
J_{x+ty}(x+ty,x+ty)=t^2(B-2H)+t^3J_y(y,y).
\]
The coefficient of \(t^3\) in the quartic is
\[
2c(y,B)-10c(y,H)-4J_x(y,H)=0 .
\]
Its pairing with \(y\) equals \(-2\langle B,H\rangle-10\|H\|^2\). Because \(\mathcal E H=B\), the resulting transport law for \(\|H\|^2\) has exponent \(-10\). Thus \(H=0\) for every \(y\), and polarization gives \(C=0\).

### Polynomial degree is visible on scalar line evaluations

If \(C\) is a nonconstant polynomial solution of degree \(k>0\) on a nonempty open set, its leading homogeneous term \(C_k\) satisfies the quartic separately. It is the coefficient of degree \(2k-1\) in the polynomial identity in the base point, for each fixed \(v\). Radial uniqueness implies \(C_k(v)(v,v,v)\) is a nonzero polynomial in \(v\). Thus for a dense open set of directions \(v\) and every base point \(p\), the degree in \(t\) of
\[
C(p+tv)(v,v,v)
\]
is exactly \(k\). This conclusion uses the quartic, as polynomial symmetric tensor fields can have zero diagonal evaluation without satisfying the quartic.

There is also a local finite-degree converse. Suppose for a fixed integer \(m\ge0\) the scalar line evaluations above have degree at most \(m\) on all segments inside a connected open set \(\Omega\). First \(C\) itself is polynomial of degree at most \(m+3\). For a smooth field, fix \(h,v\); write \(K_j=C(v^{3-j},h^j)\) and \(D_v,D_h\) for constant directional derivatives. Put \(s=m+1\). The scalar line condition gives
\[
(D_v+\lambda D_h)^s\sum_{j=0}^3 {3\choose j}\lambda^jK_j=0 .
\]
The coefficient of \(\lambda^{s+3}\) gives \(D_h^s K_3=0\). Descending in \(j\) in the coefficients of \(\lambda^{s+j}\) gives \(D_h^{s+3-j}K_j=0\): to eliminate the \(K_{j+l}\) term, apply \(D_h^{3-j}\), which makes its \(D_h\) exponent exactly \(s+3-j-l\). Thus \(D_h^{s+3}C(v,v,v)=0\) for all \(h,v\). Polarization in both arguments gives the local polynomial claim. On a ball a \(C^1\) field can be mollified on smaller concentric balls. The scalar line condition is linear, remains valid after mollification, and the finite-dimensional space of polynomials of bounded degree is closed under local uniform limits. Polynomials on overlapping balls agree identically, and connectedness gives one polynomial on \(\Omega\).

Applying the previous leading-term argument sharpens the total polynomial degree to **at most \(m\)**. In particular:

- For \(m=0\), every Euclidean Killing symmetric cubic tensor field satisfying the quartic is constant. Its first derivative obeys the symmetrized Killing equation, and the scalar contractions are constant along lines.
- For \(m=1\), every such field is affine. The already established linear-field theorem rules out a nonzero linear part: writing \(C=C_0+Jx\), the term of first base degree gives \(Q_{Jx}(J)=0\) for all \(x\), which forces \(J=0\). Thus scalar contractions merely affine along all lines already force global constancy. See the adjacent W100 paper one directory up, LinearFieldZero.md, and the kernel-checked LinearFieldCore source.

### Verification and credits

The radial transport proof and scalar line-degree argument are W100 additions to the original fourth obstruction. The earlier W100 homogeneous argument and zero linear-field theorem supply context and the final affine implication. The executable companion checks the scalar transport and both coefficient extractions against the full unsymmetrized quartic over integers, including the final pairing. It runs fifteen vector and tensor samples in each of dimensions two through five. These computations validate the coefficient formulas. The universal assertions follow from the proof above. The radial and line-degree hypotheses are additional mathematical assumptions in the applications to the catalog problem.
