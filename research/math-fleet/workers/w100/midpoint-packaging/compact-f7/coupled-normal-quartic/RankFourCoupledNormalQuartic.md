# The two first-jet equations at a regular support plane

Let \(c_q\colon E\times E\to E\) be a smooth symmetric cubic tensor field in a Euclidean vector space. Symmetry means that \(\langle c_q(a,b),d\rangle\) is totally symmetric. At a point \(p\) in a constant flattening-rank patch write \(c=c_p\), \(U=\operatorname{span}\{c(a,b)\}\), \(N=U^\perp\), and let \(P(q)\) be the support projector. The quartic midpoint obstruction at \(p\), with \(J_l=(\partial_l c)_p\), reads
\[
 2c(h,J_h(h,h))+5J_{c(h,h)}(h,h)-4J_h(h,c(h,h))=0.
\]
The coefficients are those in the catalog quartic. The trilinear form of each \(J_l\) is symmetric by differentiation. Write \(F(u)=c(u,u)\). All unlabeled vectors \(u\) below belong to \(U\).

## Projector and sign

Since \(c_q((I-P(q))n,a)=0\), differentiating at \(p\) for a fixed \(n\in N\) gives
\[
 J_l(n,a)=c((\partial_l P)n,a).
\]
The sign is positive. Differentiating \(P^2=P\) shows \((\partial_l P)n\in U\). Fix \(n\) for the rest of the calculation and define \(M u=(\partial_uP)n\), a linear endomorphism of \(U\). Define \(D(a,b)=P(p)J_n(a,b)\) on \(U\). Its trilinear form is fully symmetric. The ambient first derivative may have other components. Restricting and projecting as above absorbs exactly the active intrinsic derivative along \(n\) into \(D\).

The support projector is smooth on a fixed-rank patch. In a fixed orthonormal frame put \(A=\sum_{ij}c_q(e_i,e_j)\otimes c_q(e_i,e_j)\). For rank \(r>0\), let \(e_k(A)\) denote the elementary characteristic coefficients and \(g(s)=s^r-e_1s^{r-1}+\cdots+(-1)^r e_r\). Then \(e_r>0\) and \(P=I-g(A)/g(0)\), as follows by diagonalizing the positive semidefinite matrix \(A\). Rank zero gives \(P=0\).

## Normal output and the active output linear in a normal

Take the inner product of the quartic at \(h=u\) with \(n\). The first term is zero. By symmetry the other two terms give
\[
  5\langle MF,F\rangle-4\langle c(Mu,u),F\rangle=0. \tag{1}
\]
Here \(J_{F}(n,u)=c(MF,u)\) and \(J_u(n,F)=c(Mu,F)\). Also \(d\|F\|^2(u)[Mu]=4\langle c(Mu,u),F\rangle\).

Next replace \(h\) by \(u+s n\), take the coefficient of \(s\) and project the output to \(U\). The identities \(c(n,\cdot)=0\) and \(c(h,h)=F\) hold for every \(s\). The first term contributes \(2c(u,D(u,u))+4c(u,c(Mu,u))\). The second contributes \(10c(u,MF)\). The third contributes \(-4D(u,F)-4c(Mu,F)\). Consequently
\[
 2c(u,D(u,u))-4D(u,F)+4c(u,c(Mu,u))
       +10c(u,MF)-4c(Mu,F)=0. \tag{2}
\]
These identities use the full quartic vector equation for all \(h\). Any extension \(J_n\) on \(E\) appears in (2) only through \(D\). Allowing all symmetric \(D\) therefore proves a necessary condition independent of later integrability restrictions.

## Exact rank-four calculation

In orthonormal coordinates \((x,y,t,z)\) use
\[
 f=z((x+z)^2+y^2+2tz),\qquad F=\nabla f.
\]
Define \(c\) by symmetric polarization of \(F\). Explicitly
\[
 F=(2xz+2z^2,\,2yz,\,2z^2,\,x^2+y^2+4xz+4tz+3z^2).
\]
This normalization matters only for tracking \(D\). All computations below use exactly this \(F\) and \(c\). The map \(M(x,y,t,z)=(-y,x-4z,-2y,0)\) is non-skew and satisfies (1). The certificate checker also verifies (1) on \(\{0,1,2,3,4\}^4\). Its degree in each variable is at most four, so this exact grid verification proves the polynomial identity.

For (1) and (2) the unknowns are the sixteen entries \(M_{ij}\) in row-major order followed by the twenty independent entries \(D_{ijk}\) for \(i\le j\le k\), listed lexicographically. A symmetric basis entry equals one on each distinct permutation of its index triple. The certificate gives 36 evaluation pairs. At each indicated \(u\), component zero is (1), and components one through four are the Cartesian components of (2). The resulting integral \(36\)-by-\(36\) evaluation matrix has determinant
\[
  -3060071720234777035149863288832000000 \equiv 990\pmod{1009}.
\]
Fraction-free integer elimination and reduction modulo the stated prime certify invertibility over the reals. Thus every joint solution at this cubic satisfies \(M=0\) and \(D=0\). Running `node check-rank-four-coupled.cjs` from this directory verifies the scalar example and the determinant using the adjacent JSON file. This is an exact arithmetic computation. Formal Lean compilation of these rank-four equations is a separate task.

## Orthogonal direct sums and the higher-dimensional examples

Suppose the active tensor is an orthogonal direct sum \(c_1\oplus c_2\), each having full support on its summand. In (1), substitute \(u=a+s b\) with \(a\) in the first block and \(b\) in the second. The coefficient of \(s\) gives \(\langle c_1(M_{12}b,a),F_1(a)\rangle=0\). For fixed \(w=M_{12}b\) this is the directional derivative of \(\|F_1\|^2/4\) along \(w\). Hence \(F_1(a+rw)\) is a bounded vector polynomial in \(r\), therefore a constant. Its linear coefficient yields \(c_1(a,w)=0\) for all \(a\). Full support and symmetry imply \(w=0\). The coefficient of \(s^3\) gives \(M_{21}=0\). By restriction, each diagonal block must satisfy its own (1). Projecting (2) at \(u\) in one block gives the same (2) for its diagonal block \(M_{ii}\) and the intrinsic restriction \(D_{iii}\).

For \(f=f_4+x_5^3+\cdots+x_r^3\), apply this decomposition to get \(M=0\). The rank-four block is handled by the determinant above and any one-dimensional nonzero cubic forces the associated scalar \(M_{ii}=0\) in (1). With \(M=0\), taking the inner product of (2) with \(u\) yields \(\langle D(u,u),F(u)\rangle=0\). Differentiation gives \(c(u,D(u,u))+D(u,F)=0\). In combination with (2) this implies \(c(u,D(u,u))=0\). In the rank-four block \(c(e_z,\cdot)\) has determinant \(-4\). Taking all extra coordinates nonzero makes \(c(u,\cdot)\) invertible on the whole sum. Its nonzero determinant then gives a Zariski-open dense set of such \(u\), forcing \(D(u,u)=0\) there and everywhere. Polarization yields \(D=0\).

## Vanishing of the normal map forces the whole intrinsic normal derivative to vanish

Assume \(c\) has full support on its active space \(U\) and \(M=0\). Set \(G(u)=D(u,u)\). As above, contracting (2) with \(u\) and differentiating yields both
\[
 c(u,G(u))=0,\qquad D(u,F(u))=0 \qquad(u\in U).
\]
If \(D\ne 0\), its nonzero homogeneous cubic has a positive maximum on the unit sphere after choosing the sign of a maximizing vector. The Lagrange multiplier equation gives a unit vector \(v\) with \(G(v)=\mu v\), \(\mu\ne0\). Then \(F(v)=0\). Let \(A=c(v,\cdot)\) and \(E_v=D(v,\cdot)\). Differentiating the two displayed identities at \(v\) gives
\[
 \mu A+2AE_v=0,\qquad 2E_v A=0.
\]
Both operators are self-adjoint, so the second identity gives \(AE_v=0\). The first now gives \(A=0\). Symmetry implies that \(v\) is orthogonal to the span of all products \(c(a,b)\), contradicting that \(c\) has full active support. Therefore \(D=0\). This proof applies even when the Hessian determinant vanishes identically.

## Normal-direction projector derivatives

Constant rank gives \(J_l(n_1,a,n_2)=\langle c((\partial_lP)n_1,a),n_2\rangle=0\) for any two normals. Pair the coefficient of \(s\) from \(h=u+s n_1\) with \(n_2\). The first quartic term has zero normal output. The term with coefficient \(5\) and one of the two terms with coefficient \(-4\) contain two normal slots and vanish. What remains is
\[
  \langle c((\partial_{n_1}P)n_2,u),F(u)\rangle=0\qquad(u\in U).
\]
Thus \(\|F\|^2\) has zero directional derivative along \(w=(\partial_{n_1}P)n_2\). Exactly as in the orthogonal-sum calculation, boundedness of \(F(u+sw)\) forces \(c(u,w)=0\) for every \(u\), whence \(w=0\). This holds in every rank. If (1) and (2) force \(M=0\) for every normal, then \((\partial_lP)n=0\) for all ambient directions \(l\) and normals \(n\). The derivative of an orthogonal projector is self-adjoint and exchanges its image and kernel. Hence \(\partial_lP=0\) for all \(l\). On a preconnected rank patch where the same coupled condition holds at every point, the support space is therefore constant.

For each fixed \(r\), nonvanishing of a minor is an open condition on tensor coefficients. The above arguments prove these specific singular higher-rank cubics satisfy the coupled rigidity condition. They do not classify all singular cubics or all pointwise quartic jets. In particular a fixed proper support on a regular patch yields exactly the local ideal required in the registered H2 reduction. Take its nonzero orthogonal complement as the ideal. Its inputs annihilate every pointwise product and differentiated slot. The preceding argument shows the full directional field derivative in each normal direction is zero as well. On a full-support patch this choice of ideal is unavailable. Intrinsic constancy on the active space and propagation across arbitrary strata remain separate questions. No H2, H3 or original catalog closure follows from this certificate alone.
