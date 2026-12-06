# Quartic rigidity for every fixed real quadratic factor

Let \(E\) be a finite-dimensional real Euclidean space and \(\Omega\subset E\) a connected open set. Suppose a \(C^1\) field of symmetric cubics \(C(p)\) satisfies the ordinary fourth-order midpoint obstruction, and its cubic polynomials are all divisible by the same nonzero homogeneous quadratic polynomial \(q\). Then **the field is constant on \(\Omega\)**. The quadratic form may be indefinite or singular, and its linear quotient may vary freely.

The statement complements the adjacent fixed-linear-factor theorem. The fourth-order obstruction comes from JD Jones's Euclidean midpoint rigidity proof. The scalar-divisibility argument, the projected finite certificates and the global fixed-quadratic argument are W100 additions. The statement assumes a common quadratic factor, rather than merely pointwise reducibility of the values.

Write \(q(v)=\langle Av,v\rangle\) with \(A\) self-adjoint. Up to the constant normalization of its linear quotient, there is a unique vector field \(b\) such that
\[
 C=C_b,\qquad C_b(x,y)=\langle Ax,y\rangle b+\langle b,x\rangle Ay+\langle b,y\rangle Ax .
\]
Its coefficients are \(C^1\), since multiplication by a fixed nonzero polynomial is an injective linear map on a finite-dimensional space and has a linear inverse on its image. At a point put \(M=Db\), so \(J_w=C_{Mw}\).

## The scalar and vector equations

Write \(t=\langle b,v\rangle,\ s=\langle Mv,v\rangle,\ R=\|Av\|^2\), and write \(q=q(v)\) in formulas. Define \(F=C_b(v,v)\) and \(G=J_v(v,v)\). They equal \(qb+2tAv\) and \(qMv+2sAv\), respectively. Pairing the original vector expression
\[
Q(v)=2C_b(v,G)+5J_F(v,v)-4J_v(v,F)
\]
with \(v\) gives \(15q\langle MF,v\rangle-2\langle F,G\rangle\). In expanded form this is
\[
q^2\langle(15M-2M^*)b,v\rangle
+30qt\langle MAv,v\rangle-4qs\langle b,Av\rangle
-4qt\langle Av,Mv\rangle-8stR=0. \tag{1}
\]

If \(q\) splits into real linear factors, every cubic in the field has a common real linear factor. The fixed-linear-factor theorem applies directly. In the remaining case \(q\) is irreducible in the real polynomial ring. This includes positive or negative semidefinite forms of rank two.

Suppose first that \(A^2\) is not proportional to \(A\) and \(b\ne0\). Then \(q\) divides neither \(t\) nor \(R\). Reduction of (1) modulo \(q\) shows \(q\mid s\). Thus \(M=\mu A+K\) with \(K\) skew-adjoint. Substitution in (1) and cancellation of one factor \(q\) gives
\[
 q\langle(9\mu A+17K)b,v\rangle+
 t\big(18\mu R-34\langle Av,Kv\rangle\big)=0. \tag{2}
\]
The expression in parentheses is \(\nu q\) for a scalar \(\nu\), by coprimality and equality of degrees. On any unit eigenvector of \(A\) with eigenvalue \(\lambda\ne0\), this gives \(18\mu\lambda=\nu\). There are two distinct nonzero eigenvalues because \(A^2\) is not proportional to \(A\). Consequently \(\mu=\nu=0\). Equation (2) and polarization give \(Kb=0\) and \([K,A]=0\).

Whenever \(M=K\) is skew, \(Kb=0\) and \(KA=AK\), direct expansion of the full vector equation gives
\[
Q(v)=4\left(3qtAKv-(q\langle b,Av\rangle+2tR)Kv\right). \tag{3}
\]
If a projection of \(Kv\) to an eigenspace of \(A\) were a nonzero vector-valued linear polynomial, its scalar factor in (3) would vanish identically. This implies \(q\mid 2tR\), a contradiction. Thus \(M=0\) at every point with \(b\ne0\). Continuity handles the boundary of that open set, and its complement has zero derivative in its interior.

## A scalar multiple of an orthogonal projection

The remaining nonzero \(A\) satisfies \(A^2=\lambda A\). Rescale it to the orthogonal projection onto \(S\), with kernel \(N\), and decompose \(b=b_S+b_N\). The rescaling changes the linear quotient by a constant only.

### Points with \(b_N\ne0\)

Consider \(V=S'\oplus N'\) with \(S'\subset S,\ N'\subset N\), \(1\le\dim S',\dim N'\le2\), and \(b_S\in S'\), \(b_N\in N'\). The product \(C_b\) preserves \(V\), hence cubic symmetry gives \(C_b(V,V^\perp)\subset V^\perp\). Also, for \(w,x,y\in V\), the projection of \(J_w(x,y)\) to \(V\) is the product formed with \(A|_V\) and \(\pi_V M w\). Thus projecting the full quartic at \(v\in V\) gives exactly the quartic for the unknown \(\pi_V M|_V\).

In orthonormal coordinates on \(V\), the fixed operator is \(\operatorname{diag}(I_r,0_k)\) for \(r=\dim S', k=\dim N'\). The normalized vector \(b/\|b_N\|\) is \(t e_1+e_{r+1}\) with \(t=\|b_S\|/\|b_N\|\). The quartic is linear in the \((r+k)^2\) matrix entries. Two specified square minors have the following determinant polynomials up to nonzero constant factors.

| \(r\) | \(k\) | First minor | Second minor |
|---:|---:|---|---|
| 1 | 1 | \(-68+189t^2\) | \(1\) |
| 1 | 2 | \(-136+582t^2-567t^4\) | \(68-81t^2\) |
| 2 | 1 | \(1156-3825t^2+1701t^4\) | \(-t^5\) |
| 2 | 2 | \(-1156+3825t^2-1701t^4\) | \(-17t^2+15t^4\) |

Each pair has polynomial gcd one, so the projected map vanishes for every real \(t\). The verifier builds the full coefficient matrix directly from \(2,5,-4\), uses the row indices in its receipt, performs fraction-free integer determinants and interpolates the polynomial minors at enough points for their degree bounds. A primitive integer remainder sequence verifies each gcd.

These subspaces suffice in arbitrary dimension. For any \(v\), choose \(S'\) containing \(v_S,b_S\) and \(N'\) containing \(v_N,b_N\). Then \(\langle Mv,v\rangle=0\), so \(M\) is skew. Taking any separate \(S,N\) test vectors shows that both off-diagonal blocks of \(M\) vanish; this uses at most two vectors per factor including the required components of \(b\). Varying \(V\) also gives \(Mb=0\). Therefore (3) applies with \(K=M\). Here \(R=q\). The scalar coefficients after projecting (3) and canceling \(4q\) are \(\langle b_N,v\rangle\) on \(S\), and \(-3\langle b_S,v\rangle-2\langle b_N,v\rangle\) on \(N\). Both are nonzero polynomials, so \(M=0\).

### Open patches with \(b_N=0\)

On the interior of this locus, \(M\) maps \(E\) into \(S\). At a point with \(b\ne0\), restrict (1) to \(S\) with \(A=I_S\) and replace \(M\) by \(M_S=M|_S\). It becomes
\[
 \|v\|^2\langle(15M_S-2M_S^*)b,v\rangle+
 14\langle b,v\rangle\langle M_Sv,v\rangle=0 .
\]
For \(\dim S\ge2\), the real polynomial \(\|v\|^2\) is irreducible. Thus \(M_S=\mu I+K\) with \(K\) skew. Substitution gives \(27\mu b+17Kb=0\); taking its inner product with \(b\) shows \(\mu=0,\ Kb=0\). The one-dimensional projection has already been covered by the fixed-linear-factor case. This calculation also covers \(S=E\).

For \(n\in N,\ u\in S\), subtract the quartics at \(v=u+n\) and \(v=u\). Since both the pointwise cubic and all derivative cubics are supported on \(S\), their difference equals
\[
2C_b(u,C_{Mn}(u,u))-4C_{Mn}(u,F)=0,\qquad F=C_b(u,u).
\]
Pairing with \(u\) shows \(\langle F,C_{Mn}(u,u)\rangle=0\). With \(w=Mn\in S\), this last pairing equals \(\|u\|^4\langle b,w\rangle+8\|u\|^2\langle b,u\rangle\langle w,u\rangle\). Taking \(u=b\) gives \(\langle b,w\rangle=0\). The remaining polynomial identity gives \(w=0\). Hence \(M\) is skew on all of \(E\) and \(Mb=0\).

On each ball in this open patch where \(b\ne0\), the Euclidean Killing equation \(Db+(Db)^*=0\) makes \(b\) affine. This uses only \(C^1\): integrating on segments gives \(\langle b(y)-b(x),y-x\rangle=0\). Subtract the identities for \(y=y_0,y_1\); the resulting expression for \(\langle b(x),y_1-y_0\rangle\) is affine in \(x\). Choose the differences to span \(E\). Also \(d\|b\|^2[w]=2\langle b,Mw\rangle=0\), because \(Mb=0\) and \(M\) is skew. An affine real Euclidean vector field of constant norm on a ball is constant there. This proves \(Db=0\) on the patch.

The union of \(\{b_N\ne0\}\) and the interior of \(\{b_N=0\}\) is dense; within the latter use \(\{b\ne0\}\) and the interior of \(\{b=0\}\). Continuity of \(Db\) now gives vanishing everywhere. This completes the theorem for every real quadratic form.

### Countably many possible fixed factors

Let \(\mathcal F\) be any countable collection of fixed nonzero real linear and quadratic forms. Suppose each \(C(p)\) is divisible by at least one member of \(\mathcal F\), which may be a different choice at different points. For each form its divisibility locus in \(\Omega\) is closed: the divisible cubics constitute a fixed linear subspace of a finite-dimensional space. By the Baire theorem, the union of the interiors of these closed loci is dense in \(\Omega\), by applying the theorem separately in each nonempty open ball. The linear- or quadratic-factor theorem gives \(DC=0\) on every such interior. Continuity and connectedness once again give a constant field. This includes factors with coefficients in any one fixed countable subfield, up to nonzero scalar multiples.

### Reproduction

The adjacent JavaScript verifier uses integer arithmetic for the matrix coefficients and BigInt arithmetic for the indexed minors, interpolation and gcd. It also compares (1), (2) and (3) against direct evaluation of the full vector quartic in 360 independent controls. The universal conclusion follows from the proof and the four finite polynomial certificates. No Lean kernel check or public catalog credit is claimed for this additional research theorem.
