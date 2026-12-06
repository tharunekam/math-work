# The fourth midpoint equation for finite Fourier fields in dimension four

**Theorem.** Let \(C(x)=\sum_{k\in S}B_k e^{i k\cdot x}\) be a finite real Fourier sum of symmetric cubic tensors on a real Euclidean space of dimension at most four. The frequencies are arbitrary real covectors, with \(B_{-k}=\overline{B_k}\). If JD Jones's fourth midpoint equation \(Q_C(DC)=0\) holds on a nonempty open set, \(C\) is constant. With polynomial amplitudes \(P_k(x)\), the fourth equation bounds their degree by three, and the fourth and sixth equations together force a constant field.

The proof uses the quartic in the normalization
\[
 Q_C(J)(v)=2 C(v,J_v(v,v))+5J_{C(v,v)}(v,v)-4J_v(v,C(v,v)).
\]
The tensor calculations, binary normal classification and exact certificate below are W100 research. The results about extreme frequencies and transport used here are proved in the preceding Fourier paper. This proof and its integer computation have not been formalized in Lean.

[Extremal coefficients, frequency transport, ternary theorem and polynomial-amplitude argument](FiniteFourierFields.md) · [Exact integer calculation](verify-binary-normal.mjs)

## The remaining two planes

By the preceding paper only dimension four needs proof. A nonconstant field would have frequency span a real plane \(U\) and common normal plane \(N=U^\perp\). Every nonzero vertex coefficient is a pure cube supported on one of the two conjugate complex null lines of \(N_\mathbb C\). The transport identity gives \(C(U,N,N)=0\) everywhere. In particular the normal cubic \(F=C|_{N^3}\) retains every vertex of the original Fourier polytope. Its frequency polygon is two-dimensional.

The real differential of \(F:U\to\operatorname{Sym}^3N\) must have rank two on a dense open set. For suppose it has rank at most one everywhere. Then every exterior product of two coordinate differentials is identically zero. Along an exposed edge, order the occupied frequencies \(k_0,k_1,\dots\) from an endpoint. If \(j\) is the first index whose tensor coefficient does not lie on the complex coefficient line of \(k_0\), compare frequency \(k_0+k_j\) in the differential exterior products. Both contributing frequency vectors must be on the edge. Except for the pair of endpoints under consideration, all contributing indices precede \(j\) and their tensor wedges vanish. The surviving coefficient is proportional to
\[
 (k_0\wedge k_j)\otimes (B_{k_0}|_{N^3}\wedge B_{k_j}|_{N^3}).
\]
The first factor is nonzero because the polygon is centrally symmetric, has interior in \(U\), and its edge lies on a supporting line away from zero. This proves every occupied coefficient on the edge is on the same complex line. Connecting the vertices through edges puts all vertex coefficients on one line. The coefficients at opposite vertices are conjugate null cubes on different complex lines, a contradiction. Analyticity gives the dense-open rank assertion.

At a point of the frequency plane write \(D_u=\partial_u F\) for \(u\in U\). For \(n\in N\) let \(T_n u=C(n,u)\in U\). Each \(T_n\) is self-adjoint. Every derivative in a normal direction vanishes. Evaluating the coefficient linear in \(t\) in \(Q_C(DC)(n+t u)\), projecting to \(N\) and dividing by 2 gives
\[
 F(n,D_u(n,n))+5D_{T_nu}(n,n)-2D_u(n,F(n,n))=0. \tag{1}
\]

## The four-column differential

Choose a complex null basis \(a,b=\bar a\) of the normal plane with \(\langle a,b\rangle=1\). Set \(A=F(a,a,a),B=F(a,a,b),D=\bar B,E=\bar A\) in trilinear notation. Write \(G=(dA,dB,dD,dE)\) as a matrix with gradient columns in \(U_\mathbb C\). If \(B\) vanishes identically, the harmonic normal case of the preceding paper rules out a nonconstant field. Thus we may work on an open set with \(B\ne0\) and \(\operatorname{rank}G=2\).

At an individual point a **constant** rotation of the normal basis followed by a **constant** real scaling of the entire tensor makes \(B=D=1\). All derivatives here refer to the resulting fixed coordinates and fixed scaling. Equation (1) is invariant under either operation. In these normalized coordinates let
\[
 M=\begin{pmatrix}
 3&-3&-4E&0\\
 3A&3&-2&-12E\\
 0&6A&7&3\\
 0&0&5A&15
 \end{pmatrix},
 \qquad Q=R\overline M R ,
\]
where \(R\) reverses four coordinates. Comparing coefficients in (1) gives \(GM=15 T_a G,\ GQ=15 T_b G\). To see the coefficients without normalization let \(P=5T_a\). The four column equations are
\[
\begin{aligned}
 P\,dA&=B\,dA+A\,dB,\\
 P\,dB&=-D\,dA+B\,dB+2A\,dD,\\
 3P\,dD&=-4E\,dA-2D\,dB+7B\,dD+5A\,dE,\\
 P\,dE&=-4E\,dB+D\,dD+5B\,dE .
\end{aligned}
\]
They and their conjugates follow by taking \(n=a+t b\) and the two output components. The real self-adjointness of \(T_n\) allows it to act on the gradients in these equations.

Since \(G\) surjects onto a space of dimension two, \([M,Q]\) induces the commutator of two two-dimensional operators. That commutator has trace zero, and its square is scalar by Cayley–Hamilton. Therefore all columns of
\[
 L=\big[\ [[M,Q]^2,M]\ \big|\ [[M,Q]^2,Q]\ \big]
\]
lie in the two-dimensional kernel of \(G\). All 224 determinants of its three-row square submatrices vanish.

## Exact reduction in two variables

In the normalized variables set
\[
 f=AE-1,\qquad j=27f^2+16(A+E-2).
\]
The verifier constructs \(M,Q,L\) over \(\mathbb Z[A,E]\), expands the 224 determinants, removes integer content, divides each exactly by the primitive polynomial \(f j\), and performs rational row reduction on the resulting coefficient vectors. Their row space has dimension 35 and contains
\[
 A-E,\qquad 27AE-14A+8E-1.
\]
Thus either \(f j=0\) or \(A=E\) with \((3A-1)(9A+1)=0\). The value \(1/3\) already belongs to \(j=0\).

The unnormalized equations represented by \(f=0\) and \(j=0\) are \(AE-BD=0\) and
\[
 J=27(AE-BD)^2+16(AD^3+B^3E-2B^2D^2)=0 .
\]
The normalized complex value of \(A\), without changing basis, is \(A\bar B/B^2\). Hence the exceptional shape \(-1/9\) also defines a real-analytic set on \(B\ne0\). On our rank-two open set at least one of these three closed analytic conditions holds throughout a nonempty open subset. It suffices to rule out each such open subset.

On an open subset of \(J=0\), differentiating \(J\) in fixed coordinates gives \(Gw=0\). At a normalized point \(w\) is the column
\[
 w=54f(E,-1,-1,A)^t+16(1,3E-4,3A-4,1)^t.
\]
The columns \(w,Mw,Qw\) are all killed by \(G\), so their four three-row minors vanish. An exact univariate calculation determines what this entails. Put \(u=(AE-1)/4\). On the curve \(j=0\) one has \(A+E=2-27u^2,\ AE=1+4u\). Reduce each minor to \(p(u)+q(u)A\) in the quadratic algebra with those trace and norm, then multiply by \(p(u)+q(u)E\). The primitive gcd of the four resulting degree-eleven polynomials is
\[
 u^3(9u+2)^6 .
\]
If the four minors vanish, \(u=0\) or \(-2/9\), giving \(A=E=1\) or \(A=E=1/3\), respectively. The first point belongs to \(f=0\). By continuity each of these discrete normalized choices is constant on a sufficiently small connected open piece. All these computations use integer arithmetic in the linked source.

## The real binary shapes

If \(AE=BD\), the operators \(F_a,F_b\) commute: their commutator in the null basis is diagonal with entries \(BD-AE\) and its negative. The family of real multiplication operators is commuting and self-adjoint, so its members have common orthogonal axes. Locally around a nonzero value these axes have smooth unit sections: choose one real multiplication operator with distinct eigenvalues (if every such operator is scalar, cubic symmetry in dimension two gives \(F=0\)). In the resulting frame \(e,n\),
\[
 F=\lambda e^3+\mu n^3,\qquad
 (dF_{111},dF_{112},dF_{122},dF_{222})
 =(d\lambda,\lambda\tau,-\mu\tau,d\mu)
\]
where derivatives on the left are evaluated on the frame after differentiating the tensor in fixed ambient coordinates, and \(\tau\) is the gradient of its frame angle. Put \(P=5T_e,Q=5T_n\) in this paragraph. The pure \(e^3,n^3\) input rows of (1) imply \(P\tau=2\lambda\tau,\ Q\tau=2\mu\tau\) whenever \(\lambda\mu\ne0\). The \(e n^2\) input row with \(e\) output is
\[
 -3\lambda\mu\tau-\mu P\tau+2\lambda Q\tau=0.
\]
Thus \(\lambda\mu\tau=0\). On a rank-one open piece assume \(\mu=0,\lambda\ne0\). The mixed rows give \(Q\tau=0,\ Q\,d\lambda=-4\lambda^2\tau\). Self-adjointness of \(Q\) forces \(\tau=0\). We may work on a constant-rank open piece, so the normal axes are fixed there in either case. Analytic continuation of the vanishing mixed components then puts all normal Fourier coefficients in the fixed complex span of \(e^3,n^3\). A null cube in the binary plane has nonzero mixed coefficients in every real orthonormal frame, contradicting the vertex condition.

In the other two cases the normalized \(A\) is constantly \(1/3\) or \(-1/9\). Use the smooth angle of the nonzero trace to choose the real frame \(e,n\). In this frame \(F_{111}=r\rho,\ F_{122}=\rho,\ F_{112}=F_{222}=0\), with \(r=5\) or \(13/5\) respectively and \(\rho\ne0\). Indeed \(A/B=(r-3)/(r+1)\) when the trace is real. If \(g=d\rho,\ t=\rho\,d\theta\), the differential components are \((rg,(r-2)t,g,3t)\). Set \(P=5T_e/\rho,\ Q=5T_n/\rho\). The rows of (1) with pure \(e,n\) inputs give
\[
 Pt=(2r-1)t,\qquad Qg=(2r-7)t,\qquad 3Qt=g .
\]
The \(e^2 n\) input row with \(e\) output reads \(-3(r-2)t+2(r-2)Pt+rQg=0\), hence
\[
 (6r^2-20r+10)t=0 .
\]
For the two displayed values of \(r\) the scalar is \(60\) and \(-36/25\). Thus \(t=g=0\), contradicting \(\operatorname{rank}G=2\).

This excludes every nonconstant four-dimensional finite real Fourier field. For polynomial amplitudes, freeze their highest homogeneous degree at a real vector. The resulting real finite Fourier field is constant by the theorem just proved. The zero-frequency degree comparison in the preceding paper then gives the degree-three bound for the quartic, and its separate affine sixth comparison forces degree zero when both midpoint equations hold.
