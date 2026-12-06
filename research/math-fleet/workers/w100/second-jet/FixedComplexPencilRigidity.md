# Fixed-complex midpoint rigidity through active complex dimension seven

Let a smooth cubic field on a connected open Euclidean domain be the real part of a field of complex cubics for one fixed orthogonal complex structure. If the quartic midpoint equation holds and the complex dimension of the active support is at most seven everywhere, the field is constant. The ambient dimension can be larger and the support rank can vary.

The proof uses a wider pointwise result for a full-support holomorphic cubic
\[
 h(x,s,y)=y^t B(x)y+D(y,s)
\]
in orthogonal complex coordinates \(X\oplus Z\oplus Y\). Suppose the matrices of the linear pencil \(B:X\to\operatorname{Sym}(Y)\) are independent, some \(B_0\) in the pencil is invertible, and \(B(X)y=Y\) for general \(y\). If there are spectator coordinates \(s\in Z\), suppose also that \(D_{ss}(y,s)\) is generically invertible. Under these hypotheses the fixed-complex intrinsic quartic kernel vanishes, in every dimension.

## The pencil calculation

Use the [intrinsic coefficient decomposition](FixedComplexIntrinsicQuartic.md) and its linear family \(P\). The three identities needed below are
\[
 P_v\bar T_a=\bar T_aP_v^t,\qquad P_{\bar H(w)}\bar H(w)=0,\qquad
 T_zP_z z=-P_z^tH(z).
\]
The first two hold for every full-support value. The third follows by substituting the descended partner into the two mixed bidegrees, as derived in the same paper. Here \(H\) is the holomorphic gradient up to a fixed normalization.

Write the blocks in order \(X,Z,Y\). For a member of the input centroid of the conjugate cubic, the Hessian slices in \(X\) have only a \(YY\) block. Their common relations and an invertible pencil member force the \(Y\leftarrow X,Z\) blocks to be zero. Denote the \(YY\) block by \(L\). It satisfies \(\bar B_i L=L^t\bar B_i\) for every \(i\). All general Hessian slices have the form, with harmless common constants omitted,
\[
 \begin{pmatrix}0&0&Q_y\\0&S&R^t\\Q_y^t&R&W\end{pmatrix},
 \qquad S=\bar D_{ss},\qquad Q_yv=(y^t\bar B_i v)_i .
\]
Symmetry of the product of this Hessian with the centroid matrix gives \(S\) times its \(Z\leftarrow X\) block equal to zero. Thus that block also vanishes. For its \(XX\) block \(A\), the same symmetry gives \(A^t Q_y=Q_y L\).

Apply these conclusions to the centroid matrix \(P_v^t\). Project \(P_{\bar H(w)}\bar H(w)=0\) to \(X\). Its expression at the gradient with \(Y\)-coordinate of \(w\) equal to \(y\) is
\[
 Q_y L_{\bar H(w)} y=0 .
\]
The map \(Q_y\) is injective for generic \(y\), so \(L_{\bar H(w)}y=0\). Each \(L\) commutes with every \(\bar B_0^{-1}\bar B_i\). Their values at such \(y\) span \(Y\), so \(L_{\bar H(w)}=0\). The gradients span the whole target, giving \(L_v=0\) for all \(v\), and then \(A_v=0\) since the \(Q_y\)-images span \(X\). Thus \(P_v\) kills \(Y\) and maps \(X\oplus Z\) into \(Z\oplus Y\).

At fixed generic \(y\), values of \(\bar H\) are dense in \(\{q(y)\}\times Z\times Y\), where \(q(y)=Q_y y\) up to normalization. Indeed, varying \(s\) makes the \(Z\) gradient dominant by the spectator Hessian condition. For each \(s\), varying \(x\) makes the \(Y\) gradient arbitrary by the pencil condition. The no-spectator version simply drops \(Z\). For every \(d\in Z,r\in Y\) it follows that
\[
 P_{(q(y),d,r)}(q(y),d,0)=0 .
\]
Subtract the equation at \(r=0\) and use the span of the \(q(y)\) to obtain \(P_{(0,0,r)}=0\). Equating degrees in \(d\) gives \(P_d d=0\) and \(P_x d+P_d x=0\) for every \(x\in X,d\in Z\). Consequently
\[
 P_{(x,s,y)}(x,s,y)=P_x x=(0,b_x,a_x)
\]
is independent of \(s,y\).

In \(T_zP_z z=-P_z^tH(z)\) the \(Y\)-component of the right side is zero, because \(P_z\) kills \(Y\). At \(z=(x,0,0)\) the \(Y\)-component on the left is proportional to \(B(x)a_x\). Generic invertibility gives \(a_x=0\) identically. The general \(Y\)-component now says \(D_{ys}(y,s)b_x=0\). Cubic symmetry implies \(D_{ss}(y,0)b_x=0\) for every \(y\) by pairing against every spectator vector. In the \(Z\)-component set \(z=(x,ts_0,0)\). The gradient \(H(x,ts_0,0)\) has order at least two in \(t\). The linear coefficient of the left side therefore gives \(D_{ss}(0,s_0)b_x=0\). Adding the two identities and using the generic spectator Hessian yields \(b_x=0\). With no spectators only the conclusion \(a_x=0\) is needed.

This proves \(P_v v=0\). The two trilinear symmetry arguments at the end of [the intrinsic proof](FixedComplexIntrinsicQuartic.md) now give \(P=0\) without any invertibility requirement for the full Hessian. The fixed-complex field derivative vanishes.

## The classification in at most seven variables

A full-support cubic with nonzero Hessian determinant is covered by the earlier intrinsic proof. Full-support reducible cubics have nonzero Hessian determinant. To see this, write \(h=zQ(u,z)\). If the horizontal quadratic form in \(u\) is invertible, the Schur complement of the \(uu\) block has a nonzero quadratic term in \(u\). If its radical is nonzero, full support forces that radical to be one-dimensional and its coordinate \(v\) to have a nonzero \(z^2v\) term. The \(v,z\) block then contributes a nonzero multiple of \(z^2\) times the determinant of the nonsingular horizontal block on the complement.

For an irreducible noncone with identically vanishing Hessian, Gondim and Russo classify the projective cases through \(\mathbb P^6\). Their Theorems 4.2, 4.3 and 4.4 give the complete binary pencil with zero, one or two spectators. Their Theorem 4.7 gives four independent ternary quadrics with no spectators. In lower dimension the vanishing Hessian forces a cone. These normal forms can be realized on an orthogonal splitting for the specified Hermitian metric. Take the subspace \(X\) in the normal form, use its metric orthogonal complement to identify the quotient, and inside that quotient take the common kernel \(Z\) of the mixed \(X\)-quadrics. Replacing the original complementary coordinates adds only terms independent of \(x\). The remaining coordinate changes act on the displayed pencil by congruence and change of its parameter basis. [Gondim and Russo, *On cubic hypersurfaces with vanishing Hessian*, §4](https://arxiv.org/pdf/1312.1618)

For the binary pencils, the spectator Hessian is generically invertible under full support. If its dimension is one this follows immediately unless the spectator derivative is a pure quadratic in \(y\). For two dimensions, a linear space of singular symmetric \(2\times2\) matrices has a common kernel, since projective rank-one matrices form a smooth conic. Any common kernel vector gives a spectator derivative independent of all spectators, hence a pure quadratic in \(y\). This belongs to the complete binary pencil and produces a vanishing constant directional derivative of \(h\), contrary to full support.

For four independent ternary quadrics, their linear span contains an invertible symmetric matrix. Indeed a space of singular symmetric \(3\times3\) matrices has dimension at most three. If its maximum rank is two, choose a basis with one matrix \(\operatorname{diag}(1,1,0)\). Determinant coefficients give zero bottom-right entry in each matrix, and the two off-block entries span a totally isotropic space of dimension at most one. Dimension four would require a nonzero such column \(b\) and all symmetric \(2\times2\) blocks in the kernel of the off-block map. The determinant then forces \(b^t\operatorname{adj}(S)b=0\) for every symmetric block \(S\), which is impossible. Maximum rank one gives at most a line. Finally \(B(X)y=Y\) for general \(y\). Otherwise the projective image of the ternary quadrics would have dimension at most one. A general source line maps nonconstantly onto the image curve. The four restricted binary quadrics satisfy a linear relation, forcing the whole image curve into a hyperplane, contrary to independence.

## Moving active supports

On an open constant-rank patch the active support \(U\) is complex-linear because \(C_zJ=-JC_z\) for the fixed complex structure. For every normal direction, the scalar and vector normal equations from the quartic are those of [the universal holomorphic classification](UniversalHolomorphicNormal.md). Thus every corresponding normal motion \(M\) is skew. The dimension-independent projector argument gives zero normal derivative of the projector and its Killing equation. Its trace and squared norm are constant, so the projector is harmonic and has zero first derivative. This makes \(U\) locally fixed, and the same universal classification with \(M=0\) kills the remaining normal derivative of the cubic. [Projector computation](../quartic-rigidity/MovingPlaneRigidity.md)

On affine slices in the fixed support, all intrinsic derivatives vanish by the pointwise result in the classified dimensions. Rank-zero patches are immediate. The locally constant rank locus is dense because a maximum-rank minor in any open subset stays nonzero near its center. Continuity therefore gives zero derivative everywhere, and connectedness proves the asserted constancy.

The [exact verifier](verify-fixed-complex-intrinsic.mjs) tests the original obstruction, its bidegree decomposition, and the full intrinsic linear systems. The additional controls gave ranks \(672/672\) for one spectator and \(1176/1176\) separately for two spectators and for the four-quadrics ternary pencil. These finite controls accompany the general argument above. [Verification output](fixed-complex-intrinsic-verification.json)
