# Every linear real cubic field satisfying the quartic vanishes

Let \(V\) be a finite-dimensional real Euclidean space. Let \(J\) be linear in a derivative slot \(w\), with \(J_w:V\times V\to V\) symmetric bilinear, and assume
\[
 (u,v,z)\longmapsto \langle J_w(u,v),z\rangle
\]
is symmetric in its three arguments for each \(w\). Suppose that for all \(w,v\in V\),
\[
 2J_w\bigl(v,J_v(v,v)\bigr)+5J_{J_w(v,v)}(v,v)
 -4J_v\bigl(v,J_w(v,v)\bigr)=0.                    \tag{1}
\]
Then \(J=0\).

Equivalently, a linear field \(C(x)=J_x\) of symmetric real cubic tensors satisfying the homogeneous midpoint quartic everywhere is zero. The proof holds in every finite dimension.

## Three polynomial maps

For \(v\in V\), set
\[
 B_vw=J_w(v,v),\quad L_vw=J_v(v,w),\quad
 G(v)=B_vv,\quad A(v)=B_v^{\mathsf T}v,\quad
 \phi(v)=\langle v,G(v)\rangle.
\]
The map \(L_v\) is self-adjoint. The cubic-slot symmetry gives
\[
 DA(v)=3B_v^{\mathsf T},\qquad DG(v)=B_v+2L_v,\qquad
 \nabla\phi(v)=A(v)+3G(v).                         \tag{2}
\]
For example, \(\langle A(v),w\rangle=\langle J_w(v,v),v\rangle\). Differentiating in a direction \(u\) gives \(3\langle J_w(v,v),u\rangle\), proving the first identity.

Taking the inner product of (1) with \(v\) yields
\[
 B_v^{\mathsf T}\bigl(5A(v)-2G(v)\bigr)=0.         \tag{3}
\]
Taking \(w=v\) in the full vector equation gives
\[
 5B_vG(v)-2L_vG(v)=0,\qquad DG(v)G(v)=6B_vG(v).  \tag{4}
\]
In particular, (3) paired with \(v\) gives
\[
 5\langle A,G\rangle=2\|G\|^2.                    \tag{5}
\]

## A differentiated identity

Differentiate (5) in the direction \(G(v)\), using (2) and (4). At the fixed point \(v\), abbreviate
\[
 u=\langle A,B_vG\rangle,\qquad t=\langle G,B_vG\rangle.
\]
The differentiated equation is
\[
 15t+30u=24t,
\]
or \(30u-9t=0\). Equation (3), paired with \(G(v)\), also gives \(5u-2t=0\). Subtracting the first relation from six times the second gives \(3t=0\). Therefore
\[
 \langle G,B_vG\rangle=\langle A,B_vG\rangle=0     \tag{6}
\]
for every \(v\).

This step differentiates polynomial identities in their vector argument. It uses the full equations for all \(v\).

## A nonzero extremum is impossible

Suppose \(\phi\) is nonzero. Since it is homogeneous of degree four, its restriction to the unit sphere has a nonzero maximum or minimum. At such a unit vector \(v\), write \(p=\phi(v)\ne0\). The constrained critical-point equation and Euler's identity give
\[
 \nabla\phi(v)=4pv,\qquad A=4pv-3G.
\]
Use (6), then (5), to obtain
\[
 0=\langle A,B_vG\rangle
 =4p\langle v,B_vG\rangle
 =4p\langle A,G\rangle
 =\tfrac85p\|G\|^2.
\]
Thus \(G(v)=0\), contradicting \(p=\langle v,G(v)\rangle\ne0\). This proves \(\phi=0\).

Equation (2) now gives \(A=-3G\), so (5) yields \(17\|G\|^2=0\). Hence \(G=0\), and then \(A=0\). The derivative identity \(DA=3B_v^{\mathsf T}\) implies \(B_v=0\) for every \(v\). Consequently \(J_w(v,v)=0\) for every \(w,v\). Polarization of each symmetric bilinear map \(J_w\) gives \(J_w(u,v)=0\) for all arguments.

If \(V\) has dimension zero, the conclusion holds immediately.

## Consequence at a zero value of a smooth field

Let \(\Omega\subseteq V\) be open, and let \(C:\Omega\to\operatorname{Sym}^3(V)\) be a \(C^1\) field satisfying
\[
 Q_{C(x)}(DC(x))=0
\]
for every \(x\in\Omega\), where
\[
 Q_C(K)(v)=2C(v,K_v(v,v))+5K_{C(v,v)}(v,v)-4K_v(v,C(v,v)).
\]
If \(C(p)=0\), then \(DC(p)=0\).

Indeed put \(J=DC(p)\). For every fixed \(w\), the quartic at \(p+tw\), divided by the nonzero real number \(t\), reads
\[
 Q_{C(p+tw)/t}(DC(p+tw))=0.
\]
The \(C^1\) hypothesis gives \(C(p+tw)/t\to J_w\) and \(DC(p+tw)\to J\). Continuity of the polynomial contractions yields \(Q_{J_w}(J)=0\). The theorem above then gives \(J=0\).

For a \(C^2\) field one can instead differentiate the quartic at \(p\). The term \(Q_{C(p)}(D^2C(p)[w,\cdot])\) vanishes because \(C(p)=0\), leaving the same linear-field equation. The conclusion here concerns the derivative at points of the zero set.

## Affine fields and a quantitative estimate

An affine field \(C(x)=C_0+J_x\) satisfying the quartic on any nonempty open domain is constant. Fix an interior point \(p\). For each \(w\), compare the quartic at \(p+tw\) and \(p\). Its derivative argument is the constant \(J\), so subtraction gives \(tQ_{J_w}(J)=0\) for small nonzero \(t\). The theorem gives \(J=0\).

Fix Euclidean norms on the finite-dimensional spaces of cubic tensors, their first and second derivatives, and vector-valued quartics. Define
\[
 \mathcal R(J)(w)=Q_{J_w}(J).
\]
This quadratic map vanishes only at zero. Compactness of the unit sphere in the first-jet space gives \(c_d>0\), depending on the dimension and the chosen norms, such that
\[
 \|\mathcal R(J)\|\ge c_d\|J\|^2.
\]
For a \(C^2\) quartic solution, differentiation gives
\[
 \mathcal R(DC(p))(w)=-Q_{C(p)}(D^2C(p)[w,\cdot]).
\]
The continuous bilinear map on the right has a finite operator bound. Consequently there is \(K_d<\infty\), depending on the same choices, for which
\[
 \|DC(p)\|^2\le K_d\|C(p)\|\,\|D^2C(p)\|.
\]
These constants are existential. The zero-value conclusion concerns \(DC\) at the zero set.

## Verification scope

All identities follow from cubic-slot symmetry, elementary differentiation, and a constrained extremum on a finite-dimensional Euclidean unit sphere. The complete proof was independently audited in the parent W100 lane. The attached exact symbolic replay verifies (2), the contraction (3), the vector specialization (4), and the two integer linear combinations used in (6), on a general formal jet in dimensions one through three. The theorem's unrestricted dimension follows from the displayed coordinate-free proof. Lean verification remains pending.
