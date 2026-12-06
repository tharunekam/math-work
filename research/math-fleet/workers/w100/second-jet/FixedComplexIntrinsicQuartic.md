# The intrinsic quartic for a fixed complex structure

Suppose a real cubic field is the real part of a family of complex cubics for one fixed orthogonal complex structure. At a point of full support, its quartic midpoint obstruction forces its entire first derivative to vanish in each of the following cases.

1. The complex Hessian determinant of the value is nonzero as a polynomial.
2. The complex trilinear centroid is semisimple.
3. The value is a complete quadratic pencil \(h(x,y)=\sum_i x_i q_i(y)+h_0(y)\) on an orthogonal splitting \(X\oplus Y\), with \(X\) parametrizing all complex symmetric quadratic forms on \(Y\).

The second and third criteria include values with identically singular Hessian. The third permits an arbitrary cubic \(h_0\). The arguments are pointwise and depend only on the quartic equation. A smooth field on a connected open domain with fixed complex structure that attains a value in the first case is constant. The complex structure of the field is held fixed throughout.

## Extracting the three coefficients

Write \(H(z)=T(z,z)\) for the complex gradient of the value, \(F=C(z,z)=\bar H(w)\) for the gradient of its real part, and \(w=\bar z\). Bars on tensors conjugate their coefficients. Write \(T_zv=T(z,v)\). For a real tangent direction \(v\), fixed complex structure gives the unique decomposition
\[
 J_v(x,y)=U_v(\bar x,\bar y)+V_{\bar v}(\bar x,\bar y).
\]
The tensors \(U_v,V_v\) depend complex-linearly on their displayed subscript. Each is fully symmetric in its three cubic slots, including its output paired by the ordinary bilinear coordinate pairing.

The quartic obstruction is
\[
 2C_z J_z(z,z)+5J_F(z,z)-4J_z(z,F)=0.
\]
Independence of \(z,w\) and collection by their respective degrees give
\[
\begin{aligned}
 (0,4)&\quad U_{\bar H(w)}(w,w)=0,\\
 (3,1)&\quad \bar T(w,\bar V_z(z,z))=2U_z(w,H(z)),\\
 (2,2)&\quad 2\bar T_w\bar U_w(z,z)+5V_{H(z)}(w,w)-4V_w(w,H(z))=0.
\end{aligned} \tag{1}
\]

Here and below we use the following elementary symmetry observation. A trilinear form alternating in one pair and symmetric in a different pair is zero. Applying the two transpositions in the two equivalent three-step orders gives opposite answers.

## Descent for every full-support value

Regard \(T\) as the surjection from the complex symmetric square to the vector space. For \(r\in\ker T\), define \(B_r w=\bar U_w(r)\). Polarize the last line of (1) in \(z\) and apply it to \(r\). This gives \(\bar T(w,B_r w)=0\). Polarize in \(w\) to see that the trilinear pairing \(\bar T(u,B_r v,q)\) is alternating in \(u,v\) and symmetric in \(u,q\). It vanishes. Full support implies \(B_r=0\). Consequently the entire family descends, giving a complex-linear family of matrices \(P_v\) with
\[
 U_v(x,y)=P_v\bar T(x,y),\qquad
 P_v\bar T_s=\bar T_sP_v^t. \tag{2}
\]
The second identity follows from the symmetry of the cubic slots. Thus the \(P_v\) lie in the transpose of the complex trilinear centroid of \(\bar T\). The first line of (1) gives
\[
 P_{\bar H(w)}\bar H(w)=0. \tag{3}
\]

If \(P=0\), the last line of (1) and the span of \(H\) give \(5V_a(w,w)=4V_w(w,a)\) for every \(a,w\). First set \(a=w\), then polarize the resulting diagonal identity to obtain \(V_a(w,w)+2V_w(w,a)=0\). These equations force \(V=0\), and hence \(J=0\).

## The first two criteria

If the Hessian determinant is nonzero, \(\bar H\) is dominant by the Jacobian criterion. Equation (3) yields \(P_vv=0\) for all \(v\), and therefore \(P_vu=-P_uv\). Choose an invertible symmetric slice \(S=\bar T_s\). Each \(P_v\) is self-adjoint for the nondegenerate symmetric bilinear form with matrix \(S^{-1}\) by (2). The tensor \((v,u,q)\mapsto (P_vu)^t S^{-1}q\) is alternating in its first pair and symmetric in its last pair, so \(P=0\).

For a semisimple centroid, the commuting family in (2) acts by characters on a direct sum of joint eigenspaces. On a block for a character \(\chi\), (3) becomes \(\chi(P_{\bar H(w)})\bar H_\chi(w)=0\). The vector polynomial \(\bar H_\chi\) is nonzero because the gradient values span. The polynomial ring is a domain, hence \(\chi(P_{\bar H(w)})=0\). Taking the span gives \(\chi(P_v)=0\) for all \(v\). All character blocks vanish. More generally, reduce each local block modulo its maximal ideal times the block. This quotient is nonzero since the ideal is nilpotent and the block nonzero. The same argument places every \(P_v\) in the nilradical for arbitrary full-support values.

For the connected-field consequence of the first criterion, the nonzero-Hessian condition and full support are open in the value. Near each point of the fiber over the chosen value the derivative vanishes everywhere, so that fiber is open. It is also closed by continuity. Connectedness gives constancy.

## Complete quadratic pencils

Use orthonormal complex bases in \(X,Y\). The coefficient map \(x\mapsto B(x)\) is an isomorphism onto the symmetric matrices of \(Y\), with \(q_i(y)=y^tB_i y\). At \(s\in X\), the only nonzero block of the Hessian of the cubic is its \(YY\) block \(2B(s)\). The input centroid equation \(T_sZ=Z^tT_s\) for all such \(s\) forces the \(Y\leftarrow X\) block of \(Z\) to vanish and its \(YY\) block to be scalar. Applying the equation at \(s\in Y\) then forces its \(XX\) block to be the same scalar since the polarizations of the \(q_i\) span \(X\). These implications also hold for the conjugate cubic. Thus \(P_v\) in (2) is scalar plus a block \(X\to Y\). Equation (3) projected to \(X\) kills the scalar part by the span of the full gradient.

Write \(\bar H(x,y)\) in the form \((\bar Q(y),2\bar B(x)y+\nabla\bar h_0(y))\). For a fixed nonzero \(y\), varying \(x\) makes the second component range over \(Y\). Subtract instances of (3) to obtain \(P_{(0,a)}\bar Q(y)=0\) for all \(a\). The \(\bar Q(y)\) span \(X\), and \(P\) acts trivially on \(Y\), so \(P_{(x,y)}=P_{(x,0)}\).

By the middle line of (1) and (2), full support gives \(\bar V_z(z,z)=2P_z^tH(z)\). In the last line of (1), replace \(H(z)\) by an arbitrary vector \(a\) after substituting \(\bar U_w=\bar P_wT\). Set \(a=w\) and compare with the conjugate of the middle identity. Conjugating back yields
\[
 T_zP_z z=-P_z^tH(z). \tag{4}
\]
At \(z=(x,0)\), the \(Y\) component of (4) gives \(B(x)P_{(x,0)}x=0\). An open set of \(x\) has invertible \(B(x)\), so \(P_{(x,0)}x=0\) identically. This gives \(P_vv=0\) for every \(v\), including those with nonzero \(Y\) component.

To finish without an invertible full Hessian, set \(S(u,v)=\bar T(u,v)\). The tensor \((u,v,q)\mapsto (P_{S(w,u)}S(w,v))^tq\) is alternating in \(u,v\) by the diagonal identity and symmetric in \(v,q\) by (2). It vanishes. Therefore \(R(a,b,c,d)=P_{S(a,b)}S(c,d)\) vanishes when \(a=c\). By polarization it is alternating in \(a,c\), while it is symmetric in \(a,b\). Thus \(R=0\), and the span of the \(S\)-values gives \(P=0\). This proves the complete-pencil case.

## Exact checks

The [coefficient verifier](verify-fixed-complex-intrinsic.mjs) evaluates the original quartic and its independently expanded bidegrees, then tests the trilinear symmetry identity. It also forms the complete complexified linear system in the unknown tensors \(\bar U,V\) and performs exact modular elimination. For the ternary \(x^2 y+z^3\) example it finds rank \(60\) in \(60\) unknowns. For the five-dimensional complete binary pencil it finds rank \(350\) in \(350\) unknowns even though the Hessian determinant vanishes identically. The exact tensor entries and deterministic samples are in the verifier and the [output](fixed-complex-intrinsic-verification.json). The general argument above is a mathematical proof. Its Lean formalization is pending.
