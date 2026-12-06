# A compatible complex structure may vary in the intrinsic quartic problem

Let \(C\) be a smooth symmetric real Euclidean cubic field on a connected open subset of a finite-dimensional Euclidean space. Write \(C_x y=C(x,y)\), \(F(x)=C(x,x)\), and \(J_v=DC[v]\). Assume the quartic equation
\[
 2 C_xJ_x(x,x)+5J_{F(x)}(x,x)-4J_x(x,F(x))=0
 \qquad(x\in E).
\]
Assume each full-support value under consideration is the real part of a holomorphic cubic for some compatible orthogonal complex structure. The structure can depend on the point.

* If the field has full support and the complex form is projectively smooth at one point, the field is constant on its connected domain of pointwise compatible cubics. The openness condition at that point is equivalently \(F(x)\ne0\) for every nonzero real \(x\).
* If every value, on its real active space, is the real part of an at most two-variable holomorphic cubic, the field is constant. This also allows proper, changing support, singular binary forms and varying compatible structures.

More generally the calculation below reduces motion of the complex structure to two explicit syzygy conditions. The complex cubic may have nontrivial infinitesimal stabilizer outside the cases proved here.

## Selecting a structure on a regular patch

At a full-support point define
\[
 \mathcal A_C=\{K\in\mathfrak{so}(E): C_xK=-K C_x \text{ for all }x\}.
\]
An orthogonal complex structure \(I\) in this space is exactly a compatible structure. Indeed the associated trilinear form then has the same action of \(I\) in all three inputs. Complexifying gives only the \((3,0)\) and \((0,3)\) types. The dimension of \(\mathcal A_C\) is the nullity of a finite matrix linear in the entries of \(C\). Its locally constant locus is open and dense. On each open ball, maximize the rank of that matrix on the ball and take a smaller ball on which a corresponding minor is nonzero.

On that locus the kernels form a smooth vector bundle. At \(p\), extend a compatible \(I_0\) to a local section \(K\) with \(K(p)=I_0\). After shrinking the neighborhood, \(K\) is invertible and \(-K^2\) is positive definite. Then
\[
 I=K(-K^2)^{-1/2}
\]
is a smooth compatible orthogonal complex structure. The positive inverse square root commutes with all \(C_x\), since \(K^2\) does. These steps give a \(C^2\) structure if the original field is \(C^2\). No frame at a jump of the nullity is required.

Choose a local orthonormal frame identifying \(I\) with multiplication by \(i\). The complex-linear part of the infinitesimal frame rotation preserves the space of holomorphic cubics and can be included in its intrinsic derivative. Denote its remaining part by \(M_v\). It is real skew and complex antilinear as an operator, and depends real-linearly on the base direction \(v\). In complex coordinates it is
\[
 M_v t=(A_v+B_{\bar v})\bar t,\qquad A_v^t=-A_v,\quad B_v^t=-B_v,
 \qquad dI_v=[M_v,I].
\]
Here \(A_v,B_v\) depend complex-linearly on \(v\). Transpose is complex bilinear transpose.

## The five coefficients of the actual quartic

Let \(h\) have symmetric polarized product \(T\), normalized so \(H(z)=T(z,z)\) is its gradient up to a constant, and \(C(x,y)=\bar T(\bar x,\bar y)\). Write \(w=\bar z\) and treat \(z,w\) independently after complexification. Put \(H=T(z,z)\), \(F=\bar T(w,w)\), and \(T_z v=T(z,v)\). A bar on a tensor conjugates its coefficients. The complete derivative is
\[
 J_v(x,y)=U_v(\bar x,\bar y)+V_{\bar v}(\bar x,\bar y)
       +M_v C(x,y)-C(M_vx,y)-C(x,M_vy),
\]
where for a fixed derivative argument the lowered tensors \(U,V\) are fully symmetric in the three cubic slots. Substituting this formula into the three terms of the quartic gives the following five sums, each zero. Subscripts give the degrees in \(z,w\).
\[
\begin{aligned}
 Q_{04}={}&5U_F(w,w)+6\bar T_w\bar A_w F,\\
 Q_{31}={}&2\bar T_w\bar V_z(z,z)-4U_z(w,H)
                 -10\bar T_w\bar A_Hz+4\bar T_H\bar A_wz,\\
 Q_{22}={}&2\bar T_w\bar U_w(z,z)+5V_H(w,w)-4V_w(w,H)\\
           &-4\bar T_wT_z(A_z w)+5 A_F H-4 A_zT_zF,\\
 Q_{13}={}&6\bar T_w\bar B_z F-4\bar T_wT_z(B_w w)
                    -10\bar T_w\bar B_F z-4B_wT_zF,\\
 Q_{40}={}&5B_H H+4\bar T_H\bar B_z z .
\end{aligned}
\]
The companion verifier constructs \(J\) from arbitrary symmetric and skew tensors, evaluates the original quartic separately from these formulas, and checks the two projections used below. It treats conjugate coefficient families as independent after complexification.

## Eliminating the \(A\) motion

The first three terms of \(Q_{31}\) are symmetric as matrices in its input \(w\) and its output. Antisymmetrize the last, pairing the output against \(v\). It gives
\[
 H(z)^t(\bar T_v\bar A_w-\bar T_w\bar A_v)z=0.
\]
The indicated matrix has trace zero because every \(\bar T_s\) is symmetric and every \(\bar A_s\) is skew. The displayed identity places that matrix in the infinitesimal linear stabilizer of \(h\). If that stabilizer contains no nonzero trace-free member, then \(\bar T_v\bar A_w=\bar T_w\bar A_v\).

For fixed \(z\), define \(R_z w=\bar A_w z\). Then \(\bar T(v,R_z w)=\bar T(w,R_z v)\). Symmetry of the lowered trilinear tensor lets \(R_z\) pass between any two input slots. For the output operator \(P_z=R_z^t\) this says
\[
 P_z\bar T_s=\bar T_s P_z^t.
\]
Furthermore \(P_z v=-P_v z\), since pairing with \(w\) gives \(v^t\bar A_w z=-z^t\bar A_w v\).

Here is the short tensor argument that forces \(P=0\). For fixed \(s\), the trilinear function \((a,b,c)\mapsto c^t P_{\bar T_s a}\bar T_s b\) is alternating in \(a,b\) and symmetric in \(b,c\), by the two displayed properties. The transposition relations imply that it vanishes. Thus \(P_{\bar T(a,b)}\bar T(a,d)=0\) for all \(a,b,d\). Polarizing in \(a\), the four-variable expression \(P_{\bar T(a,b)}\bar T(c,d)\) is alternating in \(a,c\) and symmetric in \(a,b\). The same relations force it to vanish. Full support makes the products span the whole complex vector space, so \(P=0\), hence \(A=0\).

## The smooth projective case in every dimension

If \(H\) has no common nonzero zero, its quadrics form a regular sequence in the complex polynomial ring. A homogeneous sequence of \(n\) positive-degree polynomials in \(n\) variables whose only affine common zero is the origin is a system of parameters and hence regular. For a regular sequence of common degree \(m\), any homogeneous syzygy of coefficient degree below \(m\) vanishes. Indeed, reducing modulo the first \(n-1\) puts the last coefficient in their ideal, so the degree bound makes it zero. Induct on the length. Taking \(m=2\) kills the linear syzygy \(H(z)^t S z=0\). Thus \(A=0\).

Pair \(Q_{40}\) with \(H\). Skewness of \(B_H\) gives
\[
 \bar H(H(z))^t\bar B_z z=0 .
\]
Both \(H\) and \(\bar H\) have no common nonzero zero, so the composite consists of a regular sequence of quartics. Its coefficient vector is quadratic and hence vanishes by the same argument. Consequently \(B_z z=0\), which gives \(M_vv=0\).

It follows that \((dI_v)v=[M_v,I]v=-2 I M_vv=0\). Polarize in \(v\). For each fixed output index \(k\), the row \(I_{k j}\) satisfies \(\partial_i I_{k j}+\partial_j I_{k i}=0\). The diagonal equations give \(\sum_i\partial_i I_{ki}=0\). Differentiating with \(\partial_i\), summing, and commuting partial derivatives gives \(\Delta I_{kj}=0\). Since \(\|I\|_{\mathrm F}^2=\dim_{\mathbb R}E\) is constant, the Laplacian of this norm equals \(2\|dI\|_{\mathrm F}^2=0\). This argument uses a \(C^2\) selection only on the regular patch, where it was constructed above.

The complex structure is therefore constant on the patch. The fixed-structure intrinsic quartic theorem gives \(DC=0\) there because \(\det T_z\) is not identically zero. Indeed \(H\) with no nonzero zero gives a finite map of affine spaces, hence a dominant map in characteristic zero, so its Jacobian is generically invertible. Density and continuity extend \(DC=0\) across nullity jumps in the open projectively smooth locus. Each fiber of a projectively smooth value is open there and in the full domain, since the nonvanishing condition on the real unit sphere is open. That fiber is also closed. Connectedness proves the first assertion. [Fixed-structure intrinsic quartic theorem](FixedComplexIntrinsicQuartic.md)

## Every full-support binary form

A two-variable full-support cubic has three distinct projective roots, or a double root and a distinct simple root. In the first case an infinitesimal projective transformation preserving those three points vanishes. Scalar dilation cannot infinitesimally fix a nonzero cubic. In the second case a linear change puts the form in \(x^2y\), with stabilizer \(\operatorname{diag}(t,-2t)\). Its trace is zero exactly for \(t=0\), independently of the choice of coordinates. Thus the previous argument always gives \(A=0\).

Write \(B_z=b(z)E\) with \(E(x,y)=(-y,x)\) and \(b\) a linear form. The syzygy from \(Q_{40}\) says \(\bar b(z)\bar H(H(z))^t E z=0\). If \(b\ne0\), the projective composite of the two polar maps must equal the identity. For three distinct roots the polar is a degree-two self-map of the projective line, and its conjugate composite has degree four. For a repeated root take unitary coordinates in which \(h=x^2(\alpha x+\beta y)\), choosing \(\beta>0\) by a phase. The polar, after removing its common factor \(x\), has matrix
\[
 D=\begin{pmatrix}3\alpha&2\beta\\\beta&0\end{pmatrix}.
\]
The composite \(\bar D D\) is scalar exactly when \(\alpha=0\). In that remaining case rescale the real nonzero multiplier to use \(H=(2xy,x^2)\). Direct multiplication yields \(\bar T_H E z=-y E H\), keeping the same normalization of \(T\) and \(H\). Now the full \(Q_{40}\) gives \(5b(2xy,x^2)=4y\bar b(x,y)\). If \(b(x,y)=u x+v y\), comparison of \(x^2\) gives \(v=0\), and \(10u=4\bar u\) gives \(u=0\). Thus \(B=0\) in every binary case.

It follows pointwise that \(dI=0\) on each regular full-support patch. Every full-support binary cubic has a generically invertible Hessian. The distinct-root case was covered above, and the Hessian determinant of \(x^2y\) is a nonzero multiple of \(x^2\), a property preserved by nonsingular changes of variables. The fixed-structure intrinsic theorem now gives \(DC=0\). The complex one-variable case is projectively smooth.

For proper support, first pass to the open dense constant-rank locus of the cubic flattening. Its active space is smooth there. The normal joint equations for the active cubic force every normal-motion operator to be skew by the universal holomorphic normal theorem, which is pointwise and allows any compatible structure. The support projector is therefore a Killing projector and is parallel by the same row and norm argument. Once the projector is fixed, the full-support symmetric-cubic elimination gives zero normal derivative of the active cubic. Restricting to the affine slices of this fixed support leaves precisely the intrinsic quartic, where the preceding one- and two-variable conclusions apply. The zero support case is locally constant on the rank-zero stratum. The first derivative vanishes on a dense open set and hence everywhere. [Pointwise normal classification](UniversalHolomorphicNormal.md) · [Moving support and transverse derivatives](MovingOrthogonalSummands.md)

The intrinsic fourth-order identity is due to JD Jones in work on the Euclidean dual-midpoint conjecture of Frank Nielsen and Kazuki Okamura. The arithmetic fixture checks tensor expansions and the exceptional binary matrix. The two theorems above are mathematical proofs awaiting Lean formalization. [Nielsen and Okamura, Conjecture 9.1](https://arxiv.org/abs/2609.07551) · [Coefficient verification](moving-complex-structure-verification.json)
