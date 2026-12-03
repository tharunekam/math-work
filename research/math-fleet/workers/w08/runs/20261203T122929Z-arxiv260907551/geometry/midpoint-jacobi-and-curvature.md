# What the midpoint identity measures about conjugate curvature

For Euclidean dual torsion-free connections \(\nabla^\pm=D\pm K\), let \(R^\pm(X,Y)Z=(\nabla^\pm_X\nabla^\pm_Y-\nabla^\pm_Y\nabla^\pm_X-\nabla^\pm_{[X,Y]})Z\). Then

\[
R^+(X,Y)Z-R^-(X,Y)Z
=2\big((D_XK)(Y,Z)-(D_YK)(X,Z)\big).
\]

Thus equality of the two curvatures is precisely the additional hypothesis needed for the Codazzi rigidity result in this project. I found three obstructions to deriving it from the midpoint identity by direct comparison of the two Jacobi equations. They delineate a missing argument. They do not contradict the conjecture with the Euclidean metric and midpoint invariance at all centers.

## Exact data at one center can hide conjugate curvature

Fix \(o\) and take **any** smooth cubic \(K\) odd about \(o\), so \(K(2o-x)=-K(x)\). The Euclidean reflection \(s_o(x)=2o-x\) preserves each of the connections \(D+K\) and \(D-K\) separately. For every small \(h\), the curve obtained by reflecting and reversing a sign-geodesic joining \(o-h\) to \(o+h\) is another geodesic of the same sign with the same endpoints. Local uniqueness gives

\[
\gamma_\pm(1-t)=s_o\gamma_\pm(t),\qquad M_\pm(o-h,o+h)=o .
\]

This is an exact assertion for every nearby chord, not an equality through a finite jet order. In particular every derivative in \(h\) of either centered midpoint agrees with the flat example. For a concrete Euclidean example in dimension two, set \(o=0\) and \(C_{222}(x)=x_1\) with all other components zero. It gives

\[
(R^+-R^-)(e_1,e_2)e_2=2e_2.
\]

Hence centered chord data alone cannot detect the sought tensor at the center. Information coupling different arithmetic centers is indispensable. The example does not satisfy midpoint invariance on all nearby centers.

## Endpoint variations and the adjoint comparison

For a variation of endpoints \(P,Q\) in Euclidean directions \(v,w\), midpoint invariance implies the exact identity

\[
J_+(1/2)+J_-(1/2)=v+w,\qquad J_\pm(0)=v,\quad J_\pm(1)=w ,
\]

where the Jacobi fields lie along their respective geodesics. In the common Euclidean trivialization the linearized plus equation along a plus geodesic \(\gamma\) is

\[
\mathcal L_+J=J''+2A J'+BJ=0,\quad A=K(\gamma',\cdot),\quad Bz=(D_zK)(\gamma',\gamma').
\]

The cubic symmetry gives \(A=A^T\). Integration by parts gives \(\mathcal L_+^*Y=Y''-2AY'+(B^T-2A')Y\). The actual minus Jacobi equation samples \(K\) along the generally different minus geodesic. Even formally linearizing the minus geodesic equation at the same curve leaves a difference of zero-order terms \(B+B^T-2A'\). For constant \(K\) this equals \(2K(K(\gamma',\gamma'),\cdot)\), which can be nonzero already in dimension one. All constant cubics satisfy exact midpoint invariance. Thus the naive Euclidean adjoint identification can fail on genuine solutions. The usual dual parallel-transport identity holds on a common prescribed curve.

An independent degeneracy occurs in variation of the cubic itself. For a smooth perturbation \(G\) of the flat tensor, the complete off-diagonal defect \(M_{\epsilon G}(P,Q)+M_{-\epsilon G}(P,Q)-P-Q\) is even in \(\epsilon\). Smooth local ODE dependence therefore makes its entire first variation zero, including all endpoint derivatives. Meanwhile the curvature difference varies as \(2\epsilon\, dG\), where \(dG(X,Y)=(D_XG)_Y-(D_YG)_X\). Choosing \(G_{222}=x_1\) makes this first variation nonzero. The same degeneracy occurs at nonzero constants by taking an orthogonal direct product of a constant nonzero block and a flat block carrying \(G\). Consequently linear injectivity of the full midpoint-data map cannot by itself establish conjugate symmetry near these backgrounds.

## An exact equation coupling different centers

Translate *both* endpoints by a constant vector \(a\). Along each sign geodesic write the resulting Jacobi field as \(a+U_\pm\), where \(U_\pm\) has zero boundary values. Write \(G_\pm(s,t)\) for the kernel of the zero-Dirichlet inverse of the corresponding coordinate Jacobi operator on the short local branch. This inverse exists for sufficiently close endpoints by local nonconjugacy. Then

\[
\mathcal L_\pm U_\pm=\mp(D_aK)_{\gamma_\pm}(\dot\gamma_\pm,\dot\gamma_\pm).
\]

Midpoint invariance under the translated endpoints implies \(U_+(1/2)+U_-(1/2)=0\), hence

\[
\int_0^1G_+(1/2,t)(D_aK)_{\gamma_+(t)}(\dot\gamma_+,\dot\gamma_+)\,dt
=
\int_0^1G_-(1/2,t)(D_aK)_{\gamma_-(t)}(\dot\gamma_-,\dot\gamma_-)\,dt .
\]

The formula integrates the actual spatial derivative with an exactly determined matrix weight for each sign. The equality holds for every nearby pair and every \(a\). At the flat background the paths and weights coincide, so the linearized integrals cancel for every perturbation. In general they follow different paths and the weights have no established transpose or sign relation. Establishing a positive-definite rigidity or injectivity result from this all-center integral equation would be additional work.

## Exact counterexample with a split-signature dual metric

Let \(W=\mathbb R^2\) and put \(V=W\oplus W^*\) with metric \(g((v,\alpha),(w,\beta))=\alpha(w)+\beta(v)\). Take any smooth symmetric cubic \(C_x\) on \(W\). Define a torsion-free connection tensor on \(V\) by

\[
K_{(x,p)}((v,\alpha),(w,\beta))=(0,C_x(v,w,\cdot)).
\]

Its lowered cubic equals \(C_x(v,w,z)\), so \(D\pm K\) are exact metric-dual connections. For any endpoints, their horizontal paths coincide with the same linear segment \(x+th\). Their vertical components satisfy \(p_\pm''=\mp C_{x+th}(h,h,\cdot)\) with identical endpoints. Hence \(p_++p_-\) is the Euclidean straight interpolation of twice the vertical endpoints. Both full paths sum to twice the straight interpolation at every time and midpoint complementarity holds for every pair. Their commutator curvature term vanishes since fiber outputs annihilate the product. Choosing \(C_{222}(x)=x_1\) gives

\[
(R^+-R^-)((e_1,0),(e_2,0))(e_2,0)=(0,2e^2)\ne0.
\]

This rules out a signature-independent geometric proof from metric duality, torsion freedom and the exact midpoint identity. Any successful proof for the Euclidean conjecture must use positive definiteness or another hypothesis that fails for this model.

## Relation to local dual geodesic symmetries

Satoh's Theorem 5.5 characterizes local dual geodesic symmetries at every point by Levi–Civita parallelism of both Riemannian curvature and the cubic tensor. Such a symmetry is an isometry interchanging the two connections on a neighborhood, including geodesics whose endpoints need not be interchanged by that reflection. Midpoint complementarity gives only \(s_oM_+(o-h,o+h)=M_-(o-h,o+h)\) for the leaf of chords with a specified center. Satoh's proof does not upgrade this restricted observation to connection interchange. Nielsen and Okamura's Theorem 4.1 likewise supplies the forward sufficient condition. [Satoh, Proposition 5.4 and Theorem 5.5](https://borowiecki.dev/pdf/2610.36803) · [Nielsen and Okamura, §§4 and 9](https://arxiv.org/html/2609.07551v2)
