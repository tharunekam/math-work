# Wall-free approximate stationary reduction

Any strict violation of the coefficient-eight mixed square-cover inequality yields arbitrarily small *positive linear perturbations* with all of the following properties on a fixed minimum-support graph: the original score is still below one, every row is away from its residual wall, the Hessian of the original score is positive definite, every vertex receives an arc from a strictly active opposite vertex, and each side has at least three strictly active vertices. This is an approximate stationarity reduction; exact stationary limits may acquire walls.

## Choosing the prices

Normalize \(t=1\) and take the underlying finite graph and cover from a counterexample of minimum positive support. Put \(S=3D+8M\), and first minimize \(S\) on the cube \(0\le p_v\le1,\ L\ge1\). Clipping and the unit-coordinate deletion of REDUCTION.md apply to coefficient eight. Its minimum \(s_0<1\) is attained only in the open cube with \(L>1\): a zero coordinate gives a smaller counterexample, \(L=1\) satisfies the small-mass bound, and a unit coordinate at a minimum can be removed together with its inneighbours at nonincreasing score. Compactness therefore separates the boundary from \(s_0\) by a positive objective gap. For sufficiently small entrywise positive \(\epsilon\), every minimizer of \(S+\sum\epsilon_vp_v\) is interior and its original score is below one. Such minimizers converge along a subsequence to original exact minimizers as \(\epsilon\to0\).

The prices can be chosen rational and generic. Each equation \(U_v=1\) is an affine hyperplane or empty. The gradient of \(S\) is Lipschitz on the cube (there are finitely many polynomial chambers and the squared positive part has Lipschitz first derivative). The image of a wall hyperplane under this gradient has ambient measure zero: a mesh of size \(\eta\) needs \(O(\eta^{-(n-1)})\) cubes on the hyperplane, with images of diameter \(O(\eta)\). Also avoid all critical values of the polynomial gradient map of every chamber. For completeness, on any compact cube its derivative is Lipschitz. In a mesh cube containing a critical point, Taylor expansion of the gradient map about that point puts the image within distance \(O(\eta^2)\) of a set in rank at most \(n-1\) with diameter \(O(\eta)\). Such an image has \(n\)-volume \(O(\eta^{n+1})\). Summing over \(O(\eta^{-n})\) cubes proves zero measure for the image of the critical set. One can use the closed wall intersections and the closed critical sets of every chamber polynomial extended to the whole cube: their finitely many images are compact and null. Arbitrarily small positive rational vectors \(\epsilon\) therefore exist with \(-\epsilon\) outside their union.

At a minimizer \(\nabla S=-\epsilon\), so no residual wall occurs. The Hessian is nonsingular by the second genericity condition. It is positive semidefinite by interior minimality in this open chamber, hence positive definite. The perturbed gradient equations are
\[
 6 I_v=3r_v^2+8m_v+\epsilon_v>0.
\]
Thus every vertex receives a strictly active vertex. Radial differentiation gives \(3S-6Z=-\epsilon\cdot p\), so \(Z<1/2\) at all sufficiently small prices since \(s_0<1\). In the limit the usual exact stationary identities return.

## Combinatorial support on the perturbed graph

Let \(W\) be the opposite strictly active incidence matrix. Positive definiteness gives \(Q_A(h)>0\) for each nonzero \(h\in\ker W\) by the quadratic calculation of WEAK_SIGNATURE_RANK.md. In particular the nonempty predecessor signatures of any one part on the strictly active vertices of the other part are distinct. If there are \(k_A,k_B\) strictly active vertices in the respective parts, then
\[
 |A|\le2^{k_B}-1,\quad |B|\le2^{k_A}-1,\qquad
 \operatorname{mass}(A)< k_B,\quad\operatorname{mass}(B)< k_A .
\]
The mass bounds follow because the outgoing neighbourhoods of the opposite strictly active vertices cover the part. If either strict-active count were at most two, the opposite part would have at most three vertices. The already proved three-by-arbitrary-support coefficient-eight inequality would then contradict the *original* strict score at this perturbed minimizer. Therefore \(k_A,k_B\ge3\).

Pick a sequence of the rational prices tending to zero, passing to a subsequence with fixed marked strictly active labels and convergent weights. The original minimizing limit is positive and has \(U\le1\) on each marked label and \(U\ge1\) on each unmarked one. Domination and distinct-signature facts depend only on the fixed orientation and labels, hence remain true. At exact stationarity the marked vertices may lie on a wall. No lower bound on their individual residuals uniform in \(\epsilon\) is assumed. For the universal proof this permits restricting to limits of wall-free perturbed cases with at least three marked vertices on each side. Exact five-strict-active configurations as individual stationary points are not ruled out by this limiting argument.
