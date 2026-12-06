# A Liouville theorem from a small cone of cubic values

Let \(d\ge1\), \(V=\operatorname{Sym}^3(\mathbb R^d)^*\), and let \(Q_C:\operatorname{Hom}(\mathbb R^d,V)\to W\) send a first jet to the vector of coefficients of the fourth midpoint obstruction. Take any fixed Euclidean norms on these finite-dimensional spaces. The operator is bilinear in \(C,J\). Let \(C_*\ne0\) have flattening rank \(r\).

**Theorem.** Given \(0\le\beta<1\), there exists \(\delta>0\) depending on \(C_*,d,\beta\) such that the following holds. Let \(C:\mathbb R^d\to V\) be a \(C^1\) solution of \(Q_C(DC)=0\) with flattening rank at most \(r\) everywhere. Suppose for every nonzero value \(C(x)\) there is a real \(s\ne0\) such that
\[
 \|C(x)/s-C_*\|<\delta ,
\]
and suppose \(\sup_{|x|\le R}\|C(x)\|=O(R^\beta)\). Then \(C\) is constant. In particular this holds for bounded entire fields, including periodic fields, of arbitrary amplitude in that cone. For full-support \(C_*\) there is no further restriction on the field's rank. At \(\beta=0\) boundedness may also be used directly in the proof.

This global theorem permits noninjectivity of \(Q_{C_*}\) on arbitrary first jets. Its hypothesis concerns only the directions of the nonzero cubic values. The domain assumption and the growth bound enter through the cutoff estimate.

## Frozen differential operator

The smooth exact-rank manifold \(\mathcal M_r\) of cubics and its tangent space \(U=T_{C_*}\mathcal M_r\) are described in RankOneSymbol.md. A tangent cubic \(D\in U\) vanishes on the cube of the radical of \(C_*\). By the real rank-one theorem,
\[
 A(\xi):U\to W,\qquad D\mapsto Q_{C_*}(\xi\otimes D)
\]
is injective for \(\xi\ne0\). Let \(L=Q_{C_*}\circ \nabla\) act on \(U\)-valued functions. For every \(1<p<\infty\) there is \(K_p\) with
\[
 \|\nabla u\|_{L^p(\mathbb R^d)}
 \le K_p\|Lu\|_{L^p(\mathbb R^d)}
 \qquad (u\in W^{1,p}\text{ with compact support}).
\]
Indeed \(\partial_j u\) is obtained from \(Lu\) by the Fourier multiplier with matrix \(\xi_j(A(\xi)^*A(\xi))^{-1}A(\xi)^*\). Its entries are smooth away from zero and homogeneous of degree zero. The Mihlin multiplier theorem applies entrywise, and approximation extends the inequality to the displayed Sobolev class. For \(p=2\), the estimate follows directly from Plancherel and the positive minimum singular value on the unit sphere.

## Coefficient perturbation in a projective cone

Write \(P:V\to U\) for orthogonal projection and \(u=P C\). Shrink \(\delta\) until \(C_*+E\) of rank at most \(r\) and \(\|E\|<\delta\) has exact rank \(r\); a nonzero flattening minor guarantees this. Here and below \(C_*\) denotes the fixed cubic. The tangent bundle is continuous, and the tangent space at a nonzero scalar multiple of a point of the rank cone is the same linear subspace. Thus, given any \(\varepsilon>0\), we can arrange
\[
 \|(I-P)DC\|\le\varepsilon\|DC\|.
\]
At nonzero values this follows from tangency. At zero values it follows by continuity from the nonzero set, together with \(DC=0\) in the interior of the zero set.

By bilinearity and the equation \(Q_{C/s}(DC)=0\) at nonzero values,
\(\|Q_{C_*}(DC)\|\le B\delta\|DC\|\) with a fixed \(B\). The same continuation gives this inequality at zeros. Consequently
\[
 \|Lu\|\le (B\delta+\|Q_{C_*}\|\varepsilon)\|DC\|
 \le \eta\|Du\|,\qquad
 \eta=(B\delta+\|Q_{C_*}\|\varepsilon)/(1-\varepsilon).
\]
Both \(\varepsilon\) and then \(\delta\) may be chosen to make \(\eta\) arbitrarily small. No differentiability of the chosen scalar \(s\) is required.

## Cutoff at infinity

Choose a finite \(p>\max(1,d/(1-\beta))\), and make \(K_p\eta<1/2\). Let \(\chi_R\) be a smooth cutoff equal to one on \(B_R\), supported in \(B_{2R}\), with gradient bounded by \(c/R\). Applying the frozen estimate to \(\chi_Ru\) gives
\[
 \|\nabla(\chi_Ru)\|_p
 \le K_p\eta\|\nabla(\chi_Ru)\|_p
 + K_p(\eta+\|Q_{C_*}\|)\|u\,\nabla\chi_R\|_p .
\]
Here the comparison uses the product rule twice, first for \(L(\chi_Ru)\), then to replace \(\chi_R Du\) by \(\nabla(\chi_Ru)-u\nabla\chi_R\). Absorption and the assumed growth give
\[
 \|Du\|_{L^p(B_R)}\le C R^{\beta+d/p-1}\longrightarrow0 .
\]
Thus \(Du=0\), and \((1-\varepsilon)\|DC\|\le\|Du\|\) gives \(DC=0\) everywhere.

On a flat torus there is a shorter argument with \(p=2\). The nonzero Fourier modes give the same frozen estimate by Plancherel, and the derivative of the zero mode is zero. One absorbs \(\eta K_2\) directly, with no cutoff or size bound on \(\|C\|_\infty\) beyond periodic continuity.

The elliptic estimate used here is the classical Mihlin multiplier theorem. An explicit statement appears in *A Course in Harmonic Analysis*, Theorem 7.1.1, [University of Oregon lecture text](https://pages.uoregon.edu/jamu/harmonic-analysis.pdf#page=167). The real characteristic classification, the rank-manifold restriction and this small-cone deduction are W100 work based on JD Jones's original quartic obstruction. This is an additional conditional theorem for global domains, independent of a catalog acceptance.
