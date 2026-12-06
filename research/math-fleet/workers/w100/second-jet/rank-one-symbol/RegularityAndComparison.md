# Weak regularity and comparison with a varying quartic solution

All fields take values in the symmetric cubic tensors of a finite-dimensional real Euclidean space \(E\). The equation is JD Jones's fourth midpoint identity \(Q_C(DC)=0\). The arguments below use the W100 rank-one symbol classification, finite prolongation bound and normal support derivative. They are written proofs.

## Continuous weak solutions on a fixed-rank open set

**Theorem.** A continuous \(W^{1,2}_{\mathrm{loc}}\) field taking values in an exact flattening-rank stratum and satisfying the first-order quartic equation almost everywhere is real analytic. At positive rank \(r\), jets through order \(k-1\) at a point suffice for uniqueness on a connected fixed-rank domain, where \(k=\binom{r+2}{3}+r(\dim E-r)\). The rank-zero case is the zero field.

Use local real-analytic coordinates \(u\) on the fixed-rank target. A smooth local extension of the coordinate map and the Sobolev chain rule give a continuous \(W^{1,2}\) map in these coordinates. Write the quartic, after collecting all polynomial coefficients, as
\[
 \sum_i A_i(u)\,\partial_i u=0.
\]
For every real nonzero \(\xi\), the symbol \(\sum_i\xi_i A_i(u)\) is injective on the coordinate variations. Indeed a rank-one kernel element would have its derivative covector in the radical and its entire cubic variation supported in that radical, whereas every tangent cubic vanishes on three radical arguments. The coefficients depend analytically on \(u\). The real rank-one bound is locally uniform by compactness. Thus \(a_{ij}=A_i(u)^t A_j(u)\) obey the locally uniform Legendre–Hadamard inequality. The first-order equation gives \(\sum_j a_{ij}\partial_j u=0\) almost everywhere for every \(i\), and hence
\[
 \sum_{ij}\partial_i(a_{ij}\partial_j u)=0
\]
weakly.

Here is the initial Hölder regularity step when \(u\) is only continuous. Freeze \(a\) at the center of a ball of radius \(s\), and solve the constant-coefficient homogeneous Dirichlet comparison system with the trace of \(u\), obtaining \(h\). For zero-boundary variations, Fourier transformation gives coercivity of the frozen form from its Legendre–Hadamard bound. Testing against \(u-h\) therefore gives
\[
 \|\nabla(u-h)\|_{L^2(B_s)}
 \le c\,\omega(s)\|\nabla u\|_{L^2(B_s)},
\]
where \(\omega\) is the local modulus of continuity of \(a\). The constant-coefficient interior gradient estimate gives
\(\int_{B_{\theta s}}|\nabla h|^2\le c\theta^n\int_{B_s}|\nabla h|^2\) for \(\theta\le1/2\), \(n=\dim E\). Apply these two bounds at every center in a smaller coordinate ball. For a fixed \(1/2<\beta<1\), choose \(\theta\) small and then the initial radius small enough that the energy contraction factor is at most \(\theta^{n-2+2\beta}\). Iteration and the Poincaré inequality yield \(u\in C^{0,\beta}_{\rm loc}\) by the Campanato characterization.

Now \(a(u)\) is Hölder, so the interior divergence-form Schauder theorem for elliptic systems gives \(u\in C^{1,\beta}_{\rm loc}\). Difference quotients, followed by the same estimate on the differentiated equations, give smoothness inductively. The constant-coefficient decay estimate and the variable-coefficient Schauder step are classical elliptic system estimates. [Luigi Ambrosio, *Lecture Notes on Elliptic Partial Differential Equations*, sections 2.3, 5 and theorem 10.4](https://www.mathematik.uni-muenchen.de/~sorensen/Lehre/WiSe2014-15/ViscSol/Literatur/PDEAAA.pdf)

By the complex characteristic calculation, the order-\(k\) symbol is zero. A fixed invertible minor of the differentiated system expresses the entire order-\(k\) derivative as an analytic function of the lower jets on a neighborhood of the given jet. This is analytic because the coefficient matrices and lower-order terms are analytic. The \((k-1)\)-jet \(Y\) therefore satisfies \(\partial_iY=V_i(Y)\) for analytic vector fields \(V_i\). Composing the local analytic flows successively along the coordinate axes recovers \(Y(x)\) by ordinary uniqueness on each segment. Joint analyticity follows, as does uniqueness from one such jet by continuation.

[Complex characteristic classification and order bound](ComplexCharacteristics.md)

## The difference equation at a regular background

Let \(B\) be a smooth quartic solution of constant flattening rank, and let \(N_x=\operatorname{rad} B(x)\), \(P_x\) the orthogonal projector onto the active space. The normal derivative theorem gives \(DP_x[v]=0\) whenever \(v\in N_x\). Two consequences at each point are
\[
 (DB_w)(n,n')=0\quad(w\in E,\ n,n'\in N_x),\qquad
 (DB_v)(v,z)=0\quad(v\in N_x,\ z\in E).
\]
For the first, differentiate the product on two local radical sections. For the second use the section \(y\mapsto(I-P_y)v\) through \(v\); its derivative vanishes in the direction \(v\). Differentiating its product with \(z\) gives the assertion. Both formulas are vector-valued. In particular, for **any** symmetric cubic \(H\) and \(v\in N_x\), each term of \(Q_H(DB)(v)\) is zero.

Let \(C\) be another solution and \(D=C-B\), with no rank assumption on \(C\). Bilinearity of the obstruction in its two tensor arguments gives
\[
 Q_{B+D}(DD)+Q_D(DB)=0,\qquad
 Q_D(DD)(v)=0\quad(v\in N_x).
\]
For the second equality use \(Q_B(J)(v)=0\) for every derivative \(J\), and the preceding vanishing of \(Q_D(DB)(v)\). Here \(DD\) denotes the ordinary spatial derivative of the difference field.

[Normal derivative of the support and the four-radical first jet](FrozenQuartic.md)

## Infinite-order contact and coincidence sets

Suppose \(C,B\) are smooth, \(B\) has constant rank, and their traces agree on a smooth hypersurface \(t=0\) with \(dt\ne0\). If locally \(D=t^m H\) for \(m\ge1\), divide the first difference equation by \(t^{m-1}\) and restrict to the hypersurface. It gives \(Q_B(dt\otimes H)=0\). At any point where \(H\ne0\), the real rank-one theorem puts \(dt\) in \(N^*\) and puts \(H\) entirely in \(\operatorname{Sym}^3 N^*\). In the second difference equation choose local sections \(v(x)\in N_x\). Divide by \(t^{2m-1}\) and take the limit. This gives \(Q_H(dt\otimes H)(v)=0\) for all \(v\in N\). The real self-symbol theorem on the Euclidean space \(N\) rules out this nonzero pair. Thus \(H=0\) along the hypersurface. Local smooth division by the defining function supplies the next power of \(t\). Induction proves infinite-order contact along the shared hypersurface.

In particular two analytic quartic fields, one of which has constant rank, that share a hypersurface patch coincide throughout their connected domain. If they differ, their real-analytic coincidence set has local dimension at most \(n-2\): any analytic zero set of dimension \(n-1\) has a smooth hypersurface patch. This conclusion applies to the continuous weak solutions of the first theorem on a connected fixed-rank domain. For smooth fields without analyticity, the conclusion just proved is infinite-order contact.

The same subtraction works at an isolated contact for the angular estimate. Put \(g=\|D\|>0,\ A=D/g\), and \(T=d\log g\otimes A+DA\). Then
\[
 Q_{B+gA}(T)=-Q_A(DB),\qquad Q_A(T)|_{N_x}=0 .
\]
On compact subsets of a fixed-rank background and for \(g\) sufficiently small,
\[
 |d\log g|\le K(\|DA\|+\|DB\|).
\]
Indeed, a sequence violating the bound would, after normalization by \(|d\log g|\), converge along a subsequence to a unit \(\xi,A\), with both \(Q_B(\xi\otimes A)=0\) and \(Q_A(\xi\otimes A)|_N=0\). Local continuity of the radical plane is used here. The first equation puts \(\xi,A\) wholly in \(N\), where the second contradicts the real self-symbol theorem. On an open overlap where \(g>0\) the bound only concerns the small-\(g\) region.

If the angular derivative of \(A\) has the critical ball estimate \(\int_{B_s}\|DA\|\le K' s^{n-1}\) near a contact point, the cone-and-shell argument in the constant-background paper applies unchanged; the locally bounded \(\|DB\|\) contributes \(O(s^n)\). Thus a flat contact cannot border \(D\ne0\) in this class. Local definability of the direction suffices for the ball estimate, including in expansions admitting the exponential.

Finally, at a coincidence point of **any two \(C^1\) quartic fields**, their differentials either agree or differ by rank at least two. No rank neighborhood is needed for this last statement. Both actual first derivatives vanish on three radical cubic slots at their common value by the four-normal and three-normal identities. If their difference had rank one, the real symbol theorem at that common value would put its nonzero cubic entirely in the radical, contradicting that vanishing.

## Analytic Cauchy uniqueness on affine hyperplanes without rank hypotheses

Let two analytic quartic fields agree on a nonempty relatively open part of an affine hyperplane with unit normal \(n\). They coincide on their whole connected common domain. Here neither field is required to have locally constant rank at a trace point.

Write the defining coordinate \(t=n\cdot(x-p)\). If \(n\notin\operatorname{rad} B\) at one trace point, this remains true on an open trace patch. For \(C-B=t^m H\), the unrestricted first difference equation gives \(Q_B(n^*\otimes H)=0\) along the patch, and hence \(H=0\) there by the real rank-one classification. Smooth division and induction imply infinite-order contact, followed by analytic continuation.

Otherwise \(n\) belongs to the radical along the patch. The common trace induces a cubic field on its affine tangent hyperplane. For a tangent input \(v\), the product \(B(v,v)\) stays tangent, so all spatial derivative directions in the quartic are tangent; projecting the identity gives the intrinsic quartic equation of the trace. In fact its extension \(\widetilde B(y+tn)=B(y)\), with \(y\) on the hyperplane, satisfies the full Euclidean quartic equation in a cylinder: the tensors and their tangential derivatives annihilate \(n\), and the normal derivative is zero. The common trace has some nonempty relatively open patch of constant flattening rank, obtained by taking a point of maximal rank within the original patch and retaining a nonzero minor. The extrusion has that same constant rank in the corresponding cylinder. Both original fields agree there with the extrusion on its central hyperplane, so the variable-background comparison proves infinite-order contact for each. Analyticity gives their equality and then continuation.

This also gives a propagation rule for a single analytic solution. If a fixed normal \(n\) belongs to its radical on an open patch of an affine hyperplane perpendicular to \(n\), then both the slot contraction by \(n\) and the spatial directional derivative in direction \(n\) vanish throughout the connected domain. Along each connected normal line segment the field is constant.

[Real characteristic and self-symbol calculations](RankOneSymbol.md) · [Constant-background contact and angular estimate](ConstantTrace.md)
