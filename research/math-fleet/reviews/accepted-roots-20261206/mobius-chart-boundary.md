# The Möbius chart and the smooth critical points of the resectioning variety

For every fixed set of distinct finite real source coordinates $X_1,\ldots,X_n$, $n\ge4$, the affine resectioning variety has smooth boundary points. A complex critical point of squared distance can lie there only when the target lies on one of $n$ explicit proper hyperplanes. Off those hyperplanes, evaluation gives a bijection from the normalized critical matrices in the registered theorem to all smooth critical points in Duff and Rydell's Conjecture 7.6(1). This author-side note proves the correspondence and gives data on one exceptional hyperplane.

## The variety and its open chart

Work over $\mathbb C$. Let $V_X\subset\mathbb C^n$ be the affine patch of the projective resectioning closure in $(\mathbb P^1)^n$, using first homogeneous coordinate one in each output. Write $I_X$ for the outputs of invertible Möbius transformations with finite values at all $X_i$. The camera matrix with rows $(d,c)$, $(b,a)$ sends $[1:X_i]$ to $[1:z_i]$ with $z_i=(aX_i+b)/(cX_i+d)$. This gives exactly the affine coordinates used to define squared distance. The paper counts complex critical points on the smooth locus of this affine variety for generic real data. [Duff and Rydell, §3.1, Eq. (3.1)](https://arxiv.org/html/2402.00648v2#S3.SS1) · [Definition 6.1 and Eq. (6.1)](https://arxiv.org/html/2402.00648v2#S6) · [Conjecture 7.6(1) and its interpretation, §7.3](https://arxiv.org/html/2402.00648v2#S7.SS3)

Three distinct source points and their three distinct images determine a unique projectivity. The inverse obtained from the two ordered triples is regular on the open set where those target entries are distinct. On $V_X$ this open set is precisely $I_X$, as the boundary description below also shows. Thus evaluation identifies a three-dimensional open subset of $\mathrm{PGL}_2$ with $I_X$, and its differential identifies their tangent spaces. All four matrix variations span the projective tangent space after quotienting out scalar variation. The first-nonzero-entry normalization chooses one representative per projectivity. The equation in $\texttt{IsCritical}$ pairs the residual bilinearly with each variation of the output. Multiplication by two gives the derivative of the complexified sum of squares, so its vanishing is equivalent to criticality on $I_X$. [Duff and Rydell, Proposition 6.7](https://arxiv.org/html/2402.00648v2#S6) · [Pinned Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/3dbf2671e2a0eda69bc23520d24de10fda697c1f/statements/arxiv-2402.00648.lean)

## All points on the affine boundary

For any $z\in V_X$, the matrix whose $i$-th row is $(X_i,1,-z_i X_i,-z_i)$ has a nonzero null vector $(a,b,c,d)$. Indeed, all its four-by-four minors vanish on the image and therefore on the closure. If $ad-bc\ne0$, its row equations imply that every denominator is nonzero, since a zero denominator would force the numerator to vanish at the same source point. Then $z\in I_X$. Otherwise the chosen camera has rank one. It has at most one sampled point in its kernel, and all its other outputs must have the same finite value $u$. If the denominator row is zero, the equations force the numerator row to vanish at all $X_i$, which would contradict the nonzero null vector.

Every configuration with $z_i=u$ for $i\ne j$ and $z_j=v\ne u$ occurs in the closure. An explicit one-parameter family is
$$
 f_\tau(x)=u+(v-u)\frac{\tau}{x-X_j+\tau}.
$$
For nonzero $\tau$ avoiding the finitely many sampled poles, its determinant is $-(v-u)\tau$. At $X_j$ its value is always $v$, while at every other sample its limit is $u$. Letting $v$ tend to $u$ gives the diagonal. Theorem 6.6 identifies exactly this diagonal as the singular locus. In particular, every one-exception configuration with $u\ne v$ is smooth. [Duff and Rydell, Theorem 6.6 and its proof](https://arxiv.org/html/2402.00648v2#S6)

## The exceptional targets

At the boundary point with exceptional index $j$, varying $u$, $v$ and then $\tau$ gives three tangent vectors.
$$
 U_i=\mathbf1_{i\ne j},\qquad V_i=\mathbf1_{i=j},\qquad
 W_j=0,\quad W_i=\frac{v-u}{X_i-X_j}\quad(i\ne j).
$$
The reciprocal differences are distinct and $u\ne v$, so these vectors are independent. They form a basis of the three-dimensional smooth tangent space. Pairing $z-y$ with them gives the necessary and sufficient equations
$$
 v=y_j,\qquad
 u=\frac{\sum_{i\ne j} y_i}{n-1},\qquad
 \sum_{i\ne j}\frac{u-y_i}{X_i-X_j}=0 .
$$
After clearing denominators the last equation is $H_j(X,y)=0$, where
$$
 H_j(X,y)=\sum_{i\ne j}
   \left(\sum_{\ell\ne j}y_\ell-(n-1)y_i\right)
   \prod_{\ell\ne i,j}(X_\ell-X_j).
$$
For each fixed distinct $X$ this is a nonzero linear form in $y$. Indeed, with $w_i=1/(X_i-X_j)$ for $i\ne j$, its coefficients away from $j$, up to a common nonzero factor, are $\sum_{\ell\ne j}w_\ell-(n-1)w_i$. If all vanished the $w_i$ would be equal. On $H_j=0$ a smooth boundary critical point with exceptional index $j$ exists exactly when $y_j$ differs from the mean of the remaining targets.

Let $p(X,y)$ be the nonzero joint real polynomial supplied by the accepted Lean proof. Its product with $\prod_{i<j}(X_i-X_j)\prod_jH_j(X,y)$ is nonzero. Where that product does not vanish, every smooth critical point is in $I_X$, and the registered bijection counts exactly $3n-8$ of them. This joint real Zariski-open condition also works in the order of quantifiers defining the paper's invariant. One nonzero coefficient of $p$, expanded as a polynomial in $y$, remains nonzero for generic $X$. For every such distinct $X$, the specialized product is a nonzero polynomial in $y$, so generic real targets suffice. The geometric bijection in this note is a mathematical argument. The canonical Lean proof supplies the parameter count. [Accepted proof at the pinned source](https://github.com/lefttosolve2/open-math-agents/blob/3dbf2671e2a0eda69bc23520d24de10fda697c1f/proofs/arxiv-2402.00648.lean)

## Exact four-point check

Use indices $0,1,2,3$ and take $X=(0,1,2,3)$, $y=(2,-1,4,-3)$, $z=(2,0,0,0)$. For $j=0$ the three tangent vectors are $(0,1,1,1)$, $(1,0,0,0)$ and $(0,2,1,2/3)$. Their pairings with $z-y=(0,1,-4,3)$ are $1-4+3=0$, $0$ and $2-4+2=0$. Direct substitution in the cleared formulas gives $(H_0,H_1,H_2,H_3)=(0,0,20,-20)$. Thus $z$ is a smooth critical point outside the invertible-matrix chart. The target itself lies outside $V_X$. Its four distinct entries have cross-ratio $4/25$, whereas $X$ has cross-ratio $4/3$, using $(x_0-x_2)(x_1-x_3)/((x_0-x_3)(x_1-x_2))$.

The result concerns part (1) of Conjecture 7.6. The canonical statement and proof have Git blobs `d36d19e8f13fdb24a23978bef5002e9f14edfa58` and `bb3ea4049facd7c6659425a8c988b35fbefa1496` respectively. [Source bindings for the five accepted roots](./source-bindings.json)
