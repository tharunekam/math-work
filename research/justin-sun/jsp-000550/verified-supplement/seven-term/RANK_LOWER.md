# Six independent rational divisor classes on every length-seven quotient

For each of the 22 admissible rational coefficients $r$, the rational Mordell–Weil rank of the genus-six quotient Jacobian is at least six. The same six pairs of rational grid points work for every coefficient. Their logarithms span the entire six-dimensional Lie algebra at 5. This proves that the classical rank-below-genus Chabauty criterion fails in every case. An upper bound on the global rank and a finite-index Mordell–Weil generating set remain unknown here.

## Grid classes

Let $F(T)=T(T^2-1)(T^2-4)(T^2-9)$, let $S_r$ be the smooth projective plane septic $F(y)=rF(x)$, and let $C_r$ be its quotient by $(x,y)\mapsto(-x,-y)$. Its genus is six. Indeed the plane genus is 15, and the involution fixes the affine origin and the seven points at infinity. The critical-value resultants in the [local packet](https://github.com/tharunekam/math-work/blob/86982321ee793bf21d9e7c5a8133d9b572545925/research/math-fleet/workers/w12/jsp-000550/descent/sources/c/length7-local/LOCAL_FEASIBILITY.md) certify smoothness for all 22 coefficients. The quotient map is defined over $\mathbf Q$. The six holomorphic forms on $C_r$ pull back to
\[
 (x,y,x^3,x^2y,xy^2,y^3)\frac{dx}{F'(y)} .
\]
By adjunction the holomorphic forms on the septic arise from monomials of degree at most four times $dx/F'(y)$. The six displayed odd-degree monomials are precisely the invariant subspace.

For each $j=0,1,-1$ take the two degree-zero divisor classes on $C_r$ given by differences of the images of
\[
 (2,j)\longrightarrow(-3,j),\qquad (j,2)\longrightarrow(j,-3).
\]
An arrow denotes the ending point minus the starting point. All twelve occurrences are rational, since their two coordinates are roots of $F$.

## Integrating on a disk at bad reduction

Use the additive 5-adic valuation. One has $v_5(r)\in\{-1,0,1\}$ for every coefficient in the list. For $j=0,\pm1$ let $L_j$ be the inverse power series satisfying $F(j+L_j(z))=z$, $L_j(0)=0$. Its coefficients are in $\mathbf Z_5$ because $F'(0)=-36$ and $F'(\pm1)=48$ are units. It converges on $|z|_5<1$.

For an arrow of the first type parametrize its disk by
\[
 x=2+5t,\qquad y=j+L_j(rF(2+5t)).
\]
For the swapped arrow use $y=2+5t$, $x=j+L_j(r^{-1}F(2+5t))$. The two endpoints correspond to $t=0,-1$. For $\lambda=r$ or $r^{-1}$ the degree-$k$ coefficient of $\lambda F(2+5t)$, for $k\ge1$, is divisible by $5^{\lceil k/2\rceil}$. At degree one this follows from $F'(2)=120$. At degree $k\ge2$ its valuation is at least $k-1\ge\lceil k/2\rceil$. The constant vanishes. Thus each graph exists on the *open* disk $|t|_5<\sqrt5$. These are analytic disks in the original smooth curve: the independent affine coordinate is $2+5t$, the other is the indicated single-valued inverse branch. One can equivalently restrict to the open subdomain where its distance to $j$ is less than one; the other roots reducing to distinct simple residues are outside it.

By Katz–Rabinoff–Zureick-Brown, Definition 3.1 and Lemma 3.23, the abelian integral on a smooth proper curve of any reduction type satisfies formal antidifferentiation on an open disk. Alternatively, their Propositions 3.16 and 3.21 show constancy of the tropical correction there. Apply the result on $S_r$, and use the functoriality of the Jacobian logarithm under the quotient map to obtain exactly the integrals of the stated classes on $C_r$. This use of an actual analytic disk permits the prime 5 even when the plane equation has bad reduction. [Katz, Rabinoff and Zureick-Brown, §§3.1 and 3.5](https://arxiv.org/pdf/1504.00694)

## The unit determinant

Fix a monomial $P$ from the six in order above. For the first arrow normalize its logarithm row by $-F'(j)/5$. Its normalized coordinate equals
\[
 -F'(j)\int_0^{-1}\frac{P(x(t),y(t))}{F'(y(t))}\,dt .
\]
For the swapped arrow use the row multiplier $-rF'(j)/5$, since $dx/F'(y)=dy/(rF'(x))$. Both row multipliers are nonzero.

The coefficient divisibility for $\lambda F(2+5t)$ is preserved under sums, products and composition with integral power series in a zero-constant argument. It is also preserved on inversion of a unit constant term. This uses $\sum_i\lceil k_i/2\rceil\ge\lceil\sum_i k_i/2\rceil$. The integrand thus has degree-$k$ coefficient of valuation at least $\lceil k/2\rceil$. For $k\ge1$, $v_5(k+1)\le k/4<\lceil k/2\rceil$. Formal integration at $-1$ shows that the normalized row reduces modulo 5 to $P(2,j)$ or $P(j,2)$. Ordering the first three arrows at $j=0,1,-1$, then the three swapped arrows in that order, produces the integer evaluation matrix
\[
 \begin{pmatrix}
 2&0&8&0&0&0\\
 2&1&8&4&2&1\\
 2&-1&8&-4&2&-1\\
 0&2&0&0&0&8\\
 1&2&1&2&4&8\\
 -1&2&-1&2&-4&8
 \end{pmatrix}.
\]
Its determinant is $-576\equiv4\pmod5$. The logarithms are independent over $\mathbf Q_5$, so the six rational divisor classes are independent over $\mathbf Z$. Their subgroup has open closure in the local Jacobian. This comparison is independent of the global subgroup index.

The replay also computes all 22 matrices modulo $5^4$. Working coefficients are reduced modulo $5^6$ and retained through degree 15. For $k\ge16$ the integrated term has valuation at least $k/4\ge4$. Through degree 15 division by $k+1$ loses at most one digit. All 22 determinants are units reducing to 4.

## Remaining global obligations

The [geometric-simplicity certificate](https://github.com/tharunekam/math-work/blob/86982321ee793bf21d9e7c5a8133d9b572545925/research/math-fleet/workers/w12/jsp-000550/descent/sources/general/length7-factors/GEOMETRIC_SIMPLICITY.md) excludes every positive-dimensional proper abelian subvariety over the algebraic closure. In particular there is no nonconstant map from $C_r$ to a positive-genus curve of smaller genus. The [infinity-class certificate](https://github.com/tharunekam/math-work/blob/86982321ee793bf21d9e7c5a8133d9b572545925/research/math-fleet/workers/w12/jsp-000550/descent/sources/general/length7-poles/INFINITY.md) settles non-torsion of the algebraic limiting pole relative to any rational point of the Jacobian. Neither result gives a Mordell–Weil upper rank. Extending the earlier explicit height method still requires control of the global generating lattice or a rigorous index bound, a positive lower bound on its canonical-height Gram matrix, and explicit global height and period comparisons for these genus-six models.

For affine Chabauty, the seven infinity points form one closed point with one real embedding and three complex pairs, as $r$ is not a rational seventh power. The right side of Leonhardt–Lüdtke's inequality is $6+1+3-1=9$. It can therefore still apply if a global upper rank of eight is proved for the noncuspidal reduction types. The function $x^2$ on $C_r$ has poles at all seven cusps. On a proper regular model resolving its map to the projective line, integral-center sections have finite reduction under $x^2$, and closures of cusps map to infinity. Even after such a rank bound, the actual logarithmic differential, its level constants and its zero sets remain to be determined. [Leonhardt and Lüdtke, Theorem A](https://arxiv.org/pdf/2511.15949)

## Reproduction

The calculation uses only Python's standard library.

    sha256sum -c MANIFEST.sha256
    sha256sum -c DEPENDENCIES.sha256
    python3 rank_lower.py | cmp - rank_lower.json
