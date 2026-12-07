# A large gap in a finite collision determines its entire moving group

Let \(S,T\) be sets of distinct positive integer exponents on each side of \(W_1(S)=W_3(T)\). Cut their union into a lower and an upper part at any threshold. Write \(C,B\) for the two lower supports and \(x_1,\ldots,x_p\) for the **distinct** upper exponents in the union, with \(p\ge1\). An exponent present on both sides is one coordinate. Let \(M=\min x_i\). Absorb the lower subsets into the coefficients of the two upper expansions. An upper ordinary subset of size \(s\) has coefficient \(s! W_{1+s}(C)\); an upper exceptional subset of size \(s\) has coefficient \((3)_s W_{3+s}(B)\) with the negative sign. Keep individual terms even if some of their exponent sums agree. Put
\[
             L=\Big\lceil\log_2\sum_{\text{all terms}} |\text{coefficient}|\Big\rceil .
\]

**Finite shape theorem.** If \(M>p^{p/2}L\), there is a unique positive primitive integer vector \(w\), for the cluster matrix below, such that the actual tuple extends to the polynomial identity obtained by giving the upper marks exponents \(x_i+w_i t\) and fixing every lower mark. Its entries are at most
\(D_p=(p-1)^{(p-1)/2}\), with \(D_1=1\). For *every* choice of anchor \(i\),
\[
     \left|x_j-(w_j/w_i)x_i\right|\le D_pL\qquad (1\le j\le p).
\]
Consequently the largest upper exponent is at most \(D_p(M+L)\). The sizes and spacings above the cut are otherwise arbitrary; no initial choice of approximate velocities is required. If a prescribed adjacent pair is in the upper part, the vector may be required to preserve that adjacency. A lower pair is fixed.

In particular the two actual lower supports already satisfy \(W_1(C)=W_3(B)\). All previously proved restrictions on positive moving marks now apply to the upper marks of this **finite** configuration. For example, [at least 15 ordinary and 13 exceptional movers](FiveImpossible.md) are required, and the [five distinct speeds](FifthVelocityByNineteen.md) requirement applies. For odd full cardinalities the [registered order band](MovingOrderBand.md) and each of its orientation-specific exclusions apply to the numbers above the cut. These restrictions can reject a numerical candidate without any upper exponent bound. They do not exclude an arbitrary finite collision when the gap test fails.

## Equal-subset rows and a positive kernel

Sort all terms by upper exponent sum \(n_\alpha=a_\alpha\cdot x\), where \(a_\alpha\in\{0,1\}^p\) is its incidence row. Split the ordered list at gaps bigger than \(L\). Every resulting cluster has signed sum zero on its own. Indeed the absolute sum through the smaller side of a gap is strictly less than the least power of two on the larger side. It is divisible by that power, hence zero. This is the [earlier binary cluster decomposition](FourPositiveHeights.md).

Form the integer matrix \(U\) whose rows are the differences of consecutive incidence vectors within each cluster. Include differences for tied exponents as well. Every entry is \(0,1\) or \(-1\), and \(\|Ux\|_\infty\le L\). To preserve an adjacent upper pair, append the difference of its two coordinate unit vectors; its actual dot product has absolute value one. Let \(r=\mathrm{rank}\,U\).

Choose \(r\) independent rows and \(r\) pivot columns giving a nonzero square minor. Solve for a correction \(z\), supported on these columns, such that \(Uz=Ux\). Solving the independent rows suffices, since both sides satisfy the remaining row dependences. Cramer's rule, an integer determinant of absolute value at least one, and Hadamard's column bound give
\[
             \|z\|_\infty\le r^{r/2}L .
\]
The column replaced by \(Ux\) has Euclidean norm at most \(\sqrt r L\), and the other columns have norm at most \(\sqrt r\). For \(r=0\) take \(z=0\). Thus \(x-z\) is an everywhere positive rational kernel vector. In particular \(r<p\).

Every vector in the kernel is constant in *total velocity* on the terms of each cluster. If the kernel had dimension at least two, perturb its positive rational vector slightly in an independent rational kernel direction to obtain two independent, everywhere positive rational vectors. Multiply both by integers. Every individual original cluster then also vanishes as a bivariate polynomial: it contributes its original zero sum times one common monomial in the two parameters. This contradicts the [rank-one theorem](RankOneCap.md), which allows all parities. Within a side permanently coincident velocity pairs keep distinct original offsets. All other coincidences lie on finitely many affine hyperplanes and one can use a positive open subcone and large integer translates avoiding them. The low marks remain fixed and the positive upper marks grow. This justifies the distinctness convention in using the rank theorem; a preserved adjacent pair also retains its unit offset.

Hence \(r=p-1\). The signed maximal minors of the chosen independent rows span the positive kernel line, so after dividing by their common divisor they give the primitive positive \(w\) with \(w_j\le D_p\). Deleting any chosen column \(i\) gives a nonzero square minor because \(w_i>0\). With this pivot set the correction has \(z_i=0\); consequently \(x-z=(x_i/w_i)w\). The same determinant estimate gives the displayed bounds simultaneously for every anchor. For \(p=1\) the empty minor has determinant one.

## Two cuts in the same tuple

For this corollary use the common **uncompressed** cluster partition: include every original subset term with its positive or negative factorial coefficient and full exponent sum. Set \(L_0\) to the ceiling of the log of the sum of their absolute coefficients. At any cut let \(U_0=\max(\sum C,\sum B)\). Join consecutive original terms in each original cluster. The difference of their *upper*-only sums now has absolute value at most \(L_0+U_0\), since both lower sums lie between 0 and \(U_0\). The same correction argument gives a positive velocity vector on all upper coordinates and zero on all lower coordinates whenever
\[
                          M>p^{p/2}(L_0+U_0).
\]
There cannot be two such cuts with different nonempty upper sets. Their extended vectors would be independent because a coordinate positive at the first cut becomes zero at the second, while some coordinates remain positive. Their sum is an interior direction. Both are constant in total velocity on the *same* original clusters, again giving a forbidden polynomial family of dimension two. Separate univariate identities without this common partition would not suffice for this last argument.

The earlier [fixed-cardinality height theorem](RecessionCardinality.md) and [finite exponent-band obstruction](FiniteExponentBands.md) already use clusters and slopes for other finite consequences. Here a specified gap selects the precise moving marks and yields an effective additive error around a unique primitive line. The two signed W403 residuals are based on @kamijyojapan's target and @RoaringRagnar's moment expansion. This theorem does not give either full residual.

[Reproducible rational matrix fixtures](verify_finite_cut_rigidity.py) · [Exact output](finite-cut-rigidity-check.json). The fixtures use deliberately balanced signed subset polynomials of known rank. They test the algebra and bounds without asserting any example of a numerical factorial-moment collision.
