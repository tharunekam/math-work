# The exact finite matrix of a native multiplier

Let \(A\subset\mathbb Z\) be ordinary \(B_{2s+1}\), \(S=sA-sA\), and \(f=\sum_{a\in E} c_a e(a\theta)\) with finite \(E\subset A\). The exact lower and upper constants of
\[
 \frac{\int |fP|^2}{\int |P|^2},\qquad {\rm supp}\,\widehat P\subset S,
\]
are attained already on the finite subspace with \({\rm supp}\,\widehat P\subset sE-sE\). The following finite integer-lattice matrix computes both, regardless of which other sites belong to \(A\). It refines the uniform bounds in [NativeLinearMultiplier.md](NativeLinearMultiplier.md).

Let \(L_s(E)\) consist of the integer vectors \(x\) on \(E\) with coordinate sum zero and \(\sum x_i^+\le s\). In the orthonormal frequency basis indexed by \(L_s(E)\), put \(\sum|c_a|^2\) on the diagonal, and place the Fourier coefficient of \(|f|^2\) at \(i-j\), namely \(c_i\bar c_j\), in entry \((x+e_i-e_j,x)\) whenever the destination is in the index set. The two sought constants are the extreme eigenvalues of this Hermitian matrix.

Indeed each native frequency has a unique formal zero-sum signed vector of positive and negative mass at most \(s\), by \(B_{2s}\). Any two frequencies differing by \(i-j\), \(i,j\in E\), must differ formally by \(e_i-e_j\), by \(B_{2s+1}\). Conversely every formal step between admissible vectors yields the corresponding integer step. So the full multiplier matrix is a direct sum over fixed outside vectors \(\gamma\) on \(A\setminus E\). Write \(P_+=\sum\gamma_i^+\), \(N_-=\sum\gamma_i^-\). The inside vectors then satisfy
\[
 \sum x_i=N_--P_+,\qquad \sum x_i^+\le s-P_+.
\]
All such vectors occur because any formal vector with balanced charges at most \(s\) can be padded by common sites to represent two \(s\)-sums. For any chosen \(i_0\in E\), translate the entire slice by \((P_+-N_-)e_{i_0}\). Its image is in \(L_s(E)\): the total charge becomes zero and the positive mass is at most \(s-P_++\max(0,P_+-N_-)\le s\). The translated slice is an induced principal submatrix for the very same steps, weights and diagonal. Its Rayleigh quotients thus lie between the central extreme eigenvalues, and the outside-zero slice attains both. An empty \(E\) is trivial.

## Exact paths and equality for two sites

For \(E=\{a,b\}\), \(d=a-b\ne0\), each outside slice is one full arithmetic path with step \(d\). The coefficient \(t\) at \(a\) ranges over all integers in \([N_--s,s-P_+]\); the coefficient at \(b\) is \(N_--P_+-t\). Thus the path length in vertices is \(2s-P_+-N_-+1\). Different slices could lie in the same integer congruence class but cannot be joined by a step \(d\). The only longest path has \(\gamma=0\), namely \(\{-sd,\ldots,0,\ldots,sd\}\).

For \(f=c_a e(a\theta)+c_b e(b\theta)\) the exact extreme ratios are
\[
 |c_a|^2+|c_b|^2\ \pm\ 2|c_ac_b|\cos\!\left(\frac{\pi}{2s+2}\right).
\]
After rephasing successive vertices, each path is the real tridiagonal matrix with constant diagonal and off-diagonal \(|c_a c_b|\). The sine vectors with \(j\)-th coordinate \(\sin(\pi\ell j/(L+1))\), \(1\le j,\ell\le L\), diagonalize a path of length \(L\). When both coefficients are nonzero the two extremizers are unique up to scalar, supported on the central path, with \(\ell=1\) and \(\ell=2s+1\) respectively and the requisite phases restored. For ordinary \(B_3\) and normalized equal-amplitude directions the exact endpoints are \(1\pm1/\sqrt2\). At \(s=1\) this is consistent with the signed endpoint geometry in [PositiveDifferenceGraph.md](PositiveDifferenceGraph.md). The physical integer-multiplier palette in [the separate boundary census](https://github.com/tharunekam/math-work/commit/5f167f790bf875931d0f6743db5fac51d6a2d10d) has a different parameter and observable.

## A sharp universal upper endpoint for \(s=1\)

With arbitrary finitely many coefficients and \(\sum|c_i|^2=1\), the best uniform upper constant in this signed-polynomial multiplier problem is \(2+\sqrt2\). To see this, work on the independent phases from (2) of [NativeLinearMultiplier.md](NativeLinearMultiplier.md). Independently rephase each coordinate so \(c_i\ge0\). Every polynomial in the central slice is \(P=b+\sum_{i\ne j}M_{ij} z_i\bar z_j\) with \(M_{ii}=0\). Its squared norm is \(|b|^2+\|M\|_{\rm HS}^2\). The Fourier output of \(fP\) consists of the linear terms \(bc+Mc\), the terms \(z_i^2\bar z_j\) with coefficient \(M_{ij}c_i\), and the three-distinct terms \(z_i z_k\bar z_j\) with coefficients \(M_{ij}c_k+M_{kj}c_i\). Parseval gives exactly
\[
 \|fP\|_2^2=\|bc+Mc\|_2^2+\|M^*c\|_2^2
   +\sum_{i\ne j}(1-c_i^2-c_j^2)|M_{ij}|^2 .
\]
Each contraction of \(M\) has norm at most \(\|M\|_{\rm HS}\); the right-hand side is bounded by \(|b|^2+2|b|\|M\|_{\rm HS}+3\|M\|_{\rm HS}^2\), whose maximum normalized quotient is \(2+\sqrt2\). For sharpness take \(m\) sites with \(c_i=m^{-1/2}\) and let \(M\) be a scalar multiple \(t\) of the constant off-diagonal matrix of Hilbert–Schmidt norm one. Both contractions approach \(tc\) in norm for fixed real \(t\), and the last sum approaches \(t^2\). Optimizing \(b,t\ge0\) in the limit realizes the upper constant. Arbitrarily large finite \(B_3\) rows exist. The general lower endpoint at order three is proved sharp in the final section.

The native checker enumerates all outside slices, adjacency steps, and central principal embeddings on ordinary examples of orders three, five and seven. The path formula and the universal extremal constant are proved on paper.

## All orders: finite sharp universal upper constant

For every \(s\), the least universal upper constant for normalized \(f\) is the largest eigenvalue of the \((s+1)\)-by-\((s+1)\) symmetric matrix with diagonal \(2k+1\), \(k=0,\ldots,s\), and successive off-diagonal entries \(1,2,\ldots,s\). Equivalently it is the largest root of the ordinary Laguerre polynomial \(L_{s+1}\). This refines the elementary \(s=1\) computation above.

Work in the independent-phase model. Decompose the polynomial \(P=\sum_{k=0}^s P_k\) by exact positive mass \(k\) of its formal monomial and hence also its exact negative mass. Multiplication by \(f\) sends a term of \(P_k\) to either positive mass \(k+1\) or \(k\), according to whether the chosen positive coordinate cancels a negative occurrence. The first map has operator norm at most \(\sqrt{k+1}\): for each output, the positive site used must be among at most \(k+1\) distinct sites of positive multiplicity. Apply Cauchy–Schwarz with this count at the output, then sum over inputs, using \(\sum_a |c_a|^2=1\). The cancellation map has norm at most \(\sqrt k\): at each output apply Cauchy–Schwarz with the factor \(\sum_a |c_a|^2\le1\) over candidate incoming indices. Each input can then reappear at most \(k\) times since a negative site of the input must have cancelled. This proof includes repeated sites and does not presume identical phase coefficients.

Writing \(t_k=\|P_k\|_2,\ t_{s+1}=0\), orthogonality of output layers and the triangle inequality within a layer give
\[
 \|fP\|_2^2\le\sum_{r=1}^{s+1}r(t_{r-1}+t_r)^2,\qquad \|P\|_2^2=\sum_{k=0}^s t_k^2 .
\]
The matrix of the first quadratic form is the displayed Jacobi matrix. Its largest eigenvalue is at most \(4s+2\) by row sums.

For sharpness take \(c_a=m^{-1/2}\) on \(m\) different sites and \(P=q(|f|^2)\) for a real polynomial of degree at most \(s\), which is supported on \(sE-sE\) by padding. In the model of independent phases the first \(2s+1\) moments of \(|f|^2\) tend to \(j!\) at moment degree \(j\): distinct selected sites supply the leading \(j!\) term after normalization and repetitions cost \(O_j(1/m)\). Hence the tested Rayleigh quotient tends to
\[
 \int_0^\infty x |q(x)|^2 e^{-x}dx\ \big/\ \int_0^\infty |q(x)|^2 e^{-x}dx .
\]
In the orthonormal basis \((-1)^jL_j(x)\), \(0\le j\le s\), multiplication by \(x\) compressed to this polynomial space has exactly the displayed Jacobi matrix, by the ordinary Laguerre three-term recurrence. Alternatively the finite matrix and moment integrals may be checked directly from \(L_j(x)=\sum_{i=0}^j(-1)^i {j\choose i}x^i/i!\) and \(\int x^r e^{-x}dx=r!\) on \([0,\infty)\). Choosing \(q\) from a largest-eigenvalue eigenvector gives sharpness. The finite physical comparisons require just \(B_{2s+1}\), by the exact transfer in the companion note.

## Explicit reverse estimate

Uniformly in the number of sites the lower constant is at least
\[
 \frac{1-\gamma}{1+\gamma}=\tan^2\!\left(\frac{\pi}{4s+4}\right),\qquad
 \gamma=\cos\!\left(\frac{\pi}{2s+2}\right).
\]
The exact two-site example gives the upper bound \(1-\gamma\) on the best universal lower constant. In particular the order \(s^{-2}\) is sharp.

Fix any bipartition \(E=I\sqcup J\) in the independent model, and rotate every phase in \(I\) simultaneously by \(e(t)\). The scalar polynomial \(P\) in \(e(t)\) has exponents in \([-s,s]\); the linear form becomes \(f_J+e(t) f_I\). The one-dimensional tridiagonal path calculation gives, conditionally in all the original phases,
\[
 \int_{\mathbb T}|(f_J+e(t)f_I)P_t|^2dt
 \ \ge (1-\gamma)(|f_J|^2+|f_I|^2)\int_{\mathbb T}|P_t|^2dt .
\]
Here \(|f_J|,|f_I|\) are unchanged by the rotation. Integration over the original independent phases therefore gives the same inequality with right side \((1-\gamma)\mathbb E[(|f_J|^2+|f_I|^2)|P|^2]\). Choose the bipartition by fair independent coin flips on the sites. At fixed phases its expected \(|f_J|^2+|f_I|^2\) is \((|f|^2+1)/2\), since off-diagonal pairs have probability \(1/2\) of remaining together. Rearrangement yields the stated estimate, including the explicit constant.

## Sharp universal lower endpoint for ordinary \(B_3\)

For \(s=1\), all finite complex coefficient vectors satisfy the sharp universal interval
\[
 (1-1/\sqrt2)\|c\|^2\|P\|^2 \le \|fP\|^2
 \le (2+\sqrt2)\|c\|^2\|P\|^2 .
\]
Use the exact order-three formula above, with \(c_i\ge0\) and \(\sum c_i^2=1\). Write \(r=1/\sqrt2\). Split \(M\) into its complex transpose-symmetric and transpose-skew parts. The sum \(\|Mc\|^2+\|M^*c\|^2\) splits as twice the respective squared norms of the two parts applied to \(c\), since \(c\) is real. Weighted squared entry sums split too, by exchanging \(i,j\). Only the symmetric part appears in \(c^T M c\). It suffices to use the following inequality on each part:
\[
 D=\sum_{ij}(c_i^2+c_j^2)|M_{ij}|^2
 \le r\|M\|_{\rm HS}^2+2(1-r)\|Mc\|^2 . \tag{4}
\]
Indeed subtract \((1-r)(|b|^2+\|M\|_{\rm HS}^2)\) from the exact formula and minimize the \(b\) quadratic. On the symmetric part the remaining expression is bounded below by \(r\|M\|_{\rm HS}^2-D+(2-1/r)\|Mc\|^2\), using \(|c^TMc|\le\|Mc\|\). The skew part has the same estimate without the subtracted square. Since \(2-1/r=2(1-r)\), (4) proves the lower bound.

For either transpose parity, \(D\le\|M\|_{\rm HS}^2\), since \(i\ne j\) on the support. We also have \(3D/2\le\|M\|_{\rm HS}^2+\|Mc\|^2\). To verify this, expand the difference of the two sides. The diagonal-in-\(c\) terms reduce to \(\sum_{j\notin\{i,k\}}|M_{ik}|^2 c_j^2\), since \(|M_{ij}|=|M_{ji}|\). Group the remaining terms by unordered triples \(i,j,k\). Each group is at least
\[
 2(|x|^2+|y|^2+|z|^2-|xy|-|xz|-|yz|)\ge0,\qquad
 (x,y,z)=(M_{ij}c_k,M_{ik}c_j,M_{jk}c_i).
\]
Indeed the three cross terms are twice real parts of three pairwise products, with signs determined by the transpose parity. The two bounds on \(D\) give (4): writing \(u=\|Mc\|^2/\|M\|_{\rm HS}^2\) for nonzero \(M\), the affine function \(r+2(1-r)u\) dominates \(\min(1,\frac23(1+u))\) on both sides of \(u=1/2\), since \(r\ge2/3\). The lower endpoint is attained by the previously described normalized two-site form and the central path sine extremizer.

The separate exact integer check expands all 23,100 triangle contributions from 630 complex symmetric and skew test matrices, with real coefficient vectors of both signs, including zero components.
