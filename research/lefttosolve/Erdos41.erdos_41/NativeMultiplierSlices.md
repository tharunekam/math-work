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
Each contraction of \(M\) has norm at most \(\|M\|_{\rm HS}\); the right-hand side is bounded by \(|b|^2+2|b|\|M\|_{\rm HS}+3\|M\|_{\rm HS}^2\), whose maximum normalized quotient is \(2+\sqrt2\). For sharpness take \(m\) sites with \(c_i=m^{-1/2}\) and let \(M\) be a scalar multiple \(t\) of the constant off-diagonal matrix of Hilbert–Schmidt norm one. Both contractions approach \(tc\) in norm for fixed real \(t\), and the last sum approaches \(t^2\). Optimizing \(b,t\ge0\) in the limit realizes the upper constant. Arbitrarily large finite \(B_3\) rows exist. The lower universal constant for arbitrarily many directions is left open here; the two-site formula determines the exact answer for two directions.

The native checker enumerates all outside slices, adjacency steps, and central principal embeddings on ordinary examples of orders three, five and seven. The path formula and the universal extremal constant are proved on paper.
