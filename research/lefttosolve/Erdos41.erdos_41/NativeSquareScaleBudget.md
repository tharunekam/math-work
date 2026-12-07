# A summable bound across physical scales for squares of linear sums

Let \(A\subset\mathbb Z\) have unique ordered positive differences and suppose \(G(T)=|(A-A)\cap[1,T]|\le C T^{2/3}\) for \(T\ge1\), counting all representations regardless of location. Every ordinary cubically capped \(B_3\) row has these two properties by the anchor argument in [PositiveNativeSpectrum.md](PositiveNativeSpectrum.md). For all finitely supported complex \(c\) on \(A\),
\[
 \sum_{a,b\in A}\frac{|c_a c_b|}{(1+|a-b|)^{1/3}}
 \ \le C' \sum_a |c_a|^2. \tag{1}
\]
Here and below the constants depend only on \(C\). In particular, for \(\sum |c_a|^2=1\) and \(v_c=|\sum c_a e(a\theta)|^2\),
\[
 \sum_{j\ge0}2^{-j/3}\sum_{|d|\le2^j}|\widehat v_c(d)|\ \le C''. \tag{2}
\]
This controls independently moved angular centers at all the dyadic scales simultaneously, also after Fejér smoothing. It holds on the entire weakly closed convex hull of these linear squares. Thus that natural class of positive polynomials has a uniform summable budget stronger than the square-summable bound proved for the full positive native-spectrum cone. The proof does not identify those two classes.

**Energy on a subset.** For \(B\subset A\) finite, \(m=|B|\ge1\), the number of ordered off-diagonal pairs at distance at most \(T\) is at most \(\min(m^2,2CT^{2/3})\). Each choice of orientation of a native gap occurs just once. Weigh the dyadic distance bands by \(2^{-j/3}\). Up to \(2^j\le m^3\), their contribution is at most a constant times \(\sum_{j\le3\log_2m}2^{j/3}\lesssim m\). The later bands contribute at most \(m^2\sum_{2^j>m^3}2^{-j/3}\lesssim m\). With the \(m\) diagonal pairs this proves the restricted version of (1) with \(c=1_B\).

**Passage to arbitrary coefficients.** Fix any translated nested dyadic grid of integer intervals of lengths \(1,2,\ldots,2^J\). Write \(\mu(I)=|A\cap I|\) and \(\lambda_I=|I|^{-1/3}\mu(I)^2\). For every grid interval \(K\),
\[
 \sum_{I\subset K}\lambda_I
 \le C_0\sum_{a,b\in A\cap K}(1+|a-b|)^{-1/3}
 \le C_1\mu(K).
\]
For each fixed pair the first inequality sums geometric weights over the possible ancestor lengths containing both sites. The second is the restricted bound just proved. For a nonnegative function \(f\) on the sites, let \(Mf\) be the supremum of dyadic counting-measure averages over grid intervals containing the given site, omitting empty intervals. Maximal intervals with average greater than \(t\) are disjoint. The preceding displayed estimate and layer-cake integration give
\[
 \sum_I\lambda_I\langle f\rangle_I^2\le C_1\|Mf\|_{\ell^2(A)}^2\le4C_1\|f\|_{\ell^2(A)}^2 .
\]
The last inequality follows from \(t\mu\{Mf>t\}\le\sum_{\{Mf>t\}}f\), integrated in \(t\), followed by Cauchy–Schwarz. All computations may be restricted to the finitely many length-\(2^J\) roots meeting the finite support.

Choose \(2^J\ge4(1+\operatorname{diam}{\rm supp}\,f)\) and translate the grid by a uniformly chosen integer modulo \(2^J\). Every pair at distance \(d\) lies together with probability at least \(1/2\) in a grid interval with dyadic length between \(2(1+d)\) and \(4(1+d)\). Expanding \(\sum_I |I|^{-1/3}(\sum_{a\in I} f_a)^2\) and averaging the previous bound consequently gives (1) with \(f=|c|\). This random shift is used only to prove the deterministic inequality.

For positive \(d\) or negative \(d\), the coefficient of \(v_c\) is the corresponding single product \(c_a\bar c_b\); its constant coefficient is one. Summing the dyadic weights over \(2^j\ge |d|\) proves (2) from (1). Each finite truncated sum of absolute coefficients is convex and weakly continuous as a function of the probability, so its uniform bound passes to convex combinations and weak limits, followed by monotone convergence in the truncation. Conversely, the same geometric sum and positive site indicators show that uniform (2) on linear squares implies the restricted estimate on every finite \(B\). Consequently in this one-dimensional setting the restricted interval-energy estimate, full operator bound and dyadic positive-square bound are equivalent, up to universal constants.

For the hypothetical cubic counterexample, the individual measures supplied by ever-larger critical prefixes can still have one critical scale each and converge weakly to Haar. A simultaneous concentration strong enough to exceed (2) requires additional properties beyond taking positive mixtures of the prefix squares.
