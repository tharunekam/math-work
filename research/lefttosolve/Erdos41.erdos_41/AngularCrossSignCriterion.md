# One binary angular prediction equivalent to bounded cubic price

Fix an infinite ordinary integer \(B_3\) row \(a_1<a_2<\cdots\). For integers \(k\ge d\ge2\), set
\[
 M=2^{k-d},\quad r=2^k,\quad N=2^{k+d},\quad q=N^3.
\]
Use the two disjoint rank intervals \(M<i\le r\) and \(2r\le j\le N\). Let \(U(\theta),V(\theta)\) be their complex harmonic sums: a coefficient on rank \(i\) has modulus \(i^{-1/2}\), renormalized in *each group separately* to make its squared coefficient sum one. Phases of the coefficients can be arbitrary and deterministic. For a Haar circle angle, the bit to predict is
\[
 B=1_{\{\operatorname{Re}(V\overline U)>0\}} .
\]
This definition is invariant under a common integer translation of every frequency in both groups. Reveal only the index of the equal angular cell of width \(q^{-1}\) containing \(\theta\). Write \(e_{k,d}\) for the smallest probability of a wrong answer, among **all** binary functions of that index. A deterministic origin for the grid may vary with the row and the indices.

* If \(\sup_i a_i/i^3<\infty\), then \(\sup_{k\ge d} e_{k,d}\to0\) as \(d\to\infty\).
* If the cubic prices are unbounded, then for every sequence \(d\to\infty\) there are arbitrarily late choices of \(k\ge d\) for which \(\liminf e_{k,d}\ge1/128\). The selection of \(k\) can be made independently of coefficient phases and of the grid origin.

Therefore an infinite counterexample to the zero lower cubic-density assertion exists exactly when some ordinary infinite \(B_3\) row makes this **single deterministic sign bit** predictable on every sufficiently wide dyadic window. The theorem supplies a fixed numerical gap between the two cases. It does not determine which of them can occur for all infinite \(B_3\) rows.

## Cap implies predictability

Suppose \(a_i\le D i^3\). For any \(|t|\le1/q\), each lane's difference between angles \(\theta+t\) and \(\theta\) has squared coefficient sum \(O_D(1/d)\): the normalization denominator in either lane is comparable to \(d\), and \(\sum_{i\le N}i^{-1}(i/N)^6=O(1)\). The \(B_2\) fourth-moment pairing bound gives full-circle expected fourth power \(O_D(d^{-2})\). Integrating over the two samples from a common cell preserves this bound up to a factor two: the union of the cell squares has angular-pair density \(q\), dominated by the integral over displacements \(|t|\le1/q\) with density \(q\). Both individual lane fourth moments are bounded by two. Cauchy now proves that \(G=V\overline U\) has mean-square difference \(O_D(1/d)\) between two independent samples in the same revealed cell. Its conditional mean-square prediction error is half that difference.

The two lanes themselves converge jointly on the full circle to independent standard proper complex Gaussians \(Z_1,Z_2\) as \(d\to\infty\), uniformly in \(k\ge d\) and fixed choices of coefficient phases. Apply the [thin-octave Sidon CLT](SidonThinOctaveBrownian.md) to real linear combinations of the two polynomials. Their sites are disjoint; the rank-spread and power-cap estimates in [AngularFiltrationWiener.md](AngularFiltrationWiener.md) place only \(O_D(1/d)\) of a lane's normalized coefficient energy in any physical octave. Their squared norms are one, and cross covariances vanish. The real variable \(\operatorname{Re}(Z_2\overline Z_1)\) has no atom at zero, by conditioning on the nonzero first Gaussian. Consequently sign errors for the sign of \(\operatorname{Re}\mathbb E[G\mid\text{cell}]\) vanish: for any \(\eta>0\), they cost at most \(\mathbb P(|\operatorname{Re}G|\le\eta)+O_D(1/(d\eta^2))\). First take \(d\to\infty\), then \(\eta\downarrow0\).

## Unbounded price leaves a positive binary error

From [the kernel-checked arithmetic extraction](DyadicGapWindow.lean), given \(K,d,J\) one can take \(k\ge J+d\) with \(b=a_{2r}-a_r>K q\). Write \(X=\operatorname{Re}G\). All Fourier frequencies of \(G\) are positive integers \(a_j-a_i\ge b\). They are distinct across ordered cross pairs by \(B_2\). Parseval gives \(\|G\|_2=1\) and, since the positive and negative spectra are disjoint, \(\|X\|_2^2=1/2\).

The two disjoint rank colors allow a sharper absolute third moment than separate sixth-moment bounds. The coefficients in \(V^2U\) are indexed by two right entries and one left entry. The \(B_3\) property matches the two right entries as a multiset and the left entry individually. Hence
\[
 \mathbb E|V|^4|U|^2=2-\sum_{j\text{ right}}|c_j|^4\le2.
\]
The other color order gives \(\mathbb E|V|^2|U|^4\le2\). Cauchy yields \(\mathbb E|X|^3\le\mathbb E|G|^3\le2\), and a second application to \(|X|^{1/2}|X|^{3/2}\) gives \(\mathbb E|X|\ge(\mathbb EX^2)^2/\mathbb E|X|^3\ge1/8\).

Let \(P_q\) average on the equal cells. The high-frequency sinc estimate in [AngularFiltrationWiener.md](AngularFiltrationWiener.md) gives \(\|P_q G\|_2^2\le2q/b\) for \(b\ge2q\), uniformly in grid origin. Thus \(\mathbb E|P_q X|\le\sqrt{2q/b}\). For any cell-measurable prediction \(s\) taking values \(\pm1\), write \(P_{\rm err}\) for its sign-classification error. The elementary pointwise sign identity and Cauchy imply
\[
 \mathbb E|X|\le \mathbb E[sX]+2\|X\|_2\sqrt{P_{\rm err}}
 \le \sqrt{2q/b}+\sqrt{2P_{\rm err}} .
\]
Values at \(X=0\) do not affect this inequality. In particular the actual finite rank rectangle has
\[
 e_{k,d}\ge \tfrac12\big(\tfrac18-\sqrt{2q/b}\big)_+^2.
\]
Sending \(K\to\infty\) proves the claimed uniform lower separation. The sign observation here needs no additional randomness, independent tags or varying thresholds. The [earlier bounded scalar test](AngularFiltrationWiener.md) works with a single full-window intensity; this version uses the two disjoint rank groups and exactly their colored triple-pairing identity.

The [native polynomial audit](verify_angular_sign.py) tests 424 disjoint rank-colorings on two genuine cubic rows and checks the exact colored third-order identities by integer convolution in both color orders. [Finite receipt](receipts/angular-sign.json). The sign-error bounds above are paper results.
