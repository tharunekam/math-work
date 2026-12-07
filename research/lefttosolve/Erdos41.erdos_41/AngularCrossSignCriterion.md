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

## A perfectly separated fair phase

There is a phase observation with maximal binary separation, valid on the same windows. Form the complex polynomial
\[
 G(z)=\sum_{i\text{ left},j\text{ right}}c_j\overline{c_i}\,z^{a_j-a_i}.
\]
Its boundary values are \(V\overline U\) and its lowest exponent is exactly \(b=a_{2r}-a_r>0\). This smallest gap comes from one pair. Include all roots of \(G\) inside the open unit disk, with multiplicities, and define its finite Blaschke product
\[
 I(z)=\prod_{|\alpha|<1}\frac{z-\alpha}{1-\bar\alpha z}.
\]
The product includes the \(b\) zero roots, so \(I(z)=z^b J(z)\) where \(|J(z)|\le1\) in the disk. The remaining factor \(O=G/I\) is a polynomial and \(|O|=|G|\) on the circle, including at possible boundary zeros. Both \(G\) and \(I\) are unchanged by a common translation of all original integer frequencies.

The continuous phase \(I(e(\theta))\) is **exactly Haar on the circle** for every input: its positive power moments are the constant terms of \(I^m\), all zero. Its negative moments are their conjugates. Predict the fair bit \(1_{\{\operatorname{Re}I(e(\theta))>0\}}\) from the same terminal cells.

Under a uniform cubic cap, the phase itself is predictable in mean square:
\[
 \mathbb E|I(e(\theta))-P_q[I(e(\theta))]|^2\longrightarrow0
\]
uniformly over \(k\ge d\) as \(d\to\infty\). Its fair sign bit therefore has error tending to zero. On an unbounded-price row the extracted rectangles, for which \(b/q\to\infty\), instead have **conditional full phase law tending to Haar in \(L^2\) density, uniformly on every interval of length at least \(1/q\)**. Thus every terminal cell, including a cell selected by an observer, gives asymptotically fair error \(1/2-o(1)\). The observation is determined by the finite polynomial. Only its root factorization and the boundary phase enter; no independent auxiliary angles are used.

### The high-gap bound, uniform on each interval

For an angular interval \(K\) of normalized length \(\ell\), and any integer \(m\ge1\), the holomorphic primitive
\[
 H_m(z)=\int_0^1 I(tz)^m\,dt/t
\]
has \(z H'_m(z)=I(z)^m\) and \(\sup_{|z|\le1}|H_m(z)|\le1/(mb)\). Integration over the two endpoints of \(K\) gives
\[
 \left|\ell^{-1}\int_K I(e(\theta))^m\,d\theta\right|\le1/(\pi m b\ell).
\]
The conditional pushforward measure thus has square-summable Fourier coefficients. By the Fourier isometry it has a density; uniqueness follows by equality on the trigonometric polynomials. Counting both signs of \(m\) gives the explicit bound
\[
 \left\|\frac{d\mathcal L(I(e(\theta))\mid\theta\in K)}{d\mathrm{Haar}}-1\right\|_2
 \le\frac1{\sqrt3\,b\ell}.
\]
In particular the conditional probability of its half-circle bit is within \(1/(2\sqrt3\,b\ell)\) of one half. This conclusion uses ordinary angular intervals and allows arbitrary placement and endpoints.

### The low-frequency bound for the inner factor

Let \(\rho=e^{-1/q}\) and \(P_\rho\) denote Poisson averaging on the circle. Since distinct cross gaps index the coefficients of \(G\), its boundary squared norm is one and
\[
 1-\|G(\rho\,\cdot)\|_2^2
 \le \frac2q\sum_{ij}|c_i|^2|c_j|^2 (a_j-a_i)
 \le \frac{C_D}d .
\]
The last inequality uses \(\sum_{2r\le j\le N} j^{-1}a_j\le D\sum_{j\le N}j^2\le C D N^3\) and the right group's squared normalization denominator of order \(d\). The same estimate bounds \(\|G-G(\rho\,\cdot)\|_2^2\). In particular \(G(\rho\,\cdot)\) shares the full-circle weak limit \(Z_2\overline Z_1\), which gives no mass to zero.

By the Poisson formula and Cauchy applied to the polynomial \(O\),
\[
 |G(\rho z)|^2\le |I(\rho z)|^2 P_\rho(|G|^2)(z),\qquad |z|=1.
\]
The nonnegative difference \(P_\rho(|G|^2)-|G(\rho\,\cdot)|^2\) has integral at most \(C_D/d\). On the event \(|G(\rho z)|^2>\tau\), the displayed inequality bounds \(1-|I(\rho z)|^2\) by that difference divided by \(\tau\). On its complement bound by one. Letting \(d\to\infty\) and then \(\tau\downarrow0\) proves \(1-\|I(\rho\,\cdot)\|_2^2\to0\), with no assumption on the locations of the complex roots.

The analytic Fourier coefficients \(d_m\) of \(I\) satisfy \(\sum|d_m|^2=1\). The last estimate says \(\sum_m(1-e^{-2m/q})|d_m|^2\to0\). For any \(|u|\le1/q\), \(|e(mu)-1|^2\le C(1-e^{-2m/q})\); integrating the same-cell pair difference now proves the mean-square prediction statement. The half-circle boundary has uniformly negligible neighborhoods because the full-circle law of the inner phase is exactly Haar, so mean-square phase prediction also predicts its sign. This completes the fair-phase equivalence.

### Quantitative information in the fair phase

For a fixed cubic cap \(D\) the mean-square phase prediction error is \(O_D(d^{-1/10})\), the sign error is \(O_D(d^{-1/30})\), and the mutual information between the phase and terminal cell is at least \((\log d)/20-O_D(1)\) in natural logarithms. On the extracted expensive rectangles the mutual information is at most \(1/(3(b/q)^2)\). These are bounds on one continuously uniform phase, not on externally supplied randomness.

For the small-ball rate, apply the [quantitative real projection estimate](QuantitativeOctaveIncidences.md) uniformly to all rotations of a normalized lane \(S\); its physical octave energy is \(O_D(1/d)\). For \(0<s\le1\) use \(1_{|S|\le s}\le e\exp(-|S|^2/s^2)\). The latter Gaussian is an average of the characteristic functions of two-dimensional projections at a Gaussian frequency of typical length \(O(1/s)\). The standard complex Gaussian comparison is \(O(s^2)\), while the mean projection error is
\[
 O_D\!\left(d^{-1/4}(s^{-2}+s^{-3})+d^{-1/2}s^{-4}\right).
\]
This follows by integrating the explicit polynomial projection error against that Gaussian. Set \(s=d^{-1/20}\) to get \(\mathbb P(|S|\le2s)=O_D(d^{-1/10})\) (enlarge constants for small \(d\)). Apply this to each independent-support lane, with no finite-row independence assumption. The probability that \(|G(\rho z)|\le s^2\) is \(O_D(d^{-1/10}+1/(ds^4))\) by the earlier radial mean-square error. Taking \(\tau=s^4\) in the Poisson variance argument gives \(1-\|I(\rho\,\cdot)\|_2^2=O_D(d^{-1/10})\), hence the same bound for cell prediction error. The Haar phase has probability \(O(t)\) to lie within distance \(t\) of the half-circle boundary. Choosing \(t=d^{-1/30}\) yields the stated sign error.

For the entropy estimate, project the conditional mean to a nearest unit complex phase. The squared circular error (shortest signed angle measured in turns) has expectation \(O_D(d^{-1/10})\), by the elementary comparison of chord and shorter arc length. Conditional on the cell, this wrapped error has the same differential entropy as the original phase. Its entropy is at most that of a real normal with the same second moment; averaging and using concavity of the logarithm gives the desired information lower bound because the unconditional phase is uniform on an interval of length one. In the large-gap case the conditional density in each cell has squared chi-square distance from the uniform law at most \(q^2/(3b^2)\); \(x\log x\le x(x-1)\) bounds the relative entropy by this quantity. Averaging over cells completes the upper bound.

The extended validator checks 459 exact rational inner-factor and Poisson inequalities and 30,240 exact half-circle predictions for monomial phases on shifted grids. The entropy comparison used here is the [Gaussian maximum-entropy bound](https://people.csail.mit.edu/madhu/ST06/scribe/L15_bcroy_main.pdf#page=3).

## Exact finite kernel

`ColoredTripleMoment.lean` proves the signed coefficient of each two-right/one-left sum and its full weighted square-sum identity for disjoint color classes in an ordinary B₃ row. With left weights f and right weights w, the identity is ∑ f(u)² times (2(∑ w(a)²)² − ∑ w(a)⁴). Repeated right indices are included. The analytic fair-phase and conditional prediction bounds above use the subsequent paper arguments.
