# Uniform local statistics on all large coordinate faces

For a square-free subgraph \(H\subseteq Q_n\), let \(\pi_k(H)\) be the law of its entire rooted, labelled \(k\)-cube edge pattern at a uniform vertex and a uniform ordered tuple of distinct directions. A coordinate face fixes an arbitrary set of outside bits. The tagged directions below need not be free in that face.

**Theorem.** Let \(L=\lceil20\log_2(n+1)\rceil\) and \(m_0=\lceil L^3(\log L)^6\rceil\). For every square-free \(H\) there is a square-free \(H'\subseteq Q_n\) such that the rooted \(k\)-cube pattern at a uniform vertex of **every** coordinate face with at least \(m_0\) free axes, in **every** fixed ordered \(k\)-tuple, has total variation distance \(o(1)\) from \(\pi_k(H)\). The error tends uniformly to zero over \(H\), all faces, all tuples and all \(0\le k\le\frac12\log_2 L\). The statement concerns dimensions in which \(m_0\le n\), as holds eventually.

In particular every directional edge density, every vacancy probability and every fixed local price of \(H'\) on all such restrictions agree asymptotically with the corresponding global statistic of \(H\). Restricting tags to free directions gives the same conclusions for the induced graph itself.

## A matrix that works on all sets of free coordinates

Choose a prime \(p\) between \(L(\log L)^2\) and \(2L(\log L)^2+2\), by Bertrand's postulate. Choose \(n\) independent columns \(a_i\) uniformly from \(\{1,2\}^L\subset\mathbb F_p^L\). Put \(c=1/16\), \(h=\lceil L/2\rceil\), and call a frequency bad on a given \(m\)-set \(F\) of axes when its evaluations on the columns in \(F\) are nonzero at most \(cm\) times. There is one matrix for which the bad frequencies span a space of dimension less than \(h\) on every \(m\)-set with \(m\ge m_0\).

To prove this, fix \(F\) and \(h\) linearly independent frequencies. Their nonzero support lists of size at most \(cm\) each have at most \(2^{H_2(c)hm}\) possibilities, by the binomial entropy bound; \(H_2\) is binary entropy in bits. For one prescribed list, the zero equations within any one column form an independent subset of our frequency list. A binary-product column satisfies \(z\) independent linear equations with probability at most \(2^{-z}\), since \(z\) pivot entries are determined after revealing the remaining entries. The \(m\) columns are independent, and there are at least \((1-c)hm\) prescribed zeros. The joint probability that all these frequencies are bad on this \(F\) is therefore at most \(2^{-(1-c-H_2(c))hm}\). The constant \(1-c-H_2(c)\) exceeds \(1/2\). There are at most \(p^{Lh}n^m\) choices of frequencies and of \(F\) at size \(m\). With our \(L\), the sum over \(m\ge m_0\) tends to zero. Fix any successful matrix; it is independent of the input graph.

On a particular free set \(F\), let \(W\) be the span of its bad frequencies. Delete pivot coordinates of \(W\) to obtain a set \(I\subseteq[L]\) of \(r=L-\dim W\ge L/2\) coordinates with \(\mathbb F_p^I\cap W=\{0\}\). Every nonzero frequency supported in \(I\) has more than \(m/16\) nonzero column evaluations in \(F\).

## Cell weights and boundary edges

Give each vertex \(x\) the modular vector \(T(x)=\sum_i x_i a_i\) in \(\mathbb F_p^L\). Partition each cyclic residue coordinate into eight consecutive intervals with lengths differing by at most one. A cell specifies one interval in each coordinate of \(T\). On a coordinate face with free set \(F\), the random contribution of each free bit is independent and fair. At frequency \(a\), the corresponding Fourier coefficient of the distribution has absolute value
\[
 \prod_{i\in F}\left|\cos\!\left(\pi(a\cdot a_i)/p\right)\right|
 \le \exp[-2|\{i\in F:a\cdot a_i\ne0\}|/p^2].
\]
Here for a nonzero residue we used \(\cos(\pi/p)\le e^{-2/p^2}\). Fixing other coordinates contributes just a phase.

Fourier inversion on the projection \(I\) bounds the mass of any residue vector there by \(p^{-r}+\exp[-m/(8p^2)]\). Thus the relative weight of every cell on every permitted face is at most
\[
 (\lceil p/8\rceil/p)^r+p^L\exp[-m/(8p^2)] = o(n^{-10}).
\]
Indeed the first term is at most \(7^{-L/2}\) for large \(p\). For the second term \(m/(8p^2)\) is bounded below by a constant times \(L(\log L)^2\), while \(L\log p=O(L\log L)\). The set \(I\) may vary with \(F\). All \(L\) intervals in the original cell remain fixed.

For an individual modular coordinate all \(n\) column entries are nonzero modulo \(p\). Its residue distribution on the face therefore has each point mass at most \(1/p+\exp[-2m/p^2]\). Say a root is unsafe if any modular coordinate is within cyclic distance \(2k\) of one of the eight interval starts. On every permitted face the unsafe fraction is at most
\[
 8L(4k+1)\,[p^{-1}+\exp(-2m/p^2)]=o(1)
\]
uniformly in the stated range of \(k\). Each input bit flip changes each modular coordinate by at most two in cyclic distance. The full tagged cube of each safe root therefore lies in one cell, even when tags alter some of the fixed outside bits.

## Gluing and concentration

In each cell independently choose a uniform cube isometry and place there the within-cell edges of the corresponding image of \(H\). Omit all edges crossing between cells. Any full square would be connected by its four retained sides inside a single cell and give a full square of that image. Hence the result is square-free.

Fix a face, a tagged tuple, and an arbitrary event of labelled patterns. For safe roots the expectation of the pattern indicator is the input probability of this event under \(\pi_k(H)\): a uniform cube isometry randomizes the root and directions jointly. The face-normalized count over safe roots is a sum of independent contributions, one per cell, with each ranging over an interval of length at most the relative cell weight on the face. The squared lengths sum to at most the largest relative cell weight. Hoeffding therefore gives error greater than \(1/L\) with probability at most \(2\exp[-2/(L^2\max w)]\). Adding all unsafe roots changes the error by at most their fraction, uniformly over events.

There are at most \(3^n\) coordinate faces and \(n^k\) tagged tuples. There are \(2^{k2^{k-1}}\) possible patterns when \(k\ge1\). The logarithm of the number of all their events is at most \((\log 2)2^{k2^{k-1}}=n^{o(1)}\) for \(k\le\frac12\log_2 L\). The union bound over all these choices tends to zero. Taking all events gives precisely total variation.

## Conditioning on additional parity equations

The same realization works on every affine subspace obtained from a coordinate face with \(m\ge m_0\) free axes by imposing at most \(d\le m/64\) independent linear equations on its free bits. The ambient codimension may be as large as \(n-m+d\). For this strengthening include all these subspaces in the concentration union bound; there are at most \(2^{O(n^2)}\) affine subspaces in the entire cube.

Here is the Fourier estimate needed in place of the independent-bit product above. If \(s\) of the \(m\) coefficients in a weighted modular sum are nonzero modulo the odd prime \(p\), its character average on a binary affine subspace of codimension \(d\) is bounded in absolute value by
\[
 \cos(\pi/(2p))^{(s-2d)_+}.
\]
Take \(m-d\) systematic free input bits. The phase from the remaining bits has modulus one and its binary Walsh support lies in the span \(U\) of at most \(d\) forms. Cauchy and Parseval bound the squared absolute average by the squared Walsh mass in \(U\) of the product phase from the systematic bits. Its normalized squared Walsh coefficients are the law of independent indicator bits with success probabilities \(\sin^2(\pi c/p)\), for systematic coefficient \(c\). Conditional on an information set of \(U\) with at most \(d\) positions, membership forces the values of all remaining positions. There are at least \(s-2d\) nonzero coefficients among them. For each, either prescribed bit has probability at most \(\cos^2(\pi/(2p))\). This proves the bound and includes affine offsets.

For every nonzero projected frequency above, \(s\ge m/16\), so \(s-2d\ge m/32\). For one modular coordinate \(s=m\). Both inversion estimates thus retain their exponential decay with a changed absolute constant. The cell mass is still \(o(n^{-10})\), and the unsafe fraction is still \(o(1)\). These bounds also justify simultaneous matching of every tagged motif law on all such affine subspaces. The additional equations act only on the sampling of roots; the tagged cube at a root can involve any directions in the ambient cube.

## Why a restriction alone need not reduce vacancies

The paired quadratic construction in [Quadratic vacancy equality](quadratic_vacancy_equality.md) has edge density exactly one half and vacancy tending to \(1/8\). Applying the theorem produces a square-free sequence in which **every** coordinate restriction with at least \(m_0\) free coordinates has both density \(1/2+o(1)\) and vacancy \(1/8+o(1)\), including every individual choice of free directional pair for the latter statistic. In particular, the positive vacancy persists everywhere in this range for a concrete sequence.

More generally, apply the same construction to any proposed sequence of unrestricted near-maximizers. Every admissible coordinate restriction of the new sequence inherits the two global statistics of its source up to \(o(1)\). Thus the fixed-shell overlap and entropy conditions on superhalf graphs do not, by themselves, distinguish these restrictions by a smaller vacancy. This does not preclude restrictions below the stated scale or additional edits after restriction. Small vacancy at preserved near-maximal density remains the open obligation.

The cell method has a lower scale constraint of its own. On a fixed \(m\)-face, let \(C(X)\) be the cell of a uniform root. In bits,
\[
 H(C(X))\ \le\ \sum_{i\in F}H(C(X)\mid X_{F\setminus\{i\}})
   \ =\ \sum_{i\in F}\Pr\{C(X)\ne C(X+e_i)\}.
\]
The inequality is the chain rule for the independent input bits: \(I(C;X_i\mid X_{<i})\le I(C;X_i\mid X_{\ne i})\), since the first conditional entropy of \(X_i\) is one in either case and its conditional entropy given \(C\) can only decrease. Determinism of \(C\) gives the displayed equality. In particular, if each cell has relative mass at most \(n^{-c}\) on this face, then its average boundary-edge fraction is at least \(c\log_2(n)/m\). A proof requiring both that mass bound and vanishing boundary loss must use \(m/\log n\to\infty\). This constrains the partition argument; it is not a lower bound for arbitrary square-free graph constructions.

The accompanying finite replay checks the binary-column subspace bound, puncturing and the adaptive frequency projection, the point-mass and box bounds by exact integer arithmetic modulo three, and an actual square-free gluing with tagged safe-root readback. Run `node coordinate_face_homogenization.js` and compare standard output with the JSON.
