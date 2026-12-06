# Translation quotients and density on the four-letter cube

Let \(H\) be a square-free spanning subgraph of \(Q_n\), \(n\ge1\), with edge density \(p\). Let \(K\) be a subspace of the even translations, and let \(V\) be the quotient of the even shore by \(K\), of size \(q=2^r\). Identify the odd shore quotient with \(V\) by translation by \(e_1\). Direction \(i\) has quotient displacement \(a_i=e_i+e_1+K\). Write \(g_a=\#\{i:a_i=a\}\).

Write \(\beta_r\) for the largest density of a subset of \(V\times V\) containing no four points
\[
(x,y),\quad (x+d,y),\quad (x,y+d),\quad (x+d,y+d),\qquad d\ne0.
\]
Set \(\beta_0=1\). If \(H\) is invariant under \(K\), then
\[
p\le\min\{q/n,\sqrt{q\beta_r/n}\}.
\]
In particular **every square-free sequence with a fixed positive density has even-translation stabilizer of index \(\omega(n)\)** in its even shore. This condition applies to density below as well as above one half.

## The finite estimate

For a quotient pair \((x,y)\) with \(x+y=a\), a retained axis between the two cosets specifies an entire \(K\)-orbit of edges. At most one such axis can occur. Indeed, if both \(i,j\) occurred then \(e_i+e_j\in K\), and translating the two retained edges from one even endpoint by \(e_i+e_j\) gives the other two edges of a full square. Let \(s_a\) be the number of occupied pairs of displacement \(a\). Then \(s_a\le q\) and \(\sum_a s_a=nq p\), since each occupied pair represents \(|K|\) edges and a shore has \(q|K|\) vertices. Also \(\sum_a s_a\le q^2\).

Independently choose one representative axis among the \(g_a\) labels for each nonempty displacement class. Keep only quotient pairs occupied by their class representative. The resulting set has at most \(q^2\beta_r\) cells. A forbidden square of increment \(d\ne0\) would use exactly two different displacements \(a=x+y\) and \(a+d\). Its parallel edges would have the same chosen labels \(i,j\) respectively. Starting at any even representative of \(x\), these four occupied cells then read back to a full \(ij\)-square in \(H\), since \(i,j\) together translate the even coset by \(a_i+a_j=d\).

Taking expectations and applying Cauchy–Schwarz yields the stronger finite estimate
\[
\sum_{a:g_a>0}s_a/g_a\le q^2\beta_r,\qquad
(nqp)^2\le q^2\beta_r\sum_a g_a s_a\le q^3 n\beta_r .
\]
No independence between occupied cells was used. After choosing a basis of \(V\), identify \(V\times V\) with words of length \(r\) on the four-letter alphabet \(\mathbb F_2^2\). A combinatorial line gives exactly four cells of the forbidden form, with \(d\) the indicator of the nonempty moving coordinate set. The density Hales–Jewett theorem therefore gives \(\beta_r\to0\). If \(p\) stays bounded below, \(q\ge np\to\infty\); the finite estimate precludes a subsequence with bounded \(q/n\). [D. H. J. Polymath, Theorem 1.4, *Annals of Mathematics* 175 (2012)](https://annals.math.princeton.edu/wp-content/uploads/annals-v175-n3-p06-p.pdf).

## Approximate translation symmetry and Fourier mass

For an arbitrary square-free \(H\), normalize the average disagreement by
\[
\Delta_K=\mathbb E_{e,\,z\in K}\big|1_H(e)-1_H(e+z)\big|
\]
with \(e\) uniform among undirected cube edges. Form \(H_K\) by retaining an entire \(K\)-orbit exactly when its occupied fraction exceeds \(3/4\). This graph is square-free. If all four edges of a square belonged to \(H_K\), a uniform \(z\in K\) would leave each translated edge missing from \(H\) with probability strictly below \(1/4\); a union bound would give a translate with all four retained.

An orbit occupied to fraction \(u\) contributes \(2u(1-u)\) to the mean disagreement before weighting by its proportion of edges. On discarded orbits \(u\le2[2u(1-u)]\), and filling the remaining orbits can only increase their retained count. Consequently
\[
p\le2\Delta_K+\min\{q/n,\sqrt{q\beta_r/n}\}.
\]
For the signed directional rows \(F_i(x)=2\,1_H(x,x+e_i)-1\), use Walsh coefficients normalized by uniform probability on the full vertex cube. Orthogonality of characters gives
\[
2\Delta_K=\frac1n\sum_{i=1}^n\sum_{\xi\notin K^\perp}\widehat F_i(\xi)^2 .
\]
Thus along any square-free sequence with \(q=O(n)\), the average Fourier mass outside \(K^\perp\) is at least \(p-o(1)\), uniformly over the choice of \(K\). For the uniform error, split \(q\le\sqrt n\) (use \(q/n\)) from \(q>\sqrt n\) (then \(r\to\infty\)). Every subspace of characters of size \(O(n)\) can first be enlarged by the all-ones character, losing at most a factor of two in its cardinality. Its annihilator is then an even-translation subspace, and the same lower bound holds outside the original character subspace.

## Four-direction periods on dense rows

Fix \(\eta>0\). In any sequence of \(K\)-invariant square-free graphs let \(I\) be a set of \(m\to\infty\) directions, each having retained density at least \(\eta\). Then
\[
 \#\{(i,j,k,l)\in I^4:e_i+e_j+e_k+e_l\in K\}=o_\eta(m^3).
\]
The little-oh is uniform over the graphs and subspaces. It permits repeated indices. Equivalently, a uniformly chosen triple of high-density directions has probability tending to zero of completing to an exact four-direction period with any high-density fourth direction.

To see why, first fix a subset \(J\subseteq I\) and freeze all host axes outside \(J\) uniformly. The graph on each resulting face is invariant under the even translations in \(K\) supported on \(J\). The index of that subgroup in the face's even shore is the size \(q_J\) of the affine span of \(\{a_j:j\in J\}\), since even differences within those directions generate exactly the span of \(a_j+a_{j_0}\). Averaging the finite estimate over the outside coordinates gives the same upper bound for the mean of the original \(J\)-direction densities. In particular there is no sequence with \(|J|\to\infty\) and \(q_J=O(|J|)\).

Each displacement has at most \(1/\eta\) labels from \(I\), since their retention densities sum to at most one. Write \(A=\{a_i:i\in I\}\). A violation of the asserted count along a subsequence would therefore yield \(\gg_\eta |A|^3\) ordered additive quadruples in \(A\), with a constant also depending on the size of the violation. The Balog–Szemerédi–Gowers theorem then gives a subset \(A'\) of positive relative size with bounded doubling. Freiman's theorem in \(\mathbb F_2^r\) puts \(A'\) inside a subspace of size \(O(|A'|)\), with the constant depending only on the doubling bound. Choose one representative in \(I\) for each label in \(A'\). These directions form a growing \(J\) with \(q_J=O(|J|)\), the contradiction above. [Reiher and Schoen, *Note on the theorem of Balog, Szemerédi, and Gowers*](https://doi.org/10.1007/s00493-024-00092-5). [Green and Tao, *Freiman's theorem in finite fields via extremal set theory*](https://arxiv.org/abs/math/0703668).

## Exact finite replay

Run `node translation_quotients.js` and compare stdout with `translation_quotients.json`. The replay enumerates every equal-increment-square-free table through \(r=2\), all square-free graphs through \(Q_3\), and every even-translation subgroup in those cubes. It tests thresholding, counts the lost mass in integers, checks every representative choice and its exact average, verifies the weighted Cauchy inequality above, and compares invariant graphs with their occupied quotient cells. The \(4\times4\) maximum is twelve occupied cells, attained by eight labelled tables. The asymptotic step uses the cited density theorem.
