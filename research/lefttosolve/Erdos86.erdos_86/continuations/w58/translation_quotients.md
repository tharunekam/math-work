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

## A half-density test using four simultaneous flips

Label \(n=2^r\) axes bijectively by \(\mathbb F_2^r\), \(r\ge3\). For an affine two-plane \(P\) in the label space let \(\tau_P=\sum_{j\in P} e_j\) denote the flip of all four corresponding host bits. With \(f_i(x)=1_H(x,x+e_i)\) and \(x\) uniform on the cube, let \(D_0\) be the mean disagreement between \(f_i(x)\) and \(f_i(x+\tau_P)\) for a uniform pair \((i,P)\) with \(i\notin P\). Define \(D_1\) in the same way with \(i\in P\).

For every \(3\le s\le r\), set \(L_s=2^s-s-2\). Then
\[
p\le\frac{1+\beta_s}{2}+L_sD_0,\qquad
0\le p-\frac{D_1}{2}\le\beta_s+\frac94L_sD_0 .
\]
Thus \(D_0\to0\) under any sequence of axis labellings implies \(\limsup p\le1/2\). In addition, a random through-axis plane then has vanishing probability of retaining the tested edge at both ends of the four-bit translate. At density tending to one half, \(D_1\to1\).

The relation \(p=D_1/2\) is sharp for every limiting \(D_1\in[0,1]\). Choose \(k\) of the \(n\) directions and retain in each selected direction \(i\) exactly the edges whose bits off \(i\) have odd parity. Other rows are empty. Two selected rows switch across one another, so every square misses an edge. Four-coordinate flips avoiding \(i\) preserve that row, while a through-axis four-flip toggles it. Thus \(D_0=0,\ D_1=k/n,\ p=k/(2n)\) exactly.

First suppose \(r=s\), write \(m=2^s\), and use the code
\[
K=\{z:\ |z|\text{ is even},\ \sum_{j:z_j=1}j=0\},\qquad
K_i=\{z\in K:z_i=0\}.
\]
The quotient displacement map is bijective on the \(m\) axes. A \(K\)-invariant square-free graph therefore has density at most \(\beta_s\) by the representative argument with no choices. The index of \(K_i\) in \(K\) is two, since every affine plane through \(i\) supplies a codeword with \(i\)-th bit one.

Fix \(i\) and consider an orbit of \(i\)-edges under \(K\), using the even endpoint to identify its group action. Its two \(K_i\)-halves have retained fractions \(a,b\). Let \(d=a(1-a)+b(1-b)\) be the within-half disagreement under a uniform \(K_i\) shift. The mismatch under a uniform shift from \(K\setminus K_i\) is \(d'=a+b-2ab\). Include the entire orbit in the core if \(\min(a,b)>3/4\). This \(K\)-invariant core is square-free, since the overall density on each included orbit exceeds \(3/4\). On a discarded orbit choose \(a\le 3/4\). Then \(a/2\le2a(1-a)\), giving
\[
 (a+b)/2\le1/2+2d,\qquad (a+b)/2-d'/2=ab\le4d .
\]
On an included orbit both left sides are at most one. Averaging, if \(c\le\beta_s\) is the core density, \(d_0\) is the mean within-half disagreement and \(d_1'\) is the mean opposite-half disagreement, then \(p\le(1+c)/2+2d_0\) and \(p-d_1'/2\le c+4d_0\).

To bound \(d_0\), translate the label \(i\) to the all-ones word. Among the remaining \(m-1\) labels keep the affine basis consisting of zero and the \(s\) unit vectors. For each remaining label \(u\not=i\) of weight at least two, take the plane \(\{0,e_j,u+e_j,u\}\), where \(e_j\) uses the lowest nonzero bit of \(u\). Every plane avoids the marked label. Ordered by weight, its largest term \(u\) occurs for the first time in its own relation. The \(m-s-2\) relations are independent. They span \(K_i\) because the affine basis gives the \(s+1\) independent parity and syndrome checks on the \(m-1\) unmarked columns.

A uniform element of \(K_i\) is a sum of a uniform subset of this basis. Translation invariance of the uniform vertex distribution and the triangle inequality bound its mean disagreement by one half the sum of the basis-plane disagreements. Randomize the basis by affine relabellings fixing \(i\); the stabilizer is transitive on the two-planes avoiding \(i\). Indeed, take a point on each plane and a basis for its direction space; adjoining \(i\) gives two affine-independent four-point frames, each extendible to a full affine basis. Averaging over \(i\) yields \(d_0\le L_sD_0/2\).

For every through-axis plane \(P\), adding a uniform element of \(K_i\) to \(\tau_P\) gives a uniform opposite-half shift. The triangle inequality consequently gives \(|d_1'-D_1|\le d_0\). Also \(p-D_1/2\) is exactly the probability that both translated indicators equal one. These facts give both displayed bounds.

For \(r>s\), apply the \(s\)-dimensional label argument on a uniformly chosen affine \(s\)-flat of axes, freezing all other host coordinates uniformly. Its expected edge density is \(p\). In this sampling the embedded ordered pairs \((i,P)\) are uniform in the respective through-axis and transverse classes by affine transitivity. Hence the same two inequalities hold for every allowed \(s\) at once. First hold \(s\) fixed while \(r\to\infty\), then let \(s\to\infty\) and use \(\beta_s\to0\). This order of limits requires no rate for \(D_0\to0\).

## Fourier interpretation of the four-flip test

For each uniformly marked row \(i\), sample a frequency \(T\subseteq[n]\) with probability \(\widehat F_i(T)^2\). Regard its incidence vector as a Boolean function on the labels \(\mathbb F_2^r\). Then \(D_0\to0\) is equivalent to the **mean relative Hamming distance** of this function from the nearest affine Boolean function tending to zero. The affine function may vary with the frequency and row.

Indeed the disagreement under a particular plane is precisely the Fourier probability of \(|T\cap P|\) odd. For fixed \(T\), let \(g(j)=(-1)^{1_T(j)}\) and let \(\delta\) be the probability of a negative product at \(x,x+h,x+k,x+h+k\), with the three variables independently uniform on the label group. Expanding in normalized Walsh characters gives \(1-2\delta=\sum_\xi\widehat g(\xi)^4\). The nearest affine distance is \(d=(1-\max_\xi|\widehat g(\xi)|)/2\). Parseval gives \(d\le\delta\); a union bound against a nearest affine sign gives \(\delta\le4d\). Degenerate ordered quadruples have probability at most \(3/2^r\), and a nondegenerate uniform plane contains \(i\) with probability \(4/2^r\). Conditioning on a transverse plane changes the negative-product probability by at most \(7/2^r\). Average these estimates over the spectral sample. The criterion permits positive Fourier mass at large ordinary support sizes, including supports close to an affine hyperplane.

## A shared parity dictionary with arbitrary column labels

The affine-plane test also applies when the axis labels need not cover their label space. Give the \(n\) axes arbitrary labels \(a_j\in V=\mathbb F_2^r\), with \(q=2^r\). For each row \(i\) and each sampled Walsh frequency \(T\) of that row, choose an affine Boolean function \(\ell_{i,T}\) on \(V\). Define
\[
 e_{ij}=\Pr_T\bigl(1_T(j)\ne\ell_{i,T}(a_j)\bigr),\qquad
 e=n^{-2}\sum_{i,j}e_{ij}.
\]
These data allow a different choice of affine function for every frequency of every row. For \(\eta>0\) let \(I=\{i:p_i\ge1/2+\eta\}\), \(A=\{a_i:i\in I\}\) and \(h=|A|\). Given \(3\le s\le r\), put
\[
 \gamma=(h/q)^{2^s}-(2^s-1)/q .
\]
Whenever \(\gamma>0\),
\[
 \eta\le\beta_s/2+4L_s\,n^2 e/(q^2\gamma).             \tag{1}
\]
In particular, if \(q=O(n)\) and \(e=o(1)\), the number of distinct labels on directions of density at least \(1/2+\eta\) is \(o(n)\). A uniformly bounded column multiplicity then implies \(\limsup p\le1/2\).

To prove (1), fix one high direction for each label in \(A\). Choose a uniform affine map \(f:\mathbb F_2^s\to V\), meaning that its translation and its \(s\) increments are independent uniforms. Its range lies in \(A\) with probability at least \((h/q)^{2^s}\). Indeed for a subset of density \(\alpha\), the corresponding probability for \(s+1\) is the average \(s\)-dimensional probability for \(A\cap(A+t)\). Induction, Jensen and the mean intersection density \(\alpha^2\) prove the claim, starting with \(s=0\). The chance of a noninjective linear part is at most \((2^s-1)/q\) by a union bound over its possible nonzero kernel vectors.

Condition on injectivity and range in \(A\). Any two distinct positions have independent uniform images before conditioning, so any specified image pair has conditional probability at most \(1/(q^2\gamma)\). Use the high representative axes of these images and freeze the remaining host bits at random. A predicted affine function sums to zero modulo two on each image plane. A true row's plane test can therefore fail only when at least one of its four target bits disagrees with its prediction. The marked row is outside that plane. The above two-position bound gives expected transverse disagreement at most \(4n^2 e/(q^2\gamma)\), using the original Walsh distribution and averaging over the frozen bits. The sampled graph has expected density at least \(1/2+\eta\). Applying the finite plane test in dimension \(2^s\) proves (1). If \(h\ge c n\) and \(q\le Cn\), fix \(s\) with \(\beta_s/2<\eta\). Then \(q\to\infty\), \(\gamma\) is bounded below, and (1) precludes \(e\to0\).

There is a complementary necessary condition on the repeated labels. Write \(I_v=\{i\in I:a_i=v\}\). When \(|I_v|\ge2^s\), inject \(2^s\) randomly labelled axes into \(I_v\). All predicted functions are constant on this set. The same four-error argument, now with uniform distinct positions in \(I_v\), gives
\[
 (\eta-\beta_s/2)|I_v|(|I_v|-1)
 \ \le\ 4L_s\sum_{\substack{i,j\in I_v\\i\ne j}} e_{ij}.      \tag{2}
\]
For fixed \(s\) with \(\beta_s/2<\eta\), (2) implies \(\sum_v |I_v|^2=o(n^2)\) whenever \(e=o(1)\); classes of size below \(2^s\) contribute only \(O_s(n)\). Therefore, if the high axes have positive density while the rank and prediction conditions hold, they must be spread over a diverging but sublinear number of occupied column labels, with no individual label carrying a positive fraction of all axes.

## Exact finite replay

Run `node translation_quotients.js` and compare stdout with `translation_quotients.json`. The replay enumerates every equal-increment-square-free table through \(r=2\), all square-free graphs through \(Q_3\), and every even-translation subgroup in those cubes. It tests thresholding, counts the lost mass in integers, checks every representative choice and its exact average, verifies the weighted Cauchy inequality above, and compares invariant graphs with their occupied quotient cells. The \(4\times4\) maximum is twelve occupied cells, attained by eight labelled tables. The asymptotic step uses the cited density theorem.

The same replay constructs and spans every transverse code basis for 4, 8 and 16 labelled axes, checks the affine-distance identity for all 256 truth tables on eight labels, and directly tests orbit, plane and Fourier formulas on 377 square-free eight-cubes. The corpus includes every phase pattern of a parity-row family and 120 deterministic greedy maximal graphs.
