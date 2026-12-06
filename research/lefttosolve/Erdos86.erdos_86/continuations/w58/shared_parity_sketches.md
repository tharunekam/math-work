# A shared linear sketch and private row probes

Let \(H_n\subseteq Q_n\) be square-free, and let \(f_i(x)\) indicate the retained direction-\(i\) edge at \(x\). Suppose there is a common binary linear map \(C:\mathbb F_2^n\to\mathbb F_2^r\) with \(2^r\le C_0 n\), for a constant \(C_0\). For each direction \(i\), allow a linear map \(B_i:\mathbb F_2^n\to\mathbb F_2^t\) for a fixed \(t\), and any Boolean readout \(G_i\). All maps and readouts may vary with \(n\), and the private maps may be different for every row. If
\[
 \frac1n\sum_i\Pr_x\{f_i(x)\ne G_i(Cx,B_ix)\}=o(1),
\]
then the edge density is at most \(1/2+o(1)\). The conclusion also holds if the predictors are specified only at the even endpoints of their edges. The case of \(t=1\) follows directly from the two-halves core construction in *translation_quotients.md*. The argument below treats every fixed \(t\).

For the even-endpoint version, extend the predictor to an odd vertex \(x\) using \(x+e_i\). The extension is still a Boolean readout of the common map augmented by the parity bit and of \(B_i x\). Its error on uniform vertices equals its error on the even shore. For a predictor already defined at all vertices, one may use its values on the even shore in this way, with error at most twice its original error. Include parity as a common probe from now on.

## Multiplicities of the common direction labels

If the conclusion fails, take a subsequence with constants \(\eta,c>0\) and at least \(cn\) directions of density \(p_i\ge1/2+\eta\) whose individual approximation errors are at most \(\gamma_n\to0\). This follows by averaging the densities and discarding rows with error larger than the square root of the mean error.

There is a uniform bound, depending only on \(\eta,t\), on how many of these directions share the same column \(C e_j\). For an earlier chosen row \(i\), translations of its predictor in directions \(j\) from that column have at most \(2^t\) distinct values as functions, determined by \(B_i e_j\). Two true translates in the same class differ on at most \(2\gamma_n\) of the vertices. Choose \(k\) with \(2k\eta>1\). If the column contained at least \(1+2^t+\cdots+(2^t)^k\) good directions, successive pigeonholing would yield \(i_1,\ldots,i_k,u\) such that each later translation agrees with the \(u\)-translation in every earlier predictor. The ordered matching inequality would then give \(2k\eta\le1+2\binom{k}{2}\gamma_n\), a contradiction for large \(n\). This use of the exact cube geometry is proved in [ordered_rows.md](ordered_rows.md).

## Removing common private information

Let \(K=\ker C\), a subspace of the even shore, and put \(U_i\le K^*\) equal to the span of the restrictions of row \(i\)'s private linear probes to \(K\). On a fixed even coset \(x+K\), the predictor depends only on the evaluation of \(U_i\) on the translation, with an arbitrary coset-dependent offset and readout.

Pass to subsequences as necessary. Suppose a positive fraction of ordered pairs in the current set of good rows have \(U_i\cap U_j\ne0\). For nonzero \(\lambda\in K^*\), write \(m_\lambda=\#\{i:\lambda\in U_i\}\). If there are \(M\) rows, then \(\sum_{\lambda\ne0}m_\lambda\le(2^t-1)M\), while \(\sum_{\lambda\ne0}m_\lambda^2\gg M^2\). Some \(\lambda\) therefore occurs in a positive fraction of the rows. Extend it linearly to the host cube, adjoin it to \(C\), and restrict attention to those rows. On the new kernel the dimension of every remaining private span has dropped by one. The number of common outputs has grown by at most a factor of two. Existing predictors and their errors remain available.

After at most \(t\) such steps we have \(M\gg n\) good directions for which \(o(M^2)\) ordered pairs have intersecting nonzero private information. This also covers termination with private spans zero. The implicit constants can depend on the subsequence; they are fixed there. The index \(q\) of the final \(K\) in the even shore still satisfies \(q=O(n)\). Adding common probes only refines the original column partition. Choose one direction per remaining distinct common column. There are still \(\gg n\) directions, and their bad pairs still number \(o(n^2)\). In particular \(q\gg n\) as well.

## A repeated square in the quotient

Identify each quotient shore with \(V\cong\mathbb F_2^{\log_2q}\) as in [translation_quotients.md](translation_quotients.md). Distinct chosen directions have distinct displacements \(a_i\), differing from their common columns only by the fixed choice of odd origin. At the pair \((u,u+a_i)\), use the even coset \(u\). Call this cell occupied if the true \(i\)-row mean there exceeds \(1/2+\eta/2\) and the local predictor error is less than \(\eta^2/64\). Each chosen row has at least a fixed positive fraction of occupied cells for large \(n\). Indeed its global mean is at least \(1/2+\eta\), while the fraction of cells discarded for predictor error is \(o(1)\) uniformly over the good rows. The resulting table \(S\subseteq V^2\) has density bounded below by a constant \(\delta>0\).

There are \(\gg_\delta q^3\) triples \((u,v,d)\) with \(d\ne0\) whose four equal-increment cells belong to \(S\). To see this, fix \(s\) with \(\beta_s<\delta/2\), where \(\beta_s\) is the table extremum from *translation_quotients.md*. Sample a uniform linear embedding \(L:\mathbb F_2^s\hookrightarrow V\) and two independent uniform translates for the row and column coordinates. The expected density on this table copy is at least \(\delta\), so with probability at least \(\delta/2\) its density exceeds \(\delta/2\). Each such copy contains a full equal-increment square. Every fixed ordered square template in the small table maps to a uniform triple \((u,v,d)\) with \(d\ne0\). Summing the probabilities over at most \(2^{3s}\) templates proves the claim by a union bound. This is the sole asymptotic use of the density Hales–Jewett theorem.

An ordered pair of directions can account for only \(q\) triples: the first displacement fixes \(u+v\) and the pair fixes \(d\). Since \(q\asymp n\), the bad pairs account for \(o(q^3)\) triples. Choose a fully occupied square using a good pair \(i,j\), so \(U_i\cap U_j=0\). Starting at an even representative of its first even coset, consider all translates of its geometric \(ij\)-square by one common uniform \(z\in K\).

On these translates the two \(i\)-predictors are functions of the same uniform \(U_i\)-evaluation, each with mean greater than \(1/2+\eta/2-\eta^2/64\). Their simultaneous acceptance therefore has probability at least \(\eta-2\eta^2/64\); this argument permits arbitrary fixed shifts between the two inputs. The analogous assertion holds for direction \(j\). The \(U_i\)- and \(U_j\)-evaluations are independent: any independent bases for the two spaces concatenate to an independent set of functionals on \(K\), so the joint evaluation is uniform on the full product. All four predictors thus accept with probability at least \((\eta-2\eta^2/64)^2\). The sum of the four true-row error probabilities is less than \(\eta^2/16\), strictly smaller. Some actual translated square has all four edges, contrary to the hypothesis.

The last step only needs a linear number of distinct high displacements and a vanishing fraction of private spaces with nonzero pairwise intersection on them. When those two properties are supplied directly, the private dimensions can be unbounded. Bounded private dimension supplies them via the two previous arguments.

Run `node shared_parity_sketches.js` and compare stdout with `shared_parity_sketches.json`. The checks cover all pairs of subspaces in \(\mathbb F_2^4\), the simultaneous acceptance bound with two two-dimensional private spaces, and all affine maps \(\mathbb F_2^3\to\mathbb F_2^4\) and candidate image sets. This is a mathematical reduction with finite checks; the sketch bound assumes bounded private dimension. The next result applies to every square-free graph.

## An unconditional obstruction from opposite edge pairs

Let \(n=2^r\) and identify the axes with \(V=\mathbb F_2^r\) by any bijection. Write \(E\) for the even shore of the cube. The map \(\sigma:E\to V\) sums the labels of the nonzero coordinates. It is onto because the sums of two distinct labels give every nonzero element of \(V\). Every fiber is a coset of \(K=\ker\sigma\). Let \(f_i(x)\) indicate the edge in direction \(i\) at the even vertex \(x\), and let \(p\) be the mean over \(i,x\). For \(i\ne j\) put
\[
 g_{ij}(x)=f_i(x) f_i(x+e_i+e_j),\qquad
 A_{ij}(u)=\mathbb E[g_{ij}(x)\mid \sigma(x)=u],\qquad
 R=\mathbb E_{i\ne j,u} A_{ij}(u)A_{ji}(u).
\]
Here \(i,j\) are ordered and distinct, and all finite averages are uniform. The two functions \(g_{ij},g_{ji}\) indicate the two possible fully retained parallel pairs on the same square. Their pointwise product vanishes in every square-free graph.

**Finite lower bound.** Let \(h_i(u)=\mathbb E[f_i\mid\sigma=u]\). For \(0<\theta<1/2\), let \(\delta\) be the density of the table
\[
 S_\theta=\{(u,v)\in V^2:h_{u+v}(u)>1/2+\theta\}.
\]
For any \(1\le s\le r\), put \(k=2^s\) and let \(\beta_s\) be the maximum density of a subset of \((\mathbb F_2^s)^2\) with no four points \((a,b),(a+d,b),(a,b+d),(a+d,b+d)\) for \(d\ne0\). Then
\[
 \delta\ge\frac{p-1/2-\theta}{1/2-\theta},
 \qquad R\ge\frac{16\theta^2}{k^2(k-1)}
                 \frac{(\delta-\beta_s)_+}{1-\beta_s}.
\]
The first bound follows by bounding the mean on \(S_\theta\) by one and on its complement by \(1/2+\theta\). For the second, take a uniform injective linear map \(L:\mathbb F_2^s\to V\) and independent uniform shifts \(u_0,v_0\). The restriction along \((a,b)\mapsto(u_0+La,v_0+Lb)\) has expected density \(\delta\). With probability at least \((\delta-\beta_s)_+/(1-\beta_s)\) it contains a rectangle of the stated kind. Each such rectangle gives four distinct ordered triples by choosing its starting corner. Each of the \(k^2(k-1)\) triples in the small table maps to a uniform triple \((u,v,d)\) with \(d\ne0\). On a full rectangle in \(S_\theta\), the four entries give both \(h_i(u),h_i(u+d)>1/2+\theta\) and \(h_j(u),h_j(u+d)>1/2+\theta\), for \(i=u+v,\ j=i+d\). Translation by \(e_i+e_j\) exchanges the two fibers, so the union bound gives \(A_{ij}(u),A_{ji}(u)>2\theta\). The map from triples to \((i,j,u)\) is bijective. Multiplying the bounds proves the claim.

In normalized Walsh coordinates on \(E\), orthogonal projection onto the \(\sigma\)-measurable functions retains precisely \(K^\perp\). Parseval and \(g_{ij}g_{ji}=0\) therefore give the exact identity
\[
 R=-\mathbb E_{i\ne j}\sum_{\chi\notin K^\perp}
                       \widehat g_{ij}(\chi)\widehat g_{ji}(\chi).
\]
In particular the mean squared variation of the distinction between the two parallel pairs inside the fibers,
\(\mathbb E_{i\ne j}\sum_{\chi\notin K^\perp}(\widehat g_{ij}(\chi)-\widehat g_{ji}(\chi))^2\),
is at least \(4R\). This follows term by term from \((a-b)^2+4ab=(a+b)^2\).

The density Hales–Jewett consequence \(\beta_s\to0\) is proved in the companion translation-quotient note. Thus any fixed positive excess \(p-1/2\ge\varepsilon\) forces \(R\ge c(\varepsilon)>0\) for every axis labelling when \(r\) is sufficiently large. In particular Erdős 86 is equivalent to the existence, in a cofinal sequence of power-of-two dimensions, of square-free graphs with densities within \(o(1)\) of the unrestricted optimum and labellings with \(R=o(1)\). For one implication use the bound and monotonicity of the optimal density under coordinate restriction. For the converse use the parity rows \(f_i(x)=\bigoplus_{j\ne i} x_j\), which have density \(1/2\) for \(n\ge2\) and satisfy \(g_{ij}=0\) for every pair. The existence of such near-optimal graphs is the remaining condition.

**Random labellings.** There is a more explicit lower bound for most labellings of a fixed graph. Put \(m_{ij}=\mathbb E_E g_{ij}\) and \(R_0=\mathbb E_{i\ne j}m_{ij}m_{ji}\). If \(p_i=\mathbb E_E f_i\), then \(m_{ij}\ge b_i=(2p_i-1)_+\). Consequently
\[
 R_0\ge (\mathbb E_i b_i)^2-\frac{\operatorname{Var}_i b_i}{n-1}
      \ge (2p-1)_+^2-\frac1{4(n-1)}.
\]
For a uniformly random bijective labelling and \(n\ge2\),
\[
 \mathbb E_{\mathrm{labelling}}|R-R_0|
       \le \frac{1}{4}\frac{2(n-1)}{\binom n{n/2}}.
\]
Indeed the \(n-1\) nontrivial syndrome characters are balanced coordinate masks. On the even shore a mask and its complement define the same character, giving \(\binom n{n/2}/2\) balanced characters. Permutations of the axes act transitively on them. A particular balanced character enters \(K^\perp\) with probability \(2(n-1)/\binom n{n/2}\), while every other nonconstant character has probability zero. The absolute change from \(m_{ij}m_{ji}\) is at most half the sum of the projected nonconstant Walsh energies of \(g_{ij}\) and \(g_{ji}\). Each indicator has variance at most \(1/4\). Averaging proves the bound. The arbitrary-labelling estimate above also covers the exceptional labellings.

**Dependence on the transverse direction.** Let \(a_{ij}=g_{ij}-\mathbb E[g_{ij}\mid\sigma]\), regarded as a vector in \(L^2(E)\), and \(\bar a_i=\mathbb E_{j\ne i}a_{ij}\). Put \(D=\mathbb E_{i\ne j}\|a_{ij}-\bar a_i\|^2\). Then
\[
 D\ge\left(R-\frac1{4(n-1)}\right)_+^2 .
\]
Indeed \(e=\mathbb E\|a_{ij}\|^2\le1/4\), \(\mathbb E\|\bar a_i\|^2\le e\), and the sum-of-vectors identity gives \(\mathbb E_{i\ne j}\langle\bar a_i,\bar a_j\rangle\ge-e/(n-1)\). The difference between this last inner product average and \(\mathbb E\langle a_{ij},a_{ji}\rangle=-R\) has magnitude at most \(2\sqrt{eD}\) by inserting \(\bar a_i,\bar a_j\) one at a time and applying Cauchy–Schwarz. It follows that for any fixed excess and every labelling, a common profile depending on \(i\) alone has a positive mean-square error in predicting the residual \(a_{ij}\). For comparison, dropping the projection gives the explicit upper bound \(D\le\mathbb E_{i,x} f_i(x)h_i'(x)(1-h_i'(x))\), where \(h_i'(x)=\mathbb E_{j\ne i}f_i(x+e_i+e_j)\). This is the variance of a binary random variable conditional on \(i,x\).

The replay checks the covariance, difference-energy, partner-variation and random-labelling bounds on 18 graphs of dimension eight. It enumerates all 40,320 labellings per graph, groups equal annihilators, and verifies 30,240 ordered-pair identities. There are 3,032 high rectangles at threshold \(9/16\) among the tested ordered triples.

## Arbitrary dimensions and common linear measurements

Let \(n\ge2\) be arbitrary and \(\sigma:E\to V\) any surjective linear map, with \(q=|V|\le Cn\) for a fixed \(C\). Pick a reference axis \(i_0\) and put \(a_i=\sigma(e_i+e_{i_0})\). Two axes \(i,j\) in the same label class \(J\) have \(\sigma(e_i+e_j)=0\). In addition to the uniform-pair average \(R\), set
\[
 R_{\mathrm{same}}=\frac1n\sum_J\frac1{|J|}
    \sum_{\substack{i,j\in J\\i\ne j}}\mathbb E_u A_{ij}(u)A_{ji}(u).
\]
This samples an axis uniformly and a second axis uniformly in its label class, with zero contribution on a repeated axis. Both \(R\) and \(R_{\mathrm{same}}\) are nonnegative.

For each fixed \(\varepsilon>0\) with \(p\ge1/2+\varepsilon\), one has
\[
 \max(R,R_{\mathrm{same}})\ge c(\varepsilon,C)>0
\]
in all sufficiently large dimensions, for **every** such \(\sigma\). To see this, take \(H=\{i:p_i\ge1/2+\varepsilon/2\}\), so \(|H|\ge\varepsilon n\), and write \(l\) for the number of its distinct labels. Let \(b_i(u)=(2h_i(u)-1)_+\). In a single label class, translation by \(e_i+e_j\) preserves each fiber, so \(A_{ij}(u)\ge b_i(u)\). Retain only pairs in \(H\), expand their sum inside each class and use \(b_i^2\le1\). The diagonal cost divided by \(|J|\) is at most one per represented class. Weighted Cauchy–Schwarz, using \(\sum_J|J|\le n\), then gives
\[
 R_{\mathrm{same}}\ge
 \left(\frac1n\sum_{i\in H}\mathbb E_u b_i(u)\right)^2-\frac{l}{n}
 \ge\varepsilon^4-\frac{l}{n}.
\]
If \(l<\varepsilon^4n/2\), this proves the claim. Otherwise take one high representative for each of the \(l\) labels. Form a table on \(V^2\) by using its representative at displacement \(u+v\), leaving other displacements empty. For each selected row, a fraction at least \(\varepsilon/2\) of its conditional means exceed \(1/2+\varepsilon/4\). Hence the table has density \(\delta\ge l\varepsilon/(2q)\ge\varepsilon^5/(4C)\). The translated common-injection argument above applies with \(\theta=\varepsilon/4\). Each counted triple in the full table gives a distinct \((i,j,u)\) of the original graph. There are \(q^2(q-1)\) possible table triples and \(qn(n-1)\) possible original triples, so its lower bound for \(R\) acquires the factor \(q(q-1)/(n(n-1))\). This factor stays bounded below since \(q\ge l\ge\varepsilon^4n/2\). Take \(s\) with \(\beta_s<\varepsilon^5/(8C)\); for large \(n\) the required injection exists. This proves the uniform claim.

Consequently the half-density bound holds if all the opposite-pair flags can be predicted with vanishing maximum pair error by arbitrary functions of a shared linear measurement with at most \(Cn\) output values. It also suffices that their mean errors vanish under both sampling laws above. Indeed, writing \(a_{ij}=g_{ij}-A_{ij}\circ\sigma\), one has \(\mathbb E_u A_{ij}A_{ji}=-\langle a_{ij},a_{ji}\rangle\le(\|a_{ij}\|_2^2+\|a_{ji}\|_2^2)/2\). The conditional mean minimizes squared error against every function of \(\sigma\). Both ordered-pair measures are symmetric, and for a binary predictor its squared error equals the probability of a wrong answer. This statement concerns direct predictions of two parallel edges simultaneously. It imposes no condition on how the individual edge rows are computed.

The replay also tests 1,224 class-weighted inequalities, including constant, distinct, repeated and unbalanced labels.
