# Independent-copy rigidity at half density and positive vacancy

Let \(H_n\subset Q_n\) be square-free, with ordinary edge density \(p_n\to1/2\) and empty-square frequency \(\liminf v_n>0\). Take any number \(k_n\ge1\) of independent uniform cube-isometric copies. A Boolean rule \(f_i:\{0,1\}^{k_n}\to\{0,1\}\) in each output direction reads the copy bits at that edge. Direction weights \(\pi_i\) sum to one with \(\max\pi_i\to0\); ordinary uniform directions are included. Suppose a graph-specific edit of expected weighted edge mass \(o(1)\) makes the output square-free. Then its limiting upper edge density is at most \(1/2\). If the output density tends to \(1/2\), there is a fixed choice of copy index \(t_n\) at each dimension such that the expected weighted edge disagreement from that copy tends to zero. In particular the expected vacancy difference tends to zero. Both the number of copies and all the individual truth tables may vary without a complexity bound.

Here weighted density of the random output refers to expectation, and a random full-square statistic samples two independent directions, assigning zero to repeated directions. The analogous vacancy convention has the same \(o(1)\) diagonal error. A repair of weighted edge mass \(\eta\) covers at most \(4\eta\) full-square probability and alters vacancy by at most \(4\eta\), by inspection of the four marginals. The conclusion also applies when \(p_n\) approaches one half from below.

## The physical law and the transfer of a rare event

Write \(P_n\) for the labelled four-edge law on a random oriented input square. After taking a subsequence we may suppose \(P_n\to P\), where each marginal of \(P\) is uniform and \(P(1111)=0\). The limit has positive masses for \(0000\), all four weight-three columns, and either all single-edge columns or a full dihedral orbit of weight-two columns. In fact \(f_3\ge4p_n-2+2v_n\); and \(f_1+f_2\ge p_n/80\) by the nonempty five-cube argument in [the finite-copy proof](copy_aggregation_price.md). We may keep one of those three cases fixed along the subsequence. Let \(a>0\) bound the indicated masses away from zero.

We use the common finite restriction transfer established in [arbitrary-copy rigidity](arbitrary_copy_rigidity.md). In its fixed-law form, suppose \(P\) has side-versus-rest maximal correlation strictly below one; \(Q\) has the same one-side marginals and its support is contained in that of \(P\). Uniformly in the number of independent columns and the four Boolean rules, a vanishing full-acceptance probability under \(P\) implies the same under \(Q\). This also holds averaged over direction choices: a positive average under \(Q\) gives a positive proportion of individual tuples exceeding a fixed threshold. The repeated-direction probability is \(o(1)\), so both calculations may use independent directions without exclusions. For each physical side, two positive atoms with all other bits equal give the required correlation bound. In the single-edge case use that edge and zero; in the weight-two case use an orbit member omitting the selected side and the three-edge pattern obtained by adding it.

Here are details for the change of marginal bias, which matters when \(k_n\) grows rapidly. Couple one column \(X\sim P_n\) to \(Y\sim P\) so that \(\Pr[X\ne Y]\to0\), and repeat this coupling independently by column. Corresponding individual bits have binary marginal correlation \(\lambda_n\to1\), uniformly over the four positions; one can average the coupling over dihedral symmetries to make these four numbers identical. The maximal side-versus-rest correlations of the \(P_n\) are bounded by a common \(\rho<1\). Indeed two atoms in a single conditional side fiber, each of mass at least \(a/2\), contribute at least \(a/4\) to \(\mathbb E\operatorname{Var}(X_{\rm side}\mid X_{\rm rest})\).

Let \(T_s\) be the product noise operator for Bernoulli \(p_n\), multiplying a normalized Walsh coefficient on \(S\) by \(s^{|S|}\). In a four-factor \(P_n\) product, replacing the four factors by \(T_s f_i\) changes expectation by at most \(4\sup_{d\ge1}(1-s^d)\rho^d\). To see this, condition a single side on the other three. The normalized bit projects to a centered function of the remaining column with \(L^2\) norm at most \(\rho\); products over distinct supports stay orthogonal and gain a factor at most \(\rho^{|S|}\). Apply Cauchy--Schwarz against the bounded other three factors and telescope.

Set \(g_i(Y_{\rm side})=\mathbb E[T_s f_i(X_{\rm side})\mid Y_{\rm side}]\). Its uniform Walsh coefficients are \((s\lambda_n)^{|S|}\widehat f_i(S)\) in the corresponding normalized biased-to-uniform bases. Also
\[
 \mathbb E|T_sf_i(X_{\rm side})-g_i(Y_{\rm side})|^2
 \le(1-\lambda_n^2)\sup_{d\ge1}d s^{2d}.
\]
Choose \(s=s_n\uparrow1\) slowly enough that the right side goes to zero. The functions \(g_i\) preserve marginal means, take values in \([0,1]\), and have vanishing averaged full acceptance under the limiting physical law \(P\). Choose \(t_n\downarrow0\) so slowly that this full probability divided by \(t_n^4\) still tends to zero. The Boolean rules \(h_i=\mathbf1_{\{g_i\ge t_n\}}\) then have vanishing full probability and mean at least the original mean minus \(t_n\). Rounding first keeps the identity \(h_i^2=h_i\) available in a duplicated-input test.

We now prove the assertion at \(P\) for these Boolean rules, writing \(\mu_i=\mathbb E h_i\), \(\mu=\sum_i\pi_i\mu_i\), \(h=\sum_i\pi_i h_i\). Use the uniform characters \(\chi_S(x)=(-1)^{\sum_{s\in S}x_s}\). A *positive parity* is \((1-\chi_S)/2\) for nonempty \(S\). Below we work along any subsequence with \(\liminf\mu\ge1/2\); this suffices both for the upper bound and for rigidity. All \(o(1)\) terms are along that subsequence.

## Parallel weight-two columns

Take independent uniform words \(X,Y\) and put \(Z=X+Y\) over \(\mathbb F_2\). In each column duplicate \(X\) on the complementary pair of sides of an available parallel weight-two pattern, and put \(Y,Z\) on its occupied pair. Every column of this auxiliary law is empty, the specified two-edge pattern, or one of the available three-edge patterns. Its marginals are uniform. Transfer therefore gives
\[
 o(1)=\mathbb E_i\mathbb E[h(X)h_i(Y)h_i(Z)]
 =\sum_S \widehat h(S)\,\mathbb E_i\widehat h_i(S)^2 .
\]
Write \(n_2=\mathbb E_i\mu_i^2\ge\mu^2\). The constant contribution is \(\mu n_2\) and the remaining squared coefficient weights sum to \(\mu-n_2\). Any nonconstant coefficient of the \([0,1]\)-valued \(h\) has absolute value at most \(1/2\), by splitting a uniform character into its two equal halves. Hence \(o(1)\ge\mu n_2-(\mu-n_2)/2\), implying \(\mu\le1/2+o(1)\) since \(\mu>1/2\) would make \(\mu^3-(\mu-\mu^2)/2>0\). At equality \(n_2=1/4+o(1)\) and some nonconstant \(\widehat h(S)\le-1/2+o(1)\). Thus the mean Hamming error of the rows from the same positive parity is \(1/2+\widehat h(S)=o(1)\).

## Adjacent weight-two columns

Duplicate \(X\) on the two adjacent sides complementary to an available adjacent weight-two pattern, and put \(Y,Z\) on the remaining sides. Now each output direction uses \(X\) once. Set \(G(x,y)=\sum_i\pi_i h_i(x)h_i(y)\); transfer gives \(\mathbb E[G(X,Y)G(X,Z)]=o(1)\). Put \(A=G(X,Y)\), \(B=G(X,Z)\), \(C=h(X)\). Then \(A,B\le C\), and \(A+B-C\le\sqrt{AB}\). Since \(X,Y\) and \(X,Z\) are independent pairs,
\[
  2\mathbb E_i\mu_i^2-\mu=\mathbb E(A+B-C)\le o(1).
\]
Consequently \(\mu\le1/2+o(1)\). In the equality case \(\mu=1/2+o(1)\), \(\mathbb E_i(\mu_i-1/2)^2=o(1)\), and \(\mathbb E|A+B-C|=o(1)\) because its positive part is at most \(\sqrt{AB}\). It follows that \(\mathbb E[A(C-A)]=o(1)\). Under independent \(X,Y\), writing \(u_{ij}=\mathbb E[h_i(X)h_j(X)]\), this is
\[
 \mathbb E_{i,j}\big[u_{ij}(\mu_i-u_{ij})\big]=o(1).              \tag{1}
\]
Indeed the first term expands as \(\mathbb E_{i,j}u_{ij}\mu_i\), and the second as \(\mathbb E_{i,j}u_{ij}^2\).

Choose an index \(i_0\) where \(|\mu_{i_0}-1/2|=o(1)\) and the mean over \(j\) of the nonnegative integrand in (1) tends to zero; averaging supplies such a sequence. Put \(F=h_{i_0}\). For all but vanishing weight of \(j\), \(u_{i_0j}\) tends either to zero or to \(1/2\), in the sense that its distance to the two-point set tends to zero. With \(\mu_j\) near \(1/2\), the corresponding Hamming distance to \(1-F\) or \(F\) is small. Assign each row to its closer of these two classes. Their total within-class mean Hamming error tends to zero by boundedness.

For either class whose weight stays positive, restricting the sampled pair to that class costs only a fixed factor in the transferred full probability. Replacing both row rules by the class representative \(J=F\) or \(1-F\) costs \(o(1)\) by the uniform one-side marginals. Thus \(\mathbb E[J(X)J(Y)J(X+Y)]\to0\). Its Fourier expansion is \(\sum_S\widehat J(S)^3\). Because \(\mathbb E J=1/2+o(1)\), the constant contribution tends to \(1/8\) and the other squared coefficients sum to \(1/4+o(1)\). Therefore some nonconstant coefficient is \(-1/2+o(1)\), so \(J\) is close to a positive parity. The two complementary representatives cannot both have this property: a positive parity and the complement of a positive parity have Hamming distance one if their supports agree, and one half otherwise. After passing to subsequences of the two class masses, one class consequently has vanishing weight. Almost every row is close to a single common positive parity in average distance.

## Single-edge columns

The support now contains all eight odd columns. Take three independent uniform words \(X,Y,Z\), and put \(1+X+Y+Z\) on the fourth side, where \(1\) is the all-one word. Every column has odd parity. With \(a_S=\mathbb E_i\widehat h_i(S)^2\), pairing opposite sides and averaging independently over their direction rules gives
\[
  o(1)=\sum_S(-1)^{|S|}a_S^2 .
\]
The sign is the character of the added all-one word. We have \(a_\varnothing=\mathbb E_i\mu_i^2\ge\mu^2\), \(\sum_S a_S=\mu\). Hence the right side is at least \(a_\varnothing^2-(\mu-a_\varnothing)^2\), implying \(\mu\le1/2+o(1)\). At equality \(a_\varnothing=1/4+o(1)\) and \(\mu-a_\varnothing=1/4+o(1)\). Since \(\sum_{|S|\ {\rm odd}}a_S^2\le(\max_{|S|\ {\rm odd}}a_S)(\mu-a_\varnothing)\), there is one odd \(S\) with \(a_S=1/4+o(1)\). The absolute coefficient of any individual row on \(S\) is at most \(1/2\). Therefore the rows on average are close to either the positive parity on the common support \(S\) or its complement; choose their nearer sign separately.

## Returning to one positive input coordinate

In all three cases there is a common nonempty support \(S\) and the mean error to one of the two signs of its parity is \(o(1)\). The preceding cases may already fix the sign. On a pair of rows assigned the same sign, the four outputs of the exact parity rules are the sum modulo two of \(|S|\) independent physical columns, or the complement of this sum. For \(|S|\ge4\), the probability of **each** of the 16 four-bit targets is at least \(a^4\). Indeed the four weight-three vectors \(1+e_i\) are linearly independent over \(\mathbb F_2\), and any target is a sum of at most four of them. Pad with zeros. Conditional on the first \(|S|-4\) columns the same bound applies to the last four. For \(|S|=2,3\), the all-zero sum occurs with probability at least \(a^3\) using zeros, and the all-one sum occurs with probability at least \(a^3\) using two complementary columns and zeros. The positive two-edge orbit always contains a complementary pair, as do the single- and three-edge orbits together.

A sign class of weight at least one half contributes a positive mass of distinct direction pairs. The last bounds contradict the vanishing full probability when \(|S|\ge2\), even after the \(o(1)\) row errors. Thus \(|S|=1\) eventually along every purported counterexample subsequence. Negative rows of that one coordinate use the positive original vacancy, so their pair mass must go to zero. This proves mean agreement with one positive projection for the Boolean rules \(h_i\).

For the original functions, \(\mu_h\le1/2+o(1)\) gives the claimed upper bound since their mean is at most \(\mu_h+t_n\). At equality,
\[
 \mathbb E_i\mathbb E|h_i-g_i|
 \le \mu_h-\mu_g+2t_n=o(1).
\]
Hence \(g_i\) are also collectively close to the same coordinate on the uniform marginal. The corresponding coefficient of the average \(g_i\), in the normalized centered-bit basis \((2Y_t-1)\), tends to \(1/2\). By the one-coordinate transfer formula the coefficient of the average original rule in the standardized Bernoulli \(p_n\) basis also tends to \(1/2\). With both means tending to \(1/2\), this is equivalent to vanishing expected Hamming disagreement from \(X_t\). Finally the repair adds only \(o(1)\). The argument establishes stability for independent-copy edgewise aggregation; the unrestricted extremal conjecture also permits unrelated graph constructions.

## Consequence for a density-extremizing sequence

The maximal limiting square-free density is at least one half by the parity construction. On any density-extremizing sequence, independent-copy aggregation followed by an edit of vanishing expected edge mass cannot preserve limiting density and lower vacancy by a fixed positive amount. Such a decrease requires an input subsequence with vacancy bounded away from zero. If the limiting input density equals one half the theorem above applies, and if it exceeds one half the arbitrary-copy rigidity theorem applies. This statement allows arbitrary numbers of copies and separate rules in every direction.
