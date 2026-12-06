# Exact exchange when every square has its middle load

Let \(K\ge1\) and assign an integer \(c_e\in[0,K]\) to every edge of the Boolean cube \(Q_n\). Suppose that every geometric square \(S\) satisfies
\[
                         \sum_{e\in S} c_e=2K.                    \tag{1}
\]
Then there are \(K\) spanning subgraphs such that every square contains one, two or three edges in each graph and the number of graphs containing the physical edge \(e\) is \(c_e\). In \(n\ge3\) each output retains **exactly half of each direction**. Thus a particular ensemble of \(K\) input graphs satisfying (1) admits an exact reassignment of its occupied slots, whether the inputs are isometric, square-free, or neither. The condition here is equality at the middle of the eligible interval \([K,3K]\).

## Fourier coefficients of the physical counts

Use \(x\in\{0,1\}^n\) and \(\chi_S(x)=(-1)^{\sum_{i\in S}x_i}\). The directional signed count \(z_i(x)=2c_{\{x,x+e_i\}}-K\) ignores \(x_i\) and is congruent to \(K\) modulo two. Write \(\bar i=[n]\setminus\{i\}\). Condition (1) says that
\[
                 z_i(x)+z_i(x+e_j)+z_j(x)+z_j(x+e_i)=0
                 \quad(i\ne j).                                  \tag{2}
\]
At a fixed character \(S\), for \(i,j\notin S\) the equation becomes
\(\widehat z_i(S)+\widehat z_j(S)=0\). When \(i\) or \(j\) belongs to \(S\) the coefficient equation is automatic by coordinate independence. If at least three axes lie outside \(S\), the pair equations force all these coefficients to vanish: three real numbers that are pairwise negatives are zero. Two outside axes allow one skew pair of opposite coefficients. A single outside axis is unrestricted. Consequently (2) is equivalent to the representation
\[
 z_i(x)=\chi_{\bar i}(x)
       \left[A_i+\sum_{j\ne i} B_{ij}\chi_{\{j\}}(x)\right],
 \qquad B_{ij}=-B_{ji}.                                          \tag{3}
\]
This includes \(Q_1\) with an empty sum. The evaluations of the bracket in (3) are integers congruent to \(K\) modulo two. Flipping coordinate \(j\) in the bracket shows \(2B_{ij}\) is an even integer. Evaluation at zero then proves integrality of \(A_i\). As the signs in this sum are freely chosen,
\[
     |A_i|+\sum_{j\ne i}|B_{ij}|\le K,\qquad
      A_i+\sum_{j\ne i}|B_{ij}|\equiv K\pmod2.                  \tag{4}
\]
Conversely any such integer data give physical counts in \([0,K]\) with (1).

## Assigning the directional rows of the children

For each \(i\) choose \(|B_{ij}|\) different slots for partner \(j\), with disjoint sets for different \(j\) within this row. Give such a slot the signed \(i\)-edge function
\(\operatorname{sgn}(B_{ij})\chi_{[n]\setminus\{i,j\}}\). Fill its remaining \(K-\sum_j|B_{ij}|\) slots with signs times \(\chi_{\bar i}\), choosing those signs to sum to \(A_i\). Condition (4) makes this possible. Positive signs on physical edges denote retained edges. Summing over slots gives exactly (3).

The choices between different rows require no coordination. On an \(ij\)-square the two \(i\)-edge signs are opposite unless row \(i\) chose \(j\) as its partner. The same statement holds in direction \(j\). If either pair has opposite signs, the square is covered and incomplete. If both rows chose each other, their signed rows are opposite multiples of the same character, by skew symmetry, so their constant signs on this square are opposite. The square then has two retained edges. For \(n\ge3\) all characters used in a single row are nonconstant on the transverse cube, which proves each child's directional balance.

## Which ensembles can have two retained edges on every square of every child?

Make the loopless axis multigraph \(M\) with \(|B_{ij}|\) parallel edges between \(i\) and \(j\). An exact decomposition with two edges on every square in every child exists **if and only if \(M\) has a proper edge colouring with at most \(K\) colours**. For sufficiency assign both ends of each multiedge to its colour slot in the preceding construction. On a square either both rows chose each other or neither did, so its total is two.

For necessity apply (3)–(4) separately with \(K=1\) to each putative child. The only possibilities in each row are one signed transverse character or one signed character missing one additional axis. In the latter case the partner must be mutual with opposite signs. Thus each slot consists of a matching of partnered axes plus its individual unpaired rows. In the sum, every pair \(ij\) must appear in at least \(|B_{ij}|\) of these matchings with the required sign in row \(i\). Retain that many occurrences per pair and colour them by the child. This gives the required proper edge colouring even if some positive and negative occurrences originally cancelled.

For example on \(Q_3\) use \(K=2\), \(A_i=0\), and a cyclically oriented triangle of \(B_{ij}=1\) with skew reverse entries. The axis triangle admits no two-edge-colouring. Two covered children do exist: with the coordinates taken modulo three, their signed \(i\)-rows are \(\chi_{\{i-1\}}\) and \(-\chi_{\{i+1\}}\). Every square has odd size in both. Reversing the coordinate cycle and flipping all vertex bits carries the first child to the second; this is an actual two-isometry input example. Its inability to decompose into two everywhere-two-edge children holds even when arbitrary physical reassignments are allowed.

The accompanying exact checker enumerates integer edge loads on \(Q_2\) through \(K=6\) and \(Q_3\) through \(K=2\), checks the coefficient readback and constructs every output. An independent pair-sum census of all everywhere-two-edge graphs on \(Q_3\) checks the edge-colouring criterion, including the triangle example. Larger finite coefficient arrays are also checked directly on all physical squares. These tests do not establish that a prescribed family of inputs will have (1).

## Measuring the failure of the exact equations

There is a sharp estimate for real physical arrays, before the integrality and capacity requirements. Let \(Pz\) be the orthogonal projection onto the real space in (3), with distance averaged over directions and vertices. For \(n\ge2\),
\[
  \mathbb E_{x,i}|z_i(x)-(Pz)_i(x)|^2
       \le \frac{n-1}{8}\,
       \mathbb E_{x,i<j}|z_i(x)+z_i(x+e_j)+z_j(x)+z_j(x+e_i)|^2. \tag{5}
\]
Indeed at a character with \(m\) outside directions the contribution of its coordinate vector \(a\) to the unnormalized sum of squared pair residuals is
\(4\sum_{i<j}(a_i+a_j)^2=4[(m-2)\sum_i a_i^2+(\sum_i a_i)^2]\).
For \(m=1\) everything lies in the kernel. When \(m=2\) the squared norm orthogonal to the skew line is \((a_1+a_2)^2/2\). For \(m\ge3\) the parenthesis bounds the squared norm of every coefficient vector. Summing Parseval and inserting the two normalization factors gives (5). For \(n\ge3\) any nonzero sum-zero vector on the three outside coordinates of one character attains equality. Estimate (5) controls distance to the real solution space. The integer construction above uses an array satisfying (1) exactly.

## Counts of the square types and degree tails in each output

For \(n\ge3\), draw an arrow \(i\to j\) for each row choosing a partner in a given output slot. Let \(m\) be its number of mutual pairs and \(u\) its number of one-way arrows. On the \(m\) mutual direction pairs every square has two parallel retained edges. On the \(u\) one-way pairs every square has odd size, with sizes one and three equally frequent, since the constant pair's sign is a nonconstant character on the remaining \(n-2\) directions. On every other pair each direction contributes one edge, so the two retained edges are adjacent. Thus every output has fraction at least \(1-2/(n-1)\) of its squares of the adjacent-two type.

Write \(D(x)\) for retained degree in this output, and \(N=n-2m\). Multiplying \(2D(x)-n\) by the full parity character leaves a sum \(T\) of signed \(\chi_i(x)\) for unpartnered rows and signed \(\chi_i(x)\chi_j(x)\) for one-way arrows. Mutual contributions cancel. These \(N\) monomials are distinct and orthogonal, and signed degree has mean zero, whence \(\operatorname{Var}(D)=N/4\).

Under a uniform vertex, the \(N\) signs in \(T\) are independent fair signs except for a single product relation on each directed cycle of length at least three. Indeed, after dropping mutual edges each weak component is a tree or a unicyclic graph. In a tree the edge products are jointly uniform, as a root bit and all edge products determine every bit uniquely. If a root has an unpartnered row, its vertex bit provides exactly the additional independent sign. There cannot be two such roots in one component. A unicyclic component has no unpartnered vertex and has just the product constraint on the cycle. Different components use disjoint independent vertex bits.

For any real \(t\) a length-\(l\) cycle contributes \(\cosh(t)^l(1\pm\tanh(t)^l)\) to the moment generating function. Its absolute upper bound is \(\cosh(2t)^{l/2}\le\exp(lt^2)\), using \(1+|u|^l\le(1+u^2)^{l/2}\) for \(l\ge2\). The independent signs also meet this bound. Thus if \(N>0\),
\[
       \Pr_x(|D(x)-n/2|\ge s)\le 2\exp(-s^2/N).
\]
When \(N=0\), every degree is exactly \(n/2\).

There is also a limiting degree law. Whenever \(N\to\infty\), the empirical distribution of \((2D-n)/\sqrt N\) converges to the standard normal. First take \(T/\sqrt N\). Its characteristic function is that of \(N\) independent signs times the factors \(1\pm(i\tan(t/\sqrt N))^l\) for the cycles. At fixed \(t\) these have combined deviation \(o(1)\) from one, because there are at most \(N/3\) cycles and every \(l\ge3\). So \(T/\sqrt N\) has the normal limit. Its even moments converge by the uniform exponential tail just proved and are also the even moments of the normalized signed degree. Every fixed odd moment of the latter is eventually zero: the odd power of the full parity prefactor contributes \(\chi_{[n]}\), orthogonal to every product of that fixed number \(r\) of monomials of degree at most two as soon as \(n>2r\). Convergence of all moments to those of the moment-determinate normal distribution proves the assertion.

## Stability for integer physical arrays at fixed \(K\)

Write \(D_F=\sum_{e\in F}c_e-2K\), and measure edits by \(\mathbb E_e|c_e-c'_e|/K\). For every fixed positive integer \(K\), every integer array \(0\le c_e\le K\) is within
\[
                   O_K\!\left(n\,\mathbb E_F D_F^2\right)       \tag{6}
\]
of an **integer** array \(0\le c'_e\le K\) satisfying (1). In particular a defect frequency \(o(1/n)\) suffices for a vanishing edit fraction. This gives \(K\) covered outputs after these physical-count edits. For an actual ensemble the estimate counts multiplicities changed, so one suitable assignment of individual slot additions or deletions costs exactly the indicated number of edits.

To pass from (5) to the integer solution, multiply each signed row by \(\chi_{\bar i}\). Call the actual row \(g_i\), taking values in \([-K,K]\cap(K+2\mathbb Z)\), and the projected affine row \(\ell_i=A_i+\sum_j B_{ij}\chi_j\), where \(B\) is skew. Put \(\varepsilon_i=\mathbb E|\ell_i-g_i|^2\). Its average is at most \((n-1)\mathbb E D_F^2/2\) by (5). Round \(B\) entrywise to the nearest integer \(b\) keeping skew symmetry, including at ties. Put \(\eta=2^{-(K+2)}/100\). On any row with \(\varepsilon_i\le\eta\), the cosine inequality gives
\[
 \Re\,\mathbb E e^{\pi i(\ell_i-K)}\ \ge\ 1-\pi^2\varepsilon_i/2=:r.
\]
The expectation has the form \(C\exp(\pi i[A_i+\sum_j b_{ij}-K])\), with \(C=\prod_j\cos(\pi(B_{ij}-b_{ij}))\in[0,1]\). Thus \(C\ge r\) and the cosine of the constant phase is at least \(r\). For \(|x|\le1/2\), \(\cos(\pi x)\le e^{-2x^2}\); for \(|x|\le1\), \(1-\cos(\pi x)\ge2x^2\). Since \(r\ge1/2\), these inequalities give
\[
 \sum_j (B_{ij}-b_{ij})^2\le-\tfrac12\log r\le\pi^2\varepsilon_i/2,
 \quad |A_i-a_i|^2\le\pi^2\varepsilon_i/4,
\]
where \(a_i\) is the nearest integer congruent to \(K-\sum_j b_{ij}\) modulo two. By orthogonality the rounded row \(\ell'_i=a_i+\sum_j b_{ij}\chi_j\) therefore has \(\mathbb E|\ell'_i-g_i|^2\le20\varepsilon_i\). If its maximum absolute value exceeded \(K\), fix at most \(K+1\) input signs to align with the constant and raise the chosen signed partial sum to at least \(K+1\). This is possible since nonzero coefficients are integers. The remaining symmetric sum is nonnegative with probability at least \(1/2\), and parity then forces magnitude at least \(K+2\). Thus a violation costs probability at least \(2^{-(K+2)}\). This contradicts the error bound and proves the row capacity in (4).

Set each bad row (\(\varepsilon_i>\eta\)) to the constant \(K\) in these transformed coordinates. Drop all incident interactions from good rows, adding their absolute integer weights to those rows' constants. This preserves capacity and parity on good rows and restores global skew. The total deleted interaction weight is bounded by
\[
  \sum_{i\ {\rm bad}}\sum_j |b_{ij}|
     \le4\sum_{i\ {\rm bad}}\sum_j B_{ij}^2
     \le8\sum_{i\ {\rm bad}}(K^2+\varepsilon_i).
\]
Here \(|\operatorname{round}(t)|\le4t^2\) for any nonzero rounded value. The number of bad rows is at most \(\sum_i\varepsilon_i/\eta\). On a good row the initial mean absolute error is at most \(10\varepsilon_i\) because the two rounded integer values have the same parity. The subsequent edit costs at most twice its discarded interaction weight. A bad row costs at most \(2K\) in the signed scale. These estimates give (6) after returning to physical counts.

The scale \(o(1/n)\) cannot be replaced by \(O(1/n)\) in this approximation statement. Partition \(n=3m\) axes into triples. In each triple give its first two rows the opposite signed characters \(\pm\chi_{\rm outside\ the\ triple}\) and its third row full transverse parity. This is a covered square-free graph: between triples both pairs flip, within a triple the first two rows have opposite constant signs across their joint square, and on the other two pairs precisely one row flips. Use \(K\) identical copies. The fraction of squares with nonzero defect is exactly \(4/[3(n-1)]\). Nevertheless the first \(2n/3\) signed rows are orthogonal to every exact middle profile, since their Fourier level \(n-3\) is absent from (3). A row of the input has only the extreme physical values zero and \(K\), so its mean normalized absolute distance from any bounded orthogonal signed profile is exactly \(1/2\). The overall edit fraction to every integer middle array, or even a bounded real one, is at least \(1/3\).

The dependence on \(K\) in (6) is necessarily exponential, up to polynomial factors. Indeed in \(n=K+3\) take one centre \(i\) and its \(K+2\) leaf axes \(j\), with \(B_{ij}=1,\ B_{ji}=-1\), and all other interactions zero. Give the centre affine constant zero, the leaves a constant in \(\{0,1\}\) congruent to \(K-1\) modulo two. This unbounded array satisfies the real middle equations. Its only capacity violation is at the centre's extreme transformed values \(\pm(K+2)\), of total probability \(2^{-(K+1)}\). Clip those values to \(\pm K\). This produces valid integer physical counts; on each centre-leaf pair a square has defect \(+1\) or \(-1\) exactly when the other \(K+1\) leaf bits all agree, an event of probability \(2^{-K}\). Hence \(\mathbb E D_F^2=2^{1-K}/n\).

For any integer middle array its centre row must differ from the original unclipped affine row in some integer coefficient by at least one, by (4). Testing against the corresponding character shows that the mean absolute signed distance from the unclipped row is at least one. The clipping itself costs only \(2^{-K}\) in that mean. Therefore the overall normalized edit fraction to every integer middle array is at least \((1-2^{-K})/(2Kn)\). In a bound of the form (6) the coefficient must consequently be \(\Omega(2^K/K^2)\). The preceding proof gives \(O(K2^K)\).

## Counting the two-slot profiles in every dimension

The description (3)–(4) also counts all middle arrays. For arbitrary \(K\), sum over nonnegative integral edge multiplicities \(m_{ij}\) on the labelled axes with \(d_i=\sum_j m_{ij}\le K\). Each multiplicity array contributes \(2^{|\{ij:m_{ij}>0\}|}\prod_i(K-d_i+1)\): there is one sign per supported pair, and the constant in row \(i\) takes the prescribed parity. For two slots the multigraph has only isolated vertices, double edges, simple paths, and simple cycles. Let \(A_n\) count all middle arrays and \(E_n\) those decomposable into two everywhere-two-edge children. Their exponential generating functions are
\[
 \sum_{n\ge0} A_n\frac{z^n}{n!}
 =\exp\!\left(3z+z^2+\sum_{r\ge2}(2z)^r+
                      \frac12\sum_{r\ge3}\frac{(2z)^r}{r}\right).
\]
For \(E_n\) retain only the even \(r\) in the final cycle sum. An isolated vertex has three constant choices. A double edge carries two alternative signs. A path on \(r\ge2\) vertices has \(r!/2\) label orders, \(2^{r-1}\) edge signs, and four endpoint-constant choices. A simple cycle has \(r!/(2r)\) orders and \(2^r\) edge signings. Odd cycles are exactly the unmatched two-edge-colouring obstructions. These counts distinguish literal physical arrays on a labelled cube; they do not quotient by its isometries. For example \(A_3=173\) and \(E_3=165\), as in the independent physical-edge census.
