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
