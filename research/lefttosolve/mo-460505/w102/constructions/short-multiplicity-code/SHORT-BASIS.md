# Weight of a short basis and the size of the weighted support

Write \(S\) for the short cap of an elementary ternary 2,187-point completion, \(w_s=(r_s-1)/3\) for its excess host multiplicities, and \(T=\{s:w_s>0\}\). Then

\[
 \boxed{\sum_{s\in B}w_s\le42 \quad\hbox{for every projective basis }B\subseteq S},
 \qquad \boxed{|T|\ge 20}.
\]

The [earlier geometric support theorem](../support31/SUPPORT-31.md) gives the stronger support lower bound 31. The argument below independently derives the weaker small-support exclusions from its Fourier basis estimate. The original [weighted section bounds](../WEIGHTED-CAP-SECTIONS.md) give the following geometric inputs: \(\sum_s w_s=108\) and \(24\le W_H=\sum_{s\in H}w_s\le75\) in every hyperplane. The upper bound follows from at most 17 vector hosts per hyperplane. Also \(0\le w_s\le12\): the \(r_s\) selected planes through \(s\) each use three other shorts, and these other shorts are disjoint across those planes, so \(3r_s\le111\). In particular \(T\) spans the vector seven-space, since its total weight exceeds 75. [Moment and code calculation](SHORT-MULTIPLICITY.md) · [Geometric hypotheses](../CAP-SECTIONS.md)

## Sign-cube calculation

Fix a short basis and take it as the coordinate axes. Average over the 128 forms \(\epsilon=(\epsilon_1,\ldots,\epsilon_7)\in\{-1,1\}^7\). None of their kernels contains a basis point. Every other cap point has coordinate support of size \(m\in\{3,4,5,6,7\}\); a point with two nonzero coordinates would be on the line joining two basis shorts. Write \(W_m\) for the total weight of the points with support size \(m\), and \(R=\sum_m W_m=108-w(B)\). Each such point lies in a fraction \(p_m\) of the kernels. The absolute value of its Fourier coefficient at a four-set \(I\) of signs is \(c_m\) when its support contains \(I\), and zero otherwise.

| \(m\) | \(64p_m\) | \(64c_m\) |
|---|---:|---:|
| 3 | 16 | 0 |
| 4 | 24 | 24 |
| 5 | 20 | 12 |
| 6 | 22 | 6 |
| 7 | 21 | 3 |

For example \(p_m=(1+2(-1/2)^m)/3\) by the ternary character sum. The four-sign coefficient has absolute value \(6/2^m\); the signs of the four corresponding coordinates multiply this coefficient. These constants can also be checked by summing the indicator over the 128 signs directly.

Let \(h(\epsilon)=W_{\ker\epsilon}-24\ge0\) and \(G=64\mathbb E h\). The table gives
\[
G=24R-1536-8W_3-4W_5-2W_6-3W_7.
\]
Fix four positions \(I\). All cap points whose support is **exactly** \(I\) have the same product of coordinate signs. Opposite products would imply that the two sign vectors differ in one or three places. On changing an overall projective sign, they differ in just one place. Their line then contains the basis point in that position, contradicting the cap property. Consequently their Fourier contributions at \(I\) have equal sign. By nonnegativity \(|\widehat h(I)|\le\mathbb E h\). Summing the resulting triangle inequalities over all 35 four-sets gives
\[
   24W_4\le35G+60W_5+90W_6+105W_7.
\]
Each point of support \(m>4\) enters \(\binom m4\) of those inequalities.

The mean already gives \(R\ge64\). For \(R=64\), positivity forces \(W_3=W_5=W_6=W_7=G=0\), and the four-set bound forces \(W_4=0\), a contradiction. For \(R=65\) the two inequalities simplify to
\[
 8W_3+4W_5+2W_6+3W_7\le24,\qquad
 720+256W_3+56W_5\le44W_6+24W_7 .
\]
The first bounds the right-hand side of the second by \(22\cdot24=528\). Hence \(R\ge66\) and \(w(B)\le42\).

## Weighted support sizes

Set \(m=|T|\), \(T_i=\{s:w_s\ge i\}\), \(n_i=|T_i|\), and \(r_i=\mathrm{rank}(T_i)\) for \(1\le i\le12\). Layers with \(n_i=0\) have rank zero. The greedy maximum-weight basis contains \(r_i\) vectors from \(T_i\) for every \(i\). Thus \(\sum_i r_i\le42\), whereas \(\sum_i n_i=108\). We have \(r_1=7\).

The maximum sizes of a cap of vector rank at most 1, 2, 3 and 4 are bounded by 1, 2, 4 and 10. For rank three, five cap points would leave no tangent and an exterior point would see their odd total in secant pairs. For rank four, eleven cap points would give \(\binom{10}2=45\) pairs of other points around a fixed cap point. Its thirteen projective planes each contain at most three other cap points, so could count at most \(13\binom32=39\) such pairs.

If \(r_i<7\), extend a basis of \(T_i\) by \(6-r_i\) positive-weight basis vectors to a hyperplane. The part outside that hyperplane weighs at least \(108-75=33\), contains at most \(m-n_i-(6-r_i)\) points, and each has weight at most \(i-1\). This gives the necessary inequalities
\[
 (i-1)(m-n_i-6+r_i)\ge33,\qquad
 i n_i+\sum_{j>i} n_j+6-r_i\le75 .
\]
The second follows by adding the at least unit weight of each extending basis point to the total weight on \(T_i\).

A finite integer check enumerates the descending sizes \(n_{12}\le\cdots\le n_1=m\). At each layer it takes the **smallest** permissible rank from the rank and hyperplane bounds above, giving a lower bound on the true sum of ranks. For \(m\le17\) no profile with total weight 108 and rank cost at most 42 exists. For \(m=18\) the sole possible size profile is \(n_1=\cdots=n_6=18\), \(n_7=\cdots=n_{12}=0\). Thus every positive point would have weight six. The checker uses only the stated inequalities and enumerates all allowed profiles without imposing realizability of the cap.

## Excluding eighteen points of weight six

Choose a basis inside this 18-cap. The remaining eleven points must contribute at least four points to every sign-cube kernel. Let \(n_j\) now count these eleven points by their coordinate support size. The mean gives
\[
 8n_3+4n_5+2n_6+3n_7\le 8.
\]
At least one point has support size four. For any four-set \(I\) supporting at least one point, its same-sign coefficient and the mean bound give
\[
 24\le 8-8n_3-4n_5-2n_6-3n_7 +12n_5+6n_6+3n_7.
\]
Combining the two inequalities forces \(n_3=n_7=0\) and \(2n_5+n_6=4\). Equality holds throughout for every occupied four-set. In particular exactly one point uses each occupied four-set, and every support of size five or six must contain **every** occupied four-set; otherwise one of the coefficient upper bounds used above would be strict.

If a five-set occurs, the number of distinct occupied four-sets is either eight or nine, exceeding the five four-subsets of that five-set. The remaining case has four six-sets and seven distinct four-sets. The intersection of the four six-sets must have size at least six, since even a five-set contains only five four-subsets. Thus all eleven nonbasis points lie in the same coordinate hyperplane. That hyperplane also contains six of the seven basis points, giving total weight \(17\cdot6=102>75\). This excludes \(m=18\).

The direct 128-sign Fourier computation, the integer layer enumeration, and the three possible equality profiles are reproducible from the accompanying program. [Independent replay](verify-short-basis.py) · [Numerical receipt](short-basis-receipt.json)

## Excluding nineteen points

Use the existing section-weight bounds in vector ranks \(0,\ldots,7\):
\[
  f=(0,12,24,36,39,51,75,108).
\]
They give one more test in the integer layer enumeration: \(i n_i+\sum_{j>i}n_j\le f(r_i)\). With \(m=19\), exactly eleven profiles remain. Ten have weights at most six. In nine of these the number of weights nonzero modulo three belongs to \(\{2,3,4,5,6\}\). The tenth has seventeen sixes and two threes. The one remaining profile is eleven sixes, seven fives, and one seven. [Original rank-by-rank section counts](../WEIGHTED-CAP-SECTIONS.md)

To use the residue information, write \(U=\{s:w_s\not\equiv0\bmod3\}\). Form the matrix \(G\) whose columns are the corresponding point vectors, and the nonsingular ternary diagonal form \(D=\mathrm{diag}(w_s:s\in U)\). For every linear form \(a\), the weighted number outside its kernel is a multiple of three, so \(a G D G^\top a^\top=0\). Polarization gives \(G D G^\top=0\). Its row space is therefore totally isotropic and \(2\,\mathrm{rank}(U)\le |U|\). A nonempty cap of at most seven points cannot satisfy this: its rank would be at most three, while ranks 1, 2 and 3 admit at most 1, 2 and 4 cap points, respectively. This eliminates the first nine profiles.

The profile with seven fives and one seven gives eight residue points, forcing rank four by the same cap bound and isotropy. In a nonsingular symmetric form with a half-dimensional totally isotropic subspace of dimension \(r\), the determinant is \((-1)^r\) up to squares. A basis extending an isotropic basis can be chosen with form matrix having off-diagonal identity blocks and zero top-left block. Here \(r=4\) and a nonzero ternary square is 1. But the diagonal form has determinant \(2^7\cdot1=2\) in \(\mathbb F_3\), a contradiction.

It remains to exclude seventeen sixes and two threes. The sixes span rank seven because their weight 102 exceeds the hyperplane bound 75. Choose all seven basis points among the sixes and divide weights by three. The nonbasis points are ten points of weight two and two points of weight one, of total weight 22. Every sign-cube kernel requires weight at least eight. Write \(m_j\) for the **total scaled weight** of points of support size \(j\). The mean bound is \(8m_3+4m_5+2m_6+3m_7\le16\). In particular at least six of the ten weight-two points have support four.

At any four-set carrying a weight-two point the noncanceling coefficient has size at least 48 in the scaled Fourier table. Therefore
\[
       48\le16-8m_3+8m_5+4m_6.
\]
The mean bound forces equality throughout, \(m_3=m_7=0\) and \(2m_5+m_6=8\). Each weight-two four-set contains only that point, and every five- or six-support contains every weight-two four-set. If \(m_5>0\), the weight on larger supports is \(8-m_5\le7\), so at least seven distinct weight-two four-sets lie in a single five-set, impossible. If \(m_5=0\), at least six such four-sets are present. The common intersection of the six-supports must have size at least six, and all those supports coincide. All ten nonbasis sixes and six basis sixes are therefore in one coordinate hyperplane, of weight at least 96. The bound 75 rules this out. Hence at least 20 short points have positive excess.
