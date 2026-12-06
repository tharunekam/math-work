# Exact optimal rules for independently mixed odd and adjacent-two square laws

Consider independent columns with fair side marginals. In column \(\ell\) the square law is the uniform adjacent-two law with probability \(\theta_\ell\), and otherwise the uniform odd law. Adjacent-two means one retained side in each parallel pair. Odd means one of the eight odd four-bit patterns, uniformly. A separate Boolean rule is permitted in each direction. This model contains actual isometric copies of balanced cube graphs with no vacancies or parallel-two squares. The moment theorem in heterogeneous_covered_aggregation.md also treats arbitrary near-covered physical inputs without requiring an exact model for their full product law.

Write \(J=\{\ell:\theta_\ell=1\}\), \(O=\{\ell:\theta_\ell=0\}\), and call the other coordinates mixed. For a sign-valued output \(F_i=2f_i-1\), use the fair Walsh basis \(\chi_A(x)=(-1)^{\sum_{\ell\in A}x_\ell}\). Sample directions with probability weights \(\pi_i\). The repeated-label test below draws the two direction rules independently, including equal labels, and evaluates them on the two parallel pairs of a genuine square law. An ordinary distinct-direction physical test with maximal axis weight \(\alpha\) differs in expectation by at most \(\alpha\).

Suppose the aggregate density is exactly one-half and the repeated-label full test is zero. Every positive-weight rule then has the following common description.

* It can use arbitrary odd functions of \(x_J\), where odd means negation under complementing all \(J\) bits.
* In addition, all the rules may use one and the same nonempty parity \(\chi_L\) outside \(J\). Either \(L\subseteq O\) has odd size, or \(L\) consists of a single genuinely mixed coordinate.
* Precisely, \(F_i(x)=g_i(x_J)+\chi_L(x)h_i(x_J)\), where \(g_i\) is odd, all \(h_i\) have one common parity of their \(J\)-Fourier supports, and that parity must be even when \(L\) is mixed. One may take all \(h_i=0\). Pointwise the Boolean condition says that one of \(g_i,h_i\) is zero and the other is \(\pm1\).

This gives every exact optimum: the \(g_i,h_i\) can be chosen independently subject to the stated shared parity and letter conditions. The same classification, up to vanishing weighted Hamming error, holds for any number of columns when all genuinely mixed weights satisfy \(\epsilon\le\theta_\ell\le1-\epsilon\) for a fixed \(\epsilon>0\), the mean output tends to one-half, and the actual full frequency and \(\alpha\) tend to zero.

## Reduction to the signs of two random shifts

The two near words \(U,V\) are independent and uniform. The far words in their respective directions are \(U+S,V+T\), with \((S,T)\) independent of the near words. On coordinate \(\ell\), the pair of shifts is \((1,1)\) in the adjacent-two constituent and is \((0,1)\) or \((1,0)\) equiprobably in the odd constituent. All coordinates are independent. This follows directly from the four adjacent pairs and eight odd patterns.

Define the probability distribution \(\eta(A)=\sum_i\pi_i\widehat F_i(A)^2\), including the empty set. For \(s\) fixed the mean probability a rule accepts both \(U,U+s\) is
\[
 \frac14\left(1+2\bar m+\sum_A\eta(A)\chi_A(s)\right),
 \qquad \bar m=\sum_i\pi_i\mathbb EF_i.
\]
Hence at \(\bar m=0\) the repeated-label full probability is exactly
\[
 \frac14\,\Pr_{A,B\ {\rm iid}\ \eta,\ S,T}
      \big[\,A\cdot S=0,\ B\cdot T=0\,\big].
\]
At general \(\bar m\) the difference from this expression is \(O(|\bar m|)\), with an absolute constant. In particular if means tend to one-half and physical full tests vanish, the probability on the right vanishes.

## Which Fourier characters may coexist?

Any \(A\subseteq J\) of odd size is harmless with every partner, since \(A\cdot S\) is always one. Remove these universal characters. If \(A\setminus J\) and \(B\setminus J\) differ, at least one genuinely random coordinate appears in just one parity. If both sets are nonempty, another genuinely random coordinate varies the other parity, so both parities can be zero simultaneously. If one set is empty, its remaining \(J\)-parity is even and is already zero. All pairs of remaining characters with distinct non-\(J\) supports are therefore forbidden.

Fix a shared support \(L\) outside \(J\). For \(L=\varnothing\), both parities are identically zero. If \(L\) contains two mixed coordinates, or a mixed coordinate and an odd coordinate, its joint two-bit shift support is the whole binary plane. Indeed two three-point subsets add to the whole plane, as do a three-point set and a line with two points. These types are likewise forbidden. If \(L\) consists of one mixed coordinate, its shift support omits only \((0,0)\). Thus an admissible pair requires both \(J\)-parts even. Finally for nonempty \(L\subseteq O\), the two shift parities sum to \(|L|\) mod two before adding their \(J\)-parts. A pair is admissible precisely when \(|L|+|A\cap J|+|B\cap J|\) is odd. In particular an even \(L\) is incompatible with itself on either \(J\)-parity phase. Because \(A,B\) are selected independently from the same distribution, the exact condition is one of the classes stated above. The fibre formula for Boolean values follows by evaluating both possible values of the nonempty outside parity.

## Uniform stability and Boolean rounding

Put \(c=\min(1/2,\epsilon/2)\). Each allowed point of the individual two-bit shift contribution has mass at least \(c\). In a convolution on \(\mathbb F_2^2\), if adding the next finite support does not enlarge the accumulated support cardinality, every translate in that convolution has the same full support as the result, and its smallest positive mass cannot fall. A strict enlargement costs a factor at worst \(c\), and occurs at most three times. Thus **every feasible simultaneous even event has probability at least \(c^3\)**, independently of the number of columns. This also holds if some shift contributes only to one of the two parities.

Let \(e\) be the resulting upper bound on the \(\eta\otimes\eta\)-mass of forbidden pairs, given by four times the full-test error plus \(O(\alpha+|\bar m|)\), divided by \(c^3\). If the total nonuniversal mass is \(b\), grouping it by \(L=A\setminus J\) gives \(b(b-\max_L b_L)\le e\). If \(b\le 4\sqrt e\) keep only universal characters. Otherwise discarding \(O(\sqrt e)\) mass leaves a single large class \(L\). A wholly forbidden class would contribute \(b_L^2\), and an even nonempty pure-odd class contributes at least \(b_L^2/2\) by its two phase masses. Both are impossible for this large class. A one-mixed class can discard its odd \(J\)-phase at cost at most \(\sqrt e\), since self-pairs there are forbidden. An odd \(L\subseteq O\) can discard its smaller phase at cost at most \(\sqrt e\), since cross-phase pairs are forbidden. Thus the average Fourier mass outside one permitted space is \(O(\sqrt e)\).

Project each sign output orthogonally onto this space. In the universal-only case the projection is odd and may be rounded on antipodal \(J\)-pairs to exactly opposite Boolean signs. If \(J\) is empty that case has no nonzero mass and cannot occur with small \(e\). Otherwise the projected sign at a \(J\)-word \(y\) and outside parity value \(t\) is \(G(y,t)=g(y)+t h(y)\). With the shared phase \(\delta\in\{1,-1\}\), one has \(G(\bar y,-\delta t)=-G(y,t)\). Round in pairs under this involution, breaking zero ties oppositely. If \(J\) is empty, only the even \(J\)-phase occurs and the involution still has no fixed points. The rounded sign depends only on \(y,t\). Its sum and difference between \(t=\pm1\) give exactly an odd \(g\) and a function \(h\) of the required phase. Any point where the rounded output differs from the original has squared projection error at least one. Hence weighted Hamming error is \(O(\sqrt e)\). The rounded family has an exactly zero repeated-label full test and exactly one-half density.


The two elementary laws are physically realizable on every \(Q_n\) for \(n\ge3\). Full transverse parity gives adjacent-two faces throughout. Orient a complete graph on the directions with no vertex of indegree zero (begin with a directed Hamilton cycle), and let direction \(i\) retain the parity of the incoming coordinates. All rows are balanced and exactly one of the two cross derivatives on every square is one, giving the odd law. To approximate any mixture coefficient use a small set of selector axes, choose the odd or adjacent-two construction independently of the ordinary vertex in each selector fibre, and put full transverse parity on selector rows. Every selector-incident square has exactly one edge in at least one parallel pair. Thus all faces still have an allowed type, every direction has density exactly one-half, and an \(o(1)\) proportion of selector-incident squares suffices to approximate any desired parameter. The abstract column law is realized exactly at its resulting coefficient. The empirical four-site laws use the uniform cube-isometry action.
