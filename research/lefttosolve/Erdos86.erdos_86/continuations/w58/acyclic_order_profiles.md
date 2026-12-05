# One-shore order bounds and degree tails on the acyclic cube

Orient retained cube edges from even to odd and missing edges from odd to even. Let \(G\) be square-free and suppose this orientation is acyclic. For an odd vertex \(v\), and a total order on the odd shore induced by a topological order, define \(J_v\) on the \(n\) coordinate directions. Join \(i,j\) if \(v\oplus e_i\oplus e_j\) occurs before \(v\). Its retained directions form a clique. Indeed, if \(v\)'s two incident edges in a square are retained, both even corners come before \(v\). At least one of their edges to the other odd corner is missing, placing that odd corner before an even corner and hence before \(v\). Thus summing \(\omega(J_v)\) bounds the number of retained edges.

Maximizing the clique sum over **every** odd-shore order gives exactly 8, 20 and 48 in dimensions 3, 4 and 5. Each equals the actual acyclic graph optimum. This provides an independent finite upper calculation for dimension five using just 65,536 states. Given a subset of preceding odd vertices \(S\), the value \(h_v(S)=\omega(J_v)\) is the largest size of an axis set whose pairwise translated odd vertices all lie in \(S\). Enumerate all axis sets, tabulate their required subsets and take subset maxima. The optimum \(C(S)\) is zero for the empty set and otherwise the maximum of \(C(S\setminus\{v\})+h_v(S\setminus\{v\})\) over \(v\in S\). The recurrence follows by removing the last vertex.

Write \(D(v)\) for retained degree and \(k>(n+1)/2\) for an integer. Call \(v\) high if \(D(v)\ge k\) and low if \(D(v)\le n+1-k\). The exact table gives the maxima of three signed counts over acyclic square-free graphs. The columns count high minus low on all vertices, on odd vertices alone, and high odd vertices minus low even vertices, respectively.

| \(n\) | \(k\) | All | Odd | Cross |
| ---: | ---: | ---: | ---: | ---: |
| 3 | 3 | 0 | 0 | 0 |
| 4 | 3 | 0 | 0 | 0 |
| 4 | 4 | 0 | 1 | 0 |
| 5 | 4 | 0 | 0 | 1 |
| 5 | 5 | 0 | 1 | 0 |

For the signed counts use the safe prefixes from *acyclic_prefix_dp.md*. When an odd vertex is placed, its degree equals its number of even neighbors already placed. When an even vertex is placed, its degree equals the number of its odd neighbors still to be placed. Each objective is therefore additive on prefix transitions, and invariant under cube isometries preserving both shores. Maximizing by the last step gives each table entry. The implementation adds one to each vertex's signed contribution, keeping every reachable score nonnegative, then subtracts \(2^n\) from the final score.

The witnesses in the receipt include complete vertex orders. Directions occupy consecutive blocks, with the direction bit omitted from the lower endpoint in each block.

- The square-free, acyclic four-cube with mask **6bd69bcd** retains five edges in each direction. This rules out induction requiring a direction with at most half its edges.
- The four-cube with mask **83c99381** has 13 retained edges. The empty face with edge IDs \(26,1,27,5\) remains empty in every square-free supergraph. In the same order, the faces with edge IDs \((24,8,26,12)\), \((8,0,9,1)\), \((27,19,31,23)\) and \((22,5,23,7)\) already have their three other sides. This rules out completion of all acyclic square-free graphs to graphs meeting every square.
- The four-cube **d6d2ea97** has one more high than low odd vertex at \(k=4\). The five-cube **e996e9166bb6c336966e** has one more high odd vertex than low even vertex at \(k=4\). These disprove the two separate one-shore versions of the total degree-tail inequality.

## A sharp class in every dimension

Suppose \(n\ge3\) and the relative order of odd vertices \(v\) and \(v\oplus e_i\oplus e_j\) depends only on \(v_i,v_j\), for each pair of distinct axes. Then the sum of the clique numbers is exactly \((n+1)2^{n-2}\). In particular this bounds every acyclic square-free graph admitting such an odd-shore order. Real affine height orders with no ties on pairs of vertices at distance two satisfy the hypothesis. The lexicographic graph in *acyclic_prefix_dp.md* attains the bound.

For each pair, its Boolean later-endpoint indicator changes to its complement when both input bits flip. Of the sixteen two-bit Boolean functions just four have this property, namely one of the two bits or its complement. All four input combinations occur on the odd shore when \(n\ge3\). Call the bit on which the comparison depends the winner, and its value at the later endpoint favorable. The pairwise winners define a tournament on axes.

Every triple of axes, with the remaining bits fixed, has four odd-shore vertices. Their distance-two comparisons give their complete order. If the winners on the triple made a directed triangle, each of the three bits would control one comparison. The earliest vertex would have each winning bit unfavorable and the latest would have each favorable. They would differ in three bits despite having the same parity. Thus the tournament is transitive. If one axis wins against two others, its favorable value in both comparisons is the same, since a latest vertex in this triple has both comparisons favorable. There is consequently a priority order of axes and a fixed favorable bit for each axis except the lowest.

At \(v\), take the lowest-priority axis and every other axis having its favorable bit. Every pair in this set is an edge of \(J_v\), since its higher-priority member is favorable. In any clique all members except its lowest-priority member must be favorable and different from the globally lowest axis. These bounds agree, so \(\omega(J_v)\) is one plus the number of favorable bits among the \(n-1\) nonlowest axes. Each is favorable at exactly half the odd vertices. This proves the formula. The replay checks all \(4^{\binom n2}\) labeled choices of two-bit comparators through dimension four. Of 64 assignments on three axes, 24 are acyclic. Of 4,096 on four axes, 192 are acyclic. Every acyclic assignment attains the clique formula.

### An order test for arbitrary square-free graphs

Now let \(G\) be any square-free graph on \(Q_n\), and choose **any** total order on its odd shore. For \(n\ge m\ge4\) sample a uniform odd vertex \(v\), a uniform coordinate pair \(A\), and a uniform pair \(B\) disjoint from \(A\). Write \(v^S\) for flipping all bits in \(S\). Define two error probabilities.

- \(\alpha\) is the probability that both edges in the directions of \(A\) are retained at \(v\) but \(v^A\) comes later than \(v\).
- \(\delta\) is the probability that the comparison between \(v\) and \(v^A\) changes when both vertices are translated by \(B\).

Put \(a_m=2^{m-1}\binom m2\), \(b_m=2^{m-3}\binom m2\binom{m-2}2\), and \(c_m=(m+1)/(2m)\). Then for every such \(G\) and order,
\[
 p(G)\ \le\ c_m+\left(\frac34-c_m\right)
                   \min\{1,a_m\alpha+b_m\delta\}.
\]
Indeed a uniformly sampled coordinate \(m\)-face has expected counts \(a_m\alpha\) and \(4b_m\delta\) of the two types of rooted violations. For each transverse reversal, fixing the ordered pair \((A,B)\) and changing the starting vertex among \(v,v^A,v^B,v^{A\cup B}\) gives four distinct witnesses. Moving by \(A\) reverses both comparisons and moving by \(B\) interchanges them. The chance of either kind of violation is therefore at most \(a_m\alpha+b_m\delta\).

In a face free of both violations, fix \(A=\{i,j\}\). Any two vertices in the distinguished parity shore agreeing in bits \(i,j\) differ by an even set of the other axes. Splitting that change into pair flips shows their comparisons with their respective \(A\)-translates agree. Thus the local ordering satisfies the preceding two-bit theorem. Absence of the first violation puts every retained direction set at a distinguished vertex inside a clique. If the global odd shore restricts to the locally even shore, exchanging the values of one free coordinate identifies it with a locally odd shore. Such a face has retained density at most \(c_m\). Every square of a bad face has at most three edges, so averaging over its two-faces gives density at most \(3/4\). The expected face density equals \(p(G)\).

Consequently a family admitting odd orders with \(\alpha,\delta\to0\) has \(\limsup p(G)\le1/2\), by first fixing \(m\), then increasing it. Conversely every fixed density excess requires a positive value of at least one error uniformly over all choices of odd order. If the order comes from the full parity orientation of an acyclic square-free graph, then \(\alpha=0\) by the initial clique argument. Exhaustion of all 40,320 odd-shore orders on \(Q_4\) gives 384 with no transverse reversals. For every order the total number of rooted reversals is a multiple of four, and the smallest positive count is four.

### Polynomial dependence on the two errors

The following estimate gives polynomial dependence on both errors.
\[
 p(G)\le\frac12+\frac1{2m}+\frac{m-1}{2}\alpha
                  +\frac{3(m-1)(m-2)}8\delta.
 \tag{1}
\]
To prove this, work first on a fixed \(m\)-face. For each pair \(\{i,j\}\) choose a two-bit predictor with least disagreement \(e_{ij}\), measured over uniform vertices of the distinguished parity shore. One can choose it antisymmetric because for complementary pair bits the prediction frequencies are complementary, so majority choices can be paired, breaking ties oppositely. Denote the resulting signed winner on this pair by its winning bit and its favorable value.

For every triple on which the chosen labels give a directed triangle, or give conflicting favorable values to an axis winning against both others, every parity tetrahedron on those axes has a mistaken comparison. Otherwise its extreme vertices would contradict the triple argument above. There are two undirected comparisons of each of the three types on a tetrahedron. A single mistake therefore contributes at least \(1/2\) to the sum of the three disagreement fractions, and averaging over the fixed other bits gives \(e_{ij}+e_{ik}+e_{jk}\ge1/2\). Delete one endpoint of each pair with \(e_{ij}\ge1/6\) and let \(t\) be the total number of axes deleted. All surviving triples must now be consistent. The surviving pair labels agree with a single priority order and favorable sign for each nonlowest axis. On zero, one, or two surviving axes this conclusion needs no triple check.

For a parity vertex \(v\), discard the \(t\) deleted axes from its retained set. Then discard one endpoint of every surviving retained pair that violates its order constraint or is mispredicted. The remaining set is a clique for the coherent labels. If \(m-t\ge1\), the expected largest size of such a model clique is \((m-t+1)/2\), by parity balance on each coordinate of the full face. If \(m-t=0\), zero is even smaller. Let \(A_F\) be the expected number of offending retained pairs at a uniform vertex in this face. With \(\mathcal B=\{\{i,j\}:e_{ij}\ge1/6\}\) we obtain
\[
 \mathbb E_F D(v) \le \frac{m+1}{2}+\frac t2+
            \sum_{\rm surviving} e_{ij}+ A_F
       \le \frac{m+1}{2}+3\sum_{i<j}e_{ij}+ A_F .
\]
Indeed \(t/2\le|\mathcal B|/2\le3\sum_{\mathcal B}e_{ij}\), and every surviving pair is outside \(\mathcal B\). The degree here counts only retained edges within the face.

To estimate the mean predictor error, sample a random face, a uniform pair \(A\) in it, and a uniform parity vertex \(v\). At fixed face and fixed two selected bits, compare \(v\) to a second independent uniformly sampled context having those bits. If the comparison frequency is \(z\), the chance the two comparisons disagree is \(2z(1-z)\ge\min(z,1-z)\), the best prediction error. The second vertex is obtained by flipping a uniform even subset of the other \(m-2\) axes. Since \(m-2\ge2\), its expected size is \((m-2)/2\). Put its axes in uniform random order and flip successive pairs. Their expected number is \((m-2)/4\).

Conditional on the number of pairs and on a particular step existing, its starting parity vertex and ordered choice of disjoint direction pairs have the original uniform law defining \(\delta\). Indeed one may choose the uniform global odd vertex and the sampled directions independently before forming the face. The random intermediate translation preserves uniform odd parity for every fixed sequence of flips. Symmetry under permutations of coordinates makes the current pair uniform among those disjoint from \(A\). A difference between the two end comparisons requires at least one changed comparison along this path. Thus the mean of \(e_{ij}\) over random faces and pairs is at most \((m-2)\delta/4\), while \(\mathbb E A_F=\binom m2\alpha\). Substituting and dividing by \(m\) proves (1). On the four-cube the two-context bound is an equality for each pair in each of the 40,320 orders. The replay checks the integer identity directly.

For example set \(r=n^{-1}+\sqrt{\alpha}+\sqrt[3]{\delta}\). If \(r\le1/8\), take \(m=\lfloor1/r\rfloor\), which lies between four and \(n\). Then the three error terms in (1) are at most \(r,r/2,3r/8\). For \(r>1/8\) the universal density bound \(3/4\) suffices. In all cases \(p(G)\le1/2+2r\).

### Odd-shore polynomial orders

The transverse error tends to zero if each pair comparison reads a fixed set of external bits and the mean size of those sets is \(o(n)\). Indeed a change can only occur if one of two uniformly chosen external axes belongs to that set. Another sufficient condition is a real polynomial \(P\) of bounded degree on the binary cube whose values strictly realize the chosen order on the odd shore. Only its odd values matter. There are no restrictions on the even vertices' positions in a full topological order.

Here are details of the influence estimate behind the polynomial condition. For \(A=\{i,j\}\), extend the odd-shore comparison to the whole cube as \(f_A(x)=\operatorname{sign}(P(x)-P(x^A))\), assigning a fixed sign to ties on the even shore. If \(P\) has degree at most \(d\), this is a degree-\(d\) real polynomial threshold function, also in \(\{-1,1\}\) coordinates. Let \(I_d(n)\) be the maximum total influence of such a Boolean function under the uniform measure. Removing the odd-shore conditioning costs a factor of at most two. A two-bit change implies one of the two successive single-bit flips changes the value. Both starting points for these single-bit comparisons are uniform after removing the conditioning. Averaging over the distinct external axes gives \(\delta\le4 I_d(n)/(n-2)\).

For completeness \(I_0(n)=0\) and \(I_d(n)^2\le n+nI_{d-1}(n-1)\). To see this, write \(f=\operatorname{sign} P\) and take \(g_i\) to be the sign of the coefficient of \(x_i\) in the multilinear form of \(P\), a threshold function of degree at most \(d-1\) independent of \(x_i\). Conditioning on other bits gives \(\operatorname{Inf}_i(f)=\mathbb E[f x_i g_i]\), including zero coefficients. By Cauchy–Schwarz the square of the sum is bounded by \(\mathbb E(\sum_i x_i g_i)^2\). On fixing every bit but \(i,j\), the cross expectation factors as \(\mathbb E_{x_j}(x_jg_i)\mathbb E_{x_i}(x_i g_j)\). Its absolute value is at most the indicator that \(g_i\) changes when \(x_j\) flips. Summing yields the recurrence. It gives \(I_d(n)=o(n)\) for every fixed \(d\). Hence a square-free graph with an acyclic parity orientation and bounded-degree polynomial order on the odd shore alone obeys the asymptotic half bound. For unrestricted graphs using such an order, the same conclusion follows when \(\alpha\to0\).

Run `node acyclic_order_profiles.js` and compare stdout with *acyclic_order_profiles.json*. All numbers are integers. The finite computations and the all-dimensional comparison theorem have distinct hypotheses.
