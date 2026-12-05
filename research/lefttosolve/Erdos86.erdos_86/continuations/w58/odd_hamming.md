# Local one-edge and three-edge imbalance in all-odd signings

Assign signs \(+1,-1\) to present and absent edges of \(Q_n\), respectively. Suppose every square has sign product \(-1\); its retained edges number one or three. Write \(S\) for the signed adjacency matrix, \(A\) for the ordinary adjacency matrix, \(h=S\mathbf{1}\), and \(N=2^n\). In dimension \(n\ge 2\), let \(b(x)\) be the number of three-edge squares through \(x\) minus the number of one-edge squares through \(x\), divided by \(\binom n2\).

The standard identity \(S^2=nI\) follows by cancellation of the two signed paths at distance two. In particular \(\sum_x h(x)^2=nN\). A direct local face count gives the additional identity
\[
 2\binom n2 b(x)=(n-2)h(x)+(Ah)(x).
\]
Each face contributes its signed edge sum, equal to twice its three-minus-one contribution. At \(x\), each incident edge occurs \(n-1\) times and the remaining edge sum is \((Ah)(x)-h(x)\).

### Extremal concentration

In any odd dimension \(n\ge3\), the fraction of roots with \(|h(x)|=n\) is at most \(1/(n+1)\). In fact every other root contributes at least 1 to the signed-degree second moment by parity. At any root with \(b(x)=1\), at most one incident edge is missing, since two missing edges on their common face preclude three retained edges. Similarly \(b(x)=-1\) implies at most one incident edge is present. Hence \(|h(x)|\ge n-2\) on \(\{|b|=1\}\). For odd \(n\ge5\) the fraction of this union is at most \(1/(n-3)\), by the same second moment and parity. For even \(n>2\) the bound \(n/(n-2)^2\) follows without parity. Thus the extreme local face imbalance can occur at most on a fraction \((1+o(1))/n\).

### Matching obstruction in Hamming dimensions

Let \(n=2^r-1\), \(r\ge2\). Use the binary Hamming code \(P\), whose parity-check columns are all nonzero words in \(\mathbb F_2^r\). Every word outside \(P\) has nonzero syndrome equal to exactly one column, hence a unique neighbor in \(P\). Its \(N/(n+1)\) closed radius-one stars partition the cube.

Start from the signing \(\sigma_i(x)=(-1)^{x_1+\cdots+x_{i-1}}\). A vertex switch multiplies each edge sign by the product of the phases at its endpoints and preserves every face product. For any prescribed signs \(t_c\) at the centers \(c\in P\), choose phases on each star so every edge incident to \(c\) has sign \(t_c\). The disjointness of the stars makes this compatible. Then \(h(c)=nt_c\). The second moment and odd parity leave exactly unit squared degree at every noncenter. At a center the identity \(Sh=n\mathbf 1\) gives \(n=t_c\sum_{v\sim c} h(v)\). This forces \(h(v)=t_c\) on every one of its neighbors. Thus all codeword signs can be prescribed and the exact signed degrees everywhere are determined.

Set all \(t_c=+1\). The graph is square-free and its edge density is \(1/2+1/(n+1)\). Every face through a center has three edges. The local identity above gives \(b(c)=1\) on centers and \(b(v)=3/n\) off centers, since a noncenter has exactly one center neighbor. For \(n\ge7\), the fraction of roots with extreme face imbalance is exactly \(1/(n+1)\). The construction attains the exact bound on \(\{|h|=n\}\) and the asymptotic leading constant in the upper bound on \(\{|b|=1\}\) along this sequence. In particular a uniform-in-root cancellation estimate is impossible even for all-odd, above-half graphs, whereas the density excess in these examples tends to zero.

The all-odd cube identity and the Hamming-code construction in lengths 3 and 7 have existing sources. Wang’s weighted eigenvector constructions use the perfect-code decomposition in Lemmas 2.1 and 3.2. Here the application records the incident-square imbalance and its concentration bound. No literature-priority claim is made. [Lujia Wang, The frustration index of fully frustrated hypercubes](https://arxiv.org/abs/2611.14906)

The independent finite check in check_odd_hamming.py enumerates all faces and validates both a constant-center and a mixed-center assignment at dimensions 3, 7 and 15. The positive-assignment counts of (one-edge, three-edge) faces are (0,6), (168,504) and (322560,537600), respectively.
