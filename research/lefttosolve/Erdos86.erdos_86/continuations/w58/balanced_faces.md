# Classification and stability for two-edge square faces

For \(n\ge2\) write \(G\subseteq Q_n\), \(V=\{0,1\}^n\), and let \(\sigma_i(x)=+1\) if \(\{x,x\oplus e_i\}\) is present, and \(-1\) otherwise. This function is invariant under the flip \(T_i\). Define \(\chi_A(x)=(-1)^{\sum_{j\in A}x_j}\). A square is balanced when exactly two of its four edges belong to \(G\).

## Exact classification

Every graph with all faces balanced is specified uniquely by a matching of the \(n\) labeled directions, and one sign for each singleton or pair. For an unmatched \(i\), the sign function is \(\sigma_i=\pm\chi_{[n]\setminus\{i\}}\). For a matched pair \(i<j\), choose \(s\in\{-1,1\}\) and put
\[
 \sigma_i=s\chi_{[n]\setminus\{i,j\}},\qquad
 \sigma_j=-s\chi_{[n]\setminus\{i,j\}}.
\]
The direction count and graphs are labeled. Complementing every edge is in general a distinct graph.

To prove this, fix distinct directions \(i,j\). For the square based at any \(x\), with \(k_{ij}(x)\) retained edges, one has
\[
 (I+T_j)\sigma_i+(I+T_i)\sigma_j=2(k_{ij}-2).
\]
Set \(a_i(A)=\widehat{\sigma_i}(A)\) in the normalized Walsh basis. Flip invariance gives \(a_i(A)=0\) if \(i\in A\). If every face is balanced, then for all distinct \(i,j\notin A\), \(a_i(A)+a_j(A)=0\). When three or more directions are outside \(A\), applying this identity to the three pairs forces all coefficients to vanish. Hence \(f_i=\chi_{[n]\setminus\{i\}}\sigma_i\) has degree at most one. A Boolean degree-one function is a signed constant or a signed coordinate character. Indeed, squaring \(b_0+\sum b_j\chi_{\{j\}}\) shows that \(2b_0b_j=0\) for every \(j\) and \(2b_jb_k=0\) for distinct \(j,k\). Exactly one coefficient has modulus one. A nonconstant \(f_i=\pm\chi_{\{j\}}\) forces the opposite coefficient at \(j\) on \(A=[n]\setminus\{i,j\}\), giving the matching.

Conversely, on faces in a matched pair of directions, one pair of parallel edges is entirely present and the other entirely absent. On every other face each pair of parallel edges has exactly one present edge; these two edges are adjacent. Thus a matching of size \(m\) gives exactly \(m 2^{n-2}\) opposite-two faces, a fraction \(m/\binom n2\). The maximum is \(1/(n-1)\) for even \(n\) and \(1/n\) for odd \(n\). For \(n=2\), the four adjacent pairs arise from the empty matching and the two opposite pairs from the single perfect matching. At \(n=1\) there are no squares and the singleton formula gives the two possible graphs. A fraction of squares is meaningful only at \(n\ge2\).

## Quantitative Fourier bound

Define \(R=\sum_{i<j}\mathbb E_x[(k_{ij}(x)-2)^2]\), and put \(m=|[n]\setminus A|\) for each Walsh mode \(A\). Parseval gives the identity
\[
 R=\sum_A\sum_{i<j,\ i,j\notin A}(a_i(A)+a_j(A))^2.
\]
A single mode contributes \((m-2)\sum_{i\notin A}a_i(A)^2+(\sum_{i\notin A}a_i(A))^2\). This expression is nonnegative also when \(m\le2\), by the pair-sum identity. Multiplication by \(\chi_{[n]\setminus\{i\}}\) transfers a mode with \(i\notin A\) to level \(m-1\) in \(f_i\). Consequently, for every \(t\ge2\),
\[
 \sum_i\sum_{|S|\ge t}\widehat f_i(S)^2\le R/(t-1).
\]

## Stability at the sharp scale for the proportion of unbalanced squares

If \(q_n\), the proportion of unbalanced geometric squares, is \(o(1/n)\), then \(G_n\) differs from some exactly balanced graph in \(o(n2^{n-1})\) edges. No regularity or square-freeness assumption is required.

In fact, \(R\le 4\binom n2 q_n=o(n)\). Let \(\epsilon_i=\sum_{|S|>1}\widehat f_i(S)^2\). Their sum is \(o(n)\). By Markov, all but \(o(n)\) indices have \(\epsilon_i\le\eta_n\) for some \(\eta_n\to0\). For each such index, a constant or single-coordinate coefficient has modulus \(1-o(1)\), uniformly. Here is a direct justification. Write \(g=b_0+\sum b_j\chi_j\) for the low-degree projection of a Boolean \(f\); then \(\|f-g\|_2^2=\epsilon\) and \(\|g\|_2^2=1-\epsilon\). Cauchy–Schwarz gives \(\|g^2-1\|_1\le2\sqrt\epsilon\). The eighth moment of the centered sum is at most \(105(\sum b_j^2)^4\), by expanding and bounding each surviving even-multiplicity term with the sum over the 105 pairings of its eight indices. The constant coefficient is bounded by one. Thus \(\|g^2-1\|_4=O(1)\), and interpolation gives \(\|g^2-1\|_2=O(\epsilon^{1/6})\). Orthogonality of the nonconstant Walsh coefficients of \(g^2\) implies
\[
 4\sum_{r<s} b_r^2 b_s^2=O(\epsilon^{1/3}),
\]
including \(r=0\). Since the sum of the \(b_r^2\) is \(1-\epsilon\), their largest square is \(1-o(1)\).

On the good indices, retain the dominant signed constant as a singleton, or interpret the dominant linear coefficient of \(f_i\) as a nomination \(i\to j\). A nomination corresponds to a coefficient of \(\sigma_i\) at \(A_{ij}=[n]\setminus\{i,j\}\) of modulus \(1-o(1)\). When good \(j\) fails to nominate \(i\) with opposite sign, either \(a_j(A_{ij})=o(1)\) or the signs agree. In either case \(|a_i(A_{ij})+a_j(A_{ij})|\ge1/2\) for large \(n\). The number of such failed nominations is \(O(R)=o(n)\), since an unordered pair is used at most twice in this count. For nominations to a bad index \(j\), if \(|a_j(A_{ij})|\le1/2\), each failure costs at least \(1/9\) in \(R\) once \(n\) is large. The other cases contribute at most three nominations per bad \(j\), by Parseval at \(j\) and the distinct indices \(A_{ij}\). Thus all but \(o(n)\) good directions are singletons or belong to reciprocal pairs of opposite sign. Keep those, and make each remaining direction an arbitrary singleton. For each good preserved direction the disagreement fraction with its dominant signed character is \((1-|a_i|)/2=o(1)\); the remaining directions form an \(o(1)\) fraction. This proves the edit bound.

The scale cannot be relaxed to \(q_n=O(1/n)\), even if \(G_n\) is square-free and has density \(1/2\). For \(n\ge3\) and selector \(s=n\), take \(\sigma_i=\chi_{[n]\setminus\{i,s\}}\) for \(i\ne s\) and \(\sigma_s=\chi_{[n]\setminus\{s\}}\). All directions have density \(1/2\). Every nonselector face is balanced. On an \(i,s\) face the \(i\)-edges agree and the \(s\)-edges disagree, so exactly one or three edges are present. The fraction of unbalanced faces is exactly \(2/n\). In an exactly balanced graph, only an \(i\) matched to \(s\) can use the horizontal character \(\chi_{[n]\setminus\{i,s\}}\). At least \(n-2\) horizontal directions in any such graph therefore use a different Walsh character and disagree on exactly half their edges. The normalized distance from every balanced graph is at least \((n-2)/(2n)\).

## Finite verification

The script check_balanced_faces.py independently constructs all balanced labeled graphs in dimensions 2 through 5 by facet recursion. Once both balanced facets are fixed, each transverse edge \(uv\) forces the sum of the vertical bits at \(u,v\) to equal two minus the number of retained copies of the edge. Connectivity leaves only two initial values to try. Separately the script generates all oriented matching forms, compares the entire sets and directly counts unbalanced and opposite faces in every graph. The enumerated totals are respectively 6, 20, 76, and 312. This establishes a restricted finite classification and stability result. General square-free graphs may have many faces with one or three edges, so the Erdős 86 root remains open.
