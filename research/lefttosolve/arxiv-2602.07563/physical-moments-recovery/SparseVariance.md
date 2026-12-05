# A finite variance upper bound and the first rectangular correction

Let \(1\le k\le\min(m,n)\), let the \(N=mn\) edge costs be independent rate-one exponentials, and let \(C\) be the minimum cost of a matching of cardinality \(k\). Write \(h=N/k,\ Y=hC\). If \(T_1<\cdots<T_N\) are the ordered edge costs and \(G_j=T_j-T_{j-1}\) with \(T_0=0\), set
\[
 S=h\sum_{i=1}^kT_i,\qquad R=Y-S,\qquad
 V=\operatorname{Var}(S)=h^2\sum_{j=1}^k\frac{(k-j+1)^2}{(N-j+1)^2}.
\]
The edge-label permutation is uniform and independent of all the spacings. The companion note proves \(\operatorname{Cov}(S,R)\ge0\), hence \(\operatorname{Var}(Y)\ge V\).

## An explicit finite rectangle bound

Define the falling factorial \((x)_{\underline k}=x(x-1)\cdots(x-k+1)\). The probability that the cheapest \(k\) labels contain conflicting edges is
\[
 p=1-\frac{(m)_{\underline k}(n)_{\underline k}}{(N)_{\underline k}}.
\]
Indeed, the numerator counts ordered choices with distinct rows and columns, and the denominator counts ordered choices of distinct cells. Form a list of nonnegative means by including
\[
 u_j=h\frac{(j-2)_+}{N-j+1}\quad (1\le j\le k),\qquad
 v_a=h\frac{k-a}{(m-a)(n-a)}\quad(1\le a<k).
\]
Put \(D=(\sum_j u_j+\sum_a v_a)^2+\sum_j u_j^2+\sum_a v_a^2\). On every feasible rectangle,
\[
 0\ \le\ \operatorname{Var}(Y)-V
 \ \le\ p\bigl(D+2\sqrt{VD}\bigr).
 \tag{1}
\]

**Proof.** Condition first on the identities in the first \(k\) positions of the edge permutation. Scan them in increasing cost order, accepting every edge disjoint from those already accepted. This gives a maximal matching of size \(r\ge1\). No one of the first \(k\) edges lies in its unused \((m-r)\)-by-\((n-r)\) rectangle. Conditional also on the first \(k\) cost values, the edges of this unused rectangle have independent rate-one exponential residuals over \(T_k\). Greedily complete the matching in this rectangle. At size \(a\), the waiting time \(H_a\) to the next chosen edge is exponential of rate \((m-a)(n-a)\). The exponential race and memorylessness make the successive \(H_a\) independent, and independent of the first \(k\) spacings conditional on the first \(k\) labels. This argument follows the unused rectangle only. It requires no assumption on the costs of edges already discarded.

Subtracting the costs of the first \(k\) unrestricted edges from the cost of this feasible completion gives
\[
 R/h\le \sum_{\text{rejected }i\le k}(T_k-T_i)
       +\sum_{a=r}^{k-1}(k-a)H_a .
\]
The coefficient of \(G_j\) in the first sum counts rejected positions \(i<j\), and is at most \((j-2)_+\) because the first edge was accepted. Pad the second sum, when necessary, with additional independent exponentials of the specified rates indexed by \(1\le a<r\). It follows that conditional on every first-\(k\) label history, the nonnegative \(R\) is bounded under this coupling by a sum of independent scaled exponentials with respective means \(u_j,v_a\). Its conditional second moment is at most \(D\). Outside the collision event \(R=0\). The distribution of \(S\) and hence its mean and variance are unchanged by conditioning on those labels. Thus
\[
 \mathbb E R^2\le pD,\qquad
 |\operatorname{Cov}(S,R)|\le
 \mathbb E\bigl[|S-\mathbb E S|R\bigr]\le p\sqrt{VD}.
\]
The last inequality applies Cauchy–Schwarz separately on each collision label history. Variance addition and \(\operatorname{Var}R\le\mathbb ER^2\) give (1). At \(k=1\), \(p=D=0\) and both sides coincide.

## First-order sparse expansion

For each fixed \(k\), put \(\lambda=1/m+1/n\). As both side lengths grow, with no restriction on their ratio,
\[
 \begin{split}
 \mathbb EY&=\frac{k+1}{2}+\frac{k^2-1}{6}\lambda+O_k(\lambda^2),\\
 \operatorname{Var}(Y)&=\frac{(k+1)(2k+1)}{6k}
                    +\frac{k^2-1}{6}\lambda+O_k(\lambda^2).
 \end{split}
 \tag{2}
\]
The two linear coefficients coincide. The exact finite mean of Coppersmith–Sorkin and exact second moment of Wästlund already determine these coefficients. The following gives a direct explanation in terms of the positions of a single conflicting pair.

**Proof.** Rank one is immediate. For fixed \(k\ge2\), expose the first \(k+1\) edge labels, independent of the first \(k+1\) spacings. A given pair conflicts with probability \(\rho=(m+n-2)/(N-1)=\lambda+O(1/N)\). Two distinct prescribed conflict pairs occur together with probability \(O_k(\lambda^2)\). For pairs sharing a position expose their common label first and then both other labels. For disjoint pairs expose the endpoints of one pair before the two endpoints of the other pair. In either case each required conflicting draw has at most \(m+n-2\) admissible labels out of at least \(N-3\). A union bound over the fixed set of pairs proves that the chance of two or more conflicts is \(O_k(\lambda^2)\). The chance that a prescribed pair is the unique conflict is therefore \(\rho+O_k(\lambda^2)\).

If there is no conflict within the first \(k\) edges, \(R=0\). If positions \(i<j\le k\) are the sole conflict among the first \(k+1\), the best matching excludes the more expensive edge at \(j\) and adds edge \(k+1\). This is feasible, and any matching must discard one member of the pair and pay for at least one edge of cost at least \(T_{k+1}\). Any additional replacements can only increase this lower bound. Thus the conditional identity is
\[
 R=h(T_{k+1}-T_j).
\]
The contribution of histories with two or more conflicts to \(\mathbb ER,\ \mathbb ER^2,\ \mathbb E[(S-\mathbb ES)R]\) is \(O_k(\lambda^2)\). For detail, condition on any first-\(k+1\) label history and greedily select up to \(k\) among these edges. If \(k\) were selected, \(Y\le hkT_{k+1}\). Otherwise the matching is maximal and can be greedily extended in its unused rectangle as in the finite proof. Consequently \(Y\) is bounded by \(hkT_{k+1}+h\sum_{a=1}^{k-1}(k-a)H_a\) conditional on that history, with the same padding convention. For \(m,n\ge2k+2\), this bound has uniformly bounded second moment depending only on \(k\). This follows termwise from the bounded ratios \(N/(N-j+1)\) and \(N/((m-a)(n-a))\) for these indices. Since \(0\le S,R\le Y\), conditional Cauchy–Schwarz gives the required uniform bounds before averaging.

For one unique pair with larger position \(j\), put \(b=k+1-j\). Each \(hG_\ell\) with \(\ell\le k+1\) has mean \(1/k+O_k(1/N)\) and variance \(1/k^2+O_k(1/N)\). Independence gives, conditionally on that label history,
\[
 \mathbb ER=b/k+O_k(1/N),\qquad
 \mathbb ER^2=(b^2+b)/k^2+O_k(1/N),
\]
\[
 \mathbb E[(S-\mathbb ES)R]=b(b-1)/(2k^2)+O_k(1/N).
\]
There are \(k-b\) choices for the earlier position. Thus the respective linear coefficients in \(\mathbb EY\) and \(\operatorname{Var}Y\) are
\[
 \frac1k\sum_{b=1}^{k-1}(k-b)b=
 \frac2{k^2}\sum_{b=1}^{k-1}(k-b)b^2=\frac{k^2-1}{6}.
\]
For the variance use \(2\mathbb E[(S-\mathbb ES)R]+\mathbb ER^2-(\mathbb ER)^2\), with the last term \(O_k(\lambda^2)\). Finally \(\mathbb ES=(k+1)/2+O_k(1/N)\), \(V=(k+1)(2k+1)/(6k)+O_k(1/N)\), and \(1/N\le\lambda^2/4\). This proves (2).

## Sources and scope

Alm and Sorkin studied fixed-rank mean and variance asymptotics in 2002. Wästlund’s exact second moment for arbitrary finite \(k,m,n\) appears in Proposition 13.1, equation (55), of *The mean field traveling salesman and related problems*, Acta Mathematica 204 (2010). Linusson and Wästlund proved the rectangular expected-value formula conjectured by Coppersmith and Sorkin. These results precede this note. The accompanying exact-rational regression reconstructs their finite moments independently of the collision argument. The arguments in this note are mathematical proofs; the related Lean modules check specified sublemmas of the companion note.

- S. E. Alm and G. B. Sorkin, [Exact expectations and distributions for the random assignment problem](https://doi.org/10.1017/S0963548302005114), Combinatorics, Probability and Computing 11 (2002), 217–248.
- S. Linusson and J. Wästlund, [A proof of Parisi's conjecture on the random assignment problem](https://doi.org/10.1007/s00440-003-0308-9).
- J. Wästlund, [The mean field traveling salesman and related problems](https://doi.org/10.1007/s11511-010-0046-7).
