# Equality structure for quadratic vacancy

Let a square-free subgraph of the binary cube have quadratic directional presence indicators \(f_i\) over \(\mathbb F_2\). Let \(p\) be the edge density and \(v\) the empty-face fraction. Along any sequence with \(n\to\infty, p\to1/2, v\to1/8\), let \(A\) consist of the nonconstant affine rows. Then

- \(|A|=(1/2+o(1))n\).
- For all but \(o(n^2)\) pairs \(i\in A,j\notin A\), the polynomial identity \(\partial_i f_j=f_i\) holds everywhere.
- For every \(\delta>0\), all but \(o(n)\) rows outside \(A\) have polar rank at least \((1/4-\delta)n\).

The constant \(1/4\) in the last assertion is optimal. Polar rank is the rank of the alternating matrix of quadratic coefficients, including zero rows and columns for unused coordinates. All derivatives below are binary first differences.

## Keeping track of the loss in the vacancy bound

We use the signed two-row identity and the bounded-translate vacancy theorem proved in *quadratic_vacancy_bound.md*. Write \(r_i\) for the polar rank. For any affine \(\ell\), \(|\mathbb E(-1)^{f_i+\ell}|\le2^{-r_i/2}\). The mean \(|p_i-1/2|\) tends to zero by the bounded-degree row theorem. Thus discarding \(o(n)\) directions leaves all row densities uniformly within \(o(1)\) of one half. In particular constant rows can be discarded.

From any subsequence take a further subsequence on which the proportions of rows at each fixed rank converge. Write \(a\) for the limiting affine proportion, \(\alpha_R\) for the limiting proportion with rank below \(R\), and \(\alpha=\lim_{R\to\infty}\alpha_R\). For fixed \(R>2\), the low-low contribution to \(v\) tends to zero, while the high-high contribution is at most \(2^{-R/2}/2+o(1)\). An affine-low/high pair has vacancy at most \((1+2^{-R/2})/4+o(1)\). On a nonaffine-low/high pair the bound improves to \((1/2+2^{-R/2})/4+o(1)\), since a nonzero alternating matrix has rank at least two. Summing the contributions, first taking the dimension limit and then the rank-cutoff limit, gives
\[
 \limsup v\ \le\ \tfrac12\alpha(1-\alpha)
                     -\tfrac14(\alpha-a)(1-\alpha).
\]
The first term is at most \(1/8\), attained only at \(\alpha=1/2\). Equality forces \(a=\alpha=1/2\). This holds on every such further subsequence. In particular half the rows are affine in the limit, and the proportion at any fixed positive rank tends to zero.

Pairs of nonaffine rows contribute \(o(1)\) to vacancy. Indeed for any fixed \(R\) the nonaffine rows of rank below \(R\) form \(o(n)\) exceptions, and pairs of ranks at least \(R\) satisfy the preceding high-high bound. Affine-affine pairs also contribute \(o(1)\) by the bounded-translate theorem. If \(i\in A,j\notin A\), the signed identity is
\[
 4v_{ij}=\mathbb E(-1)^{f_i+\partial_i f_j}
           +(1+(-1)^{\partial_j f_i})(1-2p_j).
\]
Here \(p_i=1/2\) and \(\partial_j f_i\) is constant. The error has vanishing pair average in absolute value. The first expectation is \(1,0\), or \(-1\), since both summands in the exponent are affine. The value \(1\) means equality of the two functions everywhere. The cross pairs are asymptotically half of all pairs, and all the limiting vacancy \(1/8\) occurs on them. Their mean first expectation must therefore tend to one. This proves the second assertion.

## A finite rank certificate

For any fixed row \(j\) let \(A_j=\{i\in A:i\ne j,\ \partial_i f_j=f_i\}\), of size \(m\). For \(i,k\in A_j\) distinct, the coefficient of \(x_i x_k\) in \(f_j\) is \(\partial_k f_i=\partial_i f_k\), since first differences commute. If this coefficient is zero, both \(f_i,f_k\) are independent of bits \(i,k\). Their supports are disjoint by square-freeness and each has density one half, so \(f_k=1+f_i\) everywhere. Two distinct axes in \(A\) cannot have the same affine row: such a row would omit both bits and its nonempty support would give a full square. Hence each row has at most one complement in \(A\). The induced polar matrix on \(A_j\) is the adjacency matrix of a complete graph with a matching removed.

Choosing one endpoint from each removed edge and all singleton vertices yields a complete principal submatrix of order \(d\ge\lceil m/2\rceil\). Its rank over \(\mathbb F_2\) is \(2\lfloor d/2\rfloor\), since its kernel consists of the zero vector and possibly the all-ones vector. Thus \(r_j\ge\lceil m/2\rceil-1\). The second assertion implies \(|A_j|\ge(1/2-o(1))n\) for all but \(o(n)\) rows outside \(A\), yielding the claimed lower bound.

## Sharpness of the rank bound

Take \(n=4t, t\ge2\) and two banks of \(2t\) axes each, called \(X,Y\). Split \(X\) into \(t\) pairs. Let \(u_h\) be the parity of the bits in pair \(h\), and assign constants \(b_i=0,1\) to its two axes. Define
\[
 Q(x)=\sum_{h<k}u_hu_k+\sum_{i\in X}b_i x_i,\qquad
 f_i=\partial_i Q\ (i\in X),\qquad
 f_j=Q+\sum_{k\in Y\setminus\{j\}}x_k\ (j\in Y).
\]
Every row has density one half. In \(X\), the two rows of each pair are complements and omit both bits. Rows on different pairs switch under the opposite flip. In \(Y\), any two rows switch under the opposite flip. All within-bank faces therefore have exactly two edges. For \(i\in X,j\in Y\), the two \(i\)-edges agree. When present, the \(j\)-edges differ since \(\partial_i f_j=f_i\). When absent, the \(j\)-edges agree, and their common bit is fair conditional on \(X\) by the remaining \(Y\)-parity. Exactly one quarter of cross faces are empty. Thus \(v\to1/8\). The polar matrix of \(Q\) is the pullback of the complete-graph matrix on \(t\) coordinates by the surjective pair-parity map. Its rank is exactly \(2\lfloor t/2\rfloor=n/4+O(1)\).

*quadratic_vacancy_equality.py* checks every quadratic from two through five variables for the finite matrix certificate with its own gradient rows. It also computes every row density, polar rank and face occupancy of paired examples through dimension 12.
