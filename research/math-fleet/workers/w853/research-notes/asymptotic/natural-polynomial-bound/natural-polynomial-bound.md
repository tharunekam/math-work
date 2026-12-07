# A polynomial bound for the normalized natural permanent

Let \(J=\mathbf1\mathbf1^\mathsf{T}/n\), \(S=J-B\), and assume \(B\) is real symmetric positive semidefinite, \(B\mathbf1=0\), \(B_{ii}=1/n\), and \(\operatorname{tr}B^2\le9/25\). For every \(n\ge225\),
\[
 \frac{\operatorname{per}S}{n!/n^n}<1.275 .
\]
Under the same assumptions and \(n\ge1024\) the bound is \(1.253\); for \(n\ge131072\) it is \(1.251\). This applies to the scaled natural distance matrix whenever the displayed trace bound has been established. The estimate uses just polynomial moments; in particular the cutoff at 425000 needs no exceptional Gaussian events to bound its natural permanent by \(1.28\).

## Permanent expansion

Choose a complex circular Wick vector through bidegree \((n,n)\) and let \(Z=B^{1/2}g\). A finite positive law with these polynomial moments is given in finite-wick-cubature.md, tree 658a26fa1086e1a2f3acccf8abcb09ea4d877d19. The product has \(\sum_i Z_i=0\) pointwise. Set \(e_k=e_k(Z)\), \(p_j=\sum_i Z_i^j\) and \(A_k=n^k/(n)_k\), where \((n)_k\) is falling. Expand the permanent in its \(B\)-entries, then sum the Wick identities over the two \(k\)-subsets to get exactly
\[
 H=\sum_{k=0}^n(-1)^k A_k {\mathbb E}|e_k|^2 .
\]
Indeed, each selected pair of row and column subsets leaves a constant \(J\)-minor \((n-k)!/n^{n-k}\). Removing negative odd terms gives an upper bound.

For a homogeneous polynomial of degree \(k\), use the norm \(\|f\|_{(k)}^2={\mathbb E}|f(g)|^2/k!\). The coefficient identity makes it the Euclidean norm of the symmetric coefficient tensor: the coefficient of \(z^\alpha\) is spread across \(k!/\alpha!\) equal entries. Products correspond to the orthogonal symmetrization of tensor products, so \(\|fg\|_{(k+l)}\le\|f\|_{(k)}\|g\|_{(l)}\). Wick gives
\[
 \|p_j\|_{(j)}^2=\sum_{i,l} B_{il}^j
 \le\sum_{i,l}|B_{il}|^j
 \le n^{-(j-2)}\operatorname{tr}B^2 \quad(j\ge2),
\]
using \(|B_{il}|\le\sqrt{B_{ii}B_{ll}}=1/n\). Newton's equations \(k e_k=\sum_{j=1}^k(-1)^{j-1}e_{k-j}p_j\) have \(p_1=0\). For an integer \(d\ge1\) with \(n\ge d^2\), put \(c_0=1\) and
\[
 c_k=\frac{3}{5k}\sum_{j=2}^k d^{2-j}c_{k-j}.
\]
Induction gives \({\mathbb E}|e_k|^2\le k!c_k^2\).
For each fixed \(k\le40\), \(A_k=\prod_{i=0}^{k-1}(1-i/n)^{-1}\) decreases with \(n\). In this sum use \(A_k\) at the integer lower endpoint \(n_0\) and \(d=\lfloor\sqrt{n_0}\rfloor\).

## Degree tail

For any deterministic \(z\) of sum zero, Cauchy's coefficient inequality and the arithmetic/geometric mean give
\[
 |e_k(z)|^2\le R^{-2k}\left(1+\frac{R^2}{n}\sum_i|z_i|^2\right)^n .
\]
Indeed the average of \(|1+Re^{i\theta}z_i|^2\) over \(i\) is the expression in parentheses. Optimize \(R^2=k n/((n-k)\|z\|^2)\); for \(k=n\) take the limit \(R\to\infty\), and use the trivial case separately if \(z=0\). As \({\mathbb E}\|Z\|^{2k}=k! h_k(B)\), the resulting bound is
\[
 A_k {\mathbb E}|e_k|^2
 \le h_k(B)\bigg[\binom nk(k/n)^k(1-k/n)^{n-k}\bigg]^{-1}.
\]
The denominator is the mode probability of \(\operatorname{Bin}(n,k/n)\), which has variance at most \(k\). The interval of radius \(2\sqrt k\) around \(k\) has probability at least \(3/4\) and contains at most \(4\sqrt k+1\) integers. The adjacent probability ratios put a mode at \(k\), including the degenerate endpoint. Hence the bracket inverse is at most \((4/3)(4\sqrt k+1)<7\sqrt k\) for \(k\ge1\).

The eigenvalues of \(B\) are in \([0,3/5]\) and sum to one. Convexity and the value at zero give \(-\log(1-3u/2)\le(5u/3)\log10\) on this interval. Therefore
\[
 \sum_{k\ge0}(3/2)^kh_k(B)=\prod_i(1-3\lambda_i/2)^{-1}\le10^{5/3}<50 .
\]
Since \(\sqrt k(2/3)^k\) decreases for integer \(k\ge1\), the sum of the positive upper bounds for all \(k\ge41\) is at most \(2450(2/3)^{41}<0.000148\). The infinite series in this argument concerns scalar eigenvalues; only the finite Wick moments \(k\le n\) are needed.

The companion exact rational checker evaluates the even terms through \(40\) and this common tail. For instance, at the first endpoint the finite sum is \(<1.274169\). A complete implementation may replace the one use of Cauchy's coefficient inequality by averaging the polynomial over the \(n+1\) roots of unity; each coefficient through \(n\) is extracted exactly. All manipulations then reduce to finite sums, real scalar inequalities and diagonalization.
