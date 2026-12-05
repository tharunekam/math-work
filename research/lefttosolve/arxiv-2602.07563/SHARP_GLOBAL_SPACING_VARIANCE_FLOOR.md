# The sharp dimension-uniform variance floor and centered convex order

Let \(N=mn\) and let \(C\) be the minimum cost of a size-\(k\) matching in an \(m\)-by-\(n\) array of independent unit-rate exponentials, \(1\le k\le\min(m,n)\). Write \(Y=NC/k\). For independent unit exponentials \(E_j\) define
\[
 B_{m,n,k}=\sum_{j=1}^k d_jE_j,\qquad
 d_j=\frac{N(k-j+1)}{k(N-j+1)} .
\]
Then \(B_{m,n,k}-\mathbb E B_{m,n,k}\) is below \(Y-\mathbb EY\) in convex order. In particular,
\[
 \operatorname{Var}(Y)\ \ge\ \sum_{j=1}^k d_j^2\ \ge\
 \frac{(k+1)(2k+1)}{6k}.
\]
The right-hand side is the infimum over all feasible integer dimensions for each fixed \(k\). For \(k\ge2\) the first inequality is strict at every finite board. This strengthens the \(k/8\) floor in [the two-sided variance estimate](UNIFORM_RECTANGULAR_VARIANCE.md). The observable here is the original matching cost.

## Condition on the order of all entries

The rank permutation of the \(N\) entries is uniform and independent of the successive ordered spacings. By the memoryless race of exponentials, the \(j\)-th spacing is \(D_j=E_j/(N-j+1)\); all \(D_j\) are independent. For a fixed ordering and a fixed matching \(M\), the coefficient of \(D_j\) in its cost is the number of its edges of rank at least \(j\). At most \(j-1\) of its \(k\) edges lie earlier. Subtracting \((k-j+1)_+\) from each coefficient leaves a nonnegative integer. Consequently, on the same probability space,
\[
 Y=B_{m,n,k}+R,\qquad R\ge0,
\]
where \(R\), conditionally on any rank permutation, is a minimum of finitely many linear functions of the spacings with nonnegative coefficients. In particular \(R\) is coordinatewise nondecreasing in all spacings. \(B_{m,n,k}\) is independent of the permutation.

For any convex Lipschitz function \(f\), choose a nondecreasing bounded subgradient \(g\). The subgradient inequality at \(X=B_{m,n,k}-\mathbb E B_{m,n,k}\) gives
\[
 \mathbb E f(Y-\mathbb E Y)-\mathbb E f(X)\ge
 \mathbb E[g(X)(R-\mathbb E R)]\ge0 .
\]
For the last inequality, condition on the rank permutation and apply positive association of an independent product law to the two increasing functions \(g(X)\) and \(R\). The conditional mean of \(g(X)\) does not depend on the permutation. Truncation of \(R\) justifies this step for the unbounded cost. Applying the result to \(f_s(x)=(x-s)_+\) for every real \(s\), and using equality of the centered means, proves the asserted convex order. Alternatively the variance inequality follows directly from \(\operatorname{Cov}(B_{m,n,k},R)\ge0\). For \(k\ge2\), the cheapest \(k\) entries form a matching with positive probability and fail to do so with positive probability. Since entries are almost surely distinct, \(R\) is zero on the first event and positive on the second. Its variance is therefore positive.

The exact finite-board bound follows from \(\operatorname{Var}E_j=1\). Since \(d_j\ge(k-j+1)/k\), summing the squares gives the dimension-uniform expression. For real \(\theta<1\) this comparison also bounds the centered moment generating function from below:
\[
 \mathbb E e^{\theta(Y-\mathbb EY)}
 \ \ge\ \prod_{j=1}^k e^{-\theta d_j}(1-\theta d_j)^{-1}.
\]
Indeed \(d_j\le1\), and convex order applies by monotone approximation after subtracting a supporting line. The usual physical integrability on the open unit disk suffices; for negative \(\theta\) the transform is finite since \(Y\ge0\).

## Sharpness for every fixed rank

Construct a greedy matching on the same array by taking the cheapest available edge and removing its row and column at each step. Conditionally on the winner and its value, the remaining available entries after subtracting that value are independent unit exponentials. Thus the normalized greedy cost \(G\) has the law of a sum of independent unit exponentials with scales
\[
 g_j=\frac{N(k-j+1)}{k(m-j+1)(n-j+1)},\qquad 1\le j\le k .
\]
Pointwise \(0\le B_{m,n,k}\le Y\le G\). The first two raw moments of each comparison variable with scales \(h_j\) are \(\sum h_j\) and \((\sum h_j)^2+\sum h_j^2\). At fixed \(k\) with both dimensions tending to infinity, \(d_j\) and \(g_j\) both tend to \((k-j+1)/k\). Squeezing the two raw moments separately gives convergence of the variance to \((k+1)(2k+1)/(6k)\). The same argument squeezes all fixed positive integer raw moments. This sharpness argument also gives explicit finite-board upper bounds by subtracting the squared lower mean from the greedy second moment.

The comparison concerns real random variables and real convex tests. The unrestricted complex zero-free disk for the physical transform remains open.
