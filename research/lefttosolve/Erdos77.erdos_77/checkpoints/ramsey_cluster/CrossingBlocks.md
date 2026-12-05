# Long intervals of intermediate Ramsey growth

Put $F(n)=\log R(n,n)$ and $y_n=F(n)/n$ for positive integers $n$. The numerator is monotone. Suppose $0<\alpha<\beta$, and $y_n\ge\beta$ and $y_n\le\alpha$ both occur arbitrarily late. Starting at any late high value, take the first subsequent low index $m$ and the last high index $j<m$. Every integer strictly between $j$ and $m$ has normalized rate strictly between $\alpha$ and $\beta$. Monotonicity gives

$$
\beta j \le F(j) \le F(m) \le \alpha m.
$$

The intervening block occupies at least $m(1-\alpha/\beta)-1$ indices among $0,\ldots,m-1$. Since these $m$ are unbounded, the set of intermediate indices has upper natural density at least $1-\alpha/\beta$. The recurrence assumptions hold whenever both thresholds lie strictly between the lower and upper subsequential logarithmic rates.

The Lean file proves the two finite quantified statements for an arbitrary monotone real numerator, including the endpoint correction in the count. In the Ramsey specialization the positive-index numerator is $F(n)=\log R(n,n)$. Setting $F(0)=0$ preserves monotonicity, since the logarithms at positive indices are nonnegative. A nondegenerate interval of cluster points is compatible with the bound.

The RamseyOccupancy.lean module instantiates the count with the pinned diagonal Ramsey numbers and the liminf/limsup hypotheses. RamseyMesh.lean tests convergence on samples whose adjacent index ratios tend to one, including the square indices.
