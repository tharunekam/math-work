# An unused-column refinement of the optimal-cone variance bound

For the minimum size-\(k\) matching cost \(C\) on an \(m\times n\) independent rate-one exponential board, let \(b=1+\max(m,n)-k\). For every real \(x<b\),
\[
      \operatorname{Var}_x(C)\le\frac{\mathbb E_x C}{b-x}
                       \le\frac{k}{(b-x)^2}.
\]
Consequently \(F(z)=\mathbb E e^{zC}\ne0\) if \(\Re z<b\) and
\[
                |\Im z|<\sqrt{2/k}\,(b-\Re z).
\]
This extends ALL_RECTANGLE_OPTIMAL_CONE_VARIANCE_TUBE.md by using one family of unused vertices. The physical normalization is \(\alpha=mn/k\); this result does not cover the full disk \(|z|<\alpha\).

Transpose if necessary so \(n=\max(m,n)\). Fix an optimal size-\(k\) matching \(M\) and write \(a_i\ge0\) for its selected entries, with selected rows \(r_i\), selected columns \(c_i\), and unused column set \(D\) of size \(n-k\). By the preceding optimal-cone argument, the conditional density of the selected entries is proportional to \(e^{-\sum_i a_i}g(a)\), where \(g\) is the probability over all other exponential entries that \(M\) is optimal.

For every \(i\) and \(c\in D\), replacing only edge \((r_i,c_i)\) with \((r_i,c)\) is feasible. Optimality requires \(Y_{r_i,c}\ge a_i\). Change variables \(Y_{r_i,c}=a_i+W_{r_i,c}\) in those disjoint entries, all \(W_{r_i,c}\ge0\). Keep all other unselected entries in their original coordinates, writing them also as \(W\). The product exponential density supplies an exact factor \(e^{-(n-k)\sum_i a_i}\). For a rival \(M'\), let \(I(M')\) be the selected indices whose original edges are absent from \(M'\), and let \(J(M')\) be the indices whose row \(r_i\) is matched to an unused column in \(M'\). A matching uses at most one edge per row, so \(J(M')\subseteq I(M')\), with no repeated indices. Its optimality inequality becomes
\[
       \sum_{i\in I(M')\setminus J(M')}a_i
                   \le\sum_{e\in M'\setminus M}W_e .
\]
Thus on the positive orthant \(g(a)=e^{-(n-k)\sum_i a_i}\tilde g(a)\). The residual \(\tilde g\) extends to every \(a\in\mathbb R^k\) by integration of the remaining exponential density over precisely the displayed constraints and \(W\ge0\). It is positive, at most one, coordinatewise nonincreasing, and log-concave by Prékopa. These properties use the nonnegative coefficients in the new left sides. Consequently the density of the selected entries under \(e^{xC}\) has exactly the form of (2) in ALL_RECTANGLE_OPTIMAL_CONE_VARIANCE_TUBE.md with \(s=b-x>0\) and \(V=-\log\tilde g\). The density also proves existence of the transform and its first two derivatives for \(x<b\), by comparison to the product rate-\(s\) exponentials locally in \(x\). Its variance bound and the centered characteristic-function inequality give the result.

Unit shifts on both the unused-row and unused-column families need a different argument: for \(k=2,m=n=3\) with \(M=\{(1,1),(2,2)\}\), the rival \(\{(1,3),(3,1)\}\) would produce \(a_2-a_1\le W_{13}+W_{31}\). The residual coordinatewise monotonicity used here follows for the one-sided shifts.
