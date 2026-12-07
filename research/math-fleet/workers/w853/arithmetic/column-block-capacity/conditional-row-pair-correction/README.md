# A rational correction to the Gibbs permanent comparison

Let $B,F$ be nonnegative square matrices with the same positive support and nonzero permanents. Write $P=\operatorname{per}(B)$. Give each allowed permutation probability proportional to its weight in $B$, and set $G=\mathbb E_B\sum_i\log(F_{i,\pi(i)}/B_{i,\pi(i)})$. Take any collection of disjoint row pairs. For one row pair $i,j$ and column pair $a<b$, let $u=B_{ia}B_{jb}$, $v=B_{ib}B_{ja}$, $x=F_{ia}F_{jb}$, $y=F_{ib}F_{ja}$ and let $M$ be the permanent after deleting these rows and columns from $B$. Boxes with only one allowed orientation contribute zero. Then

$$
\log\frac{\operatorname{per}(F)}{P}
\ge G+\frac1P\sum_{(i,j)}\sum_{\substack{a<b\\uv>0}}
\frac{2M(uy-vx)^2}{(u+v)(x+y)^2}.
$$

Condition on the unordered columns assigned to every row pair and on the exact columns assigned to all singleton rows. Under the reference distribution the orientations within the different boxes are conditionally independent. The probability that one pair sees a specified column box is $M(u+v)/P$. Apply Jensen's inequality to the conditional expectation of the likelihood ratio. Compared with the ordinary Gibbs bound this adds the sum, over boxes, of $M(u+v)/P$ times the relative entropy of the Bernoulli laws with parameters $p=u/(u+v)$ and $q=x/(x+y)$. For fixed $p$ the derivative of this entropy with respect to $q$ is $(q-p)/(q(1-q))$. Integration from $p$ to $q$, using $q(1-q)\le1/4$, gives the lower bound $2(p-q)^2$. Substitution gives the displayed correction. Each summand is nonnegative. Thus any subset of column boxes and any certified lower bounds for the associated double minors give valid corrections. Maximizing the sum over disjoint row pairs is an ordinary maximum-weight matching problem.

The W32 investigation supplied the conditional row-pair decomposition. This packet gives the rational divergence bound and checks its effect on complete small orders. The checker computes lower logarithmic bounds by the atanh series with outward integer rounding. For negative logs it uses an upper bound on the reversed ratio, including a geometric upper bound on the series tail. It rounds every edge contribution down before solving the row matching exactly. Sample numerators are in units of $1/(10^{12}P)$.

Every census uses the natural path-distance matrix as its only reference. The known small-order comparisons supply controls. A remaining profile is inconclusive for this particular bound.
