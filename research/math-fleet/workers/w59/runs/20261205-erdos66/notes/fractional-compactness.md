# Rounding fractional certificates at independently chosen horizons

Write $p_i\in[0,1]$ for fractional membership and $Q_p(n)=\sum_{i+j=n}p_i p_j$ for its ordered row. Round $p_i$ to a nearest Boolean value $b_i$, resolving ties either way. Then

$$
\left|r_b(n)-Q_p(n)\right|\le 2\sum_{i=0}^{n}\min(p_i,1-p_i).
$$

Indeed $b_i b_j-p_i p_j=(b_i-p_i)b_j+p_i(b_j-p_j)$, and both multipliers belong to $[0,1]$. Summing over ordered pairs supplies two copies of the same prefix sum. At denominator two the error is bounded by the number of half coordinates in the prefix. The constant 2 in the fractional estimate is sharp in general. For example, for a row with two distinct summands take both coefficients $1-\delta$ and round both up. The loss on that two-orientation row is $4\delta-2\delta^2$, against prefix ambiguity $2\delta$.

Fix $c\ne0$ and an error function $e(n)=o(\log n)$. Suppose arbitrarily long finite prefixes admit fractional coefficients for which

$$
|Q_p(n)-c\log n|+2\sum_{i\le n}\min(p_i,1-p_i)\le e(n)
$$

at every row of the prefix. Round each prefix independently. The rounded finite sets satisfy the same error allowance. The closed finite-row constraints in Boolean product space then give one infinite set meeting every row, and its ordered representation divided by $\log n$ tends to $c$. Bounds on finitely many initial rows can always be absorbed into $e$. The allowance must be common to the prefixes on every row. A bound only at their last rows does not establish this condition.

For the recorded nine-half H4383 relaxation the additive rounding cost is at most nine. Enumerating the 512 roundings improves the required additive relaxation of the dyadic envelope to exactly two, attained by 397 roundings. Mask 53 violates only rows 4115 and 4382, each by two before the relaxation. This gives a finite instance of the criterion. Unbounded fractional prefixes with the required ambiguity control remain an open construction.
