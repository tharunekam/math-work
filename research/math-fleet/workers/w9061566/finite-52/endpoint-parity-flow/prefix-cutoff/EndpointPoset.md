# A 112-unit endpoint loss for ordered cap seven

Let $A$ be a finite set of at least eight integers, with ordered sum counts $r(s)\le7$. Then

$$\sum_s r(s)^2\le 6|A|^2+7|A|-112.$$

For the local statement, the seven smallest distinct elements of $A+A$ together contribute at least 56 to the defect $\Delta(r)=6r+7(r\bmod 2)-r^2$. All possible defects are nonnegative. Reflecting the set gives the identical bound for the seven largest distinct sums. These two groups are disjoint because the two translates $\min(A)+A$ and $\max(A)+A$ meet only at $\min(A)+\max(A)$, giving at least $2|A|-1\ge15$ distinct sums. The sums of $r$ and $r\bmod 2$ equal $|A|^2$ and $|A|$, respectively, by counting all ordered pairs and all diagonals.

Write $a_0<\dots<a_{k-1}$. Partially order the index pairs $(i,j)$ with $0\le i\le j$ by coordinatewise comparison. A strict comparison forces a strict inequality $a_i+a_j<a_{i'}+a_{j'}$. Consequently the unordered pairs responsible for sums already encountered form an order ideal. In each nonempty row $i$ their second coordinates are $i,i+1,\dots,i+\ell_i-1$. The row lengths $\ell_0,\dots,\ell_{d-1}$ are strictly decreasing positive integers, because the previous row covers the same second indices.

A new sum consumes a nonempty subset of the minimal cells outside the ideal. Its available off-diagonal cells append to row zero, when present, or to row $i>0$ whenever $\ell_{i-1}\ge\ell_i+2$. A diagonal cell starts a new row exactly when the ideal is empty or its last row has length at least two. The checker allows unbounded column indices, giving a superset of paths from any finite $A$. Every selected off-diagonal cell contributes two to $r$ and each new row contributes one. At most three off-diagonal cells may be selected under the cap. Keeping just the least cumulative defect at each resulting row-length vector preserves a lower bound for every actual path, since its next admissible transitions depend only on that vector.

The complete enumeration in `endpoint-poset.py` yields the successive minimum defects **12, 20, 28, 36, 44, 52, 56**. It uses integer arithmetic, enumerates every corner subset under the cap, and needs no data tables. The row counts and minima are recorded in `validation-endpoint-poset.json`. An eight-term set need not attain equality in the global inequality; only the universal lower bound is asserted.
