# A quadratic rectangular threshold when one side is saturated

Suppose $n=k\ge1$ and $m>k$. Let $F_{k,m,k}$ be the matching-cost MGF. The full disk asserted by Wästlund's Conjecture 11 holds if
$$
 (1+k/(m-k))^k<2.
$$
Thus it is enough that $m>k+k/(2^{1/k}-1)$, of order $k^2$, in this family. In particular $m\ge k+2k^2$ suffices, since $(1+1/(2k))^k<e^{1/2}<2$. Transposition supplies the symmetric case. The argument retains cancellation across stages in the [finite queue recurrence](queue-cayley.md). It does not use a coefficient-positivity conjecture about scalar or joint cumulants.

Fix $|u|<1$, $w=(1-u)^{-1}$, and view $Q_d$ as a function of the stage index $i\in\{0,\ldots,k\}$. The boundary values are $Q_0(i)=1$ and $Q_d(i)=0$ for $i<d$. Let $T$ denote $i$ times the backward difference in $i$, with $(Tf)(0)=0$. Multiplying the Cayley recurrence by $i$ and collecting terms gives
$$
 [T+d(w-1)]Q_d=\frac{w}{m}\big[d\,iQ_d+i(i-d+1)Q_{d-1}\big]\qquad(1\le d\le k).
$$
At $i=d-1$ the injection vanishes, and at smaller indices the preceding vector already vanishes. This extends the recurrence to the entire finite grid.

Use $p_l(i)=i(i-1)\cdots(i-l+1)$, with $p_0=1$, as a basis on that grid. Its triangular evaluation matrix has nonzero diagonal. A function vanishing at $i<d$ uses only the span of $p_d,\ldots,p_k$. We have $Tp_l=l p_l$ and $i p_l=p_{l+1}+l p_l$, with $p_{k+1}=0$ on the grid. In particular multiplication by $i$ has nonnegative coefficients in the basis. Multiplication by $i-d+1$ on a basis element $p_l$ for $l\ge d-1$ gives $p_{l+1}+(l-d+1)p_l$. This also has nonnegative coefficients and belongs to the span starting at $d$, including the case $l=d-1$. These observations justify all finite-dimensional projections without an approximation.

For $f=\sum_l b_lp_l$ write $N(f)=\sum_l |b_l|p_l(k)$. This bounds $|f(k)|$. If a multiplication operator acts with nonnegative coefficients on the relevant span, the triangle inequality in this basis followed by evaluation at $k$ bounds its norm by that evaluation on $\sum_l|b_l|p_l$. Consequently
$$
 N(if)\le kN(f),\quad
 N(i(i-d+1)g)\le k(k-d+1)N(g)
$$
for $f$ in the span starting at $d$ and $g$ in the span starting at $d-1$. The first statement holds more generally for arbitrary $f$.

Since $\Re w>1/2$, for $l\ge d\ge1$ we have $|l-d+dw|\ge d|w|$. Thus the inverse of $T+d(w-1)$ on this span exists and, after multiplication by $w$, has norm at most $1/d$. Put $N_d=N(Q_d)$ in the displayed recurrence. The triangle inequality now yields
$$
 (1-k/m)N_d\le\frac{k(k-d+1)}{dm}N_{d-1}.
$$
With $N_0=1$, induction gives $N_d\le\binom{k}{d}(k/(m-k))^d$. Hence
$$
 \left|\sum_{d=1}^k Q_{k,d}\right|
 \le \sum_{d=1}^k N_d
 \le (1+k/(m-k))^k-1<1.
$$
The zero-death term is 1 and its reference transform is nonzero for $m>k$. This proves the claim for the registered MGF at the level of ordinary mathematics, using the established queue identification derived from Wästlund's Theorem 8. A Lean bridge from the registered integral and the all-dimensions result are both still pending.

IbnouT previously reported the all-$n$ sufficient condition $\max(m,n)\ge k+12k^{5/2}$ on the public problem board. The independent rectangle review obtained $m\ge8k^{5/2}$ with $n\ge k$. The exponent here applies to the subfamily $n=k$. In this case $w_i=w$ at every stage, which makes the inverse simultaneously diagonal in the fixed basis. For $n>k$ the same simplification does not follow.
