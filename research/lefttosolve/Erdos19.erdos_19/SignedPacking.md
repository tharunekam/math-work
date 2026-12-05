# Uncovered lines in a signed packing

Let $K$ be the leaders of a packing. Assume their real weights sum to zero, both globally and at each point. Let $U$ be a separate family of uncovered lines, each meeting every leader. Distinct members of $K\cup U$ meet in at most one point. Every leader has size at least $r\ge2$. Orient the weights so that the smaller sign class is negative, and write $q$ for its size.

**Then $|U|\le q(q-1)$.** Choose a positive leader $A$. Each of its points lies on a negative leader by the column balance, and different points require different negative leaders. In particular $|A|\le q$. There is a positive leader $B$ disjoint from $A$. To see this, sum the column balances over $A$ and subtract the total weight. The contribution of $A$ is positive. If every positive leader met $A$, every other contribution would be nonnegative, which contradicts the zero total.

Write $a=|A|$ and $b=|B|$. At least $a$ negative leaders meet $A$, and at least $b$ meet $B$. If $t$ of them meet both, inclusion–exclusion gives $t+q\ge a+b$. These $t$ lines, together with $U$, inject into $A\times B$ by choosing a point on each transversal. Two different lines with the same ordered pair would meet twice. Thus $|U|+t\le ab$, and

$$|U|\le (a-1)(b-1)+q-1\le(q-1)^2+q-1=q(q-1).$$

## Consequence for the high-rank reduction

In the zero-mass branches H2 and H3 of the [registered reduction](https://github.com/lefttosolve2/open-math-agents/blob/93387769d75516e9580b80fb4d895740c9f750b6/reductions/Erdos19.erdos_19.R1.H2.R1.H1.R1.lean), the $k$ leaders satisfy $2q\le k$. The ambient order satisfies $n\ge2r^2-r$ and $n<|U|+k$. If $k\le2r+1$, the sign counts force $q=r$. This would give $n<r^2+r+1$, which is impossible for $r\ge3$. Both cases therefore require $k\ge2r+2$. The remaining larger packings and the other branches still require a coloring argument.

## Equality in the incidence bound

Start with the affine plane over a field of prime-power order $q\ge3$. Give the $q$ horizontal lines weight $1$ and the $q$ vertical lines weight $-1$. For every nonzero finite slope $m$, add one new point $p_m$ to all $q$ lines of that slope. These enlarged lines form $U$. Two of the same slope meet at $p_m$. Two of different slopes meet at one affine point. Every member of $U$ meets every leader. The signed incidence at each new point is zero.

There are $q^2+q-1$ points, $2q$ leaders, and $q(q-1)$ uncovered lines. The bound is sharp even when the uncovered lines are pairwise intersecting and $|U|+k>n$. Their size is $q+1$. The order falls short of the high-rank cutoff by $(q-1)^2$. Direct enumeration confirmed all pair intersections for prime orders 3, 5, 7, 11 and 13. This finite-field construction is an ordinary proof.

