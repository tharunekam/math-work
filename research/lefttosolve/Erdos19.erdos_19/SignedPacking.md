# A signed incidence bound for the remaining packing cases

Let $K$ be the collection of leaders. Suppose their real weights have total zero and sum to zero at each point, and that every leader has at least $r\ge2$ points. Let $U$ be disjoint from $K$ as a collection, with each member of $U$ meeting every leader. Any two distinct sets in their union meet in at most one point. Orient the weights so the smaller nonempty sign class is negative, and write $q$ for its size.

Choose a positive leader $A$. At every point of $A$, the column sum forces a negative leader there. Distinct points require distinct negative leaders. In particular $r\le |A|\le q$. There is a positive leader $B$ disjoint from $A$. To see this, sum the column balances over $A$ and subtract the total weight. The term from $A$ is strictly positive. If every positive leader met $A$, each other term would be nonnegative, a contradiction.

At least $r$ negative leaders meet each of $A$ and $B$, so at least (\max(0,2r-q)) meet both. These negative leaders and every member of $U$ each determine an ordered pair in $A\times B$. The points of the pair are distinct by disjointness. Two different sets cannot determine the same pair by linearity. This gives

$$ |U|+\max(0,2r-q)\le q^2. $$

In the zero-mass branches H2 and H3 of the [high-rank reduction](https://github.com/lefttosolve2/open-math-agents/blob/93387769d75516e9580b80fb4d895740c9f750b6/reductions/Erdos19.erdos_19.R1.H2.R1.H1.R1.lean), the number $k$ of leaders satisfies $2q\le k$, the ambient order satisfies $n\ge2r^2-r$, and $n<|U|+k$. If $k\le2r+1$, then $q=r$ and $n<r^2+r+1$, an impossibility for $r\ge3$. Both branches therefore require $k\ge2r+2$. Larger values of $k$ and the other branches still need a coloring argument.

## A sharp example for the incidence bound

On the affine plane over a field of prime-power order $q\ge3$, use the $q$ horizontal lines as positive leaders of weight 1 and the $q$ vertical lines as negative leaders of weight −1. For each nonzero finite slope $m$, add a new point $p_m$ and append it to all $q$ lines of slope $m$. These enlarged lines form $U$. Two with the same slope now meet at $p_m$; two with different slopes meet at one affine point. All meet every leader. The new points have zero incidence weight.

There are $q^2+q-1$ points, $2q$ leaders, and (q(q-1)) uncovered lines. Thus equality holds in the bound even with pairwise intersection in $U$ and with $|U|+k>n$. The uncovered lines have rank $q+1$. The order falls short of the high-rank cutoff by ((q-1)^2). Direct enumeration checked all intersections for prime orders 3, 5, 7, 11 and 13.

The Lean files in this directory contain the formal counting arguments. The finite-field construction here is an ordinary mathematical argument.
