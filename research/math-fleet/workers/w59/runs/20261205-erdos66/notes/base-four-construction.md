# Logarithmic counts on a density-one set of ordinary integer rows

Let U be the nonnegative integers having base-four digits in {0,1}, V=2U, and E={4^j : j≥0}. Define the single infinite set S=U∪(V+E). For n≥1 write k=⌊log₄ n⌋. Its ordered two-sum count has the following properties.

* Every positive integer satisfies r_S(n)≥2k.
* Apart from at most (1+m²)3^m integers below 4^m, the exact count is 2(k+1). The count of exceptions includes n=0 under the convention Nat.log 4 0=0. The exception set has natural density zero.
* Along the complementary density-one set the quotient r_S(n)/ln n tends to 2/ln 4.
* There are arbitrarily large integers where the count exceeds any prescribed multiple of k+1. This construction leaves the all-integers limit unresolved.

## Unique decomposition and the exact count

Each base-four digit has a unique expression a+2b with a,b in {0,1}. This proves U⊕V=ℕ₀, digit by digit. Since E⊂U, the addition map V×E→V+E is also injective. For a fixed shift e≤n, there is a unique mixed representation of n as u+(v+e); the decomposition of n−e recovers u and v. The mixed count in that order is thus k+1.

Both orientations contribute to r_S. A representation counted in both orientations has both entries in U∩(V+E), which equals E by uniqueness of U⊕V. Two powers of four can produce at most two ordered pairs at any fixed row. Indeed the larger power is exactly 4^⌊log₄ n⌋, after which the other summand is fixed. Subtracting the possible overlap gives the global lower bound.

When n has no U+U representation and no (V+E)+(V+E) representation, only mixed representations occur, and the two orders are disjoint. This gives the exact count on that row.

## Counting all exceptional rows

Let W_m contain the base-four numbers of length at most m using only {0,1,2}. There are at most 3^m such words including leading zeros. Any sum of two elements of U below 4^m lies in W_m because digits add without a carry. If n<4^m is a sum of two elements of V+E, it has the form 2w+4^i+4^j for w∈W_m and 0≤i,j<m. Hence the possible self-sum rows occupy at most (1+m²)3^m integers. For 4^k≤N<4^(k+1) the fraction of exceptions below N is at most 3(1+(k+1)²)(3/4)^k, which tends to zero. On every exact row, k·ln 4≤ln n<(k+1)·ln 4 gives the asserted limit.

## Why ordinary convergence fails here

The base-four integer n_m with m digits all equal to one is (4^m−1)/3. Each of the 2^m words with m digits in {0,1} reflects to another such word by complementing each digit. These supply at least 2^m ordered representations from S at the same row n_m. Its logarithm grows linearly with m.

The earlier square-block construction on this branch has fewer exceptional rows in its written estimate. The fixed base-four construction gives a simpler explicit set for formal verification, with a finite bound valid at every scale.

## Exact size and where the representation mass lies

Write S(N) for the number of members strictly below N. For every m≥0,

$$S(4^m)=(m+1)2^m-m.$$

There are exactly 2^m binary digit words of length m. Each of the m disjoint shifted copies 2U+4^j with j<m also contributes exactly 2^m. For m≥1, every such word u gives 2u+4^j≤2(4^m−1)/3+4^(m−1)<4^m. Conversely 2u+4^j<4^m forces u<4^m and j<m. The intersection with U consists of the m powers of four. For m=0 the interval contains just zero.

Consequently $S(N)$ has order $\sqrt{N}\log N$ by monotonicity between powers of four. The cumulative representation count on rows below N has order $N(\log N)^2$. The upper bound counts all ordered pairs of members below N. For the lower bound count all pairs with both members below $\lfloor N/2\rfloor$. Rows having the exact staircase contribute at most $O(N\log N)$, so the proportion of the entire representation count lying on exceptional rows tends to one.
