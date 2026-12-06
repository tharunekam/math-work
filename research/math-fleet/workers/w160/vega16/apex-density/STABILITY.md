# Quantitative stability of the Vega16 minimum

Let $w$ be a nonnegative normalized weighting of the Vega16 graph. Suppose every independent set has mass at most $2/5$. Write $u=(2,3,2,2,3,2,3,3,0,0,1,0,0,1,4,4)$ and let $Q(w)$ count the ordered edges with their endpoint weights. Then

$$Q(w)\ \ge\ \frac{37}{150}+\frac{1}{210}\left\|w-\frac{u}{30}\right\|_2^2.$$

The 41 edges and the two positivity certificates are those in the accompanying exact minimum certificate. Write $D$ for the low denominator. Let $H$ be the sum of the matrices $2t hh^T$ over its square terms, including each of the four row permutations. On the low side the positivity certificate gives $D(Q(w)-37/150)\ge w^THw$. Consider the integer matrix

$$M=900\cdot210 H-D(30I-u\mathbf1^T)^T(30I-u\mathbf1^T).$$

This matrix annihilates $u$. Its first fifteen leading principal minors are strictly positive. The accompanying replay computes them by fraction-free Gaussian elimination, checks every division, and records the exact integers. Sylvester’s criterion makes the leading $15\times15$ block positive definite. For an arbitrary real vector $v$, subtract $v_{15}u/4$ to make its last coordinate zero. This preserves $v^TMv$, so $M$ is positive semidefinite. Applying the result to $v=w$ gives the bound.

On the high side the verified lower bound $212450904/800000000$ exceeds $37/150+2/210$. Both $w$ and $u/30$ are probability vectors. Their squared norms are at most one and their dot product is nonnegative, so their squared distance is at most two.

## Strict independence

The uniform weighting has maximum independent mass $6/16$. The minimizing weighting has mass $12/30$ on the independent set $\{4,5,6,14\}$. Consequently strict independence gives $Q(w)>37/150$. The sharp infimum on this open domain is approached by $w_\varepsilon=(1-\varepsilon)u/30+\varepsilon\mathbf1/16$ for $0<\varepsilon<1$. Direct substitution gives

$$Q(w_\varepsilon)=37/150+(59/600)\varepsilon-(79/3200)\varepsilon^2.$$

These approximating weights also satisfy the weak crown orientation and have core mass $2/3-\varepsilon/6$.
