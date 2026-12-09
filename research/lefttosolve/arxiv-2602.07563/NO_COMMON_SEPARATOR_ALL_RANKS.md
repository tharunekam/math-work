# Why the rank-four separator cannot stay independent of the dimensions at all ranks

The rank-four proof places all transformed numerator values, at each fixed argument, in a common open half-plane after a single parameter-independent complex multiplier. That last feature cannot extend to arbitrary rank, even on the saturated subfamily and very near the origin. This is an obstruction to a proof method, not a counterexample to zero-freeness.

Let k be a multiple of four with k ≥ 1,000,000; set n=k and let the integer m range from 2k to 3k. Use the common normalized variable u=z/m. Let P_m(u)=D_m(u)F_m(u) be the normalized numerator of the matching recurrence, where F_m(0)=1 and
$$D_m(u)=\prod_{i=1}^k\prod_{0\le j<i}(1-\alpha_{ij}(m)u),\qquad
\alpha_{ij}(m)=\frac{i-j}{i}\frac m{m-j}.$$
All scales lie in [0,1]. Take $u=it$, $t=10000/k^2$. The angular span of the finite family $P_m(it)$ exceeds a full turn, with small enough steps that the values cannot belong to any common closed half-plane through zero.

Indeed, write $F_m(it)=E\exp(itY_m)$ under the recurrence's physical queue. The sum of the conditional means of the at most $2k$ holding rewards is at most $2k$, so $E Y_m\le2k$; nonnegativity gives $|F_m(it)-1|\le t E Y_m\le2kt$. In particular $F_m(it)$ lies in the open right half-plane, and its principal argument has absolute value at most $4kt$ since $2kt\le1/2$. An actual (unwrapped) angle of the nonzero numerator is
$$\phi_m=-\sum_{ij}\arctan(t\alpha_{ij}(m))+\arg F_m(it).$$
For $3k/4\le i\le k$ and $k/4\le j\le k/2$, the scale decreases between the endpoints by
$$\alpha_{ij}(2k)-\alpha_{ij}(3k)
=\frac{i-j}{i}\frac{k j}{(2k-j)(3k-j)}\ge\frac1{72}.$$
There are at least $k^2/16$ such pairs, and every other scale also decreases. The derivative of $x\mapsto\arctan(tx)$ on [0,1] is at least $t/(1+t^2)$. Consequently
$$\phi_{3k}-\phi_{2k}\ge\frac{10000}{1152(1+t^2)}-8kt>2\pi.$$
For a single integer step the scale decreases by at most $j/[(m-j)(m+1-j)]\le1/k$. There are at most $k^2$ factors and the derivative is at most $t$, so
$$|\phi_{m+1}-\phi_m|\le tk+8kt=90000/k\le0.09.$$
For any proposed half-plane choose a representative of its opposite central ray between the unwrapped endpoint angles. The sequence crosses this angle in steps of at most 0.09 radians (monotonicity is unnecessary), so some actual value lies strictly in the opposite half-plane. This proves the obstruction.

A positive real normalization, a fixed automorphism in u, or multiplication by any nonzero complex scalar depending only on k and u changes none of this conclusion. A higher-rank separator must use the dimensions, keep more phase information, or otherwise avoid demanding a common half-plane for the raw numerators. The dimension-dependent Janson reference polynomial is not ruled out. Source for the finite queue/path representation and scaling: the W24 archive and the reviewed W08 recurrence derivation. No claim about zeros at the test point is made; all the tested values are quantitatively nonzero.
