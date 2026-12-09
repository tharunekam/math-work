# The original-zero signed mean, an independent overlap check and exact simplification

I verified [the first original-zero power sum](../original-zero-signed-mean.md) at SHA-256 `5f18ef264e842cb0b91993ec319d4d8812fe3edfc97a5af9e53de2a0accc952c`. Both its finite identity and its aspect-uniform expansion hold. The following independent overlap calculation avoids sorting all edge costs. The pivot sum can also be reduced to a single harmonic number with explicit symmetric coefficients.

## Count duplicate witnesses by inclusion-exclusion

At fixed board and rank, any contribution involving at least $k+2$ distinct active edges has order $O(t^{k+2})$: each such independent edge costs at most $t$, and the board is finite. All inclusion-exclusion multiplicities are bounded for that fixed board. Single matching probabilities have expansion $t^k/k!-kt^{k+1}/(k+1)!+O(t^{k+2})$ by integrating their Gamma densities. In an overlap on $k+1$ edges, two distinct matchings share a core of $k-1$ disjoint edges. The two additional edges avoid the core and either conflict with each other or are disjoint.

For a conflicting pair the core is unique and the two possible matchings are the only ones on the union. The number of unions is $M_{k-1}[b\binom c2+c\binom b2]$ with $b=m-k+1$, $c=n-k+1$. Dividing by $M_k=M_{k-1}bc/k$ gives $k(m+n-2k)/2$. Integration of the density-one overlap over the core simplex gives $2t^{k+1}/(k+1)!$, since the two extra coordinates each range from zero to the remaining slack.

For a disjoint union of $k+1$ edges label each of its $k+1$ possible matching witnesses by the omitted edge. Fix a specified intersection of $l\ge2$ witnesses with distinct omitted labels. Partition by which of the $l$ corresponding edge costs is least, ignoring null ties. Write this minimum as $v$ and subtract it from the other $l-1$ labeled coordinates. The strongest inequality is the one omitting the least edge: $(l-1)v+\sum y_i\le t$, where there are $k$ nonnegative $y_i$. The Jacobian is one. The intersection volume is therefore $l t^{k+1}/[(l-1)(k+1)!]$. Inclusion-exclusion gives the duplicate volume relative to the sum of singles:
$$
 \frac{t^{k+1}}{(k+1)!}\sum_{l=2}^{k+1}(-1)^l\binom{k+1}l\frac{l}{l-1}
 =\frac{H_kt^{k+1}}{k!}.
$$
The last identity follows by integrating $[1-(1-x)^k]/x$ on $[0,1]$. There are $M_{k+1}$ such unions. The event with at least two omissions forces all its coordinates below $t$, so replacing the product exponential density by one costs only $O(t^{k+2})$. These classifications remain valid at saturation, with infeasible matching counts zero. The Laplace transform of each CDF monomial has the indicated factorial, and comparison at $u=-s$ gives the claimed sign of the Vieta identity even with common numerator/denominator factors.

## A finite symmetric formula

Let $N=k(k-1)/2$, $p=k/m$, $q=k/n$, $H=H_k$. The result simplifies exactly to
$$
 \boxed{\;\frac1N\sum_h\zeta_h
 =\frac{2k}{k-1}(H-1)+(p+q)(3/2-H)
 +pq\left[\frac{k^2-6k-1}{3k(k-1)}H
 -\frac{11k^2-78k+31}{18k(k-1)}\right].\;}
$$
To obtain this identity, first sum the inverse pivots in the difference coordinate $i-j$. The resulting sum is $k\sum_i [(1-pi/k)(1-q+qi/k)H_i+(pi/k)(1-q+qi/k)]$. The physical correction is $pq+k(p+q-2pq)+k(1-p)(1-q)H$. Now interchange the two finite sums in $\sum_{i=1}^k i^d H_i$ for $d=0,1,2$. This gives
$$
 (k+1)H-k,\quad
 \frac{k(k+1)}2H-\frac{k(k-1)}4,\quad
 \frac{k(k+1)(2k+1)}6H-\frac{k(4k^2-3k-1)}{36},
$$
respectively. Substitution and elementary collection of coefficients in $p,q$ yield the boxed expression.

For $A=2-p-q+pq/3$, $B=-2+3(p+q)/2-11pq/18$, it gives the stronger uniform expansion
$$
 \frac1N\sum_h\zeta_h
 =A(\log k+\gamma)+B
 +\frac{(2-5pq/3)(\log k+\gamma)+A/2-2+67pq/18}{k}
 +O\!\left(\frac{\log(2k)}{k^2}\right).
$$
Indeed the exact difference from $AH+B$ is
$$
 \frac{2(H-1)}{k-1}
  +pq\left[-\frac{(5k+1)H}{3k(k-1)}+\frac{67k-31}{18k(k-1)}\right].
$$
Uniformity uses only $p,q\in[0,1]$ and $H=\log k+\gamma+1/(2k)+O(k^{-2})$. This also confirms directly the Riemann-sum constants in the original source.

The [independent exact checker](check_signed_mean_independent.py) expands the positive death-queue transform at $u=-s$ through order $s^{-k-1}$ by linear series division at every state, independently of the original polynomial Vieta checker. It verifies both physical coefficients and the finite symmetric formula on 176 boards through rank 12. It also enumerates unordered pairs of actual matchings and their union multiplicities on eight small boards. The [receipt](SIGNED_MEAN_INDEPENDENT_RECEIPT.json) records all comparisons.
