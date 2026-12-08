# The median return distance of maximal Jacobsthal intervals

Consider all positive starts of maximum Jacobsthal gaps over the fourteen ranks
24, 27, 30, and 33 through 43. Order the distinct starts as ordinary integers. The **unique median distance between consecutive starts** is
$$
1{,}442{,}144{,}124{,}528{,}582{,}110{,}071{,}725{,}268{,}980.
$$
The median uses equal weight for each consecutive pair of starts in one common period. This event-counting convention also gives the limiting empirical distribution in the ordered positive integers. The input is the [physical location classification](../rank-maximizer-census/PHYSICAL-STARTS.md) deduced from Ziller’s balanced listings. The [separate spacing calculation](../rank-maximizer-census/PHYSICAL-SPACING.md) gives both extreme distances.

### An exact count on the two denser ranks

The rank-24 period divides the rank-27 period
$$
Q=32{,}622{,}336{,}796{,}573{,}408{,}631{,}659{,}385{,}701{,}950{,}665{,}533{,}590.
$$
One such period contains 5,365,358,459 short/long pairs of rank-24 return intervals and 8,682,422 rank-27 starts. Only four rank-24 intervals contain two of these additional starts, and every other such interval contains at most one. Their union has 10,739,399,340 return intervals with 144,184 distinct lengths.

Write $m$ for the claimed median. There are 5,369,699,546 spacings strictly below $m$ and 5,369,699,673 at most $m$. The length $m$ thus occurs exactly 127 times in one period of the two-rank union. If $N$ is the total number of spacings and $C$ the corresponding lower-tail count, the signed quantities $2C-N$ on either side of $m$ are exactly $-248$ and $+6$.

The [verifier](verify.mjs) computes these figures twice. The first procedure merges twelve arithmetic progressions, combines simultaneous hits, and constructs the complete spacing histogram by splitting just the affected rank-24 intervals. The second enumerates all 8,708,076 raw rank-27 entries independently. With $W$ the product of the primes fixed in every rank-27 progression, their residues modulo $W$ take only ten values. Sorting a position by its quotient by $W$ followed by the index of that residue gives an exact integer key below $2^{53}$. After sorting and deduplicating, the second procedure counts at the two proposed thresholds by considering each rank-27 start and the next rank-24 endpoint. It checks the counts without constructing the first procedure’s histogram. Their records are in [median.json](median.json).

### Why all remaining ranks preserve the answer

The start sets at different ranks are disjoint. Let $r$ be the sum of the other twelve start densities multiplied by $Q$. Their exact rational densities give
$$
1<r=1.0307283937410343\ldots<4/3.
$$
Over a common period of all fourteen ranks the average number of points to insert per period $Q$ is exactly $r$.

For either threshold convention, inserting one point splits one spacing into two. The lower-tail count increases by zero, one, or two. If the old length already counted, both shorter pieces still count. The total count always increases by one, so $2C-N$ changes by a number between $-1$ and $3$. Over the full common period, divide all signed counts by its number of $Q$-blocks. The margin strictly below $m$ is at most $-248+3r<0$, while the margin at $m$ is at least $6-r>0$. These strict inequalities prove the unique median for the full union, without enumerating its much longer common period.
