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

## Sampling consecutive gaps and sampling integer locations

Let $N=10{,}739{,}399{,}340$ and let $r$ denote the exact mean number of added starts per two-rank period calculated above. The full distribution of consecutive gaps is within $2r/(N+r)<1.92\\cdot10^{-10}$ in total variation of the explicitly computed 144,184-length distribution. More generally the distributions of an ordered block of $j$ consecutive gaps differ by at most $(j+1)r/(N+r)$, uniformly for all events involving those gaps.

To check this, work over one common period. Suppose it contains $n$ old starts and $k$ inserted starts. At most $jk$ old starts have any of their next $j$ gaps split. At each of the other old starts the same observed block occurs under both laws. Each unaltered start accounts for at least $1/(n+k)$ of common mass. The fraction of unmatched mass is at most $(j+1)k/(n+k)$, with $k/n=r/N$.

The short and long rank-24 spacings occur respectively 5,365,137,623 and 5,356,896,877 times in a rank-24/27 period. If one samples a uniform *integer location* and takes the half-open return interval containing that point, the interval has the maximum possible length $g=5{,}916{,}654{,}138{,}099{,}491{,}685{,}300{,}955{,}242{,}690$ with probability strictly between 0.9715706837 and 0.9715706840. Each inserted point destroys at most one old interval of length $g$, and splitting any interval cannot create a new interval of the maximum length. Consequently the probability lies between $(5{,}356{,}896{,}877-r)g/Q$ and $5{,}356{,}896{,}877g/Q$. In particular **the median length of the interval containing a uniform site equals the maximal length**.

When each interval is given equal weight, the median absolute deviation from its median $m$ is exactly $1{,}278{,}619{,}827{,}979{,}070{,}480{,}446{,}283{,}400{,}660$. It equals $m$ minus the shorter rank-24 gap. The two independent computations give lower and upper signed margins of $-10{,}724{,}755{,}860$ and $+5{,}519{,}386$ for the absolute deviations at that value. For an arbitrary set of lengths a split changes its count by an integer from $-1$ to $2$, so the corresponding signed margin changes by at most $3$ in absolute value. The higher-rank contribution cannot overturn either sign.
