# Three-position capacity and sparse Hall witnesses

Written proof, December 7, 2026. Not Lean or OMA acceptance. This covers integer progressions; the order argument does not automatically apply to wrapped modular progressions.

## Three position sets

For finite nonempty integer sets A, B, C of sizes x,y,z and positive integers u,v,w, let M count pairs (a,c) with ua+vc in wB. Then

    M <= x*z - sum_{i=0}^{min(x,z)-1} max(0,x+z-1-2*i-y).

Order A and C increasingly. Partition the grid into monotone chains by taking the top row followed by the rightmost column, omitting the duplicated corner, and recursively partitioning the remaining rectangle. Their lengths are x+z-1,x+z-3,...,|x-z|+1. The weighted sum is strictly increasing on each chain, so at most y pairs per chain are counted. If |x-z|<=y<=x+z, the missing-pair sum is floor((x+z-y)^2/4), by summing the positive terms L-1,L-3,... for L=x+z-y.

For m integer arithmetic progressions a_d+j*d with distinct d and k>=3, let X_j be the j-th layer of sites. For i<j<l, set A=X_i,B=X_j,C=X_l. Each row satisfies (l-j)a+(j-i)c=(l-i)b. Any two sites in specified layers determine d, so m<=xy,yz,xz,M. Put S=x+y+z. In the middle range of y, expanding the chain bound gives

    m <= (2*S*y-3*y^2-(x-z)^2+1)/4 <= S^2/12+1/4.

The final inequality completes the square. If y>x+z, m<=xz<=S^2/16. If y<|x-z|, assume x>=z without loss; m<=yz<=S^2/16. Thus every triple satisfies S^2>=12m-3. Summation over all index triples yields sum_j |X_j| >= (k/3)*sqrt(12m-3). If every site occurs in at most R layers, the union has size >= k*sqrt(12m-3)/(3R). Without a better bound on R this does not establish unrestricted expansion.

## Uniform sparse prime-family bound

For k a positive multiple of 3, k>=3, set T=floor(10609*k^2/10000). If n>=ceil(T^2/k), every choice of at most T distinct prime rows <=n has distinct multiples in every interval of kn consecutive integer slots.

To prove this, suppose a deficient subset has t<=T rows and union size s<t. Every row has fewer than t hits, so floor(kn/p)<t implies p>kn/t. For two distinct primes p,q, lcm(p,q)=pq>(kn)^2/t^2>=kn, so two rows cannot share two sites. The subsequent argument works for independent congruence offsets and arbitrary periods <=n satisfying this at-most-one-common-site condition.

Partition the interval into k blocks of n consecutive slots. Every row has at least one hit in each block. Write x_i for each block occupancy. Cross-block pairs contributed by different rows are disjoint, hence x_i*x_j>=t.

In three consecutive blocks with occupancies x,y,z, call a row good if exactly one hit lies in each block. A row with two or more hits in the first or second block contributes at least two pairs to the first pair of blocks; all rows contribute at least one, so at most xy-t rows have this property. Likewise at most yz-t rows have an extra hit in the second or third block. Thus at least 3t-xy-yz rows are good. Their three hits are consecutive in their row, so their endpoint pair satisfies a+c=2b and is distinct across rows. The chain bound gives

    3t <= xy+yz+xz - sum_i max(0,x+z-1-2i-y).

For t>=10 this forces S=x+y+z>(309/100)*sqrt(t). Otherwise pair products >=t imply each size <=(109/100)*sqrt(t), and each >=(100/109)*sqrt(t). These put y in the middle range. The preceding inequality becomes

    3t <= (3/2)*S*y-(7/4)*y^2-(x-z)^2/4+1/4.

Substitute S<=(309/100)*sqrt(t) and discard the negative square. The resulting quadratic is increasing for 0<=y<=(109/100)*sqrt(t); its endpoint value before the additive 1/4 is (118919/40000)*t. For t>=10 that value plus 1/4 is strictly less than 3t. Contradiction.

Partition k blocks into disjoint consecutive triples. Then s>(103/100)*k*sqrt(t)>=t for 10<=t<=T, impossible. For t<=9 the pair inequalities already imply s>=k*sqrt(t)>=t: the two smallest occupancies have sum >=2sqrt(t), and the second smallest and every later occupancy are >=sqrt(t). Hall proves the theorem.

At k=60, T=3819 vs k(k+1)=3660 from the earlier all-cutoff sparse theorem, with the additional large-cutoff requirement. The improved asymptotic coefficient is 1.0609. The hypothesis kn>=t^2 and the pairwise lcm restriction prevent applying this to unrestricted growing Hall witnesses. No root proof claimed.
