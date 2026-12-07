# A limit on separating Sidon blocks by valuations

For a nonempty finite integer set $B$ and an integer base $p\ge2$, let $V_p(B)$ contain the exponents $v_p(|x-y|)$ for distinct $x,y\in B$. Here $v_p(d)$ is the greatest $r$ with $p^r\mid d$. Disjoint valuation profiles certify disjoint positive differences. This certificate has a uniform capacity limit, even for arbitrary irregular choices of occupied scales. The conclusion applies to this particular certificate; the Erdős 39 block hypothesis only requires unequal differences.

## A product inequality

Suppose nonempty finite sets $B_1,\ldots,B_k$ each lie in an interval of at most $N$ successive integers. The intervals can have different origins. If no valuation level occurs in more than $m$ profiles, then
$$
\prod_{i=1}^k |B_i|\le \left(p^s\left\lceil N/p^s\right\rceil\right)^m<(2N)^m
$$
for $N\ge2$ and $m\ge1$, where $s$ is the greatest nonnegative integer with $p^s<N$. When $N$ is a power of $p$ the first upper bound is $N^m$.

Indeed, partition a block successively by residue modulo $1,p,p^2,\ldots,p^{s+1}$. If $r\notin V_p(B_i)$, each occupied residue class modulo $p^r$ has exactly one occupied child modulo $p^{r+1}$. At an active level it has at most $p$ children. At the final level it has at most $\lceil N/p^s\rceil$ children, since that bounds the number of integers from the interval in any one residue class modulo $p^s$. At depth $s+1$ a class contains at most one mark. Multiply the factors through the levels, and then over the blocks. Each active-level factor occurs at most $m$ times. Finally, $p^s\lceil N/p^s\rceil<N+p^s<2N$ unless the ceiling already gives $N$, when the bound is immediate. Primality is unnecessary.

## An obstruction already at scale 29

The registered polynomial envelope requires the minimum size
$$
k_j=1+\left\lfloor\sqrt{\left\lfloor(2^j-1)/(j+2)^4\right\rfloor}\right\rfloor .
$$
On scales 15 through 29 inclusive the quotas are $1,1,2,2,2,3,3,4,5,7,8,11,14,19,25$. Their product is $5{,}898{,}816{,}000>2^{30}$. Each block lies in an interval of length at most $2^{29}$. No common integer base can give pairwise disjoint profiles to this finite family. Each pair $i<j$ in this slab has $j\le 2i$, so the registered near-scale restriction still compares them. That restriction follows from $2^j\le(2^i\cdot4g_j)^2$ when $g_j\ge1$. [Registered window](https://github.com/lefttosolve2/open-math-agents/blob/7db811feded46a07f5b9ae20e9fb5433d883d937/reductions/Erdos39.erdos_39.R2.lean#L520-L529)

More generally, take the slab $\lceil J/2\rceil\le i\le J$. If all its blocks have $\log_2|B_i|\ge\beta i$ with fixed $\beta>0$, a common choice of base forces at least one valuation level to belong to $m\ge\beta\sum_i i/(J+1)$ profiles. This grows linearly in $J$, even if the base is chosen anew on each slab. Taking any three sufficiently large consecutive scales already precludes disjoint profiles for the required size $2^{j/2-o(j)}$. Thus a proof via exact differences needs to distinguish many pairs of gaps with the same valuation.

## A one-quarter ceiling for irregular schedules

Suppose one block $B_j\subset[2^j,2^{j+1})$ is specified at every scale and all profiles are pairwise disjoint for a fixed integer base. Empty blocks may first be replaced by singletons: this creates no new valuation and only increases the count. Let $A$ be the union. Then
$$
\liminf_{X\to\infty}\frac{\log_2 |A\cap[1,X]|}{\log_2 X}\le\tfrac14
$$
whenever $A$ is infinite. In fact only the prefix budget $\sum_{i\le J}\log_2|B_i|\le J+1$ is needed; the product inequality gives it with $N=2^J$.

Write $x_j=\log_2|B_j|$. If all $x_j$ are bounded, the cumulative count through scale $J$ is $O(J)$ and the claim follows. Otherwise take strictly increasing record highs $u_t=x_{j_t}$ and $S_t=u_1+\cdots+u_t$, starting with the first positive record. If the lower counting exponent exceeded $1/4$, there would be constants $1/4<b<a$ such that eventually the cumulative number at $X=2^{j_{t+1}}-1$ is at least $2^{a(j_{t+1}-1)}$. At that endpoint at most $j_{t+1}2^{u_t}$ points have appeared. Hence
$$
u_t\ge a(j_{t+1}-1)-\log_2 j_{t+1}\ge b(j_{t+1}+1)\ge b S_{t+1}
$$
for all sufficiently large $t$. Set $c=1/b<4$. Then $S_{t+1}\le c(S_t-S_{t-1})$ eventually. The ratios $r_t=S_t/S_{t-1}>1$ would satisfy $r_{t+1}\le c(1-1/r_t)<r_t$: the strict inequality is $r_t^2-cr_t+c>0$, since $0<c<4$. These decreasing ratios would have a limit $L\ge1$ with $L^2-cL+c\le0$, a contradiction.

The exponent $1/4$ is sharp for the valuation-budget model without individual Sidonicity. At scales $j=2^t$, $t\ge1$, take $B_j=2^j+2^{j/2}[0,2^{j/2})$ in the integers. At all other scales take a singleton. With $p=2$ the nonsingleton valuation levels are exactly $j/2,\ldots,j-1$; different such intervals are disjoint. At $X=2^{2j}-1$ the cumulative count is $2^{j/2+o(j)}$. Between the start and end of an occupied scale $j$, the previous complete occupied block supplies $2^{j/4}$ marks; from the end of scale $j$ until the next occupied scale it supplies at least $2^{j/2}$. These bounds give the lower counting exponent $1/4$. The product inequality and the ceiling remain valid when individual Sidonicity is imposed.

The binary statement is formalized for finite residue tries. `Fits` allows a node two occupied children only at an assigned level, and `Assigned` gives nonoverlapping level masks to a family of blocks. The pinned Lean 4.33.1 kernel checked `product_le_binary_width` and the depth-29 contradiction. Reimporting the resulting object and checking the declarations reported only `propext` and `Quot.sound`. The general-base and asymptotic arguments above are mathematical proofs on paper. [Lean source](ValuationCapacity.lean) · [Kernel receipt](valuation-kernel.json) · [Exact finite checks](valuation_capacity.py)

## A stronger ceiling for Sidon blocks

Suppose now that every block is Sidon, so its positive differences have unique representations. Under the same fixed-base, pairwise disjoint valuation assumption, the lower counting exponent is at most
$$
\frac{1}{3\sqrt{3}}=0.192450\ldots .
$$
Use the record scales and partial sums defined above. Put $D=p^{\lceil \log_p(2^{j_t})\rceil}$, so $2^{j_t}\le D<p2^{j_t}$. Reduce the next record block modulo $D$, and let $H$ count its occupied residues. At depth $\log_p D$, every earlier record block occupies as many residues as it has elements, because its length is at most $D$. Across these earlier blocks and the next block, each level branches in at most one block. Multiplying the bounds on branching gives
$$
2^{S_t} H\le D.
$$
In a single residue class the next block, after rescaling by $D$, is a Sidon set of diameter at most $2^{j_{t+1}}/D$. If its size is $h$, then $h(h-1)/2$ distinct positive integers fit within that diameter. Therefore $h\le 1+\sqrt{2\cdot 2^{j_{t+1}}/D}\le (1+\sqrt2)2^{(j_{t+1}-j_t)/2}$. Combining the two bounds yields
$$
S_{t+1}\le \frac{j_t+j_{t+1}}{2}+\log_2\!\bigl(p(1+\sqrt2)\bigr).
$$

If the lower counting exponent were greater than $1/(3\sqrt3)$, choose $b,b'$ strictly between them with $b<b'$. The endpoint argument above gives $u_{t-1}\ge b'j_t$ and $u_t\ge b'j_{t+1}$ eventually. Since $u_t\to\infty$, the slack absorbs the fixed additive constant, giving $2b S_{t+1}\le u_{t-1}+u_t=S_t-S_{t-2}$ eventually. With $r_t=S_t/S_{t-1}$, this shows
$$
1<r_{t+1}\le\frac{1}{2b}\left(1-\frac{1}{r_tr_{t-1}}\right).
$$
Its finite upper limit $R=\limsup_t r_t\ge1$ satisfies $2b\le (R^2-1)/R^3$. For $R\ge1$, the latter expression has maximum $2/(3\sqrt3)$ at $R=\sqrt3$, contradicting the choice of $b$. This argument proves an upper bound; the construction attaining $1/4$ in the preceding section uses blocks with repeated differences.
