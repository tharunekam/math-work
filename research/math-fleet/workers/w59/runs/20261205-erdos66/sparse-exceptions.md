# An explicit infinite lower bound with a power-sparse exceptional set

There is one deterministic set $S\subseteq\mathbb N_0$ with the following properties. Write $r_S(n)$ for **ordered** pairs and $k=\lfloor\log_2(n+1)\rfloor$.

* Every sufficiently large $n$ satisfies $r_S(n)\ge 2k-2\lceil\sqrt k\rceil$.
* Both inequalities $|r_S(n)-2k|\le 2\lceil\sqrt k\rceil$ hold on every sufficiently large row outside a specific set $T$ with $|T\cap[0,N]|\le \sqrt N\,2^{O(\sqrt{\log N})}$.
* Thus $r_S(n)/\log n$ tends to $2/\log 2$ outside $T$, with that same value as its global limit inferior. Its global limit superior is infinite. At infinitely many cutoffs $N$, at least a constant times $\sqrt N$ actual upper-bound violations occur below $N$.

## Digit positions and a calibrated mixed count

For each $t\ge0$ split the binary bit positions from $t^2$ through $(t+1)^2-1$. Give $V$ the first $t$ positions and $U$ the last $t+1$. Denote also by $U,V$ the sets of integers allowing only their respective binary positions. Splitting every binary expansion gives $U\oplus V=\mathbb N_0$, with exactly one ordered decomposition.

Construct sparse sets of powers $D\subset V$ and $E\subset U$. Begin each with the powers at its first eight assigned positions, all strictly below position 64. For every $t\ge 8$, add $2^{d_t}$ to $D$ and $2^{e_t}$ to $E$, where

$$d_t=\lfloor t^2+t/2\rfloor,\qquad e_t=\lfloor t(t+1)+(t+1)/2\rfloor.$$

These exponents belong to the indicated halves of the square interval. Write $D(x),E(x)$ for the number of elements through $x$. The product $F(z)=D(2^z)E(2^z)$ passes through the values $t^2,t(t+1),(t+1)^2$. Each jump occurs within one unit of the midpoint of its two adjacent values. On either plateau for level $t$, the adjacent jumps have sizes at most $t+1$. Consequently

$$ |F(z)-z|\le (t+1)/2+1 \le \tfrac12\sqrt z+O(1) $$

for sufficiently large $z$, since $z=t^2+O(t)$ there.

Put $B=U+D$, $C=V+E$, and $S=B\cup C$. Both internal sums are unique. For fixed $d,e$ with $d+e\le n$, the remainder $n-d-e$ has exactly one representation in $U+V$. Hence the mixed count $r_{B,C}(n)$, with the first summand in $B$, is exactly the number of such $(d,e)$. Setting $z=\log_2 n$ gives

$$ F(z-1)\le r_{B,C}(n)\le F(z),\qquad |r_{B,C}(n)-z|\le \tfrac12\sqrt z+O(1). $$

## The lower bound on every row

Write $I=B\cap C$. Uniqueness of the $U+V$ coordinates gives $I=E\oplus D$. Each ordered representation in $I+I$ determines an ordered four-tuple of powers of two. The number of such tuples summing to any fixed positive integer is bounded by $4!\,4^3$. To see this, carry equal powers until the ordinary binary expansion remains. If a four-term expansion exists, reversing the carries requires at most three splits. At each step there are at most four terms to choose from, and a resulting multiset has at most $4!$ orders. The number of reverse steps is fixed by the binary digit sum of the target. Thus $r_I(n)\le 1536$ uniformly.

The ordered mixed pairs and their reversals are all pairs of members of $S$. Their overlap is exactly the ordered pairs from $I\times I$. Inclusion-exclusion yields

$$ r_S(n)\ge 2r_{B,C}(n)-r_I(n)\ge 2k-\sqrt{k}-O(1). $$

Here $|k-\log_2 n|\le 1$ for $n\ge1$. This implies the claimed global lower bound.

## Counting the exceptional rows

Take $T=(B+B)\cup(C+C)$. Outside $T$, each ordered representation from $S$ has one summand of each type, with no duplicates. Thus $r_S(n)=2r_{B,C}(n)$ and $|r_S(n)-2k|\le\sqrt{k}+O(1)$.

For an integer cutoff $N\ge2$ let $L=\lfloor\log_2N\rfloor+1$. Through bit $L-1$, each type owns $L/2+O(\sqrt L)$ positions in $O(\sqrt L)$ contiguous runs. Indeed each complete square interval assigns one more position to $U$ than to $V$, and the unfinished interval has only $O(\sqrt L)$ positions. On a run of $h$ bits the sum of two permitted bit patterns has at most $2^{h+1}-1$ possible values. Multiplying these independent upper bounds over runs bounds the number of distinct sums, even when carries between runs coincide. Any nonnegative summand of a sum through $N$ is itself at most $N$. It follows that each of $U+U,V+V$ has at most $2^{L/2+O(\sqrt L)}$ elements through $N$. Also $D(N),E(N)=O(\sqrt L)$. As $B+B=(U+U)+(D+D)$ and $C+C=(V+V)+(E+E)$, at most $O(L)$ shifts suffice through $N$. This gives $|T\cap[0,N]|\le\sqrt N\,2^{O(\sqrt{\log N})}$, an exceptional set of natural density zero.

## Why this particular set fails on the exceptional rows

Fix $d\in D$. For $P=2^{t^2}$ the set $U_0=U\cap[0,P)$ has $M=2^{t(t+1)/2}\ge\sqrt P$ elements. Within this finite block, complementing all allowed bits is a reflection. It yields a single row below $2P+2d$ with at least $M$ ordered representations from $U_0+d\subseteq S$. These rows give unbounded normalized counts.

Moreover, the $M^2$ pairs from the translate use at most $\sqrt P\,2^{O(\sqrt{\log P})}$ rows. Each row that satisfies the upper envelope supports $O(\log P)$ such pairs. In aggregate these rows account for $o(M^2)$ pairs. A single exceptional row accounts for at most $M$, since the first summand fixes the second. Hence at least $(1-o(1))M$ distinct upper violations occur below $2P+2d$. This explains the exponent $1/2$ in this construction and leaves open the uniform upper bound required by the registered theorem.

The obstruction also quantifies how much of this set an alternative construction could retain. If $A$ has $r_A(n)=O(\log(n+2))$ on every row, then

$$ |A\cap S\cap[0,N]|\le N^{1/4}\,2^{O(\sqrt{\log N})}. $$

Indeed, in a single translate $U+d$ or $V+e$, let $a$ be the number of retained members through $N$. Their $a^2$ ordered pairs use at most $\sqrt N\,2^{O(\sqrt{\log N})}$ possible rows by the same run count. Each row contains at most $O(\log N)$ pairs of $A$. Take square roots and sum over the $O(\sqrt{\log N})$ relevant translates. A set satisfying the lower envelope everywhere must have at least order $\sqrt{N\log N}$ members through $N$, by summing its ordered counts up to $N$. Consequently thinning this near-witness cannot supply the missing upper bound while retaining the all-row lower bound.
