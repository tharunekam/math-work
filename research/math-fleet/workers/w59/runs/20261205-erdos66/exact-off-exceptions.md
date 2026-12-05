# Exact logarithmic counts away from a sparse set

There is an explicit infinite $S\subseteq\mathbb N_0$, an absolute constant $C$, and a set of exceptions $T$ such that, writing $k(n)=\lfloor\log_2(n+1)\rfloor$,

$$ r_S(n)\ge 2k(n)-C\quad\text{for every sufficiently large }n,\qquad r_S(n)=2k(n)\quad\text{for every sufficiently large }n\notin T. $$

Here $|T\cap[0,N]|\le\sqrt N\,2^{O(\sqrt{\log N})}$. There are infinitely many upper-bound failures on $T$. This strengthens the error away from the exceptional rows in the companion construction.

## One shift per binary octave

Partition binary digit positions into $U$ and $V$ as in `sparse-exceptions.md`: the first $t$ positions of $[t^2,(t+1)^2)$ belong to $V$, the last $t+1$ to $U$. Write $U,V$ also for the corresponding sets of integers. Then $U\oplus V=\mathbb N_0$. List the $U$ positions in increasing order as $u_0,u_1,\ldots$, so $u_0=0$ and $u_i=O(i+1)$. An explicit bound is $u_i\le 4(i+1)$: among the first $t^2$ positions exactly $t(t+1)/2$ belong to $U$, and one can choose the least such $t$ with $t(t+1)/2>i$.

Take $J=1024$. For every $j\ge J$, put $b=\lfloor\sqrt j\rfloor$, $s=j-b^2$, and define

$$ e_j=2^j+2^{u_b}+2^{u_{b+1+s}}. $$

Both marker positions are strictly below $j$, since $0\le s\le 2b$ and $u_{3b+1}\le 4(3b+2)<b^2$ for $b\ge32$. Let $E$ consist of these $e_j$ and the $J-1$ additional integers $2^{u_0}+2^{u_i}$, $1\le i\le J-1$. For fixed $j$, $e_j$ is in the octave $[2^j,2^{j+1})$ and $e_j-2^j\le 2^{O(\sqrt j)}$.

For distinct $e,e'\in E$, their least differing binary position belongs to $U$. For marked shifts in different buckets it is the smaller first marker, and within one bucket it is the smaller second marker. Between a marked and an additional shift it is $u_0$, and two additional shifts differ only at $U$ positions. The 2-adic valuation of a difference of integers is precisely their least differing binary position. Every nonzero difference of elements of $V$ instead has valuation at a $V$ position. Consequently $v+e=v'+e'$ forces $v=v'$ and $e=e'$.

Put $B=U$, $C_1=V\oplus E$, and $S=B\cup C_1$. The ordered mixed count with first member in $B$ equals $E(n)=|E\cap[0,n]|$ exactly: once $e\le n$ is fixed, $n-e$ has exactly one $U+V$ representation. For $n$ larger than every additional shift, writing $j=\lfloor\log_2 n\rfloor\ge J$, exactly $j-J$ earlier marked shifts occur and the current marked shift occurs if $n\ge e_j$. Thus $E(n)=j-1+\mathbf1_{n\ge e_j}$. Outside $[2^j,e_j)$ and the points $2^a-1$, this equals $k(n)$. On every sufficiently large row $k(n)-1\le E(n)\le k(n)$: the two types of exceptional positions are disjoint for large $j$.

## Controlling overlaps and self sums

For fixed $e\in E$, there is at most one $u\in U$ of the form $v+e$ with $v\in V$, since $(U-U)\cap(V-V)=\{0\}$. For an additional shift, or a marked shift with $j$ in $U$, the choice $v=0$ works. For a marked shift with $j$ in $V$, take $h>j$ the first $U$ position and let $v=2^h-2^j\in V$. The carry moves the leading bit to $h$ and leaves both low markers in place. This proves every element of $I=B\cap C_1$ has at most three binary ones.

The number of ordered pairs from such an $I$ at any given sum is bounded by an absolute constant. For each total number $1\le l\le6$ of power-of-two terms, start at the ordinary binary expansion of the sum. In at most $l-1$ reverse carries one obtains any multiset of $l$ terms, with at most $l$ choices per reverse carry. The number of steps is fixed for each $l$. Permute the terms and choose the split between the first and second summand in at most $l!(l+1)$ ways. This bounds $r_I$ uniformly. Double-counting the mixed pairs gives $r_S(n)\ge 2E(n)-r_I(n)\ge 2k(n)-O(1)$ everywhere in the tail.

Outside $(U+U)\cup(C_1+C_1)$, every representation is mixed and the two orders are distinct, so $r_S(n)=2E(n)$. As proved by the contiguous digit-run count in `sparse-exceptions.md`, $U+U$ and $V+V$ each have at most $\sqrt N\,2^{O(\sqrt{\log N})}$ elements through $N$. The support of $C_1+C_1=(V+V)+(E+E)$ uses $O((\log N)^2)$ shifts through $N$. Enlarging these exceptional supports by the short octave intervals and the single endpoints adds at most $2^{O(\sqrt{\log N})}$ rows. This gives the stated bound on $T$ and the exact integer formula on its complement.

Finally $U\subseteq S$. The $2^{t(t+1)/2}$ elements of $U$ below $2^{t^2}$ reflect into one another when their allowed bits all flip. Each contributes to one common ordered sum of size less than $2^{t^2+1}$. Hence $r_S(n)/\log n$ is unbounded on a subsequence. The uniform upper bound in Erdős 66 remains open.

There is a universal obstruction to making the exceptional set for this **exact even-valued formula** arbitrarily small. At $n=2a$, all off-diagonal ordered representations occur in swapped pairs. The single diagonal representation occurs exactly when $a\in S$. Thus every $2a$ with $a\in S$ differs from the even target. Moreover $|S\cap[0,M]|^2\ge\sum_{n\le M}r_S(n)\gg M\log M$ under the global logarithmic lower bound. Taking $M=\lfloor N/2\rfloor$ forces at least order $\sqrt{N\log N}$ exceptions through $N$ to exact equality, for any such set. This parity calculation is compatible with the original limiting problem, which allows bounded errors on these rows.
